
/* tests/fuzz_gf2_harness.c - compiled fuzz for the GF(2) engine (M4RI-labelled solver).
 * The validation notebook embeds this same copy until the file is committed. */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#include "gf2_bfpass_v1_pretty.c"   /* engine TU included directly: statics stay visible */

static uint64_t s_state[4];
static uint64_t rotl64(uint64_t x, int k){ return (x<<k)|(x>>(64-k)); }
static uint64_t rnd64(void){
  uint64_t r = rotl64(s_state[1]*5,7)*9;
  uint64_t t = s_state[1]<<17;
  s_state[2]^=s_state[0]; s_state[3]^=s_state[1]; s_state[1]^=s_state[2];
  s_state[0]^=s_state[3]; s_state[2]^=t; s_state[3]=rotl64(s_state[3],45);
  return r;
}
static void seed_prng(uint64_t x){
  for(int i=0;i<4;i++){
    x += 0x9E3779B97F4A7C15ULL;
    uint64_t z = x;
    z = (z^(z>>30))*0xBF58476D1CE4E5B9ULL;
    z = (z^(z>>27))*0x94D049BB133111EBULL;
    s_state[i] = z^(z>>31);
  }
  if(!s_state[0]&&!s_state[1]&&!s_state[2]&&!s_state[3]) s_state[0]=1;
}
static uint32_t rnd_below(uint32_t n){ return (uint32_t)(rnd64()%n); }

static GF2System sysP, sysA, sysB, sysC;
static GF2Result resA, resB, resC;
static GF2NullSpace nsB;
static int *enum_buf;
static long n_cases = 0;
static const char *fam = "";

_Noreturn static void fail(const char *what, int n, int m){
  fprintf(stderr, "FAIL [%s] n=%d m=%d (case #%ld): %s\n", fam, n, m, n_cases, what);
  exit(1);
}

/* Row from a dense bitmask. Valid only for n<=64: the mask must fit one
 * 64-bit word. Rows for larger n go through gf2_add_xor with an explicit
 * variable list (gen_random_system below) - a 32-bit mask cannot address
 * v>=32, which is UB and silently aliased columns on x86. */
static void add_row(int n, uint64_t mask, int par){
  int vs[GF2_MAX_VARS]; int nv = 0;
  if(n > 64) fail("add_row bitmask form is only valid for n<=64", n, -1);
  for(int v=0; v<n; v++) if((mask>>v)&1ULL) vs[nv++]=v;
  if(gf2_add_xor(&sysP, vs, nv, par)) fail("gf2_add_xor rejected a row", n, -1);
}

static void gen_random_system(int n, int m, uint32_t dens_pm, int planted){
  uint8_t xs[GF2_MAX_VARS];
  for(int v=0; v<n; v++) xs[v] = (uint8_t)rnd_below(2);
  if(gf2_init(&sysP, n)) fail("gf2_init", n, m);
  for(int r=0; r<m; r++){
    int vs[GF2_MAX_VARS]; int nv = 0; int par = 0;
    for(int v=0; v<n; v++)
      if(rnd_below(1000) < dens_pm){ vs[nv++] = v; if(planted) par ^= xs[v]; }
    if(!planted) par = (int)rnd_below(2);
    if(gf2_add_xor(&sysP, vs, nv, par)) fail("gf2_add_xor rejected a row", n, -1);
  }
}

static void oracle_verify(const int *asg, int n, int m, const char *what){
  for(int i=0; i<m; i++){
    int sum = sysP.parity[i];
    for(int j=0; j<n; j++)
      if(sysP.rows[i][j/64] & (1ULL<<(j%64))) sum ^= asg[j];
    if(sum & 1) fail(what, n, m);
  }
}

static void negative_control(const GF2Result *res, int n, int m){
  int c = -1;
  for(int j=0; j<n; j++) if(res->pivot_row[j] >= 0){ c = j; break; }
  if(c < 0) return;
  int tmp[GF2_MAX_VARS];
  memcpy(tmp, res->assignment, sizeof(int)*(size_t)n);
  tmp[c] ^= 1;
  for(int i=0; i<m; i++){
    int sum = sysP.parity[i];
    for(int j=0; j<n; j++)
      if(sysP.rows[i][j/64] & (1ULL<<(j%64))) sum ^= tmp[j];
    if(sum & 1) return;
  }
  fail("negative control did NOT fire - oracle is vacuous", n, m);
}

static void check_nullspace(int n, int m){
  gf2_nullspace(&sysB, &resB, &nsB);
  int nf = 0;
  for(int c=0; c<n; c++) if(resB.pivot_row[c]==-1) nf++;
  if(nsB.num_free != nf)                 fail("nullspace free-count mismatch", n, m);
  if(nf != n - resB.num_pivots)          fail("num_free != n - num_pivots", n, m);
  int bmax = (nf < GF2_NS_MAX_FREE) ? nf : GF2_NS_MAX_FREE;
  for(int fi=0; fi<bmax; fi++){
    int fc = nsB.free_cols[fi];
    if(resB.pivot_row[fc] != -1)         fail("basis free col is not free", n, m);
    for(int c=0; c<n; c++){
      int other_free = 0;
      for(int fj=0; fj<bmax; fj++) if(fj!=fi && nsB.free_cols[fj]==c) other_free=1;
      if(c==fc && nsB.basis[fi][c]!=1)   fail("basis unit missing", n, m);
      if(other_free && nsB.basis[fi][c]) fail("basis nonzero at other free col", n, m);
    }
    for(int i=0; i<m; i++){
      int sum = 0;
      for(int j=0; j<n; j++)
        if(nsB.basis[fi][j] && (sysP.rows[i][j/64] & (1ULL<<(j%64)))) sum ^= 1;
      if(sum) fail("basis vector not a homogeneous solution (pristine)", n, m);
    }
  }
  if(nf <= 10){
    int total = 1 << nf;
    long got = gf2_enumerate(&sysB, &resB, &nsB, enum_buf, total, n);
    if(got != total) fail("gf2_enumerate returned wrong count", n, m);
    for(long s2=0; s2<got; s2++)
      oracle_verify(enum_buf + s2*(long)n, n, m, "enumerated solution fails pristine oracle");
    if(nf==0 && memcmp(enum_buf, resB.assignment, sizeof(int)*(size_t)n))
      fail("nf==0: enumerated solution != assignment", n, m);
  }
}

static void run_case_ex(int n, int m, int expect_sat){
  n_cases++;
  memset(&resA,0,sizeof resA);
  memset(&resB,0,sizeof resB);
  sysA = sysP;  solve_direct(&sysA, &resA);
  sysB = sysP;  solve_m4ri(&sysB, &resB);

  if(resA.satisfiable != resB.satisfiable) fail("sat mismatch direct vs m4ri", n, m);
  if(memcmp(resA.pivot_row, resB.pivot_row, sizeof(int)*(size_t)n))
    fail("pivot_row mismatch (RREF not unique?)", n, m);
  if(resA.num_pivots != resB.num_pivots) fail("pivot count mismatch", n, m);
  int nfA=0; for(int c=0;c<n;c++) if(resA.pivot_row[c]==-1) nfA++;
  if(nfA != n - resA.num_pivots) fail("free vars != n - pivots", n, m);
  if(expect_sat>=0 && resA.satisfiable != expect_sat)
    fail("satisfiability disagrees with brute-force oracle", n, m);

  /* Documents engine defect #3: gf2_verify against an already-solved system
     passes trivially. This harness never relies on it - every oracle uses sysP. */
  if(resA.satisfiable){
    oracle_verify(resA.assignment, n, m, "direct assignment fails pristine oracle");
    oracle_verify(resB.assignment, n, m, "m4ri assignment fails pristine oracle");
    if(gf2_verify(&sysP, resB.assignment)!=1) fail("gf2_verify(pristine) disagrees with oracle", n, m);
    negative_control(&resB, n, m);
    check_nullspace(n, m);
  }

  memset(&resC,0,sizeof resC);
  sysC = sysP;  gf2_solve(&sysC, &resC);
  const GF2Result *chosen = resC.used_m4ri ? &resB : &resA;
  if(resC.satisfiable != chosen->satisfiable) fail("dispatch: sat disagrees", n, m);
  if(resC.num_pivots != chosen->num_pivots)   fail("dispatch: pivot count", n, m);
  if(resC.satisfiable &&
     memcmp(resC.assignment, chosen->assignment, sizeof(int)*(size_t)n))
    fail("dispatch: assignment disagrees", n, m);
}
static void run_case(int n, int m){ run_case_ex(n, m, -1); }

static int brute_sat(int n, int m){
  int a[GF2_MAX_VARS];
  for(long long mask=0; mask < (1LL<<n); mask++){
    for(int j=0; j<n; j++) a[j] = (int)((mask>>j)&1);
    int ok = 1;
    for(int i=0; i<m && ok; i++){
      int sum = sysP.parity[i];
      for(int j=0; j<n; j++)
        if(sysP.rows[i][j/64] & (1ULL<<(j%64))) sum ^= a[j];
      if(sum & 1) ok = 0;
    }
    if(ok) return 1;
  }
  return 0;
}

int main(int argc, char **argv){
  uint64_t sd    = argc>1 ? strtoull(argv[1], NULL, 0) : 20261206ULL;
  int     rounds = argc>2 ? atoi(argv[2]) : 1;
  enum_buf = malloc((size_t)1024 * GF2_MAX_VARS * sizeof(int));
  if(!enum_buf){ fprintf(stderr, "oom: enum_buf\n"); return 2; }

  for(int it=0; it<rounds; it++){
    seed_prng(sd + (uint64_t)it*0x100000001B3ULL);

    fam="exhaustive-small";
    for(int n=1; n<=4; n++){
      int nmask = 1<<n;
      for(uint32_t a=0; a<(uint32_t)nmask; a++) for(int pa=0; pa<2; pa++){
        gf2_init(&sysP, n); add_row(n,a,pa); run_case(n,1);
        for(uint32_t b=0; b<(uint32_t)nmask; b++) for(int pb=0; pb<2; pb++){
          gf2_init(&sysP, n); add_row(n,a,pa); add_row(n,b,pb); run_case(n,2);
        }
      }
    }
    { int n=2, types[8], pt[8], nt=0;
      for(uint32_t a=0;a<4;a++) for(int p=0;p<2;p++){ types[nt]=(int)a; pt[nt]=p; nt++; }
      for(int i=0;i<nt;i++) for(int j=i;j<nt;j++) for(int k2=j;k2<nt;k2++){
        gf2_init(&sysP,n);
        add_row(n,(uint32_t)types[i],pt[i]);
        add_row(n,(uint32_t)types[j],pt[j]);
        add_row(n,(uint32_t)types[k2],pt[k2]);
        run_case(n,3);
      }
    }

    fam="random";
    for(int t=0; t<200; t++){
      int n = 1 + (int)rnd_below(300), m = (int)rnd_below(300);
      gen_random_system(n, m, 1 + rnd_below(999), (int)rnd_below(2));
      run_case(n, m);
    }

    fam="boundary";
    {
      static const int ns[] = {62,63,64,65,126,127,128,186,187,249,250,251,
                               252,253,254,255,256,257,258,259,262,263,264,300};
      for(size_t i=0; i<sizeof(ns)/sizeof(ns[0]); i++){
        int n = ns[i], ms[3] = { n/2, n, n+17 };
        if(ms[2] > 400) ms[2] = 400;
        for(int mi=0; mi<3; mi++) for(int planted=0; planted<2; planted++){
          gen_random_system(n, ms[mi], 500, planted);
          run_case(n, ms[mi]);
        }
      }
    }

    fam="degenerate";
    gf2_init(&sysP,10); add_row(10,0,0); add_row(10,0,0); run_case(10,2);
    gf2_init(&sysP,10); add_row(10,0,0); add_row(10,0,1); run_case(10,2);
    gf2_init(&sysP,10); add_row(10,1u<<7,1); add_row(10,1u<<7,0); run_case(10,2);
    gf2_init(&sysP,4);  add_row(4,0x3,1); add_row(4,0x6,0); add_row(4,0xC,1); run_case(4,3);
    gf2_init(&sysP,12); for(int i=0;i<12;i++) add_row(12,1ULL<<i,(int)rnd_below(2)); run_case(12,12);
    gf2_init(&sysP,12); for(int i=0;i<12;i++) add_row(12,1ULL<<i,(int)rnd_below(2));
                        add_row(12,1u<<0,1); run_case(12,13);
    gf2_init(&sysP,12);
    for(int r2=0;r2<6;r2++){ uint64_t mk=0;
      for(int v=5;v<12;v++) if(rnd_below(2)) mk|=1ULL<<v;
      add_row(12,mk,(int)rnd_below(2)); }
    run_case(12,6);
    gf2_init(&sysP,6); add_row(6,0x5,1); add_row(6,0x14,1);
    add_row(6,0x10,1); add_row(6,0x0,0); run_case(6,4);
    gf2_init(&sysP,0); add_row(0,0,0); add_row(0,0,1); run_case(0,2);
    gf2_init(&sysP,0); add_row(0,0,0); run_case(0,1);
    gf2_init(&sysP,16); run_case(16,0);
    gf2_init(&sysP,1);  add_row(1,1,1); run_case(1,1);

    fam="brute-oracle";
    for(int t=0; t<60; t++){
      int n = 1 + (int)rnd_below(12), m = 1 + (int)rnd_below(12);
      gen_random_system(n, m, 200 + rnd_below(700), (int)rnd_below(2));
      run_case_ex(n, m, brute_sat(n, m));
    }
  }
  printf("gf2 fuzz: OK - %ld systems, 0 failures (seed=%llu rounds=%d)\n",
         n_cases, (unsigned long long)sd, rounds);
  free(enum_buf);
  return 0;
}
