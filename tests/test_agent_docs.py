"""AGENTS.md, and the flags the package and the docs name, held to the code.

(a) AGENTS.md stays short (100 lines at most) and CLAUDE.md imports it.
(b) Every PQVnnn AGENTS.md names is a rule in pq_verify.report.RULES.
(c) Every --flag of a `pq-verify` command in the Markdown at the repository's
    root or in docs/ is an option of pq_verify.cli.build_parser(). CHANGELOG.md
    is left out: its history may name flags since removed.
(d) Every string literal in pq_verify/ that names a --flag sharing its first
    word with a real option (--fresh, beside --fresh-key) is a real option, so
    a message or a docstring cannot send a user to a flag that does not exist.

Each check is also run on a planted fault, which it must catch.
"""
import io
import re
import tokenize
from pathlib import Path

import pytest

from pq_verify import report
from pq_verify.cli import build_parser

ROOT = Path(__file__).resolve().parent.parent

FLAG = re.compile(r"(?<![\w-])--([a-z][a-z0-9]*(?:-[a-z0-9]+)*)")
# `pq-verify` as a command: at the start of a line or after a space, a
# backtick, "$", "(", "|", ";" or "&", and followed by its arguments. Not
# bigDSanalyst/pq-verify, pq-verify's, or pq-verify[full].
COMMAND = re.compile(r"(?:^|(?<=[\s`$(|;&]))pq-verify(?=[ \t])")
# Where a command's arguments end: its inline code span, a pipe, a list.
COMMAND_END = re.compile(r"`|\||;|&&|\s#\s")
# On Python 3.12+ an f-string is tokens of its own, its text in FSTRING_MIDDLE;
# before 3.12 it is one STRING token. Reading both checks the same text.
STRING_TOKENS = {tokenize.STRING} | (
    {tokenize.FSTRING_MIDDLE} if hasattr(tokenize, "FSTRING_MIDDLE") else set())

# Strings that name a flag of another program, or test a prefix of argv:
# (file under pq_verify/, flag) -> why it is not a pq-verify option.
NOT_OUR_FLAGS = {
    ("cli.py", "--dsa"): "an argv prefix test: --dsa-abi and --dsa-symbol",
    ("ct_audit.py", "--no-show-raw-insn"): "objdump's",
    ("ct_div.py", "--no-show-raw-insn"): "objdump's",
    ("fndsa.py", "--check"): "tools/pin_fndsa_vectors.py's",
    ("source_audit.py", "--json-ui"): "CBMC's",
}


def _options():
    return {o for a in build_parser()._actions for o in a.option_strings
            if o.startswith("--")}


def _docs():
    """The Markdown at the root and in docs/, CHANGELOG.md left out."""
    found = sorted(ROOT.glob("*.md")) + sorted((ROOT / "docs").glob("*.md"))
    return [p for p in found if p.name != "CHANGELOG.md"]


def _command_flags(text):
    """(line, flag) for every flag of every `pq-verify` command in text."""
    out = []
    for n, line in enumerate(text.splitlines(), 1):
        for c in COMMAND.finditer(line):
            args = line[c.end():]
            end = COMMAND_END.search(args)
            out += [(n, "--" + m.group(1))
                    for m in FLAG.finditer(args[:end.start()] if end else args)]
    return out


def _string_flags(source):
    """(line, flag) for every --flag in a string literal of source; a flag
    followed by "-*" (--audit-*) names a family, not a flag."""
    out = []
    for tok in tokenize.generate_tokens(io.StringIO(source).readline):
        if tok.type not in STRING_TOKENS:
            continue
        for m in FLAG.finditer(tok.string):
            if tok.string[m.end():m.end() + 2] == "-*":
                continue
            out.append((tok.start[0] + tok.string.count("\n", 0, m.start()),
                        "--" + m.group(1)))
    return out


def _unreal(flags, options):
    """The flags that share a first word with an option and are not one."""
    first = {o[2:].split("-")[0] for o in options}
    return [(n, f) for n, f in flags
            if f[2:].split("-")[0] in first and f not in options]


# (a)

def test_agents_md_is_short_and_claude_md_imports_it():
    agents = (ROOT / "AGENTS.md").read_text(encoding="utf-8").splitlines()
    assert len(agents) <= 100, f"AGENTS.md is {len(agents)} lines; keep it to 100"
    claude = (ROOT / "CLAUDE.md").read_text(encoding="utf-8").splitlines()
    assert "@AGENTS.md" in [line.strip() for line in claude], \
        'CLAUDE.md has no "@AGENTS.md" line'


# (b)

def test_every_rule_agents_md_names_exists():
    named = set(re.findall(r"\bPQV\d{3}\b", (ROOT / "AGENTS.md").read_text(encoding="utf-8")))
    assert named, "AGENTS.md names no rule: this check would pass on nothing"
    assert not sorted(named - set(report.RULES)), sorted(named - set(report.RULES))


# (c)

def test_every_flag_of_a_documented_command_is_an_option():
    options, bad, seen = _options(), [], 0
    for path in _docs():
        flags = _command_flags(path.read_text(encoding="utf-8"))
        seen += len(flags)
        bad += [f"{path.relative_to(ROOT)}:{n}: {f}" for n, f in flags if f not in options]
    assert seen > 50, f"only {seen} flags of `pq-verify` commands found in the docs"
    assert not bad, bad


def test_command_flags_catches_a_flag_that_is_not_an_option():
    planted = ("```bash\npq-verify --emit-prompt ML-KEM-768 --fresh audit.key\n```\n"
               "Run `pq-verify --acvp-all`, then `gh release view --repo x/pq-verify`.\n"
               "bigDSanalyst/pq-verify --not-a-command\n")
    flags = _command_flags(planted)
    assert flags == [(2, "--emit-prompt"), (2, "--fresh"), (4, "--acvp-all")], flags
    assert [f for _, f in flags if f not in _options()] == ["--fresh"]


# (d)

def test_every_flag_a_package_string_names_is_an_option():
    options, flagged = _options(), set()
    bad = []
    for path in sorted((ROOT / "pq_verify").rglob("*.py")):
        rel = path.relative_to(ROOT / "pq_verify").as_posix()
        for n, f in _unreal(_string_flags(path.read_text(encoding="utf-8")), options):
            if (rel, f) in NOT_OUR_FLAGS:
                flagged.add((rel, f))
            else:
                bad.append(f"pq_verify/{rel}:{n}: {f}")
    stale = sorted(set(NOT_OUR_FLAGS) - flagged)
    assert not stale, f"NOT_OUR_FLAGS entries no string names any more: {stale}"
    assert not bad, bad


def test_string_flags_catches_a_flag_that_is_not_an_option():
    planted = ('"""Run:\n\n    pq-verify --emit-prompt SET --fresh --fresh-key k\n"""\n'
               'msg = f"use --fresh for an audit, {x} with --audit-*"\n'
               'ok = "--fresh-key FILE"\n')
    flags = _string_flags(planted)
    assert (3, "--fresh") in flags and (5, "--fresh") in flags, flags
    assert not [f for _, f in flags if f.startswith("--audit")], flags
    assert _unreal(flags, _options()) == [(3, "--fresh"), (5, "--fresh")]


@pytest.mark.parametrize("flag", ["--json-ui", "--dsa", "--check"])
def test_a_first_word_shared_with_an_option_is_what_marks_a_flag(flag):
    """A flag outside the allowlist that shares a first word with a real
    option is reported; one that shares none (objdump's --demangle) is not."""
    options = _options()
    assert _unreal([(1, flag)], options) == [(1, flag)]
    assert _unreal([(1, "--demangle")], options) == []
