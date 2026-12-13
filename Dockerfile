# pq-verify's container image: the release's wheel, in a slim Python image
# pinned by digest, run as a user that is not root.
#
# The build context is the wheel in dist/ and the constraints file, nothing
# else (.dockerignore), so the image cannot be built from this checkout's
# source. release.yml's image job builds it from the wheel its build job made
# and attested, once it has verified that attestation, and pushes it to GHCR.
# Dependabot proposes new digests for the base below.
# oci-image.yml builds a pull request's wheel the same way, and pushes
# nothing. To build one yourself:
#
#   python -m build --wheel && docker build --tag pq-verify-local .
FROM python:3.13-slim@sha256:168d3a5d10f2152f8e8d77b6843ac82c22a846cfefeef7afdf9aa630404e82a7

ARG VERSION=""
LABEL org.opencontainers.image.title="pq-verify" \
      org.opencontainers.image.description="Independent verification of post-quantum implementations" \
      org.opencontainers.image.source="https://github.com/bigDSanalyst/pq-verify" \
      org.opencontainers.image.licenses="MIT" \
      org.opencontainers.image.version="${VERSION}"

# pq-verify compiles its engines and drivers when it runs: gcc and g++, with
# libc6-dev's headers, and binutils for objdump. Nothing else is installed:
# valgrind, gdb, CBMC, Z3 and Coq are not in the image, and the checks that
# need them (--constant-time, --audit-source, the Coq proofs) report that
# they could not run.
RUN apt-get update \
 && apt-get install -y --no-install-recommends gcc g++ libc6-dev binutils \
 && rm -rf /var/lib/apt/lists/*

# The wheel, with its reference implementations (the [full] extra) at the
# versions constraints-reference.txt pins. Exactly one wheel, or the build
# stops.
COPY dist/ /tmp/dist/
COPY constraints-reference.txt /tmp/
RUN set -eu; \
    set -- /tmp/dist/pq_verify-*-py3-none-any.whl; \
    if [ "$#" -ne 1 ] || [ ! -f "$1" ]; then \
        echo "expected one pq-verify wheel in dist/, found: $*" >&2; exit 1; \
    fi; \
    python -m pip install --no-cache-dir --root-user-action=ignore \
        --disable-pip-version-check -c /tmp/constraints-reference.txt "$1[full]"; \
    rm -rf /tmp/dist /tmp/constraints-reference.txt

RUN useradd --create-home --uid 10001 --user-group pqv \
 && mkdir /work \
 && chown pqv:pqv /work
USER pqv
WORKDIR /work
ENTRYPOINT ["pq-verify"]
CMD ["--help"]
