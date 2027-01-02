"""Audit results written by hand, for the tests of what a report says about
them: which rule a finding files under, what keys it, how SARIF shows it."""
from pq_verify import verdict as V


def as_audited(detail, cannot=(), findings=False, required=(), **rest):
    """An audit's result with the stage counts `detail`, {stage: (passed,
    total)}, as the audit gives it: its totals, each stage's outcome and the
    verdict from them (pq_verify.verdict). A report takes its verdict from the
    outcomes and is CANNOT VERIFY when a result's own fields disagree, so a
    result written by hand has to agree as an audit's does. `cannot` names the
    stages that could not be checked; `findings` says there are findings
    outside the stages; `required` names stages the audit requires, so one
    that is not in `detail` was not run."""
    outcomes = V.stage_outcomes(detail, required=required, cannot=cannot)
    status, verified = V.verdict(outcomes, findings)
    return dict({"verified": verified, "status": status, "outcomes": outcomes,
                 "passed": sum(p for p, _ in detail.values()),
                 "total": sum(t for _, t in detail.values()), "detail": detail}, **rest)
