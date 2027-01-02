"""pq-verify's own verdict code, with one mistake planted in it at a time: a
mutation test of its unit tests.

Would they notice a mistake? In each function below, this makes the slips
that are easy to make, one at a time, and runs the unit tests on each, in this
process. If they all still pass, no unit test holds that piece of the
function, and this fails with the line and the slip.

The functions are those between an audit's checks and its verdict: all of
pq_verify/verdict.py and, in pq_verify/response.py, the comparison of an
answer and the scoring of an LMS signature. The slips are made on the syntax
tree; _EXAMPLES has each kind.
"""
import ast
import copy
import functools
import importlib
import inspect

import pytest

from tests import test_pqverify, test_scoring_units, test_verdict_gates

# The unit tests: every one in tests/test_scoring_units.py, then the earlier
# ones of verdict.py, the slowest last, since the first that fails is enough.
_UNITS = [f for name, f in vars(test_scoring_units).items() if name.startswith("test_")]
_UNITS += [
    test_verdict_gates.test_finalize_refuses_a_report_that_disagrees_with_its_outcomes,
    test_verdict_gates.test_finalize_takes_each_way_an_audit_says_a_stage_did_not_run,
    test_pqverify.test_finalize_refuses_a_report_that_disagrees_with_its_outcomes,
    test_pqverify.test_stage_outcomes_follow_each_audit_s_policy,
    test_pqverify.test_the_verdict_rule_holds_on_every_combination_of_outcomes]

# {function: {slip: why it changes nothing that a caller could see}}. There is
# none: every slip is noticed.
_EQUIVALENT = {}

# an outcome, a verdict, or an answer's score, one taken for another
_WORDS = [("PASS", "FAIL", "CANNOT_CHECK", "NOT_RUN", "NOT_APPLICABLE"),
          ("VERIFIED", "FINDINGS", "CANNOT"), ("'ok'", "'mismatch'", "'malformed'")]

_OTHERS = {ast.Eq: [ast.NotEq], ast.NotEq: [ast.Eq], ast.Is: [ast.IsNot], ast.IsNot: [ast.Is],
           ast.In: [ast.NotIn], ast.NotIn: [ast.In], ast.Lt: [ast.LtE, ast.GtE],
           ast.LtE: [ast.Lt, ast.Gt], ast.Gt: [ast.GtE, ast.LtE], ast.GtE: [ast.Gt, ast.Lt],
           ast.And: [ast.Or], ast.Or: [ast.And], ast.Add: [ast.Sub], ast.Sub: [ast.Add],
           ast.Mult: [ast.FloorDiv], ast.FloorDiv: [ast.Mult]}


def _expr(text):
    return ast.parse(text, mode="eval").body


def _slips(node, field):
    """`node`, which its parent has as `field`, with one slip in it: each
    there is."""
    def but(**changed):
        new = copy.copy(node)
        for name, value in changed.items():
            setattr(new, name, value)
        return new

    def one_left_out(values):
        return [values[:i] + values[i + 1:] for i in range(len(values))]
    if isinstance(node, ast.Compare):
        for i, op in enumerate(node.ops):
            for other in _OTHERS[type(op)]:
                yield but(ops=[*node.ops[:i], other(), *node.ops[i + 1:]])
    elif isinstance(node, ast.BoolOp):
        yield but(op=_OTHERS[type(node.op)][0]())
        for rest in one_left_out(node.values):
            yield but(values=rest) if len(rest) > 1 else rest[0]
    elif isinstance(node, ast.BinOp) and type(node.op) in _OTHERS:
        if not any(isinstance(x, ast.List) or isinstance(x, ast.Constant)
                   and isinstance(x.value, str) for x in (node.left, node.right)):
            yield but(op=_OTHERS[type(node.op)][0]())       # a list or a string has no -
        yield from (node.left, node.right)
    elif isinstance(node, ast.UnaryOp) and isinstance(node.op, ast.Not):
        yield node.operand
    elif isinstance(node, ast.Constant) and isinstance(node.value, bool):
        yield _expr(repr(not node.value))
    elif isinstance(node, ast.Constant) and isinstance(node.value, int):
        yield from (_expr(repr(node.value + 1)), _expr(repr(node.value - 1)))
    elif isinstance(node, ast.Tuple) and field in ("comparators", "iter", "type"):
        yield from (but(elts=rest) for rest in one_left_out(node.elts))
    elif field == "iter":
        yield _expr(f"list({ast.unparse(node)})[:1]")       # only the first is looked at
    elif isinstance(node, (ast.Name, ast.Constant)):
        for words in (w for w in _WORDS if ast.unparse(node) in w):
            yield from (_expr(w) for w in words if w != ast.unparse(node))
    if field in ("test", "ifs"):
        yield from (_expr("True"), _expr("False"))


def _mutants(fn):
    """Each slip in the function `fn`: its line, and the slip in words. `fn`
    has it while the caller looks at it, and is as it was once the next one is
    asked for."""
    first = {}                          # the line that gives each name its first value
    for n in ast.walk(fn):
        if isinstance(n, ast.Name) and isinstance(n.ctx, ast.Store):
            first[n.id] = min(n.lineno, first.get(n.id, n.lineno))

    def only_effect(n):
        return (isinstance(n, ast.Expr) and isinstance(n.value, ast.Call)
                or isinstance(n, ast.Assign) and all(
                    first[x.id] < n.lineno for t in n.targets for x in ast.walk(t)
                    if isinstance(x, ast.Name) and isinstance(x.ctx, ast.Store)))
    for parent in list(ast.walk(fn)):
        for field, value in list(ast.iter_fields(parent)):
            many = isinstance(value, list)
            for i, node in list(enumerate(value)) if many else [(0, value)]:
                if not isinstance(node, ast.AST):
                    continue
                put = functools.partial(value.__setitem__, i) if many else (
                    functools.partial(setattr, parent, field))
                for new in [ast.Pass()] if only_effect(node) else _slips(node, field):
                    put(new)
                    yield node.lineno, f"{ast.unparse(node)}  ->  {ast.unparse(new)}"
                    put(node)


# {a function's body: what becomes of its pieces, one at a time}
_EXAMPLES = {
    "return a == b": ["a != b"],
    "return a < b": ["a <= b", "a >= b"],
    "return 0 <= a <= b": ["0 < a <= b", "0 > a <= b", "0 <= a < b", "0 <= a > b", "1", "-1"],
    "return a is not None": ["a is None"],
    "return a and b": ["a or b", "b", "a"],
    "return a or b or c": ["a and b and c", "b or c", "a or c", "a or b"],
    "return not a": ["a"],
    "return a in (b, c)": ["a not in (b, c)", "(c,)", "(b,)"],
    "return True": ["False"],
    "return VERIFIED, 'ok', 'else'": ["FINDINGS", "CANNOT", "'mismatch'", "'malformed'"],
    "return a // 2 * b": ["a // 2 // b", "a // 2", "b", "a * 2", "a", "2", "3", "1"],
    "return a + [b]": ["a", "[b]"],
    "return b if a else c": ["True", "False"],
    "return [b for b in (a, c) if b]": ["(c,)", "(a,)", "True", "False"],
    "for a in b: c": ["list(b)[:1]"],
    "try: a\n    except (b, c): d": ["(c,)", "(b,)"],
    "a = b; a = c; b.x = a; a()": ["pass"] * 3,     # all but the one that gives a its first value
}


@pytest.mark.parametrize("body", _EXAMPLES)
def test_the_slips_that_are_made(body):
    """The function is left as it was."""
    [fn] = ast.parse("def f():\n    " + body.replace("; ", "\n    ")).body
    before = ast.dump(fn)
    made = [slip.partition("  ->  ")[2] for _, slip in _mutants(fn)]
    assert sorted(made) == sorted(_EXAMPLES[body])
    assert ast.dump(fn) == before


def _calls(test):
    """A test function's calls: one, or one for each combination of what it is
    parametrized with."""
    calls = [test]
    for mark in getattr(test, "pytestmark", ()):
        assert mark.name == "parametrize", (test, mark)
        names = [n.strip() for n in mark.args[0].split(",")]
        calls = [functools.partial(c, **dict(zip(names, row if len(names) > 1 else [row])))
                 for c in calls for row in mark.args[1]]
    return calls


def _fails(call):
    try:
        call()
    except (Exception, pytest.fail.Exception):      # pytest's own is not an Exception
        return True
    return False


def _not_noticed(module, name, tests):
    """How many slips there are in the function, and those that every test
    passes on, each with its line."""
    real, count, left = getattr(module, name), 0, []
    [fn] = [n for n in ast.parse(inspect.getsource(module)).body
            if isinstance(n, ast.FunctionDef) and n.name == name]
    calls = [c for t in tests for c in _calls(t)]

    def install():
        tree = ast.fix_missing_locations(ast.Module([fn], type_ignores=[]))
        exec(compile(tree, module.__file__, "exec"), vars(module))
    try:
        install()
        for call in calls:              # the control: as it is, they all pass
            call()
        for line, slip in _mutants(fn):
            count += 1
            install()
            if not any(map(_fails, calls)):
                left.append((line, slip))
    finally:
        setattr(module, name, real)
    return count, left


_VERDICT, _RESPONSE = map(importlib.import_module, ("pq_verify.verdict", "pq_verify.response"))
_FUNCTIONS = [(_VERDICT, n.name) for n in ast.parse(inspect.getsource(_VERDICT)).body
              if isinstance(n, ast.FunctionDef)]
_FUNCTIONS += [(_RESPONSE, "_compare"), (_RESPONSE, "_score_lms_siggen")]


@pytest.mark.parametrize("module, name", _FUNCTIONS, ids=[name for _, name in _FUNCTIONS])
def test_the_unit_tests_notice_every_slip(module, name):
    count, left = _not_noticed(module, name, _UNITS)
    print(f"{module.__name__}.{name}: {count} slips, {count - len(left)} noticed")
    assert count and sorted(s for _, s in left) == sorted(_EQUIVALENT.get(name, ())), (
        f"every unit test passes with these slips in {name}:\n"
        + "\n".join(f"  line {line}: {slip}" for line, slip in left))


def test_a_slip_that_no_unit_test_notices_is_named():
    """The control. Without the unit test of a response that gives no public
    key, the slips that only it notices are left; without any, all are. The
    function is the original again afterwards."""
    real = _RESPONSE._score_lms_siggen
    without = test_scoring_units.test_a_response_group_without_a_public_key_is_malformed
    _, left = _not_noticed(_RESPONSE, "_score_lms_siggen", [t for t in _UNITS if t != without])
    assert sorted(s for _, s in left) == [
        "'malformed'  ->  'mismatch'", "'malformed'  ->  'ok'",
        "pk_hex is None  ->  False", "rgroup or {}  ->  rgroup"]
    count, left = _not_noticed(_RESPONSE, "_score_lms_siggen", [])
    assert count == len(left) > 30
    assert _RESPONSE._score_lms_siggen is real
