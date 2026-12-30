"""Rational checks for the numerical inequalities in Sections 2--4."""
from fractions import Fraction as Q


def require(ok):
    if not ok:
        raise ArithmeticError("failed rational bound")


def unit_log(x):
    """Enclose log(x) for 1 <= x <= 2 using its atanh series."""
    require(1 <= x <= 2)
    y = (x - 1) / (x + 1)
    n = 24
    lower = 2 * sum(y**j / j for j in range(1, 2*n, 2))
    return lower, lower + 2 * y**(2*n+1) / ((2*n+1) * (1-y*y))


def enclose(x):
    x = Q(x)
    k = 0
    while x > 2:
        x /= 2
        k += 1
    a, b = unit_log(x)
    c, d = unit_log(Q(2))
    return a + k*c, b + k*d


def log_bounds(x, lo, hi):
    a, b = enclose(x)
    require(Q(lo) < a <= b < Q(hi))


log_bounds(2, ".693", ".694")
log_bounds(3, "1.098", "1.099")
log_bounds(19, "2.94", "2.95")
log_bounds(1000, "6.9", "7")
log_bounds(Q(2000, 1001), ".69", ".70")
log_bounds(8000000, "15.89", "16")
log_bounds(128000000, "18.66", "19")
log_bounds(32, "3.46", "3.47")

# Convexity comparison at the two ends of the forbidden interval.
require(Q(1, 2) - 1/(4*Q("6.9")) > Q(".46"))
require(1 / (4*Q("1.098")) < Q(".228"))
require(2*Q(".46")*Q("1.098") > 1)
require(min(Q(".022")*1000, Q(1000, 8*7)) > 2+2*7)
require(Q(".23567") - Q(1, 6) > Q(".069"))
require((Q(5, 3)+3)*Q(".694") + (Q(1, 2)+Q(11, 5)+Q(1, 6))*Q("1.099") + Q(79, 180) < 10)

weights = [736, 472, 400, 328, 270, 230, 199, 173, 154, 138]
delta = sum(Q(u-v, 1000*(2*j-1))
            for j, (u, v) in enumerate(zip(weights, weights[1:]), 2))
require(Q(".128844") < delta < Q(".129"))
require((4*16*Q("3.47")+20*16)/8000000 < Q(".0001"))


def cutoff(a, length_gain, L, K, left, right):
    # L is a lower bound for log(a). Both comparisons improve for larger a.
    require(a / Q(19) > (3594641 if K == Q(".2") else 2))
    lower = Q(".069") * length_gain * (L-1)/2
    upper = (Q(".607156") + Q(".736")*Q(".2")/L**2
             + Q(".129")*K/(L-Q("2.95"))**2 + Q(".0001"))
    require(lower > left > right > upper)
    print(f"a >= {a}, gain {length_gain}: left > {left} > {right} > right")


cutoff(128000000, 1, Q("18.66"), Q(".2"), Q(".6092"), Q(".6081"))
cutoff(8000000, Q(6, 5), Q("15.89"), Q("3.965"), Q(".6164"), Q(".6111"))
