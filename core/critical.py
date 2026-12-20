"""Storage costs and rejected deposits in the critical regime (Sections 6–9)."""

import math
import numpy as np
from scipy.linalg import eigh_tridiagonal
from scipy.optimize import brentq, minimize_scalar


def spill_projection(resource_cov, cross_cov, scaled_spill):
    """Return Cᵀ S⁺ s for the specified law (Theorem 6.5).

    Use long-run covariances of the uncapped increments and the capacity-scaled
    spill rate measured under service and readiness, before filtering the current.
    Each column of cross_cov identifies one centred current. Near a singularity,
    the rank chosen by numerical precision matters. A small computed value by
    itself cannot certify an exact zero.
    """
    S = np.asarray(resource_cov, dtype=float)
    C = np.asarray(cross_cov, dtype=float)
    s = np.asarray(scaled_spill, dtype=float)
    if (
        s.ndim != 1
        or S.shape != (s.size, s.size)
        or C.ndim != 2
        or C.shape[0] != s.size
    ):
        raise ValueError("Expected S[d,d], C[d,k] and s[d].")
    if not all(np.isfinite(v).all() for v in (S, C, s)) or not np.allclose(S, S.T):
        raise ValueError("Use finite inputs and a symmetric resource covariance.")
    return C.T @ np.linalg.pinv(S, hermitian=True) @ s


def robin(r):
    """Leading cost for one unit-variance store, with r = |correlation|."""
    if not 0 <= r <= 1:
        raise ValueError("r must lie in [0,1]")
    if r == 0:
        return math.pi**2 / 8
    if r == 1:
        return math.pi**2 / 2

    # maximize in k directly (q=correlation, no storage data)
    def crit(k):
        a = -k / math.tan(k)
        return k - (r**-2 - 1) * a * (-1 / math.tan(k) + k / math.sin(k) ** 2)

    k = brentq(crit, math.pi / 2, math.pi - 1.0e-7, xtol=1.0e-14)
    return (k * k - (r**-2 - 1) * (k / math.tan(k)) ** 2) / 2


def root_pair(B):
    # Symmetric operator built directly from the possible physical steps.
    diag = np.zeros(B + 1)
    sub = np.full(B, 0.5)

    def top():
        return eigh_tridiagonal(
            diag, sub, eigvals_only=True, select="i", select_range=(B, B)
        )[0]

    killed = top()
    diag[0] = 0.5
    reflected = top()
    np.testing.assert_allclose(
        [reflected, killed],
        [np.cos(np.pi / (2 * B + 3)), np.cos(np.pi / (B + 2))],
        atol=2.0e-15,
        rtol=0,
    )
    return reflected, killed


def finite_tail(B, steps):
    # Backward recursion at every state including first loss. All rows q=1/2.
    v = np.ones(B + 1)
    u = v.copy()
    for _ in range(steps):
        u[0] = (v[0] + v[1]) * 0.5
        u[1:B] = (v[:-2] + v[2:]) * 0.5
        u[B] = 0.5 * v[B - 1]
        u, v = v, u
    return v


def retention(B, target=0.8):
    """Largest admissible initial deficit for the B²/5-step future test."""
    if B < 1 or not 0 < target <= 1:
        raise ValueError("Use a positive integer capacity and a target in (0,1].")
    survival = finite_tail(B, B * B // 5)
    eligible = np.flatnonzero(survival >= target)
    return int(eligible[-1]) if eligible.size else None


def unequal_widths():
    # Finite tilted birth-death matrices. Y1=+/-1 and Y2=+/-1 fair and
    # independent. Centered current is Y1-Y2, usable widths B and B/2.
    # Self-loop at 0 has weight .5 exp(-z/B) on line 1 and opposite on 2.
    # Off-diagonal product 1/4 -> symmetric tridiagonal by similarity.
    def finite(L, s):
        diag = np.zeros(L + 1)
        diag[0] = 0.5 * np.exp(-s)
        return eigh_tridiagonal(
            diag, np.full(L, 0.5), eigvals_only=True, select="i", select_range=(L, L)
        )[0]

    def psi(z, a):
        b = a * z
        if abs(b + 1) < 1.0e-11:
            lam = 0.0
        elif b > -1:
            k = brentq(lambda k: -k / np.tan(k) - b, 1.0e-10, np.pi - 1.0e-10)
            lam = k * k
        else:
            k = brentq(lambda k: k / np.tanh(k) + b, 1.0e-10, -b + 1.0)
            lam = -k * k
        return 0.5 * (z * z + lam / a**2)

    limfun = lambda z: z * z - psi(z, 1.0) - psi(-z, 0.5)
    bound = minimize_scalar(limfun, bracket=(-2.0, 0.0))
    data = []
    for B in (20, 40, 80, 160, 320, 640, 1280):
        fun = lambda z: B * B * np.log(finite(B, z / B) * finite(B // 2, -z / B))
        result = minimize_scalar(fun, bounds=(-5, 5), method="bounded")
        assert result.success and result.fun < fun(0.0)
        data.append([B, -fun(0.0), result.x, -result.fun, bound.x, -bound.fun])
    assert abs(data[-1][3] / data[-1][5] - 1) < 0.01
    return data


def residual_noise():
    # A two-line current Y1 + Y2 + noise, all independent unit signs.
    # The profile in the trace variational formula is a symmetric product.
    # K=1, C=(1,1)^T. Stationarity gives z = T1 = T2.
    from scipy.integrate import quad

    def spectral(z):
        k = brentq(lambda k: -k / np.tan(k) - z, np.pi / 2 - 1.0e-12, np.pi - 1.0e-12)
        norm = quad(lambda x: np.sin(k * (1 - x)) ** 2, 0.0, 1.0)[0]
        trace = np.sin(k) ** 2 / norm
        e = quad(lambda x: (k * np.cos(k * (1.0 - x))) ** 2, 0.0, 1.0)[0] / norm
        return k, trace, e

    z = brentq(lambda z: spectral(z)[1] - z, 0.0, 4.0)
    k, t, e = spectral(z)
    dual = k * k - z * z / 2
    primal = e + t * t / 2
    assert abs(primal - dual) < 1.0e-10
    rows = []
    for B in (16, 32, 64, 128, 256, 512, 1024):

        def fun(z):
            v = np.zeros(B + 1)
            v[0] = 0.5 * np.exp(-z / B)
            r = eigh_tridiagonal(
                v, np.full(B, 0.5), eigvals_only=True, select="i", select_range=(B, B)
            )[0]
            return B**2 * np.log(r * r * np.cosh(z / B))

        result = minimize_scalar(fun, bounds=(-5, 5), method="bounded")
        assert result.success
        rows.append([B, -result.fun, result.x, primal, dual, z])
    assert abs(rows[-1][1] / dual - 1.0) < 0.005
    return rows


def two_stores():
    # Build each transition without using the eigenfunction formula.
    from scipy.sparse import coo_matrix
    from scipy.sparse.linalg import eigsh

    rows = []
    for B in (1, 2, 4, 8, 16, 32, 64, 128, 256):
        state = {
            (i, j): i * (B + 1) - i * (i - 1) // 2 + j
            for i in range(B + 1)
            for j in range(B + 1 - i)
        }
        src = []
        dst = []
        costs = []
        errors = []
        for (i, j), k in state.items():
            for di, dj in [(1, 0), (-1, 0), (0, 1), (0, -1)]:
                y = (max(i + di, 0), max(j + dj, 0))
                if y in state:
                    src.append(k)
                    dst.append(state[y])
        P = coo_matrix(
            (np.full(len(src), 0.25), (src, dst)), shape=(len(state), len(state))
        ).tocsr()
        assert (P - P.T).nnz == 0
        i, j = np.array(list(state)).T
        a = np.pi / (2 * (B + 2))
        u = np.pi / (B + 3)
        f = np.cos(a * (i + j + 1)) * np.cos(a * (i - j))
        h = (
            np.sin(u * (i + 1))
            * np.sin(u * (j + 1))
            * (np.cos(u * (i + 1)) + np.cos(u * (j + 1)))
        )
        for v, r in [(f, np.cos(a) ** 2), (h, 0.5 * (np.cos(u) + np.cos(2 * u)))]:
            assert v.min() > 0.0
            resid = np.max(abs(P @ v - r * v))
            assert resid < 2.0e-15
            if B <= 64:
                top = eigsh(
                    P,
                    k=1,
                    which="LA",
                    v0=np.ones(len(v)),
                    return_eigenvectors=False,
                    tol=1.0e-13,
                )[0]
                assert abs(r - top) < 8.0e-14
            errors.append(resid)
            costs.append(-B * B * np.log(r))
            P.setdiag(0.0)
            P.eliminate_zeros()
        t1 = B * np.sum(f[i == 0] ** 2) / np.sum(f**2)
        t2 = B * np.sum(f[j == 0] ** 2) / np.sum(f**2)
        assert abs(t1 - t2) < 1.0e-12
        if B <= 64:
            left = np.ones(len(f))
            # Independent finite middle-time distribution from survival propagation.
            P0 = coo_matrix(
                (np.full(len(src), 0.25), (src, dst)), shape=(len(state), len(state))
            ).tocsr()
            for _ in range(3 * (B + 2) ** 2):
                left = P0 @ left
            middle = left**2 / np.sum(left**2)
            assert np.max(abs(middle - f**2 / np.sum(f**2))) < 1.0e-7
        rows.append(
            [
                B,
                len(state),
                *costs,
                costs[1] / costs[0],
                *errors,
                t1,
                t2,
                (t1 + t2) * 0.25,
                (t1 - t2) * 0.25,
            ]
        )
    assert abs(rows[-1][4] - 5.0) < 0.05

    assert abs(rows[-1][7] - 3.0) < 0.03
    return rows


def main():
    if not __debug__:
        raise RuntimeError("Run without -O so that the numerical checks are enabled.")
    print("One store, unit variance.  |correlation|   limiting scaled cost")
    for r in (0, 0.5, 0.75, 1):
        print(f"{r:39.2f} {robin(r):12.7f}")
    print("\n80% future reliability.  capacity   minimum reserve   scaled cost")
    for B in (20, 40, 80, 160, 320, 640, 1280):
        width = retention(B)
        if width is None:
            raise RuntimeError("Target infeasible at full stock")
        cost = -B * B * math.log(root_pair(width)[0])
        print(f"{B:32d} {B-width:17d} {cost:14.7f}")
    print("\nTwo stores, long-time limit at each B. Costs are scaled by B².")
    print(
        "     B    cost A    cost B       A/B   projected spill A   projected spill B"
    )
    # H_A = Y1 + Y2 and H_B = Y1 - Y2. Each step selects one of the
    # stores uniformly and moves it by one signed unit.
    S = np.eye(2) / 2
    C = S @ np.array([[1.0, 1.0], [1.0, -1.0]])
    for B, _, free, rate, ratio, _, _, t1, t2, _, _ in two_stores():
        # Under long survival the state weights are proportional to f².
        # A deposit at a full store is a self-loop of weight 1/4. The
        # conditional transition probability divides this by the free root.
        root = math.exp(-free / B**2)
        scaled_spill = np.array([t1, t2]) / (4 * root)
        a, b = spill_projection(S, C, scaled_spill)
        print(f"{B:6d} {rate:9.5f} {free:9.5f} {ratio:9.5f} {a:19.8f} {b:19.8f}")
    print("\nAdditional two-store cases. Last computed capacity and limiting cost")
    mixed = unequal_widths()[-1]
    residual = residual_noise()[-1]
    print(f"Unequal widths    B={mixed[0]}    limit={mixed[-1]:.8f}")
    print(f"Independent noise B={residual[0]}    limit={residual[3]:.8f}")


if __name__ == "__main__":
    main()
