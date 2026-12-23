# Formal proofs of renewable self-revision

[RenewableSelfRevision.ConsolidatedProofs](RenewableSelfRevision/ConsolidatedProofs.lean) imports the complete development. The [inverse-square law](RenewableSelfRevision/Routed/Law.lean#L46) gives the leading cost of finite storage under the stated assumptions. The [two-store comparison](RenewableSelfRevision/Triangle/Fivefold.lean#L88) shows how changing which transactions count as revisions can alter that cost.

## Rejected deposits and the cost of a revision rate

Theorem 6.5 asks whether requiring a particular revision rate adds to the leading cost of staying in service and ready for another change. Under the reference law, select histories by service and readiness alone. For each such history, record the [amount rejected at each deposit](RenewableSelfRevision/Spill/Counter.lean#L22) and count the revisions.

The proof gives [concentration bounds](RenewableSelfRevision/Spill/Law.lean#L34) and [asymptotic values for the conditional means](RenewableSelfRevision/Spill/Mean.lean#L157). For any prescribed accuracy the capacity must first be large enough, and the observation time must then be sufficiently long for that capacity.

Multiply the difference between the observed revision frequency and its target by the storage capacity. Average this scaled difference over the selected histories. Under the theorem's assumptions, the extra leading cost is positive exactly when [the asymptotic value of this average is nonzero](RenewableSelfRevision/Spill/Mean.lean#L191). The [rejected-deposit criterion](RenewableSelfRevision/Spill/Mean.lean#L273) detects the same effect by weighting the rejected amounts according to how resource use and revisions vary together.

## Paired experiment for Theorem 6.5

The [experiment](../core/paired/) compares the shortfall predicted from rejected deposits with the shortfall measured from revision counts. The proof in [Means](RenewableSelfRevision/Paired/Means.lean) shows that the two conditional averages approach the same value under each of the five rules. For any positive tolerance, the mean difference falls within that tolerance for all sufficiently large capacities and all sufficiently long histories at each such capacity.

| Question | Lean proof |
| --- | --- |
| How do the transactions determine the weights? | [Offers](RenewableSelfRevision/Paired/Offers.lean) defines the indicators. [Moments](RenewableSelfRevision/Paired/Moments.lean) computes the covariances and solves the two equations for each rule. |
| When does fitting recover the exact weights? | [Calibration](RenewableSelfRevision/Paired/Calibration.lean) proves this for A and B whenever the empirical debit covariance is nonsingular. |
| How close must the paired measurements be on a finite history? | [FourPaths](RenewableSelfRevision/Paired/FourPaths.lean) bounds the gap for A and B. [Noise](RenewableSelfRevision/Paired/Noise.lean) gives the corresponding bound for C after averaging over its independent flips. |
| What changes when both stores move together? | [SixPaths](RenewableSelfRevision/Paired/SixPaths.lean) relates the two revision counts to the stock balances and exhibits two histories with zero net use and different counts under E. |
| Which histories does the sampler select? | [Sampling](RenewableSelfRevision/Paired/Sampling.lean) proves the conditional path law. [Conditioning](RenewableSelfRevision/Paired/Conditioning.lean) specializes it to the four and six offers. |
| Which quantities enter the general theorem? | [Law](RenewableSelfRevision/Paired/Law.lean), [Readiness](RenewableSelfRevision/Paired/Readiness.lean), [Observations](RenewableSelfRevision/Paired/Observations.lean) and [Rejected](RenewableSelfRevision/Paired/Rejected.lean) identify the offer laws, stock tests, revision counts and rejected amounts. |
| Why does the projection detect the leading cost? | [Drift](RenewableSelfRevision/Paired/Drift.lean) and [Projection](RenewableSelfRevision/Paired/Projection.lean) identify the population statistic. [Diagnostic](RenewableSelfRevision/Paired/Diagnostic.lean) applies the cost criterion to the triangular readiness region. |

The proofs use exact arithmetic and population weights. The simulation also uses estimated weights for A–C. Its floating-point computations, random draws, numerical eigenvalues and confidence intervals are separate numerical evidence.

## Building the proofs

With Git, Lean and Lake installed, run the following from the repository root to check the paired experiment, Theorem 6.5 and the two-store comparison together with their dependencies.

```sh
cd lean
lake exe cache get
lake build RenewableSelfRevision.Paired.Means RenewableSelfRevision.Triangle.Fivefold
```

To compile the full development, run `lake build RenewableSelfRevision` in the same directory. With elan, the toolchain file selects Lean 4.24.0. The Lake manifest pins Mathlib and its dependencies. The first run needs internet access to fetch missing packages. The cache command is optional and saves time compiling Mathlib.

The proof of the Wiener process construction uses modules from Rémy Degenne and contributors' [Brownian motion library](https://github.com/RemyDegenne/brownian-motion) and [Kolmogorov extension library](https://github.com/RemyDegenne/kolmogorov_extension4). The Gaussian covariance modules include the upstream compatibility change for Mathlib 4.24. The licenses accompany [BrownianMotion](External/BrownianMotion/LICENSE), [KolmogorovExtension4](External/KolmogorovExtension4/LICENSE) and the [Lévy proofs](RenewableSelfRevision/Levy/LICENSE).
