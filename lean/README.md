# Formal proofs of renewable self-revision

[RenewableSelfRevision.ConsolidatedProofs](RenewableSelfRevision/ConsolidatedProofs.lean) imports the complete development. Three starting points are the [inverse-square law for inherited reserves](RenewableSelfRevision/Routed/Law.lean), the [cost criterion based on rejected deposits](RenewableSelfRevision/Spill/Routed.lean) and the [two-store comparison](RenewableSelfRevision/TriangleAudit/WalkerRates.lean).

Modules with `Audit` in their names contain mathematical proofs. For example, [TriangleAudit.WalkerRates](RenewableSelfRevision/TriangleAudit/WalkerRates.lean) derives rate bounds by a determinant argument. The directory names follow the original Lean module names so that imports remain stable.

To compile all proofs, install Git and Lean with Lake. From the repository root, run

```sh
cd lean
lake exe cache get
lake build RenewableSelfRevision
```

With elan, the toolchain file selects Lean 4.24.0. The Lake manifest pins Mathlib and its dependencies. The first run needs internet access. The cache command is optional and saves time compiling Mathlib.

The proof of the Wiener process construction uses modules from Rémy Degenne and contributors' [Brownian motion library](https://github.com/RemyDegenne/brownian-motion) and [Kolmogorov extension library](https://github.com/RemyDegenne/kolmogorov_extension4). The Gaussian covariance modules include the upstream compatibility change for Mathlib 4.24. The licenses accompany [BrownianMotion](External/BrownianMotion/LICENSE), [KolmogorovExtension4](External/KolmogorovExtension4/LICENSE) and the [Lévy proofs](RenewableSelfRevision/Levy/LICENSE).
