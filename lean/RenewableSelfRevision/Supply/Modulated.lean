import RenewableSelfRevision.Supply.Battery

noncomputable section
namespace RenewableSelfRevision.Supply.Drive
open Finset Real Entry Entry.Graph Filter Topology Menu UnitLaw Matrix Sparse
open scoped Classical
variable {S E : Type} [Fintype E] [Fintype S] (D : Drive S E)
  {δ : ℝ} (hd : δ ∈ Set.Icc (0:ℝ) 1) {L : ℕ → ℝ} {k : ℕ}

theorem powered_rate (hL : powerBounds L D.v k) (M : ℕ) (i : Site S M) :
    Perron.Block.factor (D.returnMass δ L M i) = rho (D.flush M δ hd).matrix :=
  (D.powered_limit hd hL M i).limsup_eq.trans (D.any_initial hd i)

theorem modulated_factor (hL : powerBounds L D.v k) (o : S) (i : ∀ M, Site S M) :
    IsLUB (Set.range fun M => Perron.Block.factor (D.returnMass 0 L M (i M)))
      (D.menu.zeroCost o 0) := by
  have hh (M) : Perron.Block.factor (D.returnMass 0 L M (i M)) = rho (D.dry M) := by
    rw [D.powered_rate (δ:=0) ⟨le_rfl,one_pos.le⟩ hL,D.no_flush]
  simp_rw [hh]
  exact D.dry_formula o

theorem modulated_criterion [Nonempty S] (hL : powerBounds L D.v k) (o : S)
    (i : ∀ M, Site S M) :
    sSup (Set.range fun M => Perron.Block.factor (D.returnMass 0 L M (i M))) = D.R ↔
      0 ≤ D.intensity o := by
  rw [(D.modulated_factor hL o i).csSup_eq (Set.range_nonempty _),D.criterion]

include hd in
theorem modulated_reset (hL : powerBounds L D.v k) (o : S) (i : ∀ M, Site S M) :
    sSup (Set.range fun M => Perron.Block.factor (D.returnMass δ L M (i M))) =
      max ((1-δ)*D.menu.zeroCost o 0)
        (sSup (insert 0 {t : ℝ | 0 < t ∧ ∃ n, 1 < rho (∑ k ∈ range n,
          ((t⁻¹)^(k+1)*δ*(1-δ)^k) • D.slice (k+1) (k+1))})) := by
  simp_rw [D.powered_rate hd hL]
  exact D.reset_formula hd o

include hd in
theorem modulated_loss [Nonempty S] (hL : powerBounds L D.v k)
    (hp : 0 < δ) (he : ∃ e, (D.signal e).1 = true) (i : ∀ M, Site S M) :
    sSup (Set.range fun M => Perron.Block.factor (D.returnMass δ L M (i M))) < D.R := by
  simp_rw [D.powered_rate hd hL]
  exact D.purge_gap hd hp he

end RenewableSelfRevision.Supply.Drive
