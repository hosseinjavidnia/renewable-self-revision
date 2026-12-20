import RenewableSelfRevision.Reversal.Single
import RenewableSelfRevision.Reversal.Entropy
import RenewableSelfRevision.Reversal.Ratio

noncomputable section
namespace RenewableSelfRevision.Reversal
open Real Finset Filter Topology Markov Markov.Law Perron Perron.Block Sensitivity Transport
open scoped Classical

variable {S A V : Type*} [Fintype S] [Fintype A] [Nonempty S] [Fintype V]
  {M N : Block S A} {R : Routes M.eigen.law V} {o : S} {W : S → A → ℝ} {f θ : ℝ}

def loss (M : Block S A) (R : Routes M.eigen.law V) (o : S) (B : ℝ) :=
  B^2 * log (M.eigen.root/factor (survival M R o B))

namespace Work
variable (h : Work M R o W f)

def Isolated := ∀ l, l ≠ h.line → drift M R o l = 0 →
  covariance (net (R.lists o l)) (net (R.lists o l)) (R.start o) (R.lifted o) = 0

include h in
theorem calibrated (C : Calibrated M N θ W) :
    IsLUB ((fun B => factor (survival M R o B)) '' Set.Ici 0) M.eigen.root ↔
      θ*(log (M.eigen.root/N.eigen.root) + C.toMatch.KL o) ≤ f := by
  rw [h.retains,C.feed o]

theorem bounded (he : f = M.localMean W o) (hv : covariance W W o M.eigen.law = 0) :
    ∀ᶠ B in atTop, ∀ i w, (R.lifted o).admissible i w →
      Reserve.funded B B ((R.lifted o).book (R.lists o h.line) i w) :=
  bounded_reserve _ _ fun ht => ((h.fluctuates he).mp ht).ne' hv

theorem flat (he : f = M.localMean W o) (hv : covariance W W o M.eigen.law = 0)
    (hs : ∀ l, l ≠ h.line → ¬ Routed.moving R o l) :
    ∀ᶠ B in atTop, ∀ n, survival M R o B n = ∑ w ∈ histories A n, M.weight o w := by
  apply bounded_identity M R o h.cut
  intro l
  by_cases hl : l = h.line
  · subst l
    exact fun ht => ((h.fluctuates he).mp ht).ne' hv
  exact hs l hl

theorem only (hs : h.Isolated) (j : Routed.CriticalLine R o) : j.val = h.line := by
  by_contra ht
  have he : drift M R o j.val = 0 := (Routed.load_eq R o j.val).symm.trans j.property.1
  have hv := (circulation (R.lifted o) (net (R.lists o j.val)) (R.start o) he).mp j.property.2
  exact hv.ne' (hs _ ht he)

theorem limit (he : f = M.localMean W o) (hv : 0 < covariance W W o M.eigen.law)
    (hs : h.Isolated) :
    Tendsto (loss M R o) atTop (𝓝 (π^2*covariance W W o M.eigen.law/8)) := by
  have hp := (Routed.service_criterion M R o).mp (h.retains.mpr he.ge)
  have hz : drift M R o h.line = 0 := h.identity.1.trans (sub_eq_zero.mpr he.symm)
  have hm := (h.fluctuates he).mpr hv
  have hc : Critical M R o := ⟨⟨h.line,hm⟩,hz⟩
  let j : Routed.CriticalLine R o :=
    ⟨h.line, (Routed.load_eq R o _).trans hz,hm⟩
  have hσ : Routed.chi M R o = π^2*covariance W W o M.eigen.law/8 := by
    have hh := scalar (R.lifted o) (R.start o) (Routed.vector R o) (Routed.projection R o)
      j (fun i => Subtype.ext (h.only hs i)) hz (hv.trans_eq h.identity.2.symm)
    exact hh.trans (congrArg (fun x => π^2*x/8) h.identity.2)
  rw [← hσ]
  exact (Routed.critical_case M R o hp hc).2.1

end Work
end RenewableSelfRevision.Reversal
