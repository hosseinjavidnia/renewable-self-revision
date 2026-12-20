import RenewableSelfRevision.HistoricalGradientAudit.Realization
import RenewableSelfRevision.HistoricalGradientAudit.Optimization

noncomputable section
namespace RenewableSelfRevision.HistoricalGradientAudit
open MeasureTheory ProbabilityTheory Set Real Finset Filter Module
open scoped ENNReal NNReal RealInnerProductSpace
variable {Ω I D : Type*} {m : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {F : Filtration ℕ m}
    [Fintype I] [Fintype D]
    {J : V D →L[ℝ] V I} {K : Ω → V D →L[ℝ] V I} {α ε δ r γ σ b h L B : ℝ} {n : ℕ}

omit [IsProbabilityMeasure μ] in
theorem Certified.implies {P Q : Ω → Prop} (hp : Certified μ α P)
    (h : ∀ ω, P ω → Q ω) : Certified μ α Q := by
  obtain ⟨E,hm,hl,he⟩ := hp
  exact ⟨E,hm,hl,fun ω hω => h ω (he ω hω)⟩

theorem separate [Nonempty I] {hits β : I → ℕ → Ω → ℝ} {t : I → ℝ} {est : I → Ω → ℝ}
    (fil : I → Filtration ℕ m)
    (hn : 0 < (n:ℝ)) (ha : α ∈ Ioc (0:ℝ) 1) (hs : 0 ≤ σ)
    (hc : ∀ j, Centered μ (fil j) n σ (hits j))
    (hb : ∀ j i, i < n → ∀ ω, |β j i ω| ≤ b)
    (hx : ∀ j ω, est j ω = (∑ i ∈ range n, (t j + β j i ω + hits j i ω))/n) :
    μ.real {ω | ∃ j, b+σ*HistoricalFormation.radius α (Fintype.card I) n < |est j ω - t j|} ≤ α := by
  let d : ℝ := Fintype.card I
  have hd : 1 ≤ d := by unfold d; exact_mod_cast (show 1 ≤ Fintype.card I from Fintype.card_pos)
  have hp := zero_lt_one.trans_le hd
  have hal : α/d ∈ Ioc (0:ℝ) 1 :=
    ⟨div_pos ha.1 hp,(div_le_one hp).mpr (ha.2.trans hd)⟩
  let bad (j : I) := {ω | b+σ*HistoricalFormation.radius α d n < |est j ω-t j|}
  have hm (j : I) : μ.real (bad j) ≤ α/d := by
    have hu := measured (I:=Unit) (hits:=fun _ => hits j) (β:=fun _ => β j)
      (t:=fun _ => t j) (est:=fun _ => est j) hn hal hs
      (fun _ => hc j) (fun _ => hb j) (fun _ => hx j)
    have hq : 2/(α/d) = 2*d/α := by have := ha.1; field_simp
    simpa [bad,HistoricalFormation.radius,hq] using hu
  refine le_trans (measureReal_mono ?_) ((measureReal_iUnion_fintype_le bad).trans
    ((sum_le_sum (fun j _ => hm j)).trans ?_))
  · exact fun _ h => Set.mem_iUnion.mpr h
  rw [sum_const,card_univ,nsmul_eq_mul]
  change d * (α/d) ≤ α
  rw [mul_div_cancel₀ _ hp.ne']

def Paid (J K : V D →L[ℝ] V I) (δ γ : ℝ) :=
  Ready J K δ δ ∧
  (∀ (g : V D) (G L s t e loss rem d count overhead : ℝ) (i : I),
    ‖g‖ ≤ G → t ∈ Icc (0:ℝ) 1 → 0 ≤ L → |e| ≤ L/2*t^2*‖gate K δ g‖^2 →
    count*d+overhead+2*δ*G+L/2*G^2 < s → loss ≤ count*d+overhead →
    s-loss ≤ rem → 0 < rem ∧ 0 < rem+(t*J (gate K δ g) i + e)) ∧
  (∀ (A : V D →L[ℝ] V I) (v g : V D) (ξ η L M t e : ℝ) (i : I),
    ‖K-A‖ ≤ ξ → 2*(δ+ξ) < γ →
    ‖v-gate A (γ/2) g‖ ≤ η → ‖J‖ ≤ M →
    t ∈ Icc (0:ℝ) 1 → 0 ≤ L → |e| ≤ L/2*t^2*‖v‖^2 →
    |t*J v i+e| ≤ 2*(δ+ξ)*‖gate A (γ/2) g‖+M*η+L/2*(‖gate A (γ/2) g‖+η)^2)

theorem oneBatch [Nonempty I] [Nonempty D] [DecidableEq D]
    {hits β : I × D → ℕ → Ω → ℝ}
    (fil : I × D → Filtration ℕ m)
    (hn : 0 < (n:ℝ)) (ha : α ∈ Ioc (0:ℝ) 1)
    (hs : 0 ≤ σ) (hb0 : 0 ≤ b)
    (hc : ∀ p, Centered μ (fil p) n σ (hits p))
    (hb : ∀ p i, i < n → ∀ ω, |β p i ω| ≤ b)
    (hx : ∀ p ω, col (K ω) p = (∑ i ∈ range n, (col J p + β p i ω + hits p i ω))/n)
    (hg : Gap J γ) (hd : δ = scale I D * (b+σ*width I D n α)) (ht : 2*δ < γ) :
    Certified μ α (fun ω => Paid J (K ω) δ γ) := by
  have hm : μ.real (misses J K (b+σ*width I D n α)) ≤ α :=
    separate (t:=col J) (est:=fun p ω => col (K ω) p) fil hn ha hs hc hb hx
  have he : 0 ≤ b+σ*width I D n α := add_nonneg hb0 (mul_nonneg hs (sqrt_nonneg _))
  subst δ
  refine (stability he hm hg le_rfl (by linarith)).implies ?_
  intro ω hω
  refine ⟨hω,?_,?_⟩
  · intro g G L s t e loss rem d count overhead i hu hT hl hy his hL hr
    exact guarded hω hu hT hl hy i his hL hr
  intro A v g ξ η L M t e i ha hs hv hm ht hl hy
  exact issuedPrefix hω.1 ha hg hs rfl hv hm ht hl hy i

end RenewableSelfRevision.HistoricalGradientAudit
