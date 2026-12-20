import RenewableSelfRevision.Soft.Mixture
import RenewableSelfRevision.Soft.Rate
import RenewableSelfRevision.Entry.Transfer

noncomputable section
namespace RenewableSelfRevision.Soft
open Filter Finset Topology Markov Markov.Law Real Coefficient Joint Upper
variable {S A X ι E V : Type*} [Fintype A] [Fintype S] [Fintype ι]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]

structure Menu (Q : Law S A) (R : Offered S A X V) (G : Set (ι → ℝ)) (B K : ℝ)
    (U : ι → S → A → ℝ) (H : S → A → V) (x : X → ι → ℝ) : Prop where
  pos : 0 ≤ K
  base : ∀ i z a j z' m, R i z a j z' m false → Q.dest i a = j
  ref : ∀ i z a j z' m, R i z a j z' m false →
    m = H i a ∧ ∀ l, x z l + U l i a ≤ x z' l
  changed : ∀ i z a j z' m, R i z a j z' m true →
    ‖m‖ ≤ K ∧ ∀ l, x z l - K ≤ x z' l
  nn : ∀ z, 0 ≤ x z
  test : ∀ i z a j z' m c, R i z a j z' m c → inRegion G B (x z')

variable (Q : Law S A) (Y : S → A → E)
    (ℓ : ι → E →L[ℝ] ℝ) (P : E →L[ℝ] V)
    (b : ℝ) (u : S → ℝ) (t : V →L[ℝ] ℝ) (p : ℝ)
    (G : Set (ι → ℝ)) (e : ℝ → ℝ) (K : ℝ)

theorem projected (g : V →L[ℝ] ℝ) :
    ∃ D : ℝ, ∀ (R : Offered S A X V) (x : X → ι → ℝ) B,
      Menu Q R G B K (lines ℓ Y) (fun i a => P (Y i a)) x →
      Rules Q (pricedRule R g) G B D (lines ℓ Y) (marks (g.comp P) Y) x := by
  obtain ⟨L,hl,hl'⟩ := finite_bound (fun ia : ι × S × A => lines ℓ Y ia.1 ia.2.1 ia.2.2)
  obtain ⟨W,hw,hw'⟩ := finite_bound (fun ia : S × A => marks (g.comp P) Y ia.1 ia.2)
  let D := L+W+K+‖g‖*K
  refine ⟨D,?_⟩
  intro R x B h
  have hp := h.pos
  have ha := mul_nonneg (norm_nonneg g) hp
  have hk : K ≤ D := by unfold D; linarith
  have hL : L ≤ D := by unfold D; linarith
  have hW : W ≤ D := by unfold D; linarith
  refine ⟨hp.trans hk,?_,fun l i a => ((le_abs_self _).trans (hl' (l,i,a))).trans hL,
    fun i a => (neg_le_neg hW).trans (abs_le.mp (hw' (i,a))).1,
    fun i a => (abs_le.mp (hw' (i,a))).2.trans hW,?_,?_,h.nn,?_⟩
  · rintro i z a j z' _ ⟨m,hm,_⟩
    exact h.base _ _ _ _ _ _ hm
  · rintro i z a j z' _ ⟨m,hm,rfl⟩
    obtain ⟨eq,h'⟩ := h.ref _ _ _ _ _ _ hm
    exact ⟨congrArg g eq,h'⟩
  · rintro i z a j z' _ ⟨m,hm,rfl⟩
    obtain ⟨hc,h'⟩ := h.changed _ _ _ _ _ _ hm
    refine ⟨?_,fun l => (sub_le_sub_left hk _).trans (h' l)⟩
    exact (le_abs_self _).trans ((g.le_opNorm m).trans
      ((mul_le_mul_of_nonneg_left hc (norm_nonneg g)).trans (by unfold D; linarith)))
  · rintro i z a j z' _ c ⟨m,hm,_⟩
    exact h.test _ _ _ _ _ _ _ hm

/-- Z can depend on capacity, tolerance and the number of steps. A supremum
is permitted. Each member is tested with the same loss fraction and gain
bound. The initial mode, deficit and continuation may all vary. -/
def admissible_mass (X : Type*) (test : ℕ → ℝ → V → Prop) (Z : Entry.Experiment) :=
  ∀ᶠ B in atTop, ∀ ε : ℝ, 0 < ε → ∀ n : ℕ, ∀ d : ℝ, 0 ≤ d →
    (∀ (R : Offered S A X V) (x : X → ι → ℝ),
      Menu Q R G ((1+e B)*B) K (lines ℓ Y) (fun i a => P (Y i a)) x →
      ∀ i z v, physical Q R b u t p (test n ε) n i z 0 v → v ≤ d) → Z B ε n ≤ d

end RenewableSelfRevision.Soft
