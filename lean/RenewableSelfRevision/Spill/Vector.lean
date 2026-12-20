import RenewableSelfRevision.Spill.Counter
noncomputable section
namespace RenewableSelfRevision.Spill
open Markov Markov.Law Upper Filter Topology Real Finset
open scoped Classical
variable {S A : Type*} [Fintype A] (Q : Law S A) (service : ℝ → S → List A → Prop)
  {F G : ℝ → S → List A → Prop}
open scoped InnerProductSpace

theorem finite_union {J : Type*} [Fintype J] (h : rare Q service F)
    (X : J → ℝ → S → List A → Prop) (hx : ∀ j, rare Q service (X j)) :
    rare Q service (fun B i w => ∃ j, X j B i w) := by
  suffices hh : ∀ t : Finset J,
      rare Q service (fun B i w => ∃ j ∈ t, X j B i w) by
    simpa using hh univ
  intro t
  induction t using Finset.induction_on with
  | empty =>
    apply smaller Q service h
    filter_upwards with B
    filter_upwards with n
    simp
  | @insert j t _ ih =>
    apply smaller Q service (both Q service (hx j) ih)
    filter_upwards with B
    filter_upwards with n i w _ _ _ hg
    obtain ⟨k,hk,h⟩ := hg
    rcases mem_insert.mp hk with rfl|ht
    · exact Or.inl h
    exact Or.inr ⟨k,ht,h⟩

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V]

theorem vector (X : ℝ → S → List A → V)
    (hx : ∀ z : V, ∀ δ : ℝ, 0 < δ → rare Q service (fun B i w => δ ≤ |⟪z,X B i w⟫_ℝ|))
    {δ : ℝ} (hδ : 0 < δ) :
    rare Q service (fun B i w => δ ≤ ‖X B i w‖) := by
  let d : ℝ := Module.finrank ℝ V
  have hd : 0 < d+1 := by unfold d; positivity
  let b := stdOrthonormalBasis ℝ V
  let a := δ/(d+1)
  have ha : 0 < a := div_pos hδ hd
  apply smaller Q service (finite_union Q service (hx 0 a ha)
    (fun j B i w => a ≤ |⟪b j,X B i w⟫_ℝ|) (fun j => hx (b j) _ ha))
  filter_upwards with B
  filter_upwards with n i w _ _ _ hg
  by_contra! hh
  let x := X B i w
  have hs : ‖x‖ ≤ ∑ _j : Fin (Module.finrank ℝ V), a := by
    conv_lhs => rw [← b.sum_repr x]
    refine (norm_sum_le ..).trans (sum_le_sum fun j _ => ?_)
    rw [norm_smul,b.orthonormal.norm_eq_one,mul_one,Real.norm_eq_abs,b.repr_apply_apply]
    exact (hh j).le
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at hs
  have he : a*(d+1) = δ := div_mul_cancel₀ _ hd.ne'
  change ‖X B i w‖ ≤ d*a at hs
  linarith only [hs,hg,he,ha]

end RenewableSelfRevision.Spill
