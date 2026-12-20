import RenewableSelfRevision.Robin.Equation

noncomputable section
namespace RenewableSelfRevision.Robin
open Real Set

structure Eigenpair (b u : ℝ) (f g : ℝ → ℝ) : Prop extends Solution u f g where
  left : g 0 = b*f 0
  right : f 1 = 0
  nonzero : ∃ x ∈ segment, f x ≠ 0

def Spectrum (b : ℝ) := {u | ∃ f g, Eigenpair b u f g}
variable {u b a : ℝ} {f g F G : ℝ → ℝ}

theorem Eigenpair.first (h : Eigenpair b u f g) : f 0 ≠ 0 := by
  intro hf
  obtain ⟨x,hx,hn⟩ := h.nonzero
  exact hn (h.unique hf (h.left.trans (by rw [hf,mul_zero])) x hx).1

theorem Eigenpair.simple (h : Eigenpair b u f g) (H : Eigenpair b u F G) :
    ∃ r : ℝ, r ≠ 0 ∧ ∀ x ∈ segment, f x = r*F x ∧ g x = r*G x := by
  have he := div_mul_cancel₀ (f 0) H.first
  refine ⟨f 0/F 0,div_ne_zero h.first H.first,fun x hx => ?_⟩
  have d := h.toSolution.difference H.toSolution (f 0/F 0)
  have e : g 0 - (f 0/F 0)*G 0 = 0 := by
    rw [h.left,H.left,mul_left_comm,he,sub_self]
  have z := d.unique (sub_eq_zero.mpr he.symm) e x hx
  exact ⟨sub_eq_zero.mp z.1,sub_eq_zero.mp z.2⟩

theorem Eigenpair.parameter (h : Eigenpair b u f g) (H : Eigenpair a u F G) : b = a := by
  have h0 : 0 ∈ segment := ⟨le_rfl,zero_le_one⟩
  have h1 : 1 ∈ segment := ⟨zero_le_one,le_rfl⟩
  have he := h.wronskian H.toSolution 0 1 h0 h1 zero_le_one
  have hd := H.wronskian h.toSolution 0 1 h0 h1 zero_le_one
  rw [h.right,H.right,h.left,H.left] at he hd
  apply mul_right_cancel₀ (mul_ne_zero h.first H.first)
  linarith

theorem Ground.eigenpair (h : Ground b u) :
    ∃ f g, Eigenpair b u f g ∧ ∀ x ∈ Ico 0 1, 0 < f x := by
  have build (f g : ℝ → ℝ) (h1 : ∀ x, HasDerivAt f (g x) x)
      (h2 : ∀ x, HasDerivAt g (-u*f x) x) (h3 : g 0 = b*f 0)
      (h4 : f 1 = 0) (h5 : ∀ x ∈ Ico 0 1, 0 < f x) :
      ∃ f g, Eigenpair b u f g ∧ ∀ x ∈ Ico 0 1, 0 < f x :=
    ⟨f,g,⟨⟨fun x _ => (h1 x).hasDerivWithinAt,fun x _ => (h2 x).hasDerivWithinAt⟩,
      h3,h4,⟨0,⟨le_rfl,zero_le_one⟩,(h5 0 ⟨le_rfl,one_pos⟩).ne'⟩⟩,h5⟩
  cases h with
  | @wave k hk =>
    refine build (fun x => sin (k*(1-x))) (fun x => -k*cos (k*(1-x))) ?_ ?_ ?_ (by simp) ?_
    · intro x
      convert (((hasDerivAt_id' x).const_sub 1).const_mul k).sin using 1
      ring
    · intro x
      convert ((((hasDerivAt_id' x).const_sub 1).const_mul k).cos).const_mul (-k) using 1
      ring
    · simp [beta,(sin_pos_of_pos_of_lt_pi hk.1 hk.2).ne']
    intro x hx
    exact sin_pos_of_pos_of_lt_pi (mul_pos hk.1 (sub_pos.mpr hx.2))
      ((mul_le_of_le_one_right hk.1.le (sub_le_self 1 hx.1)).trans_lt hk.2)
  | flat =>
    refine build (fun x => 1-x) (fun _ => -1) (fun x => (hasDerivAt_id' x).const_sub 1)
      (fun x => by simpa using hasDerivAt_const x (-1:ℝ)) (by simp) (by simp)
      (fun _ hx => sub_pos.mpr hx.2)
  | @decay k hk =>
    refine build (fun x => sinh (k*(1-x))) (fun x => -k*cosh (k*(1-x))) ?_ ?_ ?_ (by simp) ?_
    · intro x
      convert (((hasDerivAt_id' x).const_sub 1).const_mul k).sinh using 1
      ring
    · intro x
      convert ((((hasDerivAt_id' x).const_sub 1).const_mul k).cosh).const_mul (-k) using 1
      ring
    · simp [gamma,(sinh_pos_iff.mpr hk).ne']
    exact fun _ hx => sinh_pos_iff.mpr (mul_pos hk (sub_pos.mpr hx.2))

theorem lowest (b : ℝ) : IsLeast (Spectrum b) (eigen b) := by
  obtain ⟨f,g,h,_⟩ := (ground b).eigenpair
  refine ⟨⟨f,g,h⟩,?_⟩
  rintro t ⟨F,G,H⟩
  by_contra! hlt
  obtain ⟨a,rfl⟩ := realize (hlt.trans (ground b).below)
  obtain ⟨p,q,hp,_⟩ := (ground a).eigenpair
  exact hlt.ne (congrArg eigen (hp.parameter H))

end RenewableSelfRevision.Robin
