import RenewableSelfRevision.Nonlinear.Holder

/-! The finite Gaussian scheme on independent consecutive driver
segments, preserving the starting deficit at every join. -/
noncomputable section
namespace RenewableSelfRevision.Nonlinear
open Wiener Set Real MeasureTheory Filter
open scoped NNReal Classical
abbrev FullPath (κ : Type*) := C(ℝ≥0,κ → ℝ)
variable {κ ι : Type*} [Fintype κ] [Fintype ι]
  {K : ℝ≥0} {b : (κ → ℝ) → (κ → ℝ)} {G : Set (κ → ℝ)}
  (D : (ι → ℝ) →L[ℝ] (κ → ℝ)) (h : ℝ≥0)
  (x : κ → ℝ) (w v : FullPath κ)

def run (h : ℝ≥0) (b : (κ → ℝ) → (κ → ℝ)) (x : κ → ℝ)
    (w : FullPath κ) : ℕ → κ → ℝ
  | 0 => x
  | j+1 => step b h (w ((j+1:ℕ)*h) - w (j*h)) (run h b x w j)

def survives (h : ℝ≥0) (b : (κ → ℝ) → (κ → ℝ)) (G : Set (κ → ℝ))
    (n : ℕ) (x : κ → ℝ) := {w : FullPath κ | ∀ i ≤ n, run h b x w i ∈ G}

def sampled (b : (κ → ℝ) → (κ → ℝ)) (G : Set (κ → ℝ)) (n : ℕ) (x : κ → ℝ) :=
  (law D).real (survives h b G n x)

omit [Fintype κ] in
theorem step_cont (hb : Continuous b) :
    Continuous (fun p : (κ → ℝ) × (κ → ℝ) => step b h p.1 p.2) := by
  refine continuous_pi fun i => ?_
  simp only [step_apply]
  fun_prop

omit [Fintype κ] in
theorem run_cont (hb : Continuous b) (n : ℕ) :
    Continuous (fun p : (κ → ℝ) × FullPath κ => run h b p.1 p.2 n) := by
  induction n with
  | zero => exact continuous_fst
  | succ n ih =>
    exact (step_cont h hb).comp ((((continuous_eval_const _).comp continuous_snd).sub
      ((continuous_eval_const _).comp continuous_snd)).prodMk ih)

omit [Fintype κ] in
theorem survives_closed (hb : Continuous b) (hG : IsClosed G) (n : ℕ) :
    IsClosed (survives h b G n x) := by
  simp only [survives,setOf_forall]
  exact isClosed_iInter fun i => isClosed_iInter fun _ =>
    hG.preimage ((run_cont h hb i).comp (continuous_const.prodMk continuous_id))

theorem run_splice (b : (κ → ℝ) → (κ → ℝ)) (n : ℕ) :
    run h b x (splice h (w,v)) (n+1) =
      run h b (step b h (w h - w 0) x) v n := by
  have he (m : ℕ) : splice h (w,v) ((m+1:ℕ)*h) = w h+v (m*h) := by
    have hh : h ≤ ((m+1:ℕ):ℝ≥0)*h := by
      rw [Nat.cast_succ,add_mul,one_mul]
      exact le_add_self
    simp only [splice,ContinuousMap.coe_mk,min_eq_right hh]
    rw [Nat.cast_succ,add_mul,one_mul,add_tsub_cancel_right]
  induction n with
  | zero => simp [run,splice]
  | succ n ih =>
    rw [run,ih,he,he,add_sub_add_left_eq_sub,run]

theorem survives_splice (b : (κ → ℝ) → (κ → ℝ)) (G : Set (κ → ℝ)) (n : ℕ) :
    splice h (w,v) ∈ survives h b G (n+1) x ↔
      x ∈ G ∧ v ∈ survives h b G n (step b h (w h - w 0) x) := by
  constructor
  · intro hv
    refine ⟨hv 0 (Nat.zero_le _),fun i hi => ?_⟩
    rw [← run_splice]
    exact hv _ (Nat.succ_le_succ hi)
  · rintro ⟨hx,hv⟩ (_|i) hi
    · exact hx
    · rw [run_splice]
      exact hv _ (Nat.le_of_succ_le_succ hi)

theorem sampled_out (b : (κ → ℝ) → (κ → ℝ)) {x : κ → ℝ} (hx : x ∉ G) (n : ℕ) :
    sampled D h b G n x = 0 := by
  have he : survives h b G n x = ∅ :=
    eq_empty_of_forall_notMem fun _ hw => hx (hw 0 (Nat.zero_le _))
  simp [sampled,he]

theorem sampled_unit (b : (κ → ℝ) → (κ → ℝ)) (G : Set (κ → ℝ)) (n : ℕ) :
    sampled D h b G n x ∈ Icc (0:ℝ) 1 :=
  ⟨measureReal_nonneg,measureReal_le_one⟩

theorem sampled_start (b : (κ → ℝ) → (κ → ℝ)) {x : κ → ℝ} (hx : x ∈ G) :
    sampled D h b G 0 x = 1 := by
  have he : survives h b G 0 x = univ := eq_univ_of_forall fun _ i hi => by
    obtain rfl := Nat.eq_zero_of_le_zero hi
    exact hx
  simp [sampled,he]

end RenewableSelfRevision.Nonlinear
