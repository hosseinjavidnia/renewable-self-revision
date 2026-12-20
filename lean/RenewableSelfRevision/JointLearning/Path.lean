import RenewableSelfRevision.Predictor.Poisson

noncomputable section
namespace RenewableSelfRevision.JointLearning
open Filter Topology Set Real Finset
open scoped Classical
open RenewableSelfRevision.Predictor
open scoped Matrix Matrix.Norms.Operator NNReal
variable {S : Type*} [Fintype S]

variable {Q P K : Matrix S S ℝ} {a r h U ζ δ t : ℝ} {i j k : S}

theorem atom_lower (hq : Killed Q) (ha : 0 < a) (hc : ∀ i, -Q i i ≤ a)
    (ht : 0 ≤ t) (n : ℕ) (i j : S) :
    poisson (a*t) n * (Step Q a ^ n) i j ≤ flow Q t i j := by
  have he := ((uniformization Q ha t).mapL
    (Matrix.entryLinearMap ℝ ℝ i j).toContinuousLinearMap)
  apply ge_of_tendsto he.tendsto_sum_nat
  filter_upwards [eventually_gt_atTop n] with m hm
  exact single_le_sum (f:=fun k => poisson (a*t) k * (Step Q a ^ k) i j)
    (fun k _ => mul_nonneg (poisson_nn (mul_nonneg ha.le ht) k)
      (((hq.uniform ha hc).pow k).nn i j)) (mem_range.mpr hm)

theorem hold (hq : Killed Q) (ha : 0 < a) (hc : ∀ i, -Q i i ≤ a)
    (ht : 0 ≤ t) (i : S) : exp (-(a*t)) ≤ flow Q t i i := by
  simpa [poisson] using atom_lower hq ha hc ht 0 i i

theorem single_jump (hq : Killed Q) (ha : 0 < a) (hc : ∀ i, -Q i i ≤ a)
    (ht : 0 ≤ t) (hne : i ≠ j) (hr : r ≤ Q i j) :
    r*t*exp (-(a*t)) ≤ flow Q t i j := by
  have he := atom_lower hq ha hc ht 1 i j
  simp [poisson,Step,hne] at he
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hr ht)
    (exp_pos (-(a*t))).le).trans (le_trans ?_ he)
  exact le_of_eq (by field_simp)

theorem follow {x y : ℝ} (hp : Subkernel P) (hk : Subkernel K)
    (h : x ≤ P i j) (h' : y ≤ K j k) (hx : 0 ≤ x) :
    x*y ≤ (P*K) i k := by
  rw [Matrix.mul_apply]
  exact ((mul_le_mul_of_nonneg_left h' hx).trans
    (mul_le_mul_of_nonneg_right h (hk.nn j k))).trans
      (single_le_sum (fun z _ => mul_nonneg (hp.nn i z) (hk.nn z k)) (mem_univ j))

/-- Each paid step records its input and output state. Jumps use a
uniform total exit-rate ceiling. Marks may already include a fixed
deadline. Separate quiet periods retain competing hazards. -/
inductive Route (r a δ ζ : ℝ) :
    S → Matrix S S ℝ → S → ℕ → ℕ → ℝ → Prop
  | done (i : S) : Route r a δ ζ i 1 i 0 0 0
  | jump {i j k : S} {Q K : Matrix S S ℝ} {L M : ℕ} {t : ℝ}
      (hq : Killed Q) (hc : ∀ x, -Q x x ≤ a) (hne : i ≠ j) (hr : r ≤ Q i j)
      (rest : Route r a δ ζ j K k L M t) :
      Route r a δ ζ i (flow Q δ * K) k (L+1) M t
  | wait {i k : S} {Q K : Matrix S S ℝ} {L M : ℕ} {t s : ℝ}
      (hq : Killed Q) (hc : ∀ x, -Q x x ≤ a) (hs : 0 ≤ s)
      (rest : Route r a δ ζ i K k L M t) :
      Route r a δ ζ i (flow Q s * K) k L M (s+t)
  | mark {i j k : S} {P K : Matrix S S ℝ} {L M : ℕ} {t : ℝ}
      (hp : Subkernel P) (hp' : ζ ≤ P i j)
      (rest : Route r a δ ζ j K k L M t) :
      Route r a δ ζ i (P*K) k L (M+1) t
  | boundary {i j k : S} {P K : Matrix S S ℝ} {L M : ℕ} {t : ℝ}
      (hp : Subkernel P) (hp' : 1 = P i j)
      (rest : Route r a δ ζ j K k L M t) :
      Route r a δ ζ i (P*K) k L M t

theorem Route.bound {L M : ℕ} (H : Route r a δ ζ i K k L M t)
    (hr : 0 < r) (ha : 0 < a) (hd : 0 < δ) (hz : 0 < ζ) :
    Subkernel K ∧ ζ^M * (r*δ*exp (-(a*δ)))^L * exp (-(a*t)) ≤ K i k := by
  induction H with
  | done => exact ⟨Subkernel.id, by simp⟩
  | jump hq hc hne hj _ ih =>
    have he := single_jump hq ha hc hd.le hne hj
    exact ⟨(hq.subkernel hd.le).mul ih.1,
      le_trans (by rw [pow_succ];exact le_of_eq (by ring))
        (follow (hq.subkernel hd.le) ih.1 he ih.2 (by positivity))⟩
  | wait hq hc hs _ ih =>
    refine ⟨(hq.subkernel hs).mul ih.1, le_trans ?_
      (follow (hq.subkernel hs) ih.1 (hold hq ha hc hs _) ih.2 (exp_pos _).le)⟩
    rw [mul_add,neg_add,exp_add]
    exact le_of_eq (by ring)
  | mark hp he _ ih =>
    exact ⟨hp.mul ih.1,le_trans (by rw [pow_succ];exact le_of_eq (by ring))
      (follow hp ih.1 he ih.2 hz.le)⟩
  | boundary hp he _ ih =>
    exact ⟨hp.mul ih.1,by simpa using follow hp ih.1 he.le ih.2 zero_le_one⟩



def floorValue (U r a δ ζ : ℝ) (L M : ℕ) (t : ℝ) :=
  (1/2)*U*ζ^M*(r*δ*exp (-(a*δ)))^L*exp (-(a*t))

theorem productive {v w : S} {A : Matrix S S ℝ} {L M l m : ℕ} {u : ℝ}
    (h1 : Route r a δ ζ i K v L M t) (h2 : Route r a δ ζ w P k l m u)
    (hA : Subkernel A) (hU : 0 < U) (hv : U ≤ A v w)
    (hr : 0 < r) (ha : 0 < a) (hd : 0 < δ) (hz : 0 < ζ) :
    0 < floorValue U r a δ ζ (L+l) (M+m) (t+u) ∧
    floorValue U r a δ ζ (L+l) (M+m) (t+u) ≤ (1/2)*(K*(A*P)) i k := by
  obtain ⟨hk,hk'⟩ := h1.bound hr ha hd hz
  obtain ⟨hp,hp'⟩ := h2.bound hr ha hd hz
  have hw := follow hk (hA.mul hp) hk' (follow hA hp hv hp' hU.le) (by positivity)
  refine ⟨by unfold floorValue;positivity,le_trans ?_
    (mul_le_mul_of_nonneg_left hw (by norm_num : (0:ℝ) ≤ 1/2))⟩
  rw [floorValue,pow_add,pow_add,mul_add,neg_add,exp_add]
  exact le_of_eq (by ring)


end RenewableSelfRevision.JointLearning
