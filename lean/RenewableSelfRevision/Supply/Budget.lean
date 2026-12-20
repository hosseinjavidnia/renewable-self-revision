import RenewableSelfRevision.Supply.CommonPrice

noncomputable section
namespace RenewableSelfRevision.Supply.Menu.UnitLaw
open Finset Real Entry Entry.Graph Filter Topology Euler Sparse
open scoped Classical
variable {S E A J X : Type} [Fintype X] [Fintype E] {M : Menu S E A J}
  {D : Set E} {x : E → ℝ} {a : S → A} {r : S} {c : E → ℕ} {N : ℕ} {L : M.UnitLaw X} {i j : X}
  {q : E → ℕ} {t b d ε : ℝ} {w : J ⊕ S ⊕ S → ℝ} {v : X → ℝ}
  {n m : ℕ} {σ : ℕ → X → A} {f : ℕ → ℝ} {C : ℝ}

theorem run_bound (hd : 0 ≤ d) (hv : ∀ j, 1 ≤ v j)
    (hu : ∀ j, reach L.graph i j → ∀ u, L.row q t j u v ≤ d * v j)
    (hC : 0 ≤ C) (hf : ∀ m : ℕ, f m ≤ C * exp (t*m)) (hj : reach L.graph i j) :
    L.run q σ n j f ≤ C * d^n * v j := by
  induction n generalizing f C j with
  | zero =>
    rw [run,pow_zero,mul_one]
    exact (by simpa using hf 0 : f 0 ≤ C).trans (le_mul_of_one_le_right hC (hv j))
  | succ n ih =>
    rw [run,pow_succ,←mul_assoc C, mul_assoc (C*d^n)]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (hu j hj (σ n j))
      (mul_nonneg hC (pow_nonneg hd _)))
    rw [row,mul_sum]
    refine sum_le_sum fun e _ => ?_
    split
    · rw [mul_sum]
      refine sum_le_sum fun k _ => ?_
      rcases (show 0 ≤ L.weight j e k from L.nn j e k).eq_or_lt with hz|hh
      · simp [←hz]
      have ht (m : ℕ) : f (q e+m) ≤ C*exp (t*q e)*exp (t*m) := by
        simpa [Nat.cast_add,mul_add,exp_add,mul_assoc] using hf (q e+m)
      exact (mul_le_mul_of_nonneg_left (ih (mul_nonneg hC (exp_pos _).le) ht
        (hj.tail (graph_iff.mpr ⟨_,hh⟩))) hh.le).trans_eq (by ring)
    rw [mul_zero]

theorem low_tail (ht : t ≤ 0) : few ε n m ≤ exp (-(ε*t)*n) * exp (t*m) := by
  unfold few
  split
  next h =>
    rw [←exp_add,one_le_exp_iff]
    linarith only [mul_le_mul_of_nonpos_left h ht]
  exact (mul_pos (exp_pos _) (exp_pos _)).le

def high (ε : ℝ) (n m : ℕ) : ℝ := if ε*n ≤ (m:ℝ) then 1 else 0

theorem high_tail (ht : 0 ≤ t) : high ε n m ≤ exp (-(ε*t)*n) * exp (t*m) := by
  unfold high
  split
  next h =>
    rw [←exp_add,one_le_exp_iff]
    linarith only [mul_le_mul_of_nonneg_left h ht]
  exact (mul_pos (exp_pos _) (exp_pos _)).le

variable [Fintype S] [Fintype J]

theorem unpruned (hw : 0 ≤ w) (hd : 0 ≤ d)
    (hb : ∀ s, (M.load q t).out (priced (M.load q t) Set.univ (charge M.data w)) s ≤ d)
    (hv : ∀ j, 1 ≤ L.potential w j)
    (hC : 0 ≤ C) (hf : ∀ m : ℕ, f m ≤ C * exp (t*m)) :
    L.run q σ n i f ≤ C * d^n * L.potential w i := by
  apply run_bound hd hv _ hC hf .refl
  intro j _ u
  have he : part Set.univ (L.potential w) = L.potential w := by ext; simp [part]
  have hh := local_price (i:=j) (L:=L) (v:=L.potential w) (C:=Set.univ) (D:=Set.univ)
    hw (fun _ _ _ _ => trivial) (fun _ _ => rfl) u q t
  rw [he] at hh
  exact hh.trans (mul_le_mul_of_nonneg_right (hb _) (exp_pos _).le)

variable [Fintype A]

theorem exponential (hb : 0 < b) (ht : t ≤ 0)
    (hc : ∀ D, M.Sector (L.mode i) D → ∀ x ∈ M.flows D, exp (M.value x+t*quota q x) < b)
    (hd : b < d) (ε : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ strategy n, L.chance q ε i strategy n ≤ C*(exp (-(ε*t))*d)^n := by
  obtain ⟨v,hv,hu⟩ := common_price hb hc hd
  obtain ⟨a,ha,ha'⟩ := finite_ratio (fun _ => 1) hv
  let z (j) := a*v j
  have hz (j) (hj : reach L.graph i j) (u : A) : L.row q t j u z ≤ d * z j := by
    refine le_trans (le_of_eq ?_) ((mul_le_mul_of_nonneg_left (hu j hj u) ha.le).trans_eq
      (mul_left_comm ..))
    rw [row,row,mul_sum]
    refine sum_congr rfl fun e _ => ?_
    split
    · rw [mul_sum]
      exact sum_congr rfl fun k _ => mul_left_comm ..
    rw [mul_zero]
  refine ⟨z i,mul_pos ha (hv _),fun strategy n => ?_⟩
  have hh := run_bound (σ:=strategy n) (n:=n) (f:=few ε n) (hb.trans hd).le
    (v:=z) ha' hz (exp_pos _).le (fun _ => low_tail ht) .refl
  rwa [mul_pow,←exp_nat_mul,mul_comm (n:ℝ),mul_comm (z i)]

theorem upper_price (hb : 0 ≤ b) (ht : t ≤ 0)
    (hc : ∀ D, M.Sector (L.mode i) D → ∀ x ∈ M.flows D, exp (M.value x+t*quota q x) ≤ b)
    (ε : ℝ) (strategy : ℕ → ℕ → X → A) :
    Perron.Block.factor (L.chance q ε i strategy) ≤ exp (-(ε*t)) * b := by
  by_contra! h
  obtain ⟨d,h1,h2⟩ := exists_between ((lt_div_iff₀' (exp_pos _)).mpr h)
  obtain ⟨a,ha,ha'⟩ := exists_between h1
  obtain ⟨C,hC,hh⟩ := exponential (hb.trans_lt ha) ht
    (fun D hD x hx => (hc D hD x hx).trans_lt ha) ha' ε
  exact ((lt_div_iff₀' (exp_pos _)).mp h2).not_ge (Perron.Block.factor_le hC
    (mul_pos (exp_pos _) (hb.trans_lt h1)).le (fun _ => chance_nn) (hh strategy))

end RenewableSelfRevision.Supply.Menu.UnitLaw
