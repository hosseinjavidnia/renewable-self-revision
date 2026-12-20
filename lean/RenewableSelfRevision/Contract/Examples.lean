import RenewableSelfRevision.Contract.Fleet

noncomputable section
namespace RenewableSelfRevision.Contract.Pool
open Set Filter Topology Markov Markov.Law Reserve
open scoped Classical

variable {S A I : Type*} [Fintype I]

def blend (share : I → ℝ) (hp : ∀ i, 0 < share i) (hs : ∑ i, share i = 1)
    (floor : I → ℝ) (hf : ∀ i, 0 ≤ floor i)
    (packets : S → A → List (I → ℝ)) (θ : ℝ) (hθ : 0 ≤ θ) (ht : θ < 1)
    (r : ℝ → S → List A → A → (I → ℝ) → ℝ)
    (hr : ∀ B i u a x, 0 ≤ r B i u a x ∧ r B i u a x ≤ θ) : Cells S A I where
  share := share
  pos := hp
  sum_one := hs
  stock := floor
  nn := hf
  packets := packets
  theta := θ
  theta_nn := hθ
  theta_lt := ht
  mix B i u a x j :=
    r B i u a x * x j + (1 - r B i u a x) * (∑ k, share k * x k)
  mixing := by
    intro B i u a x hx hh
    let m := ∑ k, share k * x k
    let ρ := r B i u a x
    have hl : 0 ≤ ρ := (hr B i u a x).1
    have hu : ρ ≤ θ := (hr B i u a x).2
    have hd := sub_nonneg.mpr (hu.trans ht.le)
    have h0 : 0 ≤ m := Finset.sum_nonneg fun k _ => mul_nonneg (hp k).le (hx k)
    have hm : m ≤ B := by
      have hh' := Finset.sum_le_sum (s:=Finset.univ) fun k _ =>
        mul_le_mul_of_nonneg_left (hh k) (hp k).le
      rwa [←Finset.sum_mul,hs,one_mul] at hh'
    refine ⟨fun j => add_nonneg (mul_nonneg hl (hx j)) (mul_nonneg hd h0),fun j => ?_,?_,?_⟩
    · exact (add_le_add (mul_le_mul_of_nonneg_left (hh j) hl)
        (mul_le_mul_of_nonneg_left hm hd)).trans_eq (by ring)
    · change ∑ j, share j * (ρ * x j + (1-ρ)*m) = m
      simp only [mul_add,mul_left_comm (share _) ρ,Finset.sum_add_distrib,
        ←Finset.mul_sum,←Finset.sum_mul,hs,one_mul]
      change ρ*m + (1-ρ)*m = m
      ring
    · intro D hD h j k
      change ρ*x j + (1-ρ)*m ≤ ρ*x k + (1-ρ)*m + θ*D
      nlinarith [mul_le_mul_of_nonneg_left (h j k) hl]

def opposite (S A : Type*) : Cells S A Bool :=
  blend (fun _ => 1/2) (fun _ => by norm_num) (by norm_num)
    0 (fun _ => by simp) (fun _ _ => [fun b => if b then 2 else -2])
    (1/2) (by norm_num) (by norm_num) (fun _ _ _ _ _ => 1/2)
    (by intros; norm_num)

variable [Fintype S] [Fintype A] (Q : Law S A)

omit [Fintype S] [Fintype A] in
theorem opposite_zero (i : S) (a : A) : net (opposite S A).charges i a = 0 := by
  norm_num [opposite,blend,Cells.charges,net,Cells.total]

theorem opposite_saturates :
    ∀ᶠ B in atTop, ∀ i w, Q.admissible i w → (opposite S A).physical Q B i w := by
  have hh (i : S) (w : List A) : Q.accumulated (net (opposite S A).charges) i w = 0 := by
    induction w generalizing i with
    | nil => rfl
    | cons a w ih => rw [accumulated,opposite_zero,ih,zero_add]
  have hc : ¬Perron.positiveCircuit Q (net (opposite S A).charges) := by
    rintro ⟨i,w,_,_,hp⟩
    exact (hh i w).not_gt hp
  filter_upwards [bounded Q (I := fun _ : Unit => Bool) (fun _ => opposite S A)
    (fun _ => hc)] with B hb i w hw
  exact hb i w hw ()

def portSafe (K : ℝ) (s t : ℕ → ℝ) :=
  s 0 = K ∧ ∀ n, 0 ≤ s n ∧ s n + t n ≤ K ∧ 0 ≤ t n ∧ t n ≤ K ∧
    1 ≤ s n + t n ∧ s (n+1) = s n + t n - 1 ∧ min K (K - t n + 1) = K

theorem bottleneck {r K : ℝ} {s t : ℕ → ℝ} (hr : r < 1) (ht : ∀ n, t n ≤ r) :
    ¬portSafe K s t := by
  intro h
  have hh (n : ℕ) : s n ≤ K - n*(1-r) := by
    induction n with
    | zero => simp [h.1]
    | succ n ih =>
      rw [(h.2 n).2.2.2.2.2.1, Nat.cast_succ]
      linarith [ht n]
  obtain ⟨n,hn⟩ := exists_nat_gt (K/(1-r))
  exact (not_lt.mpr ((h.2 n).1.trans (hh n))) (sub_neg.mpr ((div_lt_iff₀
    (sub_pos.mpr hr)).mp hn))

theorem unmixed (K : ℝ) (s : ℕ → ℝ) : ¬portSafe K s 0 :=
  bottleneck zero_lt_one (fun _ => le_rfl)

theorem pointwise_strict :
    ∃ s t, portSafe 2 s t ∧ (∀ n, t n = 1 - s n / 2) ∧ (∀ n, t n < 1) := by
  let s := fun n : ℕ => 2 * (1/2 : ℝ)^n
  have hs (n : ℕ) : 0 < s n ∧ s n ≤ 2 :=
    ⟨by unfold s; positivity,mul_le_of_le_one_right (by norm_num)
      (pow_le_one₀ (by norm_num) (by norm_num))⟩
  refine ⟨s,fun n => 1 - s n / 2,⟨by simp [s],fun n => ?_⟩,fun _ => rfl,
    fun n => sub_lt_self _ (half_pos (hs n).1)⟩
  have he : s (n+1) = s n / 2 := by unfold s; rw [pow_succ]; ring
  obtain ⟨h0,h1⟩ := hs n
  exact ⟨h0.le,by linarith,by linarith,by linarith,by linarith,by linarith,
    min_eq_left (by linarith)⟩

end RenewableSelfRevision.Contract.Pool

