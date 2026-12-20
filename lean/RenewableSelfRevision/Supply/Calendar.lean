import RenewableSelfRevision.Supply.Sector

noncomputable section
namespace RenewableSelfRevision.Supply.Menu.UnitLaw
open Finset Real Entry Entry.Graph Filter Topology Euler Perron.Block
open scoped Classical
variable {S E A J X : Type} [Fintype X] [Fintype E] {M : Menu S E A J}
  {D : Set E} {x : E → ℝ} {a : S → A} {r : S} {c : E → ℕ} {N : ℕ} {L : M.UnitLaw X} {i j : X}
  {q : E → ℕ} {σ : ℕ → X → A} {τ : ℕ → S → A} {f : ℕ → ℝ} {K B ε : ℝ} {n : ℕ}

/- The recursion counts remaining strokes. The cyclic controller is fixed in elapsed time. -/
def calendar (L : M.UnitLaw X) (N d : ℕ) (τ : ℕ → S → A) (n k : ℕ) (i : X) :=
  L.cyclic N τ (k+N+d-n%N) i

omit [Fintype E] in
theorem calendar_fixed (hN : 0 < N) (d : ℕ) (u v k l : ℕ) (h : Nat.ModEq N (u+l) (v+k)) :
    L.calendar N d τ u k = L.calendar N d τ v l := by
  have hh : Nat.ModEq N (k+N+d-u%N) (l+N+d-v%N) := by
    apply Nat.ModEq.add_right_cancel' (u%N+v%N)
    rw [show k+N+d-u%N+(u%N+v%N)=v%N+k+(N+d) by have := Nat.mod_lt u hN; omega,
        show l+N+d-v%N+(u%N+v%N)=u%N+l+(N+d) by have := Nat.mod_lt v hN; omega]
    exact Nat.ModEq.add_right _ (by simpa only [Nat.ModEq,Nat.mod_add_mod] using h.symm)
  ext z
  exact congrArg (fun m => τ m (L.mode z)) hh

omit [Fintype E] in
theorem calendar_repeat (hN : 0 < N) (d k : ℕ) :
    L.calendar N d τ (k*N+d) = L.cyclic N τ := by
  ext j i
  have hh := Nat.mod_lt d hN
  have hh' : Nat.ModEq N (j+N+d-(k*N+d)%N) j := by
    apply Nat.ModEq.add_right_cancel' (d%N)
    rw [show (k*N+d)%N = d%N by simp [Nat.add_mod],Nat.sub_add_cancel (by omega)]
    simp [Nat.ModEq,Nat.add_mod]
  exact congrArg (fun m => τ m (L.mode i)) hh'

def few (ε : ℝ) (n : ℕ) (k : ℕ) : ℝ := if (k:ℝ) ≤ ε*n then 1 else 0

def chance (L : M.UnitLaw X) (q : E → ℕ) (ε : ℝ) (i : X) (σ : ℕ → ℕ → X → A) (n : ℕ) :=
  L.run q (σ n) n i (few ε n)

theorem chance_nn {strategy : ℕ → ℕ → X → A} : 0 ≤ L.chance q ε i strategy n :=
  L.run_nn fun k => by change 0 ≤ few ε n k; unfold few; split <;> simp

theorem chance_bound (strategy : ℕ → ℕ → X → A) (q : E → ℕ) (ε : ℝ) (i : X) (n : ℕ) :
    L.chance q ε i strategy n ≤ (∑ e, M.p e)^n := by
  suffices hh : ∀ (σ : ℕ → X → A) (n i) (f : ℕ → ℝ), f ≤ 1 →
      L.run q σ n i f ≤ (∑ e, M.p e)^n from
    hh _ _ _ _ fun k => by change few ε n k ≤ 1; unfold few; split <;> simp
  intro σ n
  induction n with
  | zero => intro i f hf; rw [run,pow_zero]; exact hf _
  | succ n ih =>
    intro i f hf
    rw [run,pow_succ',sum_mul]
    refine sum_le_sum fun e _ => ?_
    have hp : 0 ≤ (∑ e, M.p e)^n := pow_nonneg (sum_nonneg fun a _ => (M.pos a).le) _
    split
    · refine le_trans ?_ (mul_le_mul_of_nonneg_right (L.bound i e) hp)
      rw [sum_mul]
      exact sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (ih j _ (fun k => hf (q e + k)))
        (L.nn i e j)
    exact mul_nonneg (M.pos e).le hp

theorem roots_bounded (strategy : ℕ → ℕ → X → A) (q : E → ℕ) (ε : ℝ) (i : X) :
    IsBoundedUnder (· ≤ ·) atTop (fun n : ℕ => L.chance q ε i strategy n ^ (1/(n:ℝ))) := by
  apply isBoundedUnder_of_eventually_le (a:=∑ e, M.p e)
  filter_upwards [eventually_gt_atTop 0] with n hn
  by_contra! h
  exact ((root_iff (sum_nonneg fun e _ => (M.pos e).le) chance_nn hn).mp h).not_ge
    (chance_bound _ _ _ _ _)

theorem lower_rate {strategy : ℕ → ℕ → X → A} {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hN : 0 < N) (d : ℕ)
    (h : ∀ᶠ k : ℕ in atTop, a * b^(k*N) ≤ L.chance q ε i strategy (k*N+d)) :
    b ≤ Perron.Block.factor (L.chance q ε i strategy) := by
  have ht : Tendsto (fun k : ℕ => k*N+d) atTop atTop :=
    tendsto_atTop_mono (f:=id) (fun k => (Nat.le_mul_of_pos_right _ hN).trans (Nat.le_add_right _ _))
      tendsto_id
  apply le_limsup_of_le (roots_bounded ..)
  intro z hz
  have hu := (root_geometric (div_pos ha (pow_pos hb d)) hb.le).comp ht
  apply le_of_tendsto hu
  filter_upwards [h,ht.eventually hz] with k hk he
  refine le_trans (rpow_le_rpow (by positivity) ?_ (by positivity)) he
  rw [pow_add]
  field_simp
  exact hk

end RenewableSelfRevision.Supply.Menu.UnitLaw
