import RenewableSelfRevision.HistoricalBelief.Filter

noncomputable section
namespace RenewableSelfRevision.HistoricalBelief
open Filter Topology Finset
open scoped Classical

structure Policy (A O : Type*) [Fintype A] where
  k : List (A × O) → A → ℝ
  law : ∀ h,Predictor.Law (k h)

namespace Process
variable {X A O : Type*} [MeasurableSpace X] [Fintype O] [Fintype A] (D : Process X A O)
    (π : Policy A O)

def play (u : X → ℝ) : ℕ → X → List (A × O) → ℝ
  | 0,x,_ => u x
  | n+1,x,h => ∑ a,π.k h a * ∑ o,D.p x a o * play u n (D.next x a o) ((a,o)::h)

def alive (x : X) (n : ℕ) := D.play π (fun _ => 1) n x []
def forever (x : X) := ⨅ n,D.alive π x n

theorem playMono {u v : X → ℝ} (h : ∀ x,u x ≤ v x) (n : ℕ)
    (x : X) (w : List (A × O)) : D.play π u n x w ≤ D.play π v n x w := by
  induction n generalizing x w with
  | zero => exact h _
  | succ n ih =>
    rw [play,play]
    exact sum_le_sum fun _ _ => mul_le_mul_of_nonneg_left (sum_le_sum
      fun _ _ => mul_le_mul_of_nonneg_left (ih _ _) (D.nonneg _ _ _)) ((π.law _).nn _)

theorem playNonneg (x : X) (n : ℕ) (w : List (A × O)) :
    0 ≤ D.play π (fun _ => 1) n x w := by
  induction n generalizing x w with
  | zero => exact zero_le_one
  | succ n ih =>
    rw [play]
    exact sum_nonneg fun _ _ => mul_nonneg ((π.law _).nn _)
      (sum_nonneg fun _ _ => mul_nonneg (D.nonneg _ _ _) (ih _ _))

theorem below (x : X) (n : ℕ) : D.forever π x ≤ D.alive π x n :=
  ciInf_le ⟨0,by rintro _ ⟨i,rfl⟩;exact D.playNonneg _ _ _ _⟩ n

/-- History is stored in reverse order. Time dependence is through the
number of elapsed steps, not a sensor for the hidden material state. -/
def state (x : X) : List (A × O) → X
  | [] => x
  | (a,o)::h => D.next (state x h) a o

def rule (x : X) (p : ℕ → X → A) : Policy A O where
  k h a := if a = p h.length (D.state x h) then 1 else 0
  law _ := ⟨fun _ => by split <;> norm_num,by simp⟩

theorem recurse (x : X) (p : ℕ → X → A) (u : X → ℝ) (n : ℕ) (h : List (A × O)) :
    let a := p h.length (D.state x h)
    D.play (D.rule x p) u (n+1) (D.state x h) h =
    ∑ o,D.p (D.state x h) a o * D.play (D.rule x p) u n
      (D.state x ((a,o)::h)) ((a,o)::h) := by
  simp [play,rule,state]

variable [Nonempty A]
theorem bound (n : ℕ) (x : X) (w : List (A × O)) :
    D.play π (fun _ => 1) n x w ≤ D.V n x := by
  induction n generalizing x w with
  | zero => exact le_rfl
  | succ n ih =>
    rw [play,V]
    calc
      _ ≤ ∑ a,π.k w a * D.best (D.V n) x := by
        apply sum_le_sum
        intro a _
        apply mul_le_mul_of_nonneg_left _ ((π.law _).nn _)
        apply le_trans _ (D.upper _ _ a)
        exact sum_le_sum fun _ _ => mul_le_mul_of_nonneg_left (ih _ _) (D.nonneg _ _ _)
      _ = _ := by rw [←sum_mul,(π.law w).sum,one_mul]

theorem maximum (n : ℕ) (x : X) :
    IsGreatest (Set.range fun κ => D.alive κ x n) (D.V n x) := by
  refine ⟨?_,?_⟩
  · choose a ha using (fun i => D.max_eq (D.V i))
    let p : ℕ → X → A := fun j => a (n-(j+1))
    have hh (i : ℕ) (w : List (A × O)) (hl : w.length+i=n) :
        D.play (D.rule x p) (fun _ => 1) i (D.state x w) w = D.V i (D.state x w) := by
      induction i generalizing w with
      | zero => rfl
      | succ i ih =>
        rw [D.recurse,V,ha]
        have he : a i = p w.length := by unfold p;rw [show n-(w.length+1)=i by omega]
        rw [he,row]
        exact sum_congr rfl fun o _ => congrArg (_ * ·)
          (ih _ (by rw [List.length_cons];omega))
    exact ⟨D.rule x p,hh n [] (by simp)⟩
  rintro _ ⟨κ,rfl⟩
  exact D.bound κ _ _ _

theorem infiniteUpper (x : X) : D.forever π x ≤ D.value x :=
  ge_of_tendsto (D.convergence x) (Eventually.of_forall fun n =>
    (D.below π x n).trans (D.bound π _ _ _))

theorem invariant (p : X → A) (hp : ∀ x,D.value x = D.row D.value (p x) x)
    (x : X) (n : ℕ) (h : List (A × O)) :
    D.play (D.rule x (fun _ => p)) D.value n (D.state x h) h = D.value (D.state x h) := by
  induction n generalizing h with
  | zero => rfl
  | succ n ih =>
    rw [D.recurse,hp (D.state x h),row]
    exact sum_congr rfl fun o _ => congrArg (_ * ·) (ih _)

theorem stationary (p : X → A) (hp : ∀ x,D.value x = D.row D.value (p x) x) (x : X) :
    D.forever (D.rule x (fun _ => p)) x = D.value x := by
  apply le_antisymm (D.infiniteUpper _ _)
  apply le_ciInf
  intro n
  exact (D.invariant p hp x n []).symm.le.trans (D.playMono _ (fun y => (D.range y).2) _ _ _)

theorem optimal [MeasurableSpace A] :
    ∃ p : X → A,Measurable p ∧ ∀ x,
      D.forever (D.rule x (fun _ => p)) x = D.value x ∧
      IsGreatest (Set.range fun κ => D.forever κ x) (D.value x) := by
  obtain ⟨p,hm,hp⟩ := D.select D.bValue
  have he x := D.stationary p (fun y => (D.fixed y).trans (hp y)) x
  refine ⟨p,hm,fun x => ⟨he x,⟨_,he x⟩,?_⟩⟩
  rintro _ ⟨κ,rfl⟩
  exact D.infiniteUpper _ _

end Process
end RenewableSelfRevision.HistoricalBelief
