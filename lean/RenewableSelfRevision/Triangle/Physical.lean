import RenewableSelfRevision.Triangle.Fivefold

/-!
Physical semantics. Ordinary withdrawals draw on one local stock only.
A separate future test can pool the stocks but does not execute in the path.
Increases at capacity spill. A change at the second actuator in design B is
counted even if the produced packet cannot be stored.
-/
noncomputable section
namespace RenewableSelfRevision.Triangle
open Act Finset Real Filter Topology
open scoped Classical

def pool (b : ℕ) (s : State) : Prop :=
  ∃ x y : ℕ, x ≤ s.1 ∧ y ≤ s.2 ∧ x+y = b

theorem pool_exact (b : ℕ) (s : State) : pool b s ↔ b ≤ s.1 + s.2 := by
  constructor
  · rintro ⟨x,y,hx,hy,e⟩; omega
  · intro h
    exact ⟨b-s.2,min b s.2,by omega,by omega,by omega⟩

def ready (b : ℕ) (s : State) := s.1 ≤ b ∧ s.2 ≤ b ∧ pool b s

def paid (s : State) : Act → Prop
  | takeL => 0 < s.1
  | takeR => 0 < s.2
  | addL | addR => True

def execute (b : ℕ) (s : State) : Act → State
  | takeL => (s.1-1,s.2)
  | takeR => (s.1,s.2-1)
  | addL => (min b (s.1+1),s.2)
  | addR => (s.1,min b (s.2+1))

def operational (b : ℕ) (s : State) : List Act → Prop
  | [] => ready b s
  | a::w => ready b s ∧ paid s a ∧ operational b (execute b s a) w

def deficit (b : ℕ) (s : State) : State := (b-s.1,b-s.2)

theorem ready_iff {b : ℕ} {s : State} (h₁ : s.1 ≤ b) (h₂ : s.2 ≤ b) :
    ready b s ↔ Valid b (deficit b s) := by
  simp only [ready,pool_exact,Valid,deficit]
  omega

theorem execute_link {b : ℕ} {s : State} (h₁ : s.1 ≤ b) (h₂ : s.2 ≤ b)
    {a : Act} (hp : paid s a) :
    (execute b s a).1 ≤ b ∧ (execute b s a).2 ≤ b ∧
    deficit b (execute b s a) = step (deficit b s) a := by
  cases a <;> simp only [paid,execute,deficit,step,Prod.mk.injEq,and_true,true_and] at * <;> omega

theorem withdrawal_required {b : ℕ} {s : State} {a : Act}
    (h : Valid b (step (deficit b s) a)) : paid s a := by
  cases a <;> simp only [Valid,deficit,step,paid] at * <;> omega

theorem start_valid {b : ℕ} {s : State} {w : List Act} (h : survives b s w) :
    Valid b s := by cases w with | nil => exact h | cons _ _ => exact h.1

theorem stock_path {b : ℕ} {s : State} (h₁ : s.1 ≤ b) (h₂ : s.2 ≤ b) (w : List Act) :
    operational b s w ↔ survives b (deficit b s) w := by
  induction w generalizing s with
  | nil => exact ready_iff h₁ h₂
  | cons a w ih =>
    rw [operational,survives,ready_iff h₁ h₂]
    apply and_congr_right
    intro _
    constructor
    · rintro ⟨hp,ho⟩
      obtain ⟨l,r,e⟩ := execute_link h₁ h₂ hp
      rw [← e]
      exact (ih l r).mp ho
    · intro h
      have hp := withdrawal_required (start_valid h)
      obtain ⟨l,r,e⟩ := execute_link h₁ h₂ hp
      rw [← e] at h
      exact ⟨hp,(ih l r).mpr h⟩

def change (second : Bool) : Act → ℕ
  | takeL => 1
  | takeR => if second then 0 else 1
  | addL => 0
  | addR => if second then 1 else 0

def changes (d : Bool) (w : List Act) := (w.map (change d)).sum

theorem change_rate (d : Bool) :
    (∑ a ∈ alphabet, (change d a:ℝ)) / 4 = 1/2 := by
  unfold alphabet; simp only [sum_insert (by decide : takeL ∉ ({takeR,addL,addR} : Finset _)),sum_insert (by decide : takeR ∉ ({addL,addR} : Finset _)),sum_insert (by decide : addL ∉ ({addR} : Finset _)),sum_singleton]; cases d <;> norm_num [change]

theorem center_changes (d : Bool) (w : List Act) :
    sumH d w = 2 * (changes d w:ℤ) - w.length := by
  induction w with
  | nil => simp [sumH,changes]
  | cons a w ih =>
    have hm : mark d a = 2*(change d a:ℤ)-1 := by cases d <;> cases a <;> decide
    rw [sumH_cons,hm,ih]
    simp only [changes,List.map_cons,List.sum_cons,List.length_cons,Nat.cast_add,Nat.cast_one]
    omega

def experiment (b : ℕ) (n : ℕ) :=
  (words n).filter (operational b (b,b))

def measured (b : ℕ) (d : Bool) (ε : ℝ) (n : ℕ) :=
  (experiment b n).filter (fun w => |2 * (changes d w:ℝ) - n| ≤ 2 * n * ε)

theorem physical_live (b n : ℕ) : experiment b n = live b full n := by
  have eq := stock_path (s := (b,b)) (le_refl b) (le_refl b)
  simp only [deficit, Nat.sub_self] at eq
  ext w
  simp only [experiment,live,mem_filter,eq,full]

theorem physical_measured (b : ℕ) (d : Bool) (ε : ℝ) (n : ℕ) :
    measured b d ε n = events b d (2*ε) n := by
  rw [measured,physical_live]
  unfold events band
  apply filter_congr
  intro w hw
  have e := ((live_mem ..).mp hw).1
  rw [center_changes,e]
  push_cast
  rw [show 2*(n:ℝ)*ε = n*(2*ε) by ring]

theorem uniform_mass (S : Finset (List Act)) (n : ℕ) :
    (S.card:ℝ) / (words n).card = mass S n := by
  simp [words_card,mass]

theorem measured_limit {b : ℕ} {d : Bool} {r : ℝ} (h : CurrentLimit b d r) :
    (∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, 0 < mass (measured b d ε n) n) ∧
    Tendsto (fun ε => limsup (fun n => rate (measured b d ε n) n) atTop)
      (𝓝[>] 0) (𝓝 (log r)) ∧
    Tendsto (fun ε => liminf (fun n => rate (measured b d ε n) n) atTop)
      (𝓝[>] 0) (𝓝 (log r)) := by
  have t : Tendsto (fun ε : ℝ => 2 * ε) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · simpa only [mul_zero,id_eq] using ((tendsto_id (α := ℝ) (x := 𝓝 0)).mono_left
        (nhdsWithin_le_nhds (s := Set.Ioi (0:ℝ)))).const_mul 2
    · filter_upwards [eventually_mem_nhdsWithin] with ε he
      exact mul_pos (by norm_num : (0:ℝ) < 2) (show 0 < ε from he)
  simp only [physical_measured]
  exact ⟨fun ε he => h.1 _ (by positivity),h.2.1.comp t,h.2.2.comp t⟩

end RenewableSelfRevision.Triangle
