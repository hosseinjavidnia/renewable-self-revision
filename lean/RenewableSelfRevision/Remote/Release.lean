import RenewableSelfRevision.Remote.Factor

/-! The dry edge sets a memory bit. If required, the next receipt is
forced either before or after its debit. A release always replaces the
residual stock after the paid step. -/
noncomputable section
namespace RenewableSelfRevision.Remote.Release
open Filter Real Matrix Sparse
open scoped Classical Topology

inductive Guard | off | late | early deriving DecidableEq
abbrev State (B : ℕ) := Fin (B+1) × Bool
def fresh (B : ℕ) : State B := (⟨min 1 B,by omega⟩,false)
def full (B : ℕ) : State B := (Fin.last B,false)

variable {B : ℕ} {a r δ C : ℝ} {G : Guard}

def stock (x : State B) := x.1.val
def available (G : Guard) (x : State B) :=
  if G = .early ∧ x.2 then min B (stock x+2) else stock x

def carried (G : Guard) (x : State B) (wet : Bool) : State B :=
  if G = .early ∧ x.2 then (⟨min B (stock x+2)-1,by omega⟩,false)
  else if wet ∨ G = .late ∧ x.2 then (⟨min B (stock x-1+2),by omega⟩,false)
  else (⟨stock x-1,by unfold stock; omega⟩,true)

def dry (δ : ℝ) := (1-δ)/10
def wet (δ : ℝ) := (1-δ)*9/10
def mix (δ a b c : ℝ) := δ*a + dry δ*b + wet δ*c
def kernel (B : ℕ) (G : Guard) (δ : ℝ) : Matrix (State B) (State B) ℝ :=
  Matrix.of fun x y => if 0 < available G x then
    mix δ (if fresh B = y then 1 else 0) (if carried G x false = y then 1 else 0)
      (if carried G x true = y then 1 else 0) else 0
def success (G : Guard) (δ : ℝ) (x : State B) (n : ℕ) := ((kernel B G δ ^ n) *ᵥ 1) x
def value (G : Guard) (δ : ℝ) (x : State B) :=
  peak (kernel B G δ) (Pi.single x 1)

theorem balance (hδ : δ < 1) : 0 < δ*1 + dry δ*0 + wet δ*2 - 1 := by
  unfold dry wet
  linarith

theorem mix_const (δ C : ℝ) : mix δ C C C = C := by unfold mix dry wet; ring

theorem mix_mono (hδ : 0 ≤ δ) (hu : δ ≤ 1) {u v w x y z : ℝ}
    (hx : u ≤ x) (hy : v ≤ y) (hz : w ≤ z) : mix δ u v w ≤ mix δ x y z := by
  have hn := sub_nonneg.mpr hu
  exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left hx hδ)
    (mul_le_mul_of_nonneg_left hy (by unfold dry; positivity)))
    (mul_le_mul_of_nonneg_left hz (by unfold wet; positivity))

theorem nn (hδ : 0 ≤ δ) (hu : δ ≤ 1) (G : Guard) (B : ℕ) : NN (kernel B G δ) := by
  intro x y
  rw [kernel,Matrix.of_apply]
  split
  · have hn := sub_nonneg.mpr hu
    unfold mix dry wet
    split_ifs <;> positivity
  exact le_rfl

theorem zero (G : Guard) (δ : ℝ) (x : State B) : success G δ x 0 = 1 := by
  simp [success]

theorem step (G : Guard) (δ : ℝ) (x : State B) (n : ℕ) :
    success G δ x (n+1) = if 0 < available G x then
      mix δ (success G δ (fresh B) n) (success G δ (carried G x false) n)
        (success G δ (carried G x true) n) else 0 := by
  rw [success,pow_succ',←mulVec_mulVec]
  unfold success
  by_cases hx : 0 < available G x
  · simp [mulVec,dotProduct,kernel,Matrix.of_apply,hx,mix,add_mul,Finset.sum_add_distrib]
  simp [mulVec,dotProduct,kernel,Matrix.of_apply,hx]

theorem nonneg (hδ : 0 ≤ δ) (hu : δ ≤ 1) (G : Guard) (x : State B) (n : ℕ) :
    0 ≤ success G δ x n := by
  exact Finset.sum_nonneg fun _ _ => mul_nonneg (pow_nn (nn hδ hu G B) n _ _) zero_le_one

theorem advance (hδ : 0 ≤ δ) (hu : δ ≤ 1) {n : ℕ} (hC : 0 ≤ C)
    (hh : ∀ x : State B, success G δ x n ≤ C) (x : State B) :
    success G δ x (n+1) ≤ C := by
  rw [step]
  split
  · exact (mix_mono hδ hu (hh _) (hh _) (hh _)).trans_eq (mix_const δ C)
  exact hC

theorem bounded (hδ : 0 ≤ δ) (hu : δ ≤ 1) (G : Guard) (x : State B) (n : ℕ) :
    success G δ x n ≤ 1 := by
  induction n generalizing x with
  | zero => rw [zero]
  | succ n ih => exact advance hδ hu zero_le_one ih x

theorem limit (ha : 0 < a) (hr : 0 < r) (hδ : 0 ≤ δ) (hu : δ ≤ 1)
    (G : Guard) (x : State B) :
    Tendsto (nth (funded a r (success G δ x))) atTop (𝓝 (r*value G δ x)) := by
  have hx : (0:State B → ℝ) ≤ Pi.single x 1 := by
    intro y
    simp [Pi.single_apply]
    split <;> simp
  have he : success G δ x = survival (kernel B G δ) (Pi.single x 1) := by
    funext n
    simp [success,survival,dotProduct,Pi.single_apply]
  rw [he,value]
  rcases (peak_nn (kernel B G δ) (Pi.single x 1)).eq_or_lt with hz|hp
  · rw [←hz,mul_zero]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop (Fintype.card (State B))] with n hn
    have hh : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    simp [nth,funded,zero_peak (nn hδ hu G B) hx hz.symm _ hn.le,zero_rpow (inv_pos.mpr hh).ne']
  exact funded_limit ha hr hp (survives (nn hδ hu G B) hx hp)
    (growth (nn hδ hu G B) hx hp)

theorem exact_value (ha : 0 < a) (hr : 0 < r) (hδ : 0 ≤ δ) (hu : δ ≤ 1)
    (G : Guard) (x : State B) :
    factor (funded a r (success G δ x)) = r*value G δ x :=
  (limit ha hr hδ hu G x).limsup_eq

end RenewableSelfRevision.Remote.Release
