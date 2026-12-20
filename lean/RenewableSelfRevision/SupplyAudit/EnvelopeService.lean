import RenewableSelfRevision.SupplyAudit.Active

noncomputable section
namespace RenewableSelfRevision.Supply.Lane
open Matrix Sparse Finset Filter Topology Set
open scoped Classical
variable {S : Type} [Fintype S] (D : Lane S)

def passive : Value S →ₗ[ℝ] Value S where
  toFun := D.bypass
  map_add' F G := by ext h i; simp [bypass,fill]; ring
  map_smul' c F := by ext h i; simp [bypass,fill]; ring

def call : Value S →ₗ[ℝ] Value S where
  toFun F h := if h=0 then D.bypass F h else D.K *ᵥ D.fill F (h-1)
  map_add' F G := by
    have hf (a) : D.fill (F+G) a = D.fill F a + D.fill G a := by ext i; simp [fill]; ring
    funext h
    simp only [Pi.add_apply]
    split
    · exact congrFun (D.passive.map_add F G) h
    rw [hf,mulVec_add]
  map_smul' c F := by
    have hf (a) : D.fill (c • F) a = c • D.fill F a := by ext i; simp [fill]; ring
    funext h
    simp only [Pi.smul_apply,RingHom.id_apply]
    split
    · exact congrFun (D.passive.map_smul c F) h
    rw [hf,mulVec_smul]

def average : Value S →ₗ[ℝ] Value S := (1-D.u) • D.passive + D.u • D.call

theorem call_eq (n : ℕ) (F : Value S) (h : ℕ) (i : S) :
    D.live.offerValue n F h i = D.call F h i := by
  by_cases hh : h = 0
  · simp [offerValue,hh,call,bypass,live,fill]
  simp [offerValue,hh,call,draw,live]
  rfl

theorem next (n : ℕ) :
    D.average (D.live.greedy n) = D.live.greedy (n+1) := by
  funext h i
  simp only [greedy,call_eq]
  rfl

def cap (n : ℕ) : Value S := D.live.greedy n +
  ∑ j ∈ range n, D.b^j • D.live.greedy (n-1-j)

theorem propagate (n : ℕ) : D.cap (n+1) = D.average (D.cap n) + D.b^n • (1 : Value S) := by
  rw [cap,cap,map_add,map_sum,next,sum_range_succ,←add_assoc]
  simp only [Nat.add_sub_cancel,tsub_self]
  congr 1
  refine congrArg (_ + ·) (sum_congr rfl fun j hj => ?_)
  have := mem_range.mp hj
  rw [map_smul,next,show n-1-j+1 = n-j by omega]

theorem prefer (hL : ∀ i, D.b ≤ (D.K *ᵥ 1) i) (n h : ℕ) (hm : h ≤ D.M) :
    D.passive (D.cap n) h ≤ D.call (D.cap n) h := by
  have he (m : ℕ) : D.passive (D.live.greedy m) h ≤ D.call (D.live.greedy m) h := by
    intro i
    rw [←call_eq D m]
    exact D.bare hL m h hm i
  rw [cap,map_add,map_add,map_sum,map_sum,Pi.add_apply,Pi.add_apply,
    Finset.sum_apply,Finset.sum_apply]
  refine add_le_add (he n) (sum_le_sum fun j _ => ?_)
  rw [map_smul,map_smul,Pi.smul_apply,Pi.smul_apply]
  exact fun i => mul_le_mul_of_nonneg_left (he _ i) (pow_nonneg D.hb.le _)

end RenewableSelfRevision.Supply.Lane
