import RenewableSelfRevision.Exchange.Estimate

noncomputable section
namespace RenewableSelfRevision.Exchange
open Filter Topology Set Real Finset
open scoped Classical
open RenewableSelfRevision.Learning RenewableSelfRevision.Commit
open scoped RealInnerProductSpace

theorem comparator (w b j k : Rows) (x v y : V) {α : ℝ} (hα : 0 < α)
    (hj : Learning.gradient w j < 0) (hk : Learning.gradient w k ≠ 0) :
    let g := rateRow w j k
    let d₀ := (-α) • g
    let d := P d₀
    let F := loss w b j k x v
    d false = 0 ∧ 0 < d₀ false ∧ d true = -α * Learning.gradient w k ∧
    F y - F (y+d₀) = α*((g false)^2+(g true)^2) ∧
    F y - F (y+d) = α*(g true)^2 ∧
    (F y - F (y+d))/(F y - F (y+d₀)) = fraction A P g ∧
    fraction A P g = (g true)^2 / ((g false)^2+(g true)^2) ∧
    fraction A P g ∈ Ioo (0:ℝ) 1 := by
  intro g d₀ d F
  have hh (z : V) : F y - F (y+z) = -⟪g,z⟫ := (neg_sub _ _).symm.trans
    (congrArg Neg.neg (difference w b j k x v y z))
  have hv : fraction A P g = (g true)^2/((g false)^2+(g true)^2) := by
    simp [fraction,energy]
  have hp : 0 < (g true)^2 := sq_pos_of_ne_zero hk
  have hq : 0 < (g false)^2 := sq_pos_of_ne_zero hj.ne
  have he : F y - F (y+d₀) = α*((g false)^2+(g true)^2) := by
    rw [hh];simp [euclid,d₀];ring
  have hd : F y - F (y+d) = α*(g true)^2 := by
    rw [hh];simp [euclid,d,d₀];ring
  refine ⟨left _,?_,rfl,he,hd,?_,hv,?_⟩
  · exact mul_pos_of_neg_of_neg (neg_neg_of_pos hα) hj
  · rw [he,hd,hv];field_simp
  rw [hv]
  exact ⟨by positivity,(div_lt_one (by positivity)).mpr (by linarith)⟩

theorem endpoint (R : ℝ → ℝ) (x u v g : V) (hu : u false = 0) (α : ℝ) :
    let d₀ := (-α) • g
    let d := P d₀
    let S := Learning.residual (node 0) (node 5) u v
    let T := Learning.residual (node 0) (node 5) (u-d) (v+d₀-d)
    let T' := Learning.residual (node 0) (node 5) (u-d) (0:V)
    x+d+T 5 = x+d₀+S 5 ∧ x+d+T 0 = x+S 0 ∧ x+d+T 10 = x+d ∧
    protect R (x+d+T 0) = protect R x ∧ protect R (x+d) = protect R x ∧
    (∀ z, 1 ≤ dist z 0 → 1 ≤ dist z 5 → T z = 0 ∧ S z = 0) ∧
    (∀ z, 1 ≤ dist z 5 → T' z = T z) := by
  intro d₀ d S T T'
  obtain ⟨hc,hp,ha,hf,hg,hz⟩ := endpoints 0 5 10 (by norm_num [Real.dist_eq])
    (by norm_num [Real.dist_eq]) (by norm_num [Real.dist_eq]) x u v d₀ d hu (left _)
  have he : protect R (x+d) = protect R x := protected_invariant R x g α
  refine ⟨hc,hp,ha,?_,he,hg,hz⟩
  exact (congrArg (fun y => 2 * R y - 1) hf).trans he

/-- An interior affine routing law on a bounded trust neighbourhood. -/
def start (e : Bool) : ℝ := if e then 0.95 else 0.05

theorem interior_step (e : Bool) {g : V} (hg : sign e * g true < 0) :
    let x := pair 0 (start e)
    let α := 0.01 / |g true|
    let d := P ((-α) • g)
    0 < α ∧ d false = 0 ∧ chance e (x true) = 0.95 ∧ chance e ((x+d) true) = 0.96 ∧
    (∀ t ∈ Icc (0:ℝ) 1, (x+t • d) true ∈ Ioo (0:ℝ) 1) := by
  intro x α d
  have hn : g true ≠ 0 := fun h => by rw [h,mul_zero] at hg; exact lt_irrefl _ hg
  have ht : d true = sign e * 0.01 := by
    simp only [d,right,PiLp.smul_apply,smul_eq_mul,α]
    cases e
    · simp [sign] at hg ⊢
      rw [abs_of_pos (by linarith : 0 < g true)]
      field_simp
    · simp [sign] at hg ⊢
      rw [abs_of_neg hg]
      field_simp
  refine ⟨div_pos (by norm_num) (abs_pos.mpr hn),left _,?_,?_,?_⟩
  · cases e <;> norm_num [chance,x,start]
  · cases e <;> norm_num [chance,x,start,ht,sign]
  · intro t h
    cases e <;> norm_num [x,start,ht,sign] <;> constructor <;> linarith [h.1,h.2]

end RenewableSelfRevision.Exchange

