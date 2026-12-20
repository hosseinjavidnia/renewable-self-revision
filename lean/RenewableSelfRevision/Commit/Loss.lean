import RenewableSelfRevision.Commit.Addresses
noncomputable section
namespace RenewableSelfRevision.Commit
open Filter Set Topology RenewableSelfRevision.Learning
open scoped RealInnerProductSpace Classical

abbrev Four := Fin 4 → ℝ
def rateRow (w j k : Four) := pair (gradient w j) (gradient w k)
def loss (w b j k : Four) (x v y : V) :=
  gradient w (fun i => b i + j i*((y-v-x) false) + k i*((y-v-x) true))

theorem difference (w b j k : Four) (x v y d : V) :
    loss w b j k x v (y+d) - loss w b j k x v y = ⟪rateRow w j k,d⟫ := by
  simp only [loss,rateRow,gradient,euclid,first,second,PiLp.sub_apply,PiLp.add_apply,
    neg_mul, Finset.sum_mul,← Finset.sum_add_distrib,←neg_add,neg_sub_neg,← Finset.sum_sub_distrib]
  rw [← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem comparator (w b j k : Four) (x v y : V) (α : ℝ)
    (hα : 0 < α) (hj : 0 < gradient w j) (hk : gradient w k ≠ 0) :
    let g := rateRow w j k
    let d₀ := (-α) • g
    let d := P d₀
    let F := loss w b j k x v
    d false = 0 ∧ d₀ false < 0 ∧ d true = -α * gradient w k ∧
    F y - F (y+d₀) = α*((gradient w j)^2+(gradient w k)^2) ∧
    F y - F (y+d) = α*(gradient w k)^2 ∧
    (F y - F (y+d))/(F y - F (y+d₀)) = fraction A P g ∧
    fraction A P g = (gradient w k)^2 / ((gradient w j)^2+(gradient w k)^2) ∧
    fraction A P g ∈ Ioo (0:ℝ) 1 := by
  intro g d₀ d F
  have hh (z : V) : F y - F (y+z) = -⟪g,z⟫ := (neg_sub _ _).symm.trans
    (congrArg Neg.neg (difference w b j k x v y z))
  have hv : fraction A P g = (gradient w k)^2/((gradient w j)^2+(gradient w k)^2) := by
    simp [fraction,energy,g,rateRow]
  have hp : 0 < (gradient w k)^2 := sq_pos_of_ne_zero hk
  have hq : 0 < (gradient w j)^2 := sq_pos_of_pos hj
  have he : F y - F (y+d₀) = α*((gradient w j)^2+(gradient w k)^2) := by
    rw [hh];simp [euclid,d₀,g,rateRow];ring
  have hd : F y - F (y+d) = α*(gradient w k)^2 := by
    rw [hh];simp [euclid,d,d₀,g,rateRow];ring
  refine ⟨left _,?_,rfl,he,hd,?_,hv,?_⟩
  · exact mul_neg_of_neg_of_pos (neg_neg_of_pos hα) hj
  · rw [he,hd,hv];field_simp
  rw [hv]
  exact ⟨by positivity,(div_lt_one (by positivity)).mpr (by linarith)⟩

theorem factor (w b j k : Four) (x v : V) :
    loss w b j k x v (x+v) = gradient w b ∧
    ∀ d : V, loss w b j k x v (x+d+v) = gradient w (fun i =>
      b i+j i*d false+k i*d true) := by
  simp [loss]

theorem cost_bound (u v d₀ d : V) {b : ℝ}
    (hu : ‖u‖ ≤ b) (hv : ‖v‖ ≤ b) (h0 : ‖d₀‖ ≤ b) (hd : ‖d‖ ≤ b) :
    ‖u-d‖ ≤ 2*b ∧ ‖v+d₀-d‖ ≤ 3*b :=
  ⟨(norm_sub_le ..).trans (by linarith),
    (norm_sub_le ..).trans (by linarith [norm_add_le v d₀])⟩

theorem retained (p : V) (x d : V) (hx : x false = p false) (hd : d false = 0)
    {b : ℝ} (hb : |p true| ≤ b) (hg : |(x+d) true| ≤ b) :
    p-x-d = p-(x+d) ∧ (p-x-d) false = 0 ∧ |(p-x-d) true| ≤ 2*b := by
  refine ⟨by abel,by simp [hx,hd],?_⟩
  rw [sub_sub, PiLp.sub_apply]
  exact (abs_sub ..).trans (by linarith)

end RenewableSelfRevision.Commit
