import RenewableSelfRevision.Commit.Stored
noncomputable section
namespace RenewableSelfRevision.Commit
open Filter Set Topology RenewableSelfRevision.Learning
open scoped RealInnerProductSpace Classical

open RenewableSelfRevision.Latches RenewableSelfRevision.Predictor
namespace Axis
variable (B : Tank) {d m t : ℝ}

def round (q : ℕ) (x : ℝ) : ℚ := (⌊q*x⌋ : ℚ)/q

theorem outward {q : ℕ} (hq : 0 < q) (x : ℝ) :
    |(round q x:ℝ)-x| ≤ 1/q := by
  have hh : (0:ℝ) < q := by positivity
  simp only [round,Rat.cast_div,Rat.cast_natCast,Rat.cast_intCast]
  rw [show (⌊q*x⌋:ℝ)/(q:ℝ)-x = ((⌊q*x⌋:ℝ)-q*x)/q by field_simp,abs_div,abs_of_pos hh]
  apply div_le_div_of_nonneg_right _ hh.le
  rw [abs_le]
  constructor <;>linarith [Int.floor_le ((q:ℝ)*x), Int.lt_floor_add_one ((q:ℝ)*x)]

def record {I : Type*} (D : I → Device) {N : ℕ} (q : ℕ) (x : Data D N) (i : I) :=
  round q ((D i).average (x i))

theorem stored {I : Type*} (D : I → Device) {N q : ℕ} {δ : ℝ} (hq : 0 < q)
    (x : Data D N) (hx : covered D δ x) (i : I) :
    |(record D q x i:ℝ)-(D i).value| ≤ 1/q + radius δ N :=
  (abs_sub_le _ ((D i).average (x i)) _).trans (add_le_add (outward hq _) (hx i))

theorem accuracy {r δ : ℝ} (hr : 0 < r) (ha : δ ∈ Ioc (0:ℝ) 1) :
    ∃ q : ℕ, 0 < q ∧ ∀ᶠ n : ℕ in atTop, 1/(q:ℝ) + radius δ n < r := by
  obtain ⟨q,hq⟩ := exists_nat_gt (2/r)
  have hh : (0:ℝ) < q := (by positivity : 0 < 2/r).trans hq
  have ha' : 1/(q:ℝ) < r/2 := (div_lt_iff₀ hh).mpr
    (by linarith [(div_lt_iff₀ hr).mp hq])
  refine ⟨q,by exact_mod_cast hh,?_⟩
  filter_upwards [(radius_tends ha.1 ha.2).eventually (gt_mem_nhds (half_pos hr))] with n hn
  linarith

abbrev Vector := Fin 4 → ℚ
def initial (w : ℕ) : Vector := ![((w:ℚ)+1)/(w+2),1,1/2,1/2]
def gaps (w : ℕ) (x : Cell → ℚ) (r : ℚ) (i : Fin 4) :=
  max 0 (initial w i-(x (none,i)-r))
def multiplier (w : ℕ) (x : Cell → ℚ) (r u : ℚ) (i : Fin 4) :=
  u * gaps w x r i / ∑ j,gaps w x r j
def slope (h : ℚ) (x : Cell → ℚ) (j : Bool) (i : Fin 4) :=
  (x (some (j,true),i)-x (some (j,false),i))/(2*h)
def digital (w : ℕ) (x : Cell → ℚ) (h r u : ℚ) (j : Bool) :=
  -∑ i,multiplier w x r u i * slope h x j i

theorem operated (d : ℝ) (x : Cell → ℚ) (h r u : ℚ) (j : Bool) :
    (digital B.W x h r u j:ℝ) =
    gradient (wgt B d u (lower (fun i => (x i:ℝ)) r)) (differ (fun i => (x i:ℝ)) h j) := by
  have he (i : Fin 4) : (initial B.W i:ℝ) = start (plan B d) i := by
    fin_cases i <;> simp [initial,start,plan,Tank.rateTable]
  simp [digital,multiplier,gaps,he,slope,gradient,wgt,weights,shortfall,lower,differ]

theorem exact_steps (w : ℕ) (x : Cell → ℚ) (h r u z : ℚ)
    (hk : digital w x h r u true ≠ 0) :
    let a := z/(-digital w x h r u true)
    (-a* digital w x h r u true) = z := by
  dsimp only;field_simp

end Axis
end RenewableSelfRevision.Commit
