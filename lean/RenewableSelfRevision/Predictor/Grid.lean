import RenewableSelfRevision.Predictor.Compute

noncomputable section
namespace RenewableSelfRevision.Predictor
open Filter Topology Set Real Finset
open scoped Classical Matrix Matrix.Norms.Operator NNReal
variable {S : Type*} [Fintype S] {Q P R : Matrix S S ℝ} {a b t : ℝ}

variable {N : ℕ}

def chip (N : ℕ) (x : ℝ) : ℚ := (⌊x*N⌋:ℚ)/N

theorem chip_error (hn : 0 < N) (x : ℝ) :
    (chip N x : ℝ) ≤ x ∧ x - (chip N x : ℝ) ≤ 1/N := by
  have hn' : 0 < (N:ℝ) := by positivity
  simp only [chip,Rat.cast_div,Rat.cast_intCast,Rat.cast_natCast]
  constructor
  · exact (div_le_iff₀ hn').mpr (Int.floor_le _)
  rw [sub_le_iff_le_add, ←add_div,le_div_iff₀ hn']
  linarith [Int.lt_floor_add_one (x*N)]

theorem chip_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ (chip N x : ℝ) := by
  unfold chip
  push_cast
  exact div_nonneg (Int.cast_nonneg.mpr (Int.floor_nonneg.mpr (by positivity))) (by positivity)

def snap (Q : Matrix S S ℝ) (N : ℕ) : Matrix S S ℚ := Q.map (chip N)

theorem snap_killed (hq : Killed Q) (hn : 0 < N) :
    Killed ((snap Q N).map Rat.cast) := by
  refine ⟨fun i j he => chip_nonneg (hq.off _ _ he),fun i => ?_⟩
  exact (sum_le_sum (fun j _ => (chip_error hn (Q i j)).1)).trans (hq.rows _)

theorem snap_norm (hn : 0 < N) (Q : Matrix S S ℝ) :
    ‖Q - (snap Q N).map Rat.cast‖ ≤ (Fintype.card S:ℝ)/N := by
  let d : ℝ≥0 := ⟨(Fintype.card S:ℝ)/N,by positivity⟩
  rw [Matrix.linfty_opNorm_def]
  change ((↑(_ : ℝ≥0)) : ℝ) ≤ ↑d
  rw [NNReal.coe_le_coe]
  refine Finset.sup_le ?_
  intro i _
  rw [←NNReal.coe_le_coe,NNReal.coe_sum]
  have h (j : S) : |Q i j-(chip N (Q i j):ℝ)| ≤ 1/N := by
    rw [abs_of_nonneg (sub_nonneg.mpr (chip_error hn _).1)]
    exact (chip_error hn _).2
  simpa [snap,d,div_eq_mul_inv] using (sum_le_sum (s:=Finset.univ) (fun j _ => h j))

def restore (i : S) (v : S → ℚ) (j : S) : ℚ := v j + if j=i then 1-∑ k, v k else 0

def rounded (i : S) (ν : S → ℝ) (N : ℕ) := restore i (fun j => chip N (ν j))

theorem rounded_law {ν : S → ℝ} (hv : Law ν) (hn : 0 < N) (i : S) :
    Law (fun j => (rounded i ν N j:ℝ)) ∧
      tv ν (fun j => (rounded i ν N j:ℝ)) ≤ (Fintype.card S:ℝ)/N := by
  let c := fun j => (chip N (ν j):ℝ)
  let d := fun j => if j=i then 1-∑ k, c k else 0
  have hl : ∑ k, c k ≤ 1 := (sum_le_sum
    (fun k _ => (chip_error hn (ν k)).1)).trans_eq hv.sum
  have hd : ∀ j, 0 ≤ d j := fun j => by
    unfold d
    split
    · exact sub_nonneg.mpr hl
    · exact le_rfl
  have hs : ∑ j, d j = 1 - ∑ k, c k := by simp [d]
  have he : (fun j => (rounded i ν N j:ℝ)) = fun j => c j + d j := by
    ext j
    by_cases h : j=i <;> simp [rounded,restore,c,d,h]
  rw [he]
  refine ⟨⟨fun j => add_nonneg (chip_nonneg (hv.nn j)) (hd j),?_⟩,?_⟩
  · rw [sum_add_distrib,hs]
    ring
  have hu (j : S) : |ν j-(c j + d j)| ≤ (ν j-c j)+d j := by
    rw [abs_le]
    have hh : c j ≤ ν j := (chip_error hn _).1
    constructor <;> linarith [hd j]
  have hb : ∑ j, (ν j-c j) ≤ (Fintype.card S:ℝ)/N := by
    simpa [c,div_eq_mul_inv] using
      sum_le_sum (s:=Finset.univ) (fun j _ => (chip_error hn (ν j)).2)
  have ht := sum_le_sum (s:=Finset.univ) fun j _ => hu j
  rw [sum_add_distrib,hs,sum_sub_distrib,hv.sum] at ht
  rw [sum_sub_distrib,hv.sum] at hb
  unfold tv
  linarith


def chipSet (N : ℕ) (H : ℝ) : Set ℚ :=
  (fun k : ℤ => (k:ℚ)/N) '' Set.Icc ⌊(-H)*N⌋ ⌊H*N⌋

theorem finite_chips (N : ℕ) (H : ℝ) : (chipSet N H).Finite :=
  (Set.finite_Icc ..).image _

theorem chip_mem {x H : ℝ} (hx : |x| ≤ H) (N : ℕ) : chip N x ∈ chipSet N H :=
  ⟨⌊x*N⌋,⟨Int.floor_mono (mul_le_mul_of_nonneg_right (abs_le.mp hx).1 (by positivity)),
    Int.floor_mono (mul_le_mul_of_nonneg_right (abs_le.mp hx).2 (by positivity))⟩,rfl⟩

theorem finite_grid (i : S) (H : ℝ) (N : ℕ) :
    ∃ G : Set ((S → ℚ) × Matrix S S ℚ), G.Finite ∧
      ∀ (ν : S → ℝ) (Q : Matrix S S ℝ), Law ν → ‖Q‖ ≤ H →
      (rounded i ν N, snap Q N) ∈ G := by
  let U := Set.univ.pi (fun _ : S => chipSet N 1)
  let V := Set.univ.pi (fun _ : S => Set.univ.pi (fun _ : S => chipSet N H))
  have hu : U.Finite := Set.Finite.pi (fun _ => finite_chips N 1)
  have hv : V.Finite := Set.Finite.pi fun _ => Set.Finite.pi fun _ => finite_chips N H
  refine ⟨(restore i '' U) ×ˢ (Matrix.of '' V),(hu.image _).prod (hv.image _),?_⟩
  intro ν Q hn hq
  constructor
  · refine ⟨fun j => chip N (ν j),fun j _ => chip_mem ?_ N,rfl⟩
    rw [abs_of_nonneg (hn.nn j)]
    exact (single_le_sum (f:=ν) (fun _ _ => hn.nn _) (mem_univ j)).trans_eq hn.sum
  refine ⟨fun j k => chip N (Q j k),fun j _ k _ => chip_mem ?_ N,rfl⟩
  exact (single_le_sum (f:=fun k => |Q j k|) (fun _ _ => abs_nonneg _) (mem_univ k)).trans
    ((row_norm Q j).trans hq)

theorem grid_bound {H : ℝ} (h : ‖Q‖ ≤ H) (hn : 0 < N) (i : S) :
    -((snap Q N i i) : ℝ) ≤ H + 1/N := by
  have hh : Q i i - ((snap Q N i i) : ℝ) ≤ 1/N := (chip_error hn _).2
  linarith [diagonal_le Q i]

theorem grid_score {ν : S → ℝ} {m n : ℕ} (i : S) (hv : Law ν) (hq : Killed Q)
    (hN : 0 < N) (ha : 0 < a) (hb : ‖Q‖ + 1/N ≤ a) (ht : 0 ≤ t)
    (hm : a*t < m) (hn : a*t < (n:ℝ)+1) :
    |alive ν (flow Q t) - alive (fun j => (rounded i ν N j:ℝ))
      (approx ((snap Q N).map Rat.cast) a t m n)| ≤
      (Fintype.card S:ℝ)/N + t*((Fintype.card S:ℝ)/N) + allowance (a*t) m n :=
  (grid_enclosure hv (rounded_law hv hN i).1 hq (snap_killed hq hN) ha
    (fun j => (grid_bound le_rfl hN j).trans hb) ht hm hn).trans
    (add_le_add (add_le_add (rounded_law hv hN i).2
      (mul_le_mul_of_nonneg_left (snap_norm hN Q) ht)) le_rfl)

end RenewableSelfRevision.Predictor
