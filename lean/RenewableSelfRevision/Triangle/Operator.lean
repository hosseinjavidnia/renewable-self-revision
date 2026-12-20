import RenewableSelfRevision.Triangle.Positive
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
Weight each spill by q. At q=1 this is the physical survival operator.
q=0 keeps exactly paths without spills. The positive q bound is needed
because a small tolerance on mean change allows some paths with spills.
-/
noncomputable section
namespace RenewableSelfRevision.Triangle
open Act Finset

def alphabet : Finset Act := {takeL, takeR, addL, addR}

@[simp] theorem mem_letters (a : Act) : a ∈ alphabet := by cases a <;> decide

def single (b : ℕ) (q : ℝ) (g : State → ℝ) (s : State) (a : Act) : ℝ :=
  if Valid b (step s a) then q ^ spill s a * g (step s a) else 0

def kernel (b : ℕ) (q : ℝ) (g : State → ℝ) (s : State) : ℝ :=
  (∑ a ∈ alphabet, single b q g s a) / 4

def grid (f : ℝ → ℝ → ℝ) (s : State) := f s.1 s.2

theorem kernel_four (b : ℕ) (q : ℝ) (g : State → ℝ) (s : State) :
    kernel b q g s = (single b q g s takeL + single b q g s takeR +
        single b q g s addL + single b q g s addR) / 4 := by
  simp [kernel, alphabet, add_assoc]

theorem ghost {b : ℕ} {q : ℝ} {f : ℝ → ℝ → ℝ}
    (sym : ∀ x y, f x y = f y x)
    (edge : ∀ x y, x+y = (b:ℝ)+1 → f x y = 0)
    (wall : ∀ y, f (-1) y = q * f 0 y)
    {s : State} (h : Valid b s) : kernel b q (grid f) s = plane f s.1 s.2 := by
  obtain ⟨i,j⟩ := s
  change i+j ≤ b at h
  have tL : single b q (grid f) (i,j) takeL = f ((i:ℝ)+1) j := by
    by_cases v : i+1+j ≤ b
    · simp [single, Valid, step, spill, grid, v]
    · have e : i+1+j = b+1 := by omega
      rw [edge _ _ (by exact_mod_cast e)]
      simp [single, Valid, step, v]
  have tR : single b q (grid f) (i,j) takeR = f i ((j:ℝ)+1) := by
    by_cases v : i+(j+1) ≤ b
    · simp [single, Valid, step, spill, grid, v]
    · have e : i+(j+1) = b+1 := by omega
      rw [edge _ _ (by exact_mod_cast e)]
      simp [single, Valid, step, v]
  have aL : single b q (grid f) (i,j) addL = f ((i:ℝ)-1) j := by
    cases i with
    | zero => simp [single, Valid, step, spill, grid, wall, show j ≤ b by omega]
    | succ i => simp [single, Valid, step, spill, grid, show i+j ≤ b by omega]
  have aR : single b q (grid f) (i,j) addR = f i ((j:ℝ)-1) := by
    cases j with
    | zero =>
      rw [sym i _]
      simp [single, Valid, step, spill, grid, wall, show i ≤ b by omega, sym 0 i]
    | succ j => simp [single, Valid, step, spill, grid, show i+j ≤ b by omega]
  rw [kernel_four,tL,tR,aL,aR]
  rfl

def gA (b : ℕ) := grid (waveA b)
def gB (b : ℕ) := grid (waveB b)
def PositiveOn (b : ℕ) (g : State → ℝ) : Prop := ∀ s, Valid b s → 0 < g s

theorem gA_pos (b : ℕ) : PositiveOn b (gA b) := by
  intro s h
  exact waveA_pos b (Nat.cast_nonneg _) (Nat.cast_nonneg _) (by
    unfold Valid at h; exact_mod_cast h)

theorem gB_pos (b : ℕ) : PositiveOn b (gB b) := by
  intro s h
  exact waveB_pos b (Nat.cast_nonneg _) (Nat.cast_nonneg _) (by
    unfold Valid at h; exact_mod_cast h)

theorem eigenA (b : ℕ) {s : State} (h : Valid b s) :
    kernel b 0 (gA b) s = factorA b * gA b s := by
  unfold gA
  rw [ghost (waveA_symm b) (waveA_edge b) (by simp [waveA_wall]) h, planeA]; rfl

theorem eigenB (b : ℕ) {s : State} (h : Valid b s) :
    kernel b 1 (gB b) s = factorB b * gB b s := by
  unfold gB
  rw [ghost (waveB_symm b) (waveB_edge b) (by simp [waveB_wall]) h, planeB]; rfl

theorem spill_bound {b : ℕ} {q : ℝ} (hq : 0 ≤ q) {s : State} (h : Valid b s) :
    kernel b q (gA b) s ≤ (factorA b + q/2) * gA b s := by
  have z := gA_pos b s h
  have hL : single b q (gA b) s addL ≤ single b 0 (gA b) s addL + q*gA b s := by
    rcases s with ⟨_|i,j⟩
    · simp [single, Valid, step, spill, show j ≤ b by unfold Valid at h; simp at h; omega]
    · simp [single, spill, mul_nonneg hq z.le]
  have hR : single b q (gA b) s addR ≤ single b 0 (gA b) s addR + q*gA b s := by
    rcases s with ⟨i,_|j⟩
    · simp [single, Valid, step, spill, show i ≤ b by unfold Valid at h; simp at h; omega]
    · simp [single, spill, mul_nonneg hq z.le]
  rw [add_mul, ← eigenA b h, kernel_four, kernel_four]
  have l : single b q (gA b) s takeL = single b 0 (gA b) s takeL := by simp [single,spill]
  have r : single b q (gA b) s takeR = single b 0 (gA b) s takeR := by simp [single,spill]
  rw [l,r]
  linarith only [hL,hR]

theorem bounds {b : ℕ} {g : State → ℝ} (hg : PositiveOn b g) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ s, Valid b s → c ≤ g s ∧ g s ≤ C := by
  let T := ((range (b+1)) ×ˢ (range (b+1))).filter (Valid b)
  have incl (s : State) (hs : Valid b s) : s ∈ T := by
    unfold Valid at hs
    simp [T, Valid, hs]
    omega
  have hn : T.Nonempty := ⟨full, incl full (Nat.zero_le _)⟩
  obtain ⟨x,hx,lx⟩ := exists_min_image T g hn
  obtain ⟨y,hy,uy⟩ := exists_max_image T g hn
  exact ⟨_,_,hg x (mem_filter.mp hx).2,hg y (mem_filter.mp hy).2,
         fun s h => ⟨lx s (incl s h),uy s (incl s h)⟩⟩

end RenewableSelfRevision.Triangle
