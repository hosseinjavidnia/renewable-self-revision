import RenewableSelfRevision.Ensemble.Slope
import RenewableSelfRevision.Size.Critical
import RenewableSelfRevision.Size.Surplus

open Real Set Matrix Finset Filter Topology
open RenewableSelfRevision.Supply RenewableSelfRevision.Sparse RenewableSelfRevision.Size
noncomputable section
namespace RenewableSelfRevision.Ensemble.Profiles

variable {b u q v : ℝ} {M i n : ℕ}

theorem uses_more {B k : ℕ} (hm : M ≤ B) (hi : i ≤ k) (w : List Flag) :
    uses M i w ≤ uses B k w := by
  induction w generalizing i k with
  | nil => exact le_rfl
  | cons a w ih =>
    rw [uses,uses]
    refine Nat.add_le_add (min_le_min_right _ hi) (ih ?_)
    unfold after refill take
    exact min_le_min hm (by omega)

theorem scalar_mono (L : Law b u q v) {B k : ℕ} (hm : M ≤ B) (hi : i ≤ k) (n : ℕ) :
    Supply.scalar b u q v M i n ≤ Supply.scalar b u q v B k n := by
  have hh := L.hb.trans L.hv
  rw [ideal_scalar q _ _ _ L.hb.ne' hh.ne' L.pos.ne',
    ideal_scalar q _ _ _ L.hb.ne' hh.ne' L.pos.ne']
  apply mul_le_mul_of_nonneg_left _ (pow_pos L.pos _).le
  exact avg_mono L.demand.1.le L.demand.2.le L.hq.1.le L.hq.2.le
    (fun w _ => pow_le_pow_of_le_one (div_pos L.hb hh).le
      ((div_lt_one hh).mpr L.hv).le (Nat.sub_le_sub_left (uses_more hm hi w) _))

theorem safe_mono (L : Law b u q v) {B k : ℕ} (hm : M ≤ B) (hi : i ≤ k) (n : ℕ) :
    safe b u q v M i n ≤ safe b u q v B k n := by
  refine avg_mono L.hu.1.le L.hu.2.le L.hq.1.le L.hq.2.le ?_
  intro w _
  dsimp only
  split
  · rename_i h
    rw [if_pos (show noMiss B k w from le_antisymm (uses_le ..) (h ▸ uses_more hm hi w))]
  have hh := L.hb.trans L.hv
  have hb := L.hb
  split <;> positivity

def top (b u q v : ℝ) (M n : ℕ) :=
  Supply.scalar b u q v M M n / ideal b u v^n

def strict (b u q v : ℝ) (M n : ℕ) :=
  safe b u q v M M n / ideal b u v^n

def primed (b u q v : ℝ) (M n : ℕ) :=
  min (top b u q v M n) (((M:ℝ)+1)*(safe b u q v M 1 n / ideal b u v^n))

theorem top_le (L : Law b u q v) (M n : ℕ) : top b u q v M n ≤ 1 := by
  have hh := L.hb.trans L.hv
  rw [top,div_le_one (pow_pos L.pos _),ideal_scalar q _ _ _ L.hb.ne' hh.ne' L.pos.ne']
  apply mul_le_of_le_one_right (pow_pos L.pos _).le
  rw [←avg_const (demand b u v) q n 1]
  exact avg_mono L.demand.1.le L.demand.2.le L.hq.1.le L.hq.2.le
    (fun _ _ => pow_le_one₀ (div_pos L.hb hh).le ((div_lt_one hh).mpr L.hv).le)

/-- The upper envelope and two lower experiments share all constants.
The single-primer lower experiment is clipped after multiplying by
M+1, an independent polynomial change of formation price. -/
structure Stream (b u q v : ℝ) (F : ℕ → ℕ → ℝ) extends Service F where
  mono : ∀ i j n, i ≤ j → F i n ≤ F j n
  lo : ∀ M n, primed b u q v M n ≤ F M n ∨ strict b u q v M n ≤ F M n
  hi : ∀ M n, F M n ≤ top b u q v M n

theorem upper_stream (L : Law b u q v) :
    Stream b u q v (top b u q v) := by
  refine ⟨⟨fun M n => div_nonneg ((safe_nn L M M n).trans (safe_le L M M n))
    (pow_pos L.pos _).le,1,one_pos,top_le L⟩,fun i j n h => ?_,fun M n => ?_,fun _ _ => le_rfl⟩
  · exact div_le_div_of_nonneg_right (scalar_mono L h h _) (pow_pos L.pos _).le
  exact Or.inl (min_le_left ..)

theorem lower_stream (L : Law b u q v) :
    Stream b u q v (strict b u q v) := by
  have h (M n) : strict b u q v M n ≤ top b u q v M n :=
    div_le_div_of_nonneg_right (safe_le L M M n) (pow_pos L.pos _).le
  exact ⟨⟨fun M n => div_nonneg (safe_nn L M M n) (pow_pos L.pos _).le,1,one_pos,
    fun M n => (h _ _).trans (top_le L M n)⟩,fun i j n he =>
      div_le_div_of_nonneg_right (safe_mono L he he _) (pow_pos L.pos _).le,
    fun _ _ => Or.inr le_rfl,h⟩

theorem primed_stream (L : Law b u q v) :
    Stream b u q v (primed b u q v) := by
  have hn := upper_stream L
  have hh (M n) := div_nonneg (safe_nn L M 1 n) (pow_pos L.pos n).le
  exact ⟨⟨fun M n => le_min (hn.nn M n) (mul_nonneg (by positivity) (hh M n)),
    1,one_pos,fun M n => (min_le_left ..).trans (top_le L M n)⟩,
    fun i j n h => min_le_min (hn.mono _ _ _ h) (mul_le_mul (by gcongr)
      (div_le_div_of_nonneg_right (safe_mono L h le_rfl n) (pow_pos L.pos _).le)
      (hh i n) (by positivity)),fun _ _ => Or.inl le_rfl,fun _ _ => min_le_left ..⟩

end RenewableSelfRevision.Ensemble.Profiles
