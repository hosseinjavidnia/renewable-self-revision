import RenewableSelfRevision.Formation.Realize

open RenewableSelfRevision.Perron RenewableSelfRevision.Markov RenewableSelfRevision.Markov.Law RenewableSelfRevision.Reserve Finset Real Filter Topology
open scoped Classical
noncomputable section
namespace RenewableSelfRevision.Formation.Supply
variable {S A : Type*} [Fintype A] [Fintype S] [Nonempty S] (s : Supply) (P : Block S A)
  (o : S) (J : S → A → ℝ)
  {reserve : ℝ} 

def width (two : Bool) (x : ℝ) := if two then |x| else -x

theorem width_add (two : Bool) (x y : ℝ) : width two (x+y) ≤ |x| + width two y := by
  cases two
  · simp [width]
    linarith [neg_le_abs x]
  exact abs_add_le x y

theorem priming (hr : reserve ∈ Set.Icc (0:ℝ) 1) (fresh free two : Bool) (i : S) :
    Entry.LowerTest (Joint.physical (s.raw P) id)
      (Joint.counted (s.law P) (s.driver P.eigen.law o J fresh) read (s.hard P) (width two))
      (s.observed P o J i reserve fresh free (width two)) := by
  filter_upwards [eventually_ge_atTop (1:ℝ)] with B hB
  filter_upwards [self_mem_nhdsWithin] with ε hε
  have he : 0 < ε := hε
  let m := ⌈B-1⌉₊
  let r := s.rate P.eigen.law o J fresh
  obtain ⟨a,ha⟩ := P.live i
  have hp : 0 < (s.raw P).p i (false,true,a) := by
    rw [s.passive]
    exact mul_pos (mul_pos s.apos (s.coin_pos _)) ((P.eigen.q_pos i a).mpr ha)
  refine ⟨fun n => n-m,fun _ => (s.raw P).p i (false,true,a)^m,Entry.Clock.delay m,
    Entry.Cost.constant (pow_pos hp m),?_⟩
  have ht := tendsto_natCast_atTop_atTop (R := ℝ)
  filter_upwards [eventually_ge_atTop m,ht.eventually (eventually_ge_atTop
    (2*|0-(m:ℝ)*r|/ε))] with n hn hcost
  rw [div_le_iff₀ he] at hcost
  refine ⟨i,?_⟩
  let t (z : ℝ) := width two z ≤ n*ε
  have h := s.fill P J (fresh := fresh) (free := free) (test := t) (r := r)
    hr hB m (n-m) i 1 0 le_rfl a
  rw [Nat.sub_add_cancel hn,min_eq_right hB,
    min_eq_left (show B ≤ 1+(m:ℝ) by linarith [show B-1 ≤ (m:ℝ) from Nat.le_ceil _])] at h
  apply le_trans _ h
  apply mul_le_mul_of_nonneg_left _ (pow_pos hp _).le
  apply le_trans _ (s.realizes P o J hr _ _ _ _)
  refine sum_le_sum fun w hw => ?_
  split
  · rename_i hf
    have hh : s.subset P o J B fresh t i B (0-(m:ℝ)*r) w := by
      refine ⟨hf.1,(width_add _ _ _).trans ?_⟩
      have hw' := hf.2
      rw [(mem_histories _ _).mp hw,Nat.cast_sub hn] at hw'
      linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) m) he.le]
    rw [if_pos hh]
    exact le_rfl
  split
  · exact (s.raw P).weight_nn _ _
  exact le_rfl

end RenewableSelfRevision.Formation.Supply
