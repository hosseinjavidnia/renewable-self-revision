import RenewableSelfRevision.ReturnTime.Repeat
noncomputable section
namespace RenewableSelfRevision.ReturnTime
open MeasureTheory Set Filter Topology
open scoped ENNReal Classical
variable {S : Type*} {p : Mass S} {K Z : Rows S}

theorem dot_limit [Countable S] {u : ℕ → Mass S} {v : Mass S}
    (hp : (∑' i, p i) < ⊤) (hu : ∀ n, u n ≤ 1) (hl : ∀ i, Tendsto (fun n => u n i) atTop (𝓝 (v i))) :
    Tendsto (fun n => dot p (u n)) atTop (𝓝 (dot p v)) := by
  letI : MeasurableSpace S := ⊤
  letI : MeasurableSingletonClass S := ⟨fun _ => trivial⟩
  have hh (n : ℕ) (i : S) : p i*u n i ≤ p i := mul_le_of_le_one_right' (hu n i)
  have he (i : S) : p i ≠ ⊤ := ((ENNReal.le_tsum (f:=p) i).trans_lt hp).ne
  simp only [dot,←lintegral_count]
  exact tendsto_lintegral_of_dominated_convergence p
    (fun _ => measurable_of_countable _) (fun n => Eventually.of_forall (hh n))
    (by rw [lintegral_count];exact hp.ne)
    (Eventually.of_forall (fun i => ENNReal.Tendsto.const_mul (hl i) (Or.inr (he i))))

def quiet (Z : Rows S) : ℕ → Mass S
  | 0 => 1
  | n+1 => act Z (quiet Z n)

def still (Z : Rows S) (i : S) := ⨅ n, quiet Z n i

theorem quiet_decr (hr : ∀ i, (∑' j, Z i j) ≤ 1) :
    Antitone (quiet Z) := by
  apply antitone_nat_of_succ_le
  intro n
  induction n with
  | zero =>
    intro i
    simpa [quiet,act,dot] using hr i
  | succ n ih => exact act_mono Z ih

theorem quiet_cap (hr : ∀ i, (∑' j, Z i j) ≤ 1) (n : ℕ) : quiet Z n ≤ 1 :=
  quiet_decr hr (Nat.zero_le n)

theorem quiet_limit (hr : ∀ i, (∑' j, Z i j) ≤ 1) (i : S) :
    Tendsto (fun n => quiet Z n i) atTop (𝓝 (still Z i)) :=
  tendsto_atTop_iInf (fun _ _ hle => quiet_decr hr hle i)

theorem quiet_fixed [Countable S] (hr : ∀ i, (∑' j, Z i j) ≤ 1) :
    still Z = act Z (still Z) := by
  ext i
  exact tendsto_nhds_unique ((tendsto_add_atTop_iff_nat 1).mpr (quiet_limit hr i))
    (dot_limit ((hr i).trans_lt ENNReal.one_lt_top) (quiet_cap hr) (quiet_limit hr))

theorem vanish [Countable S] {π : Mass S} (hp : ∑' i, π i = 1) (hx : ∀ i, 0 < π i)
    (hs : send π K = π) (hk : ∀ i j, 0 < K i j) (hr : ∀ i, ∑' j, K i j = 1)
    (hl : Z ≤ K) {x y : S} (ha : Z x y < K x y)
    (hv : (∑' i, p i) < ⊤) : Tendsto (fun n => dot p (quiet Z n)) atTop (𝓝 0) := by
  have hn (i : S) := (ENNReal.tsum_le_tsum (hl i)).trans_eq (hr i)
  have hh := dot_limit hv (quiet_cap hn) (quiet_limit hn)
  have hb : still Z ≤ 1 := fun i => iInf_le (fun n => quiet Z n i) 0
  simpa [repeated hp hx hs hk hl ha hb (quiet_fixed hn),dot] using hh

end RenewableSelfRevision.ReturnTime
