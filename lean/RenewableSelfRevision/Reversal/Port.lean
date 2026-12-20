import RenewableSelfRevision.Reversal.Result

noncomputable section
namespace RenewableSelfRevision.Reversal
open Real Filter Topology Markov Markov.Law Perron Perron.Block Sensitivity Transport
open scoped Classical

variable {S A : Type*} [Fintype S] [Fintype A] [Nonempty S] (M : Block S A) (o : S)
  (W : S → A → ℝ) (f : ℝ)

/-- The stroke is paid first. Signed feed follows, including return or
spillage at capacity. The initial reserve is full. -/
def store : Routes M.eigen.law Unit where
  prev _ _ _ := some ()
  inject _ _ _ _ _ _ _ _ := rfl
  load _ _ _ := 0
  nn _ _ _ := le_rfl
  use i x _ := [W i x,-f]

theorem inherited (u : Unit) : ¬ (store M W f).replaced o u := by
  rintro ⟨y,h⟩
  induction h with
  | birth i x v _ he => simp [store] at he
  | carry _ _ _ _ _ _ _ _ ih => exact ih

def label : Work M (store M W f) o W f where
  line := ⟨(),inherited M o W f _⟩
  units i x _ := by simp [net,Routes.lists,store,sub_eq_add_neg]
  cut i v z h := (inherited M i W f v ⟨z,h⟩).elim
  pass _ hn := (hn (Subtype.ext rfl)).elim

theorem isolated : (label M o W f).Isolated :=
  fun _ hn => (hn (Subtype.ext rfl)).elim

theorem individual :
    IsLeast {x | retains M o (store M W x)} (M.localMean W o) ∧
    IsLeast {x | 0 ≤ x ∧ retains M o (store M W x)} (max 0 (M.localMean W o)) :=
  signed _ (label M o W)

theorem port_limit (hv : 0 < covariance W W o M.eigen.law) :
    Tendsto (loss M (store M W (M.localMean W o)) o) atTop
      (𝓝 (π^2*covariance W W o M.eigen.law/8)) :=
  (label M o W _).limit rfl hv (isolated M o W _)

/-- The work paid on a stroke now comes only from the latest loading.
Every closure purges residual work, regardless of demand history. -/
def purge (hf : 0 ≤ f) : Routes M.eigen.law Unit where
  prev _ _ _ := none
  inject _ _ _ _ _ _ _ _ := rfl
  load _ _ _ := f
  nn _ _ _ := hf
  use i x _ := [W i x]

theorem gap_after_purge (hf : 0 ≤ f) (j : S) (x y : A)
    (hx : 0 < M.p j x) (hy : 0 < M.p (M.dest j x) y) (hu : f < W (M.dest j x) y) :
    ∃ r : ℝ, 0 < r ∧ r < 1 ∧ ∀ B i s,
      factor (M.mass i ((purge M W f hf).paid B i s)) / M.eigen.root ≤ r := by
  apply failed_cut_loss
  intro hc
  have he := hc (M.dest j x) () f
    (.birth j x () ((M.eigen.q_pos _ _).mpr hx) rfl) y ((M.eigen.q_pos _ _).mpr hy) 1
  exact hu.not_ge (by simpa only [purge,List.take_succ_cons,List.take_zero,
    List.sum_cons,List.sum_nil,add_zero] using he)

end RenewableSelfRevision.Reversal
