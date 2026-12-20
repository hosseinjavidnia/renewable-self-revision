import RenewableSelfRevision.Wiener.Partition

/-! Any finite set of times is contained in a monotone prefix starting at
zero. Its evaluation map is a measurable function of that prefix's increments. -/
noncomputable section
namespace RenewableSelfRevision.Wiener
open ProbabilityTheory MeasureTheory Finset
open scoped NNReal

def grid (S : Finset ℝ≥0) : ℕ → ℝ≥0
  | 0 => 0
  | n+1 => if h : n < S.card then S.orderEmbOfFin rfl ⟨n,h⟩ else S.sup id

theorem grid_mono (S : Finset ℝ≥0) : Monotone (grid S) := by
  apply monotone_nat_of_le_succ
  rintro (_|n)
  · exact zero_le _
  · simp only [grid]
    split_ifs with h k
    · exact (S.orderEmbOfFin rfl).monotone (by change n ≤ n+1; omega)
    · exact le_sup (f:=id) (S.orderEmbOfFin_mem rfl _)
    · omega
    · exact le_rfl

theorem grid_covers (S : Finset ℝ≥0) (t : S) :
    ∃ k, k ≤ S.card ∧ grid S k = t.val := by
  have h : t.val ∈ Set.range (S.orderEmbOfFin rfl) := by
    rw [S.range_orderEmbOfFin]
    exact t.property
  obtain ⟨⟨k,hk⟩,e⟩ := h
  exact ⟨k+1,hk,by rw [grid,dif_pos hk]; exact e⟩

variable {E : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]

theorem rebuild (S : Finset ℝ≥0) :
    ∃ F : (Fin S.card → E) → (S → E), Measurable F ∧
      ∀ w : C(ℝ≥0,E), w 0 = 0 → ∀ t : S, F (deltas (grid S) S.card w) t = w t.val := by
  choose k le eq using grid_covers S
  let F (z : Fin S.card → E) (t : S) :=
    ∑ i : Fin (k t), z (Fin.castLE (le t) i)
  refine ⟨F,measurable_pi_iff.mpr (fun _ =>
    Finset.measurable_sum _ fun _ _ => measurable_pi_apply _),?_⟩
  intro w hw t
  change (∑ i : Fin (k t), (w (grid S (i.val+1)) - w (grid S i.val))) = w t.val
  rw [Fin.sum_univ_eq_sum_range
       (fun i => w (grid S (i+1)) - w (grid S i)),
      sum_range_sub (fun i => w (grid S i)), eq t]
  simp [grid,hw]

theorem agree_finite {μ ν : Measure C(ℝ≥0,E)}
    (zμ : ∀ᵐ w ∂μ, w 0 = 0) (zν : ∀ᵐ w ∂ν, w 0 = 0)
    (same : ∀ t : ℕ → ℝ≥0, Monotone t → ∀ n : ℕ, μ.map (deltas t n) = ν.map (deltas t n))
    (S : Finset ℝ≥0) :
    μ.map (fun w => fun t : S => w t.val) = ν.map (fun w => fun t : S => w t.val) := by
  obtain ⟨F,hF,e⟩ := rebuild (E:=E) S
  have h (P : Measure C(ℝ≥0,E)) (z : ∀ᵐ w ∂P, w 0 = 0) :
      P.map (fun w => fun t : S => w t.val) = (P.map (deltas (grid S) S.card)).map F := by
    rw [Measure.map_map hF (deltas_measurable ..)]
    refine Measure.map_congr ?_
    filter_upwards [z] with w hw
    exact (funext (e w hw)).symm
  rw [h μ zμ,h ν zν,same _ (grid_mono S)]

end RenewableSelfRevision.Wiener
