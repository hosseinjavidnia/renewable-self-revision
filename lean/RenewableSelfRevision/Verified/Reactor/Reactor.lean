import RenewableSelfRevision.HistoricalBasal.Hereditary

/-! Section 54.36, reverse separation. Single reactor, two ordered
simultaneous-yield packets, end wear, and the four single diagnostics. -/
noncomputable section
namespace RenewableSelfRevision.Reactor
open MeasureTheory Set Real Boundary.Clock

structure State where
  e : ℕ
  q : ℕ
  u : ℕ
  c : Bool
  second : Bool
  deriving DecidableEq

def core (z : Bool) : State := ⟨3,2,1,z,false⟩
inductive Trial where
  | ordinary | energy | maintenance | reviser | route
  deriving DecidableEq

def start (z : Bool) : Trial → State
  | .ordinary => core z
  | .energy => ⟨2,2,1,z,false⟩
  | .maintenance => ⟨3,1,1,z,false⟩
  | .reviser => ⟨3,2,0,z,false⟩
  | .route => core (!z)

abbrev safe (s : State) : Prop :=
  0 < s.e ∧ s.e ≤ 3 ∧ 0 < s.q ∧ s.q ≤ 3 ∧ s.u ≤ 1

def stock (s : State) : ℕ := s.e + s.q + s.u
def wear (s : State) : ℕ := if s.second then 1 else 0
def loaded (s : State) : State :=
  ⟨min 3 (s.e+1), min 3 (s.q+1), min 1 (s.u+1), s.c, !s.second⟩
def packet (s : State) : State := {loaded s with q := (loaded s).q - wear s}
def waste (s : State) : ℕ := 4 + stock s - stock (loaded s)
def gate (z : Bool) (s : State) : State :=
  ⟨s.e-1, s.q, s.u-1, z, s.second⟩
def prepare (z : Bool) (s : State) : State :=
  if s.c = z then s else gate z s
abbrev armed (s : State) : Prop := 1 < s.e ∧ 0 < s.q ∧ s.u = 1 ∧ s.second = false

/-- Only one enabled reaction at a time. No daughter channel. -/
inductive Jump (z : Bool) : State → ℕ → State → Prop
  | switch (s : State) (hs : safe s) (h : s.c ≠ z) (ha : armed s) :
      Jump z s 1 (gate z s)
  | fuel (s : State) (hs : safe s) (h : s.c = z) :
      Jump z s 10 (packet s)

theorem packet_paid (s : State) (hs : safe s) :
    safe (loaded s) ∧ safe (packet s) ∧ 1 ≤ waste s ∧
    stock s + 4 = stock (packet s) + waste s + wear s := by
  unfold safe at *
  simp only [loaded, packet, stock, waste, wear]
  split <;> omega

theorem gate_paid (z : Bool) (s : State) (hs : safe s) (ha : armed s) :
    safe (gate z s) ∧ stock s = stock (gate z s) + 2 ∧
    (gate z s).e + 1 = s.e ∧ (gate z s).u = 0 := by
  unfold safe at *
  unfold armed at ha
  simp only [gate,stock]
  omega

theorem unique {z : Bool} {s x y : State} {a b : ℕ}
    (h : Jump z s a x) (g : Jump z s b y) : a = b ∧ x = y := by
  cases h <;> cases g <;> simp_all

theorem ready (z : Bool) (d : Trial) :
    safe (start z d) ∧ (start z d).second = false ∧
    ((start z d).c ≠ z → armed (start z d)) ∧
    packet (packet (prepare z (start z d))) = core z := by
  cases z <;> cases d <;> decide

theorem stocked (z : Bool) : armed (core z) ∧ safe (core z) ∧
    gate (!z) (core z) = ⟨2,2,0,!z,false⟩ ∧
    Jump (!z) (core z) 1 (gate (!z) (core z)) ∧
    ¬ ∃ x, Jump (!z) (core z) 10 x := by
  have ha : armed (core z) := by unfold armed; decide +revert
  have hs : safe (core z) := by unfold safe; decide +revert
  have hn : (core z).c ≠ !z := by simp [core]
  have h := Jump.switch (z:=!z) _ hs hn ha
  refine ⟨ha,hs,rfl,h,?_⟩
  rintro ⟨x,hx⟩
  exact absurd (unique h hx).1 (by decide)

theorem preparation (z : Bool) (d : Trial) :
    let s := start z d
    let x := prepare z s
    safe x ∧ x.c = z ∧ x.second = false ∧
    (s.c ≠ z → Jump z s 1 x ∧ stock s = stock x + 2 ∧ x.u = 0) := by
  obtain ⟨hs,hp,ha,_⟩ := ready z d
  dsimp only
  by_cases h : (start z d).c = z
  · simp [prepare,h,hp]
    exact hs
  rw [prepare,if_neg h]
  obtain ⟨hv,he,_,hu⟩ := gate_paid z _ hs (ha h)
  exact ⟨hv,rfl,hp,fun _ => ⟨.switch _ hs h (ha h),he,hu⟩⟩

theorem cycle (z : Bool) (d : Trial) :
    let s := start z d
    let x := prepare z s
    let y := packet x
    Jump z x 10 y ∧ Jump z y 10 (core z) ∧ safe y ∧
    wear x = 0 ∧ wear y = 1 ∧
    stock s + 8 = stock (core z) + (if s.c = z then 0 else 2) +
      waste x + waste y + 1 := by
  obtain ⟨hs,hz,hf,hg⟩ := preparation z d
  dsimp only
  obtain ⟨_,hy,_,he⟩ := packet_paid _ hs
  obtain ⟨_,_,_,hy'⟩ := packet_paid _ hy
  have h := (ready z d).2.2.2
  have hf' : wear (prepare z (start z d)) = 0 := by simp [wear,hf]
  have hw : wear (packet (prepare z (start z d))) = 1 := by
    simp [wear,packet,loaded,hf]
  refine ⟨.fuel _ hs hz,h ▸ Jump.fuel _ hy hz,hy,hf',hw,?_⟩
  rw [h] at hy'
  split
  next heq =>
    have : prepare z (start z d) = start z d := by simp [prepare,heq]
    have hstock := congrArg stock this
    omega
  next hne =>
    have hstock := (hg hne).2.1
    omega

/-- The gate's wait is unused if the reactor is already aligned. The
last clock is the following operation, to certify holding the decision
state after the reset. -/
abbrev Tape := ℝ × ℝ × ℝ × ℝ
def law : Measure Tape := (timer 1).prod ((timer 10).prod ((timer 10).prod (timer 10)))
instance : IsProbabilityMeasure law := by unfold law; infer_instance

def slot (t : ℝ) : Set Tape :=
  Ioc 0 (t/3) ×ˢ Ioc 0 (t/3) ×ˢ Ioc 0 (t/3) ×ˢ Ioi t

theorem silence {r t : ℝ} (hr : 0 < r) (ht : 0 ≤ t) :
    (timer r).real (Ioi t) = exp (-(r*t)) := by
  rw [measureReal_def,←show quiet r t = Ioi t by ext; simp [quiet,hr],
    one hr.le ht,ENNReal.toReal_ofReal (exp_pos _).le]

theorem arrival {r t : ℝ} (hr : 0 < r) (ht : 0 < t) :
    (timer r).real (Ioc 0 t) = 1-exp (-(r*t)) := by
  rw [show Ioc 0 t = Ioi 0 \ Ioi t by ext; simp,
    measureReal_diff (Ioi_subset_Ioi ht.le) measurableSet_Ioi,
    silence hr le_rfl,silence hr ht.le]
  simp

theorem mass {t : ℝ} (ht : 0 < t) :
    MeasurableSet (slot t) ∧ 0 < law.real (slot t) := by
  refine ⟨measurableSet_Ioc.prod (measurableSet_Ioc.prod
    (measurableSet_Ioc.prod measurableSet_Ioi)),?_⟩
  have hw : 0 < t/3 := by positivity
  have hp (r : ℝ) (hr : 0 < r) : 0 < (timer r).real (Ioc 0 (t/3)) := by
    rw [arrival hr hw]
    exact sub_pos.mpr (exp_lt_one_iff.mpr (neg_lt_zero.mpr (mul_pos hr hw)))
  have hh : 0 < (timer 10).real (Ioi t) := by
    rw [silence (by norm_num) ht.le]
    exact exp_pos _
  simpa only [law,slot,measureReal_def,Measure.prod_prod,ENNReal.toReal_mul] using
    mul_pos (hp 1 (by norm_num)) (mul_pos (hp 10 (by norm_num))
      (mul_pos (hp 10 (by norm_num)) hh))

/-- A timed trace lists each fresh wait, its actual rate and destination. -/
abbrev Trace := List (ℝ × ℕ × State)
inductive Path (z : Bool) : State → Trace → State → Prop
  | stop (s : State) (hs : safe s) : Path z s [] s
  | fire {s x y : State} {a : ℕ} {t : ℝ} {w : Trace}
      (ht : 0 < t) (h : Jump z s a x) (g : Path z x w y) :
      Path z s ((t,a,x)::w) y

def play (z : Bool) (s : State) (v : Tape) : Trace :=
  let x := prepare z s
  let y := packet x
  let w := [(v.2.1,10,y), (v.2.2.1,10,packet y)]
  if s.c = z then w else (v.1,1,x)::w

def duration (w : Trace) : ℝ := (w.map Prod.fst).sum

theorem timed (z : Bool) (d : Trial) {t : ℝ} {v : Tape} (hv : v ∈ slot t) :
    let s := start z d
    let w := play z s v
    Path z s w (core z) ∧ duration w ≤ t ∧ t < duration w + v.2.2.2 ∧
    (s.c ≠ z → w.head? = some (v.1,1,gate z s)) := by
  rcases hv with ⟨⟨ha,hb⟩,⟨hc,hd⟩,⟨he,hf⟩,hg⟩
  change t < v.2.2.2 at hg
  obtain ⟨h1,h2,_⟩ := cycle z d
  have hw := Path.fire hc h1 (Path.fire he h2 (Path.stop _ (stocked z).2.1))
  have hend := (ready z d).2.2.2
  dsimp only [play]
  rw [hend]
  split
  next h =>
    rw [show prepare z (start z d) = start z d by simp [prepare,h]] at hw ⊢
    refine ⟨hw,?_,?_,fun hn => False.elim (hn h)⟩ <;> simp [duration] <;> linarith
  next h =>
    have hgate := ((preparation z d).2.2.2 h).1
    refine ⟨Path.fire ha hgate hw,?_,?_,?_⟩
    · simp [duration]; linarith
    · simp [duration]; linarith
    · simp [prepare,h]

/-- The clamped generator permits only channels preserving the chosen
catalytic mode. The tested jump increases maintenance from 2 to 3. -/
def clamped (z c : Bool) (a : ℕ) (x : State) : Prop :=
  Jump z (core c) a x ∧ x.c = c

theorem contrast (z : Bool) :
    (∃ x, clamped z z 10 x ∧ x.q = 3) ∧
    ¬ ∃ a x, clamped z (!z) a x := by
  refine ⟨⟨packet (core z),⟨.fuel _ (stocked z).2.1 rfl,rfl⟩,rfl⟩,?_⟩
  rintro ⟨a,x,h,hc⟩
  cases h with
  | switch => simp [gate] at hc
  | fuel _ h => simp [core] at h

theorem stays {z : Bool} {s x : State} {w : Trace}
    (h : Path z s w x) (hz : s.c = z) : x.c = z := by
  induction h with
  | stop => exact hz
  | fire _ h _ ih =>
    cases h with
    | switch _ hn _ => exact False.elim (hn hz)
    | fuel _ he => exact ih he

/-- Without another trigger an aligned start never switches. With the
opposite mode the first switch has the rate-one gate clock. -/
def retain (z c : Bool) (t : ℝ) : Set ℝ :=
  if c = z then univ else Ioi t

theorem assay (z : Bool) :
    (∀ c, (3:ℝ)/4 ≤ (timer 1).real (retain z c (1/10))) ∧
    (1:ℝ)/4 < (timer 10).real (Ioc 0 (1/10)) ∧
    (∃ x, clamped z z 10 x ∧ x.q = 3) ∧ ¬ ∃ a x, clamped z (!z) a x := by
  refine ⟨?_,?_,contrast z⟩
  · intro c
    unfold retain
    split
    · rw [measureReal_univ_eq_one]; norm_num
    · rw [silence (by norm_num) (by norm_num)]
      linarith [add_one_le_exp (-(1*(1/10)))]
  · rw [arrival (by norm_num) (by norm_num)]
    norm_num
    have hh : exp (-1) ≤ 1 / 2 := by
      rw [exp_neg, inv_le_iff_one_le_mul₀ (exp_pos _)]
      linarith [add_one_le_exp 1]
    linarith

/-- Each permitted step transforms a retained boundary in place.
Arbitrary regime changes and arbitrary interleavings on an inventory
of individually identified reactors are allowed in this test. -/
abbrev Inventory := List (ℕ × State)
inductive Local : Inventory → Inventory → Prop
  | update (left right : Inventory) (i : ℕ) {z : Bool} {x y : State} {a : ℕ}
      (h : Jump z x a y) :
      Local (left ++ (i,x)::right) (left ++ (i,y)::right)

theorem identity {xs ys : Inventory} (h : Relation.ReflTransGen Local xs ys) :
    ys.map Prod.fst = xs.map Prod.fst := by
  induction h with
  | refl => rfl
  | tail _ h ih => cases h; simpa using ih

theorem single {i : ℕ} {s : State} {ys : Inventory}
    (h : Relation.ReflTransGen Local [(i,s)] ys) : ∃ t, ys = [(i,t)] := by
  have he := identity h
  rcases ys with _ | ⟨⟨j,t⟩,ys⟩
  · simp at he
  simp at he
  exact ⟨t,by rw [he.1,he.2]⟩

theorem retained_path (i : ℕ) {z : Bool} {s x : State} {w : Trace}
    (h : Path z s w x) : Relation.ReflTransGen Local [(i,s)] [(i,x)] := by
  induction h with
  | stop => exact .refl
  | fire _ h _ ih => exact .head (.update [] [] i h) ih

/-- No positive diagnostic loss is silently credited as reactor income. -/
def loss : Trial → ℕ
  | .ordinary | .route => 0
  | _ => 1

theorem diagnostic_cost (z : Bool) (d : Trial) :
    stock (start z d) + loss d = stock (core z) := by
  cases z <;> cases d <;> decide

/-- Total external fuel and dissipated work along a trace. The gate
dissipates its work and consumed capacity. Packet waste includes all
capped surplus, and wear is recorded separately in the formula. -/
def ledger (s : State) : Trace → ℕ × ℕ
  | [] => (0,0)
  | (_,a,x)::w =>
    let f := ledger x w
    if a = 1 then (f.1,2+f.2) else (4+f.1,waste s + wear s + f.2)

theorem balance {z : Bool} {s x : State} {w : Trace} (h : Path z s w x) :
    stock s + (ledger s w).1 = stock x + (ledger s w).2 := by
  induction h with
  | stop => rfl
  | @fire s y x a t w _ h _ ih =>
    cases h with
    | switch hs _ ha =>
      have he := (gate_paid z _ hs ha).2.1
      simp only [ledger,if_true]
      omega
    | fuel hs _ =>
      have he := (packet_paid _ hs).2.2.2
      simp [ledger]
      omega

theorem bill (z : Bool) (d : Trial) (v : Tape) :
    (ledger (start z d) (play z (start z d) v)).1 = 8 := by
  unfold play
  dsimp only
  split <;> rfl

/-- The window event is a measurable positive-mass subset of successful
records. It also guarantees a quiet interval until the next decision. -/
def Return (z : Bool) (s : State) (T : ℝ) : Prop :=
  ∃ A : Set Tape, MeasurableSet A ∧ 0 < law.real A ∧ ∀ v ∈ A,
    let w := play z s v
    Path z s w (core z) ∧ duration w ≤ T ∧ T < duration w + v.2.2.2 ∧
    (s.c ≠ z → w.head? = some (v.1,1,gate z s)) ∧
    (ledger s w).1 = 8 ∧ stock s + 8 = stock (core z) + (ledger s w).2 ∧
    (∀ i, Relation.ReflTransGen Local [(i,s)] [(i,core z)]) ∧ armed (core z)

theorem returns (z : Bool) (d : Trial) {T : ℝ} (ht : 0 < T) :
    Return z (start z d) T := by
  obtain ⟨hm,hp⟩ := mass ht
  refine ⟨slot T,hm,hp,?_⟩
  intro v hv
  obtain ⟨hw,hd,hq,hg⟩ := timed z d hv
  have he := balance hw
  rw [bill] at he
  exact ⟨hw,hd,hq,hg,bill z d v,he,fun i => retained_path i hw,(stocked z).1⟩

theorem crossing (z : Bool) {T : ℝ} (ht : 0 < T) :
    Return (!z) (core z) T ∧
    (∀ x, ¬ Jump (!z) (core z) 10 x) ∧
    (∀ a x, Jump (!z) (core z) a x →
      a = 1 ∧ x = gate (!z) (core z) ∧ x.e = 2 ∧ x.q = 2 ∧ x.u = 0 ∧ x.c = !z) := by
  have h := returns (!z) .route ht
  rw [start,Bool.not_not] at h
  refine ⟨h,fun x hx => (stocked z).2.2.2.2 ⟨x,hx⟩,?_⟩
  intro a x hx
  obtain ⟨rfl,rfl⟩ := unique hx (stocked z).2.2.2.1
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

/-- A necessary condition for the benchmark's new daughter compartment. -/
def createsAnother : Prop :=
  ∃ i s ys, Relation.ReflTransGen Local [(i,s)] ys ∧ 1 < ys.length

theorem no_daughter : ¬ createsAnother := by
  rintro ⟨i,s,ys,h,hn⟩
  obtain ⟨t,rfl⟩ := single h
  simp at hn

/-- Both directed edges receive forced paid changes. The next mode
retains a further switch, as witnessed by the same uniform certificate. -/
theorem separation {T : ℝ} (ht : 0 < T) :
    (∀ z, safe (core z) ∧ armed (core z) ∧
      (∀ d, safe (start z d) ∧ Return z (start z d) T) ∧
      Return (!z) (core z) T ∧
      (∀ a x, Jump (!z) (core z) a x →
        a = 1 ∧ x = gate (!z) (core z) ∧ x.e = 2 ∧ x.q = 2 ∧ x.u = 0 ∧ x.c = !z) ∧
      (∀ c, (3:ℝ)/4 ≤ (timer 1).real (retain z c (1/10))) ∧
      (1:ℝ)/4 < (timer 10).real (Ioc 0 (1/10)) ∧
      (∃ x, clamped z z 10 x ∧ x.q = 3) ∧ ¬ ∃ a x, clamped z (!z) a x) ∧
    ¬ createsAnother :=
  ⟨fun z => ⟨(stocked z).2.1,(stocked z).1,
    fun d => ⟨(ready z d).1,returns z d ht⟩,
    (crossing z ht).1,(crossing z ht).2.2,assay z⟩,no_daughter⟩


/-- Positive guards and simultaneous caps leave only finitely many
physical states, even though the transaction ledger is unbounded. -/
theorem finite_states : Finite {x : State // safe x} := by
  let f : {x : State // safe x} → Fin 4 × Fin 4 × Fin 2 × Bool × Bool :=
    fun s => (⟨s.val.e,Nat.lt_succ_of_le s.property.2.1⟩,
      ⟨s.val.q,Nat.lt_succ_of_le s.property.2.2.2.1⟩,
      ⟨s.val.u,Nat.lt_succ_of_le s.property.2.2.2.2⟩,s.val.c,s.val.second)
  apply Finite.of_injective f
  rintro ⟨⟨e,q,u,c,b⟩,hs⟩ ⟨⟨e',q',u',c',b'⟩,hs'⟩ h
  simp [f,Fin.mk.injEq] at h
  rcases h with ⟨rfl,rfl,rfl,rfl,rfl⟩
  rfl

theorem first_clock (z c : Bool) (v : Tape) :
    (play z (core c) v).head? = if c = z
    then some (v.2.1,10,packet (core c))
    else some (v.1,1,gate z (core c)) := by
  by_cases h : c = z <;> simp [play,prepare,core,h]

/-- Marginals of the very same tape used to run the finite challenge. -/
theorem measured (z c : Bool) :
    (3:ℝ)/4 ≤ law.real {v | v.1 ∈ retain z c (1/10)} ∧
    (1:ℝ)/4 < law.real {v | v.2.1 ∈ Ioc 0 (1/10)} := by
  have he : {v : Tape | v.1 ∈ retain z c (1/10)} = retain z c (1/10) ×ˢ univ := by
    ext; simp
  have hf : {v : Tape | v.2.1 ∈ Ioc 0 (1/10)} =
      univ ×ˢ Ioc 0 (1/10) ×ˢ univ := by
    ext; simp
  rw [he,hf]
  simpa only [law,measureReal_def,Measure.prod_prod,measure_univ,mul_one,one_mul] using
    And.intro ((assay z).1 c) (assay z).2.1

theorem following (z : Bool) :
    Jump z (core z) 10 (packet (core z)) ∧
    (∀ a x, Jump z (core z) a x → a = 10 ∧ x = packet (core z)) := by
  have h := Jump.fuel (z:=z) _ (stocked z).2.1 rfl
  exact ⟨h,fun _ _ g => unique g h⟩

end RenewableSelfRevision.Reactor
