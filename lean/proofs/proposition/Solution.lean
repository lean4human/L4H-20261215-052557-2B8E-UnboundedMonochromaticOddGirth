import Target

def roundAdjacent (r a b : ℕ) : Prop :=
  a + 1 = b ∨ b + 1 = a ∨ (a = 0 ∧ b + 1 = r) ∨ (b = 0 ∧ a + 1 = r)

def liftedLabel (r : ℕ) (v : Bool × ℕ) : Prop :=
  v.2 < r ∧ (v.1 = false ∨ v.2 ≠ 0)

def moveToNewColor (r : ℕ) (a b : Bool × ℕ) : Prop :=
  (a.2 = b.2 ∧ a.1 ≠ b.1) ∨
  (a.2 = 0 ∧ ((b.1 = false ∧ b.2 = 1) ∨ (b.1 = true ∧ b.2 + 1 = r))) ∨
  (b.2 = 0 ∧ ((a.1 = false ∧ a.2 = 1) ∨ (a.1 = true ∧ a.2 + 1 = r))) ∨
  (a.1 = true ∧ b.1 = false ∧ a.2 ≠ 0 ∧ a.2 + 1 = b.2) ∨
  (b.1 = true ∧ a.1 = false ∧ b.2 ≠ 0 ∧ b.2 + 1 = a.2)

def retainedLabel (v : Bool × ℕ) : ℕ :=
  if v.2 = 0 ∨ v.1 = true then v.2 else v.2 + 2

def addedLabel (v : Bool × ℕ) : ℕ :=
  if v.1 = true then 2 * v.2 else 2 * v.2 - 1

theorem DayJohnson.retained_adjacent (r : ℕ) (hr : 3 ≤ r) (a b : Bool × ℕ)
    (ha : liftedLabel r a) (hb : liftedLabel r b)
    (hnear : roundAdjacent r a.2 b.2) (hmove : ¬ moveToNewColor r a b) :
    roundAdjacent (r + 2) (retainedLabel a) (retainedLabel b) := by
  obtain ⟨sideA, a⟩ := a
  obtain ⟨sideB, b⟩ := b
  cases sideA <;> cases sideB <;>
    simp [liftedLabel, roundAdjacent, moveToNewColor, retainedLabel] at * <;>
    (try split_ifs) <;> omega

theorem DayJohnson.added_adjacent (r : ℕ) (hr : 3 ≤ r) (a b : Bool × ℕ)
    (ha : liftedLabel r a) (hb : liftedLabel r b) (hmove : moveToNewColor r a b) :
    roundAdjacent (2 * r - 1) (addedLabel a) (addedLabel b) := by
  obtain ⟨sideA, a⟩ := a
  obtain ⟨sideB, b⟩ := b
  cases sideA <;> cases sideB <;>
    simp [liftedLabel, roundAdjacent, moveToNewColor, addedLabel] at * <;> omega

private theorem roundWalkLift {V : Type} {G : SimpleGraph V} (r : ℕ) (label : V → ZMod r)
    (hadj : ∀ u v, G.Adj u v → label v - label u = 1 ∨ label v - label u = -1)
    {u v : V} (w : G.Walk u v) :
    ∃ z : ℤ, (z : ZMod r) = label v - label u ∧
      -(w.length : ℤ) ≤ z ∧ z ≤ (w.length : ℤ) ∧ z % 2 = w.length % 2 := by
  induction w with
  | nil => exact ⟨0, by simp, by simp, by simp, by simp⟩
  | @cons u v w huv tail ih =>
    obtain ⟨z, hz, hl, hu, hp⟩ := ih
    rcases hadj u v huv with h | h
    · refine ⟨z + 1, ?_, ?_, ?_, ?_⟩
      · push_cast
        rw [hz, ← h]
        abel
      all_goals simp only [SimpleGraph.Walk.length_cons, Nat.cast_succ]; omega
    · refine ⟨z - 1, ?_, ?_, ?_, ?_⟩
      · push_cast
        rw [hz, sub_eq_add_neg, ← h]
        abel
      all_goals simp only [SimpleGraph.Walk.length_cons, Nat.cast_succ]; omega

theorem oddWalkOfRoundGraph {V : Type} {G : SimpleGraph V} (r : ℕ)
    (label : V → ZMod r)
    (hadj : ∀ u v, G.Adj u v → label v - label u = 1 ∨ label v - label u = -1)
    {u : V} (w : G.Walk u u) (hood : Odd w.length) :
    r ≤ w.length := by
  obtain ⟨z, hz, hlo, hhi, hparity⟩ := roundWalkLift r label hadj w
  have hz0 : (z : ZMod r) = 0 := by simpa using hz
  have hdiv := (ZMod.intCast_zmod_eq_zero_iff_dvd z r).mp hz0
  have hz' : z ≠ 0 := by
    intro hzero
    rw [hzero] at hparity
    obtain ⟨j, hj⟩ := hood
    omega
  have hr := Int.natAbs_dvd_natAbs.mpr hdiv
  have hbound := Nat.le_of_dvd (Int.natAbs_pos.mpr hz') hr
  omega

structure RootedRoundColoring (V I : Type) where
  root : V
  color : V → V → I
  symmetric : ∀ u v, color u v = color v u
  size : I → ℕ
  large : ∀ c, 3 ≤ size c
  label : I → V → ℕ
  label_lt : ∀ c v, label c v < size c
  root_iff : ∀ c v, label c v = 0 ↔ v = root
  near : ∀ u v, u ≠ v → roundAdjacent (size (color u v)) (label (color u v) u)
    (label (color u v) v)

abbrev DoubledVertex {V : Type} (root : V) := Option (Bool × {v : V // v ≠ root})

def DoubledVertex.project {V : Type} (root : V) : DoubledVertex root → V
  | none => root
  | some v => v.2

def DoubledVertex.side {V : Type} {root : V} : DoubledVertex root → Bool
  | none => false
  | some v => v.1

theorem DoubledVertex.project_eq_root {V : Type} (root : V) (v : DoubledVertex root) :
    v.project root = root ↔ v = none := by
  cases v with
  | none => exact ⟨fun _ => rfl, fun _ => rfl⟩
  | some v => simp [DoubledVertex.project, v.2.property]

theorem DoubledVertex.side_ne {V : Type} {root : V} {u v : DoubledVertex root}
    (hne : u ≠ v) (h : u.project root = v.project root) : u.side ≠ v.side := by
  intro he
  apply hne
  cases u with
  | none =>
    exact ((DoubledVertex.project_eq_root root v).mp h.symm).symm
  | some u =>
    cases v with
    | none =>
      exfalso
      exact u.2.property h
    | some v =>
      simp only [DoubledVertex.side, DoubledVertex.project] at he h
      exact congrArg some (Prod.ext he (Subtype.ext h))

def RootedRoundColoring.lifted {V I : Type} (C : RootedRoundColoring V I) (c : I)
    (v : DoubledVertex C.root) : Bool × ℕ :=
  (v.side, C.label c (v.project C.root))

theorem RootedRoundColoring.lifted_valid {V I : Type} (C : RootedRoundColoring V I) (c : I)
    (v : DoubledVertex C.root) : liftedLabel (C.size c) (C.lifted c v) := by
  refine ⟨C.label_lt _ _, ?_⟩
  cases v with
  | none => exact Or.inl rfl
  | some v => exact Or.inr (fun h => v.2.property ((C.root_iff _ _).mp h))

theorem moveToNewColor_symm (r : ℕ) (u v : Bool × ℕ) :
    moveToNewColor r u v ↔ moveToNewColor r v u := by
  have swap (x y : Bool × ℕ) : moveToNewColor r x y → moveToNewColor r y x := by
    intro h
    rcases h with h | h | h | h | h
    · exact Or.inl ⟨h.1.symm, h.2.symm⟩
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inr (Or.inr h)))
    · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
  exact ⟨swap u v, swap v u⟩

noncomputable def RootedRoundColoring.liftColor {V I : Type}
    (C : RootedRoundColoring V I) (c : I) (u v : DoubledVertex C.root) : Option I :=
  open Classical in
  if u.project C.root = v.project C.root then none
  else
    let base := C.color (u.project C.root) (v.project C.root)
    if base = c ∧ moveToNewColor (C.size c) (C.lifted c u) (C.lifted c v)
    then none
    else some base

theorem RootedRoundColoring.liftColor_symmetric {V I : Type}
    (C : RootedRoundColoring V I) (c : I) (u v : DoubledVertex C.root) :
    C.liftColor c u v = C.liftColor c v u := by
  classical
  simp only [RootedRoundColoring.liftColor]
  rw [C.symmetric (v.project C.root) (u.project C.root)]
  rw [show v.project C.root = u.project C.root ↔ u.project C.root = v.project C.root from eq_comm]
  rw [moveToNewColor_symm (C.size c) (C.lifted c v) (C.lifted c u)]

noncomputable def RootedRoundColoring.liftSize {V I : Type}
    (C : RootedRoundColoring V I) (c : I) (i : Option I) : ℕ :=
  open Classical in
  match i with
  | none => 2 * C.size c - 1
  | some j => if j = c then C.size j + 2 else C.size j

noncomputable def RootedRoundColoring.liftLabel {V I : Type}
    (C : RootedRoundColoring V I) (c : I) (i : Option I)
    (v : DoubledVertex C.root) : ℕ :=
  open Classical in
  match i with
  | none => addedLabel (C.lifted c v)
  | some j => if j = c then retainedLabel (C.lifted j v) else C.label j (v.project C.root)

theorem RootedRoundColoring.liftLabel_lt {V I : Type}
    (C : RootedRoundColoring V I) (c : I) (i : Option I) (v : DoubledVertex C.root) :
    C.liftLabel c i v < C.liftSize c i := by
  classical
  cases i with
  | none =>
    simp only [RootedRoundColoring.liftLabel, RootedRoundColoring.liftSize, addedLabel]
    have h := (C.lifted_valid c v).1
    change (C.lifted c v).2 < C.size c at h
    split_ifs <;> omega
  | some i =>
    simp only [RootedRoundColoring.liftLabel, RootedRoundColoring.liftSize]
    split_ifs with hi
    · have h := (C.lifted_valid i v).1
      change (C.lifted i v).2 < C.size i at h
      unfold retainedLabel
      split_ifs <;> omega
    · exact C.label_lt _ _

private theorem addedLabel_zero (v : Bool × ℕ) : addedLabel v = 0 ↔ v.2 = 0 := by
  obtain ⟨side, n⟩ := v
  cases side <;> simp [addedLabel]
  omega

private theorem retainedLabel_zero (v : Bool × ℕ) : retainedLabel v = 0 ↔ v.2 = 0 := by
  obtain ⟨side, n⟩ := v
  cases side <;> simp [retainedLabel]
  split_ifs <;> simp_all

theorem RootedRoundColoring.liftLabel_root {V I : Type}
    (C : RootedRoundColoring V I) (c : I) (i : Option I) (v : DoubledVertex C.root) :
    C.liftLabel c i v = 0 ↔ v = none := by
  classical
  have hc (j : I) : C.label j (v.project C.root) = 0 ↔ v = none :=
    (C.root_iff _ _).trans (DoubledVertex.project_eq_root _ _)
  cases i with
  | none => exact (addedLabel_zero (C.lifted c v)).trans (hc c)
  | some i =>
    simp only [RootedRoundColoring.liftLabel]
    split_ifs
    · exact (retainedLabel_zero (C.lifted i v)).trans (hc i)
    · exact hc i

theorem RootedRoundColoring.liftNear {V I : Type} (C : RootedRoundColoring V I)
    (c : I) (u v : DoubledVertex C.root) (hne : u ≠ v) :
    roundAdjacent (C.liftSize c (C.liftColor c u v))
      (C.liftLabel c (C.liftColor c u v) u) (C.liftLabel c (C.liftColor c u v) v) := by
  classical
  have ha := C.lifted_valid c u
  have hb := C.lifted_valid c v
  have hlarge := C.large c
  by_cases he : u.project C.root = v.project C.root
  · have hm : moveToNewColor (C.size c) (C.lifted c u) (C.lifted c v) :=
      Or.inl ⟨congrArg (C.label c) he, DoubledVertex.side_ne hne he⟩
    simpa [liftColor, he, liftSize, liftLabel] using
      DayJohnson.added_adjacent (C.size c) hlarge _ _ ha hb hm
  · let j := C.color (u.project C.root) (v.project C.root)
    have hj := C.near (u.project C.root) (v.project C.root) he
    change roundAdjacent (C.size j) (C.label j (u.project C.root))
      (C.label j (v.project C.root)) at hj
    by_cases hc : j = c
    · by_cases hm : moveToNewColor (C.size c) (C.lifted c u) (C.lifted c v)
      · have hbase : C.color (u.project C.root) (v.project C.root) = c := hc
        have hs : C.liftColor c u v = none := by simp [liftColor, he, hbase, hm]
        rw [hs]
        exact DayJohnson.added_adjacent (C.size c) hlarge _ _ ha hb hm
      · have hj' : roundAdjacent (C.size c) (C.lifted c u).2 (C.lifted c v).2 := by
          simpa only [hc, lifted] using hj
        have hs : C.liftColor c u v = some c := by
          simp [liftColor, he, hc, hm, j] at *
        rw [hs]
        simpa [liftSize, liftLabel] using
          DayJohnson.retained_adjacent (C.size c) hlarge _ _ ha hb hj' hm
    · have hs : C.liftColor c u v = some j := by
        simp only [liftColor, he, ↓reduceIte]
        change (if j = c ∧ _ then none else some j) = some j
        simp [hc]
      rw [hs]
      simpa [liftSize, liftLabel, hc] using hj

noncomputable def RootedRoundColoring.lift {V I : Type} (C : RootedRoundColoring V I)
    (c : I) : RootedRoundColoring (DoubledVertex C.root) (Option I) where
  root := none
  color := C.liftColor c
  symmetric := C.liftColor_symmetric c
  size := C.liftSize c
  large i := by
    have hc := C.large c
    cases i with
    | none =>
      change 3 ≤ 2 * C.size c - 1
      omega
    | some i =>
      have hi := C.large i
      classical
      simp only [liftSize]
      split_ifs <;> omega
  label := C.liftLabel c
  label_lt := C.liftLabel_lt c
  root_iff := C.liftLabel_root c
  near := C.liftNear c

structure RoundWitness where
  V : Type
  I : Type
  [finiteV : Fintype V]
  [finiteI : Fintype I]
  C : RootedRoundColoring V I
  colors_pos : 0 < Fintype.card I
  vertex_count : Fintype.card V = 2 ^ Fintype.card I + 1

def fiveColor (u v : Fin 5) : Bool :=
  !(decide (u.val + 1 = v.val ∨ v.val + 1 = u.val ∨
    (u.val = 0 ∧ v.val = 4) ∨ (v.val = 0 ∧ u.val = 4)))

def fiveLabel (c : Bool) (v : Fin 5) : ℕ := if c then (3 * v.val) % 5 else v.val

private instance (r a b : ℕ) : Decidable (roundAdjacent r a b) := by
  unfold roundAdjacent
  infer_instance

def fiveWitness : RoundWitness where
  V := Fin 5
  I := Bool
  C :=
    { root := 0
      color := fiveColor
      symmetric := by decide +kernel
      size := fun _ => 5
      large := by decide +kernel
      label := fiveLabel
      label_lt := by decide +kernel
      root_iff := by decide +kernel
      near := by decide +kernel }
  colors_pos := by decide
  vertex_count := by decide

noncomputable def RoundWitness.lift (D : RoundWitness) (c : D.I) : RoundWitness := by
  classical
  let : Fintype D.V := D.finiteV
  let : Fintype D.I := D.finiteI
  refine
    { V := DoubledVertex D.C.root
      I := Option D.I
      C := D.C.lift c
      colors_pos := ?_
      vertex_count := ?_ }
  · rw [Fintype.card_option]
    omega
  · have hsub : Fintype.card {v : D.V // v ≠ D.C.root} = Fintype.card D.V - 1 := by
      rw [Fintype.card_subtype_compl]
      simp
    change Fintype.card (Option (Bool × {v : D.V // v ≠ D.C.root})) = _
    rw [Fintype.card_option, Fintype.card_prod, Fintype.card_bool, hsub, D.vertex_count,
      Fintype.card_option, pow_succ]
    omega

private abbrev ShortColor (D : RoundWitness) (r : ℕ) := {i : D.I // D.C.size i = r}

private theorem RoundWitness.lift_lower (D : RoundWitness) (c : D.I) (r : ℕ)
    (h : ∀ i, r ≤ D.C.size i) : ∀ i, r ≤ (D.lift c).C.size i := by
  classical
  intro i
  have hc := D.C.large c
  cases i with
  | none =>
    change r ≤ 2 * D.C.size c - 1
    have hlow := h c
    omega
  | some i =>
    change r ≤ if i = c then D.C.size i + 2 else D.C.size i
    have hi := h i
    split_ifs <;> omega

private theorem RoundWitness.short_decreases (D : RoundWitness) (r : ℕ)
    (c : D.I) (hc : D.C.size c = r) :
    Nat.card (ShortColor (D.lift c) r) < Nat.card (ShortColor D r) := by
  classical
  let : Fintype D.I := D.finiteI
  let : Fintype (D.lift c).I := (D.lift c).finiteI
  have hlarge := D.C.large c
  have hold (x : ShortColor (D.lift c) r) :
      ∃ i : D.I, x.val = some i ∧ D.C.size i = r ∧ i ≠ c := by
    obtain ⟨i, hi⟩ := x
    cases i with
    | none =>
      change 2 * D.C.size c - 1 = r at hi
      omega
    | some i =>
      change (if i = c then D.C.size i + 2 else D.C.size i) = r at hi
      by_cases he : i = c
      · subst i
        simp [hc] at hi
      · exact ⟨i, rfl, by simpa [he] using hi, he⟩
  let f (x : ShortColor (D.lift c) r) : ShortColor D r :=
    ⟨(hold x).choose, (hold x).choose_spec.2.1⟩
  have hInj : Function.Injective f := by
    intro x y hxy
    apply Subtype.ext
    have he := congrArg Subtype.val hxy
    change (hold x).choose = (hold y).choose at he
    rw [(hold x).choose_spec.1, (hold y).choose_spec.1, he]
  have hSurj : ¬ Function.Surjective f := by
    intro h
    obtain ⟨x, hx⟩ := h ⟨c, hc⟩
    exact (hold x).choose_spec.2.2 (congrArg Subtype.val hx)
  simpa only [Nat.card_eq_fintype_card] using Fintype.card_lt_of_injective_not_surjective f hInj hSurj

private theorem raiseThreshold (r n : ℕ) (D : RoundWitness)
    (hcount : Nat.card (ShortColor D r) = n) (h : ∀ i, r ≤ D.C.size i) :
    ∃ E : RoundWitness, ∀ i, r + 1 ≤ E.C.size i := by
  induction n using Nat.strong_induction_on generalizing D with
  | h n ih =>
    by_cases ht : ∀ i, r + 1 ≤ D.C.size i
    · exact ⟨D, ht⟩
    · push Not at ht
      obtain ⟨c, hc⟩ := ht
      have hc' : D.C.size c = r := by have := h c; omega
      have hlt : Nat.card (ShortColor (D.lift c) r) < n := by
        rw [← hcount]
        exact D.short_decreases r c hc'
      exact ih _ hlt (D.lift c) rfl (D.lift_lower c r h)

theorem roundWitness_exists (r : ℕ) :
    ∃ D : RoundWitness, ∀ i, r ≤ D.C.size i := by
  induction r with
  | zero => exact ⟨fiveWitness, fun _ => Nat.zero_le _⟩
  | succ r ih =>
    obtain ⟨D, hD⟩ := ih
    exact raiseThreshold r (Nat.card (ShortColor D r)) D rfl hD

private theorem roundAdjacent_mod {r a b : ℕ} (h : roundAdjacent r a b) :
    (b : ZMod r) - (a : ZMod r) = 1 ∨ (b : ZMod r) - (a : ZMod r) = -1 := by
  rcases h with h | h | ⟨ha, h⟩ | ⟨hb, h⟩
  · left
    have hz := congrArg (fun n : ℕ => (n : ZMod r)) h
    push_cast at hz
    linear_combination -hz
  · right
    have hz := congrArg (fun n : ℕ => (n : ZMod r)) h
    push_cast at hz
    linear_combination hz
  · right
    subst a
    have hz := congrArg (fun n : ℕ => (n : ZMod r)) h
    push_cast at hz
    simp only [ZMod.natCast_self] at hz
    simp only [Nat.cast_zero, sub_zero]
    linear_combination hz
  · left
    subst b
    have hz := congrArg (fun n : ℕ => (n : ZMod r)) h
    push_cast at hz
    simp only [ZMod.natCast_self] at hz
    simp only [Nat.cast_zero, zero_sub]
    linear_combination -hz

theorem wishpool_solution : wishpool_target_prop := by
  intro r
  obtain ⟨D, hD⟩ := roundWitness_exists r
  let : Fintype D.V := D.finiteV
  let : Fintype D.I := D.finiteI
  let k := Fintype.card D.I
  let vertices : Fin (2 ^ k + 1) ≃ D.V := (Fintype.equivFinOfCardEq D.vertex_count).symm
  let colors : D.I ≃ Fin k := Fintype.equivFin D.I
  let pairColor : {f : Fin (2 ^ k + 1) → Fin (2 ^ k + 1) → Fin k //
      ∀ a b, f a b = f b a} := ⟨fun a b => colors (D.C.color (vertices a) (vertices b)),
      fun a b => congrArg colors (D.C.symmetric (vertices a) (vertices b))⟩
  refine ⟨k, D.colors_pos, Sym2.lift pairColor, ?_⟩
  intro color u w _ hood
  let c := colors.symm color
  let label (u : Fin (2 ^ k + 1)) : ZMod (D.C.size c) := D.C.label c (vertices u)
  let G := SimpleGraph.fromRel
    (fun u v : Fin (2 ^ k + 1) => Sym2.lift pairColor s(u, v) = color)
  have hadj (u v) (huv : G.Adj u v) : label v - label u = 1 ∨ label v - label u = -1 := by
    obtain ⟨hne, hc⟩ := (SimpleGraph.fromRel_adj _ _ _).mp huv
    have hcol : colors (D.C.color (vertices u) (vertices v)) = color := by
      rcases hc with hc | hc
      · simpa only [Sym2.lift_mk] using hc
      · rw [D.C.symmetric]
        simpa only [Sym2.lift_mk] using hc
    have he : D.C.color (vertices u) (vertices v) = c :=
      colors.eq_symm_apply.mpr hcol
    have hnear := D.C.near (vertices u) (vertices v) (vertices.injective.ne hne)
    rw [he] at hnear
    exact roundAdjacent_mod hnear
  exact (hD c).trans (oddWalkOfRoundGraph (D.C.size c) label hadj w hood)
