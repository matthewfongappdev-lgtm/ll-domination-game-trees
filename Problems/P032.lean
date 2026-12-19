import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Data.Fin.VecNotation

namespace P032

variable {V : Type*} (T : SimpleGraph V)

def Legal (A : Set V) (v : V) : Prop :=
  v ∉ A ∨ ∃ w, T.Adj v w ∧ w ∉ A

/-- Dominator can force completion within the remaining number of moves.
The Boolean is true on Dominator's turn. Both players may repeat vertices. -/
def CanFinish : ℕ → Bool → Set V → Prop
  | 0, _, A => A = Set.univ
  | b + 1, true, A => A = Set.univ ∨
      ∃ v, Legal T A v ∧ CanFinish b false (A ∪ T.neighborSet v)
  | b + 1, false, A => A = Set.univ ∨
      ∀ v, Legal T A v → CanFinish b true (A ∪ T.neighborSet v)

def LLValue (n : ℕ) : Prop :=
  IsLeast {b | CanFinish T b true ∅} n

lemma complete (b : ℕ) (p : Bool) : CanFinish T b p Set.univ := by
  cases b <;> cases p <;> simp [CanFinish]

lemma shorten (k : ℕ) (A : Set V) :
    CanFinish T (2*k+2) true A → CanFinish T (2*k+1) true A := by
  induction k generalizing A with
  | zero =>
    simp only [CanFinish]
    rintro (h | ⟨v, hv, h | h⟩)
    · exact Or.inl h
    · exact Or.inr ⟨v, hv, h⟩
    · right
      refine ⟨v, hv, Set.eq_univ_of_forall fun w => ?_⟩
      by_contra hw
      have e := h w (Or.inl hw)
      have hm : w ∈ (A ∪ T.neighborSet v) ∪ T.neighborSet w :=
        e.symm ▸ Set.mem_univ w
      exact T.loopless.irrefl w (hm.resolve_left hw)
  | succ k ih =>
    rw [Nat.mul_succ]
    conv_lhs => rw [CanFinish]
    conv_rhs => rw [CanFinish]
    rintro (h | ⟨v, hv, h⟩)
    · exact Or.inl h
    refine Or.inr ⟨v, hv, ?_⟩
    rw [CanFinish] at h ⊢
    exact h.imp_right fun f w hw => ih _ (f w hw)

lemma extend (b : ℕ) (p : Bool) (A : Set V) :
    CanFinish T b p A → CanFinish T (b+1) p A := by
  induction b generalizing p A with
  | zero =>
    rw [CanFinish]
    rintro rfl
    exact complete T _ _
  | succ b ih =>
    cases p <;> (conv_lhs => rw [CanFinish]) <;> (conv_rhs => rw [CanFinish])
    · exact fun h => h.imp_right fun f v hv => ih _ _ (f v hv)
    · exact fun h => h.imp_right fun ⟨v, hv, e⟩ => ⟨v, hv, ih _ _ e⟩

lemma legal_subset {A B : Set V} (sub : A ⊆ B) {v : V} :
    Legal T B v → Legal T A v := by
  rintro (h | ⟨w, e, h⟩)
  · exact Or.inl (mt (@sub v) h)
  · exact Or.inr ⟨w, e, mt (@sub w) h⟩

lemma coverage (b : ℕ) (p : Bool) {A B : Set V} (sub : A ⊆ B)
    (win : CanFinish T b p A) : CanFinish T b p B := by
  induction b generalizing p A B with
  | zero =>
    rw [CanFinish] at win ⊢
    exact Set.eq_univ_of_forall fun v => sub (win.symm ▸ Set.mem_univ v)
  | succ b ih =>
    by_cases done : B = Set.univ
    · rw [done]
      exact complete T _ _
    have ne : A ≠ Set.univ := fun eq =>
      done (Set.eq_univ_of_forall fun v => sub (eq.symm ▸ Set.mem_univ v))
    cases p <;> rw [CanFinish] at win ⊢
    · right
      intro v hv
      exact ih _ (Set.union_subset_union_left _ sub)
        ((win.resolve_left ne) v (legal_subset T sub hv))
    · obtain ⟨v, _, h⟩ := win.resolve_left ne
      right
      by_cases legal : Legal T B v
      · exact ⟨v, legal, ih _ (Set.union_subset_union_left _ sub) h⟩
      have miss : ¬ ∀ w, w ∈ B := fun e => done (Set.eq_univ_of_forall e)
      obtain ⟨w, hw⟩ := not_forall.mp miss
      refine ⟨w, Or.inl hw, ih _ ?_ h⟩
      intro t ht
      left
      rcases ht with ha | ha
      · exact sub ha
      · by_contra hn
        exact legal (.inr ⟨t, ha, hn⟩)

lemma repeat_reply (b : ℕ) {A : Set V} {v : V} (hv : v ∉ A) :
    CanFinish T (b+1) false (A ∪ T.neighborSet v) ↔
      CanFinish T b true (A ∪ T.neighborSet v) := by
  rw [CanFinish]
  constructor
  · rintro (done | f)
    · rw [done]
      exact complete T _ _
    have hu : v ∉ A ∪ T.neighborSet v :=
      fun h => T.loopless.irrefl v (h.resolve_left hv)
    simpa only [Set.union_assoc, Set.union_self] using f v (Or.inl hu)
  · exact fun h => Or.inr fun _ _ => coverage T _ _ Set.subset_union_left h

/-- A vertex is dead if it and all its neighbours are covered: no one can
play it legally any more. -/
def Dead (A : Set V) (t : V) : Prop := t ∈ A ∧ T.neighborSet t ⊆ A

lemma dead_mono {A B : Set V} (sub : A ⊆ B) {t : V} (h : Dead T A t) :
    Dead T B t :=
  ⟨sub h.1, h.2.trans sub⟩

lemma not_legal_iff {A : Set V} {t : V} : ¬ Legal T A t ↔ Dead T A t := by
  unfold Legal Dead
  constructor
  · intro h
    push Not at h
    exact ⟨h.1, fun u hu => h.2 u hu⟩
  · rintro ⟨h1, h2⟩ (h | ⟨u, hu, h⟩)
    · exact h h1
    · exact h (h2 hu)

/-- Dominator may make a "virtual" move at any vertex `w`: if `w` is illegal it
adds nothing and any legal move does at least as well (Lemma 1). -/
lemma dom_move (b : ℕ) (A : Set V) (w : V)
    (h : CanFinish T b false (A ∪ T.neighborSet w)) : CanFinish T (b+1) true A := by
  rw [CanFinish]
  by_cases hw : Legal T A w
  · exact Or.inr ⟨w, hw, h⟩
  have dw := (not_legal_iff T).mp hw
  by_cases all : A = Set.univ
  · exact Or.inl all
  have miss : ¬ ∀ x, x ∈ A := fun e => all (Set.eq_univ_of_forall e)
  obtain ⟨x, hx⟩ := not_forall.mp miss
  refine Or.inr ⟨x, Or.inl hx, coverage T b false ?_ h⟩
  intro t ht
  rcases ht with ht | ht
  · exact Or.inl ht
  · exact Or.inl (dw.2 ht)

section Cut

variable [DecidableEq V]

/-- The potential of Lemma 2: the sum over label classes of half their size. -/
def pot (lab : V → ℕ) (L : Finset ℕ) (R : Finset V) : ℕ :=
  ∑ i ∈ L, (R.filter (fun s => lab s = i)).card / 2

/-- The hypotheses of the pair-deletion strategy of Lemma 2, with label classes
playing the role of components of the remaining forest. -/
structure CutInv (lab : V → ℕ) (L : Finset ℕ) (R : Finset V) (A : Set V) : Prop where
  lab_mem : ∀ s ∈ R, lab s ∈ L
  outside : ∀ t, t ∉ R → Dead T A t
  boundary : ∀ s ∈ R, ∀ t, T.Adj s t → (t ∉ R ∨ lab t ≠ lab s) → t ∈ A
  partner : ∀ s ∈ R, Dead T A s ∨ ∃ t ∈ R, T.Adj s t ∧ lab t = lab s

lemma pot_erase_pair (lab : V → ℕ) (L : Finset ℕ) (R : Finset V) {v w : V}
    (hv : v ∈ R) (hw : w ∈ R) (ne : w ≠ v) (same : lab w = lab v)
    (hL : lab v ∈ L) :
    pot lab L ((R.erase v).erase w) + 1 = pot lab L R := by
  unfold pot
  rw [← Finset.add_sum_erase L _ hL, ← Finset.add_sum_erase L _ hL]
  have rest : ∑ i ∈ L.erase (lab v), (((R.erase v).erase w).filter
        (fun s => lab s = i)).card / 2 =
      ∑ i ∈ L.erase (lab v), (R.filter (fun s => lab s = i)).card / 2 := by
    apply Finset.sum_congr rfl
    intro i hi
    have hi' : i ≠ lab v := Finset.ne_of_mem_erase hi
    congr 2
    ext s
    simp only [Finset.mem_filter, Finset.mem_erase]
    constructor
    · rintro ⟨⟨_, _, h⟩, e⟩
      exact ⟨h, e⟩
    · rintro ⟨h, e⟩
      refine ⟨⟨?_, ?_, h⟩, e⟩
      · rintro rfl
        exact hi' (e.symm.trans same)
      · rintro rfl
        exact hi' e.symm
  rw [rest]
  have hc : (((R.erase v).erase w).filter (fun s => lab s = lab v)).card + 2 =
      (R.filter (fun s => lab s = lab v)).card := by
    have e1 : ((R.erase v).erase w).filter (fun s => lab s = lab v) =
        ((R.filter (fun s => lab s = lab v)).erase v).erase w := by
      ext s
      simp only [Finset.mem_filter, Finset.mem_erase]
      tauto
    have mv : v ∈ R.filter (fun s => lab s = lab v) := Finset.mem_filter.mpr ⟨hv, rfl⟩
    have mw : w ∈ (R.filter (fun s => lab s = lab v)).erase v :=
      Finset.mem_erase.mpr ⟨ne, Finset.mem_filter.mpr ⟨hw, same⟩⟩
    rw [e1, Finset.card_erase_of_mem mw, Finset.card_erase_of_mem mv]
    have := Finset.card_pos.mpr ⟨_, mw⟩
    rw [Finset.card_erase_of_mem mv] at this
    omega
  omega

/-- Lemma 2 (first assertion): with Staller to move, Dominator finishes within
`pot` of its own turns, by answering each Staller move inside its class. -/
theorem cut (lab : V → ℕ) (L : Finset ℕ) :
    ∀ (n : ℕ) (R : Finset V) (A : Set V), CutInv T lab L R A →
      pot lab L R = n → CanFinish T (2 * n) false A := by
  intro n
  induction n with
  | zero =>
    intro R A inv hp
    rw [Nat.mul_zero, CanFinish]
    apply Set.eq_univ_of_forall
    intro t
    by_cases ht : t ∈ R
    · rcases inv.partner t ht with d | ⟨u, hu, a, same⟩
      · exact d.1
      exfalso
      have hle := Finset.single_le_sum (f := fun i =>
        (R.filter (fun s => lab s = i)).card / 2) (fun _ _ => Nat.zero_le _)
        (inv.lab_mem t ht)
      have two : 2 ≤ (R.filter (fun s => lab s = lab t)).card := by
        have hsub : ({t, u} : Finset V) ⊆ R.filter (fun s => lab s = lab t) := by
          intro s hs
          simp only [Finset.mem_insert, Finset.mem_singleton] at hs
          rcases hs with rfl | rfl
          · exact Finset.mem_filter.mpr ⟨ht, rfl⟩
          · exact Finset.mem_filter.mpr ⟨hu, same⟩
        have := Finset.card_le_card hsub
        rwa [Finset.card_pair (T.ne_of_adj a)] at this
      unfold pot at hp
      omega
    · exact (inv.outside t ht).1
  | succ n ih =>
    intro R A inv hp
    rw [show 2 * (n+1) = 2*n+1+1 by omega, CanFinish]
    right
    intro v hv
    have hvR : v ∈ R := by
      by_contra h
      exact (not_legal_iff T).mpr (inv.outside v h) hv
    obtain ⟨w, hwR, a, same⟩ := (inv.partner v hvR).resolve_left
      (fun d => (not_legal_iff T).mpr d hv)
    refine dom_move T (2*n) _ w ?_
    set A' := A ∪ T.neighborSet v ∪ T.neighborSet w with hA'
    have sub : A ⊆ A' := fun x hx => Or.inl (Or.inl hx)
    have cv : v ∈ A' := Or.inr ((T.mem_neighborSet _ _).mpr a.symm)
    have cw : w ∈ A' := Or.inl (Or.inr ((T.mem_neighborSet _ _).mpr a))
    have nv : T.neighborSet v ⊆ A' := fun x hx => Or.inl (Or.inr hx)
    have nw : T.neighborSet w ⊆ A' := fun x hx => Or.inr hx
    have ne : w ≠ v := T.ne_of_adj a.symm
    set R' := (R.erase v).erase w with hR'
    have memR' : ∀ s, s ∈ R' ↔ s ≠ w ∧ s ≠ v ∧ s ∈ R := by
      intro s
      simp [hR', Finset.mem_erase]
    have inv' : CutInv T lab L R' A' := by
      refine ⟨fun s hs => inv.lab_mem s ((memR' s).mp hs).2.2, ?_, ?_, ?_⟩
      · intro t ht
        by_cases tv : t = v
        · subst tv
          exact ⟨cv, nv⟩
        by_cases tw : t = w
        · subst tw
          exact ⟨cw, nw⟩
        have : t ∉ R := fun h => ht ((memR' t).mpr ⟨tw, tv, h⟩)
        exact dead_mono T sub (inv.outside t this)
      · intro s hs t ast cond
        by_cases tv : t = v
        · subst tv
          exact cv
        by_cases tw : t = w
        · subst tw
          exact cw
        have hs' := ((memR' s).mp hs).2.2
        refine sub (inv.boundary s hs' t ast ?_)
        rcases cond with c | c
        · exact Or.inl fun h => c ((memR' t).mpr ⟨tw, tv, h⟩)
        · exact Or.inr c
      · intro s hs
        have hs' := ((memR' s).mp hs)
        rcases inv.partner s hs'.2.2 with d | ⟨t, htR, ast, st⟩
        · exact Or.inl (dead_mono T sub d)
        by_cases ex : ∃ t ∈ R', T.Adj s t ∧ lab t = lab s
        · exact Or.inr ex
        push Not at ex
        left
        constructor
        · by_cases tv : t = v
          · subst tv
            exact nv ((T.mem_neighborSet _ _).mpr ast.symm)
          by_cases tw : t = w
          · subst tw
            exact nw ((T.mem_neighborSet _ _).mpr ast.symm)
          exact absurd st (ex t ((memR' t).mpr ⟨tw, tv, htR⟩) ast)
        · intro u hu
          have asu : T.Adj s u := hu
          by_cases uv : u = v
          · subst uv
            exact cv
          by_cases uw : u = w
          · subst uw
            exact cw
          by_cases uR : u ∈ R
          · by_cases su : lab u = lab s
            · exact absurd su (ex u ((memR' u).mpr ⟨uw, uv, uR⟩) asu)
            · exact sub (inv.boundary s hs'.2.2 u asu (Or.inr su))
          · exact sub (inv.boundary s hs'.2.2 u asu (Or.inl uR))
    have hp' : pot lab L R' = n := by
      have := pot_erase_pair lab L R hvR hwR ne same (inv.lab_mem v hvR)
      rw [← hR'] at this
      omega
    exact ih R' A' inv' hp'

omit [DecidableEq V] in
lemma pot_le (lab : V → ℕ) (L : Finset ℕ) (R : Finset V) (h : ∀ s ∈ R, lab s ∈ L) :
    pot lab L R ≤ R.card / 2 := by
  unfold pot
  have hc : R.card = ∑ i ∈ L, (R.filter (fun s => lab s = i)).card :=
    Finset.card_eq_sum_card_fiberwise h
  rw [Nat.le_div_iff_mul_le (by norm_num), hc, Finset.sum_mul]
  exact Finset.sum_le_sum fun i _ => Nat.div_mul_le_self _ _

end Cut

lemma extend_le {b b' : ℕ} (h : b ≤ b') {p : Bool} {A : Set V} :
    CanFinish T b p A → CanFinish T b' p A := by
  induction h with
  | refl => exact id
  | step _ ih => exact fun x => extend T _ _ _ (ih x)

lemma odd_value {n : ℕ} (h : LLValue T n) (hn : 2 ≤ n) : Odd n := by
  by_contra ho
  have he : Even n := Nat.not_odd_iff_even.mp ho
  obtain ⟨k, hk⟩ := he
  cases k with
  | zero => omega
  | succ k =>
    have e : n = 2*k+2 := by omega
    rw [e] at h
    have a := h.2 (show 2*k+1 ∈ {b | CanFinish T b true ∅} from shorten T k _ h.1)
    omega

lemma value_three [Nonempty V]
    (h : CanFinish T 3 true ∅) : LLValue T 3 := by
  refine ⟨h, fun b hb => ?_⟩
  by_contra! lt
  change CanFinish T b true ∅ at hb
  have two : CanFinish T 2 true ∅ := by
    interval_cases b
    · exact extend T 1 _ _ (extend T 0 _ _ hb)
    · exact extend T 1 _ _ hb
    · exact hb
  have one := shorten T 0 ∅ two
  simp only [CanFinish, Set.empty_union] at one
  rcases one with e | ⟨v, _, e⟩
  · exact Set.empty_ne_univ e
  · exact T.loopless.irrefl v (show v ∈ T.neighborSet v from e.symm ▸ Set.mem_univ v)

lemma adjacent_pair [Nonempty V] (x y : V) (a : T.Adj x y)
    (cover : ∀ w, T.Adj x w ∨ T.Adj y w) : LLValue T 3 := by
  apply value_three
  rw [CanFinish]
  refine Or.inr ⟨x, Or.inl (by simp), ?_⟩
  rw [CanFinish]
  right
  intro v _
  rw [CanFinish]
  by_cases hx : x ∈ (∅ ∪ T.neighborSet x) ∪ T.neighborSet v
  · by_cases all : (∅ ∪ T.neighborSet x) ∪ T.neighborSet v = Set.univ
    · exact Or.inl all
    have missing : ¬ ∀ w, w ∈ (∅ ∪ T.neighborSet x) ∪ T.neighborSet v :=
      fun h => all (Set.eq_univ_of_forall h)
    obtain ⟨w, hw⟩ := not_forall.mp missing
    right
    refine ⟨y, Or.inr ⟨w, (cover w).resolve_left (fun e => hw (.inl (.inr e))), hw⟩, ?_⟩
    rw [CanFinish]
    exact Set.eq_univ_of_forall fun t => (cover t).imp_left fun e => Or.inl (Or.inr e)
  · right
    refine ⟨y, Or.inr ⟨x, a.symm, hx⟩, ?_⟩
    rw [CanFinish]
    exact Set.eq_univ_of_forall fun t => (cover t).imp_left fun e => Or.inl (Or.inr e)

/-- The central path is x-z-y. Each arm i joins one endpoint to a
leaf through its own midpoint. The bijection accounts for every vertex. -/
def SubdividedDoubleStar : Prop :=
  ∃ (k : ℕ) (f : Fin 3 ⊕ (Fin k × Bool) ≃ V) (side : Fin k → Bool),
    let x := f (.inl 0)
    let z := f (.inl 1)
    let y := f (.inl 2)
    let forward := fun u v : V =>
      (u = x ∧ v = z) ∨ (u = z ∧ v = y) ∨
      ∃ i : Fin k, u = f (.inr (i, false)) ∧
        (v = (if side i then x else y) ∨ v = f (.inr (i, true)))
    ∀ u v, T.Adj u v ↔ forward u v ∨ forward v u

section SDS

/-- The `forward` relation of `SubdividedDoubleStar`, on indices. -/
def fw {k : ℕ} (side : Fin k → Bool) (a b : Fin 3 ⊕ (Fin k × Bool)) : Prop :=
  (a = .inl 0 ∧ b = .inl 1) ∨ (a = .inl 1 ∧ b = .inl 2) ∨
  ∃ i : Fin k, a = .inr (i, false) ∧
    (b = (if side i then .inl 0 else .inl 2) ∨ b = .inr (i, true))

lemma sds_index (h : SubdividedDoubleStar T) :
    ∃ (k : ℕ) (f : Fin 3 ⊕ (Fin k × Bool) ≃ V) (side : Fin k → Bool),
      ∀ a b, T.Adj (f a) (f b) ↔ fw side a b ∨ fw side b a := by
  obtain ⟨k, f, side, h⟩ := h
  refine ⟨k, f, side, fun a b => ?_⟩
  dsimp only at h
  rw [h]
  simp only [fw, eq_ite_iff, Equiv.apply_eq_iff_eq]

/-- Labels for the cut after Dominator plays `x` and `z`: the arms at `x` get
their own labels, and everything at `y` shares label `0`. -/
def labI {k : ℕ} (side : Fin k → Bool) : Fin 3 ⊕ (Fin k × Bool) → ℕ
  | .inl _ => 0
  | .inr (i, _) => if side i then i.val + 1 else 0

lemma labI_adj {k : ℕ} (side : Fin k → Bool) (a b : Fin 3 ⊕ (Fin k × Bool))
    (ha : a ≠ .inl 0 ∧ a ≠ .inl 1) (hb : b ≠ .inl 0 ∧ b ≠ .inl 1)
    (h : fw side a b ∨ fw side b a) : labI side a = labI side b := by
  rcases a with a | ⟨i, p⟩ <;> rcases b with b | ⟨j, q⟩
  · fin_cases a <;> fin_cases b <;> simp_all [fw]
  · fin_cases a <;> simp at ha
    cases hs : side j <;> simp_all [fw, labI]
  · fin_cases b <;> simp at hb
    cases hs : side i <;> simp_all [fw, labI]
  · simp [fw, eq_ite_iff] at h
    obtain ⟨-, rfl, -⟩ | ⟨-, rfl, -⟩ := h <;> rfl

lemma sds_upper [Fintype V] [DecidableEq V] {k : ℕ} (f : Fin 3 ⊕ (Fin k × Bool) ≃ V)
    (side : Fin k → Bool) (adj : ∀ a b, T.Adj (f a) (f b) ↔ fw side a b ∨ fw side b a) :
    CanFinish T (2*k+3) true ∅ := by
  have xz : T.Adj (f (.inl 0)) (f (.inl 1)) := (adj _ _).mpr (.inl (.inl ⟨rfl, rfl⟩))
  have zy : T.Adj (f (.inl 1)) (f (.inl 2)) :=
    (adj _ _).mpr (.inl (.inr (.inl ⟨rfl, rfl⟩)))
  apply dom_move T (2*k+2) ∅ (f (.inl 0))
  rw [show 2*k+2 = (2*k+1)+1 by omega, repeat_reply T _ (Set.notMem_empty _)]
  apply dom_move T (2*k) _ (f (.inl 1))
  set A := ∅ ∪ T.neighborSet (f (.inl 0)) ∪ T.neighborSet (f (.inl 1)) with hA
  let lab : V → ℕ := fun v => labI side (f.symm v)
  have hlab : ∀ a, lab (f a) = labI side a := fun a => by simp [lab]
  let R : Finset V := (Finset.univ.erase (f (.inl 0))).erase (f (.inl 1))
  have memR : ∀ a, f a ∈ R ↔ a ≠ .inl 0 ∧ a ≠ .inl 1 := fun a => by
    simp [R]
    tauto
  have card : Fintype.card V = 2*k+3 := by
    have := Fintype.card_congr f
    simp at this
    omega
  have hR : R.card = 2*k+1 := by
    have m : f (.inl 1) ∈ Finset.univ.erase (f (.inl 0)) := by
      simp
    simp only [R]
    rw [Finset.card_erase_of_mem m, Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ, card]
    omega
  have Ax : f (.inl 0) ∈ A := Or.inr xz.symm
  have Az : f (.inl 1) ∈ A := Or.inl (Or.inr xz)
  have Ay : f (.inl 2) ∈ A := Or.inr zy
  have notR : ∀ t, t ∉ R → t = f (.inl 0) ∨ t = f (.inl 1) := by
    intro t ht
    obtain ⟨a, rfl⟩ := f.surjective t
    rw [memR] at ht
    simp only [Equiv.apply_eq_iff_eq]
    tauto
  have inv : CutInv T lab (Finset.range (k+1)) R A := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro s _
      obtain ⟨a, rfl⟩ := f.surjective s
      rw [hlab, Finset.mem_range]
      rcases a with a | ⟨i, p⟩
      · simp [labI]
      · simp only [labI]
        split_ifs <;> omega
    · intro t ht
      rcases notR t ht with rfl | rfl
      · exact ⟨Ax, fun u hu => Or.inl (Or.inr hu)⟩
      · exact ⟨Az, fun u hu => Or.inr hu⟩
    · intro s hs t ast cond
      by_cases ht : t ∈ R
      · exfalso
        obtain ⟨a, rfl⟩ := f.surjective s
        obtain ⟨b, rfl⟩ := f.surjective t
        refine (cond.resolve_left (not_not.mpr ht)) ?_
        rw [hlab, hlab]
        exact (labI_adj side a b ((memR a).mp hs) ((memR b).mp ht) ((adj a b).mp ast)).symm
      · rcases notR t ht with rfl | rfl
        · exact Ax
        · exact Az
    · intro s hs
      obtain ⟨a, rfl⟩ := f.surjective s
      rcases a with a | ⟨i, p⟩
      · fin_cases a
        · exact absurd ((memR _).mp hs) (by simp)
        · exact absurd ((memR _).mp hs) (by simp)
        by_cases ex : ∃ i, side i = false
        · obtain ⟨i, hi⟩ := ex
          right
          refine ⟨f (.inr (i, false)), (memR _).mpr (by simp), (adj _ _).mpr ?_, ?_⟩
          · exact .inr (.inr (.inr ⟨i, rfl, .inl (by simp [hi])⟩))
          · simp [hlab, labI, hi]
        · push Not at ex
          left
          refine ⟨Ay, fun u hu => ?_⟩
          obtain ⟨b, rfl⟩ := f.surjective u
          have := (adj _ _).mp hu
          rcases b with b | ⟨j, q⟩
          · fin_cases b
            · simp [fw] at this
            · exact Az
            · simp [fw] at this
          · exfalso
            have hj := ex j
            simp_all [fw]
      · right
        refine ⟨f (.inr (i, !p)), (memR _).mpr (by simp), (adj _ _).mpr ?_, ?_⟩
        · cases p
          · exact .inl (.inr (.inr ⟨i, rfl, .inr rfl⟩))
          · exact .inr (.inr (.inr ⟨i, rfl, .inr rfl⟩))
        · simp [hlab, labI]
  have hp := pot_le lab (Finset.range (k+1)) R inv.lab_mem
  rw [hR] at hp
  exact extend_le T (show 2 * pot lab (Finset.range (k+1)) R ≤ 2*k by omega)
    (cut T lab _ _ R A inv rfl)

lemma stall {A : Set V} {b : ℕ} {w : V} (hw : w ∉ A)
    (sub : T.neighborSet w ⊆ A) (h : CanFinish T (b+1) false A) :
    CanFinish T b true A := by
  rw [CanFinish] at h
  have e := h.resolve_left (fun eq => hw (eq.symm ▸ Set.mem_univ w)) w (.inl hw)
  rwa [Set.union_eq_self_of_subset_right sub] at e

lemma packing {I : Type} [DecidableEq I] (p : I → V)
    (ind : ∀ i j, ¬ T.Adj (p i) (p j))
    (unique : ∀ v i j, T.Adj v (p i) → T.Adj v (p j) → i = j)
    (n : ℕ) (R : Finset I) (A : Set V) (free : ∀ i ∈ R, p i ∉ A)
    (win : CanFinish T (2*n) true A) : R.card ≤ n := by
  induction n generalizing R A with
  | zero =>
    rw [Nat.mul_zero, CanFinish] at win
    by_contra! h
    obtain ⟨i, hi⟩ := Finset.card_pos.mp h
    exact free i hi (win.symm ▸ Set.mem_univ _)
  | succ n ih =>
    by_contra! h
    obtain ⟨i, hi⟩ := Finset.card_pos.mp (show 0 < R.card by omega)
    rw [Nat.mul_succ, CanFinish] at win
    obtain ⟨v, _, s⟩ := win.resolve_left (fun e => free i hi (e.symm ▸ Set.mem_univ _))
    obtain ⟨j, hj, only⟩ : ∃ j ∈ R, ∀ l ∈ R, T.Adj v (p l) → l = j := by
      by_cases hit : ∃ j ∈ R, T.Adj v (p j)
      · obtain ⟨j,hj,a⟩ := hit
        exact ⟨j,hj,fun l _ b => unique v l j b a⟩
      exact ⟨i,hi,fun l hl a => False.elim (hit ⟨l,hl,a⟩)⟩
    have card := Finset.card_erase_of_mem hj
    have miss (l) (hl : l ∈ R.erase j) : p l ∉ A ∪ T.neighborSet v := by
      obtain ⟨ne, mem⟩ := Finset.mem_erase.mp hl
      exact fun e => e.elim (free l mem) (fun a => ne (only l mem a))
    obtain ⟨l,hl⟩ := Finset.card_pos.mp (show 0 < (R.erase j).card by omega)
    rw [CanFinish] at s
    have d := s.resolve_left (fun e => miss l hl (e.symm ▸ Set.mem_univ _)) (p l) (.inl (miss l hl))
    have := ih (R.erase j) ((A ∪ T.neighborSet v) ∪ T.neighborSet (p l)) (fun t ht e => e.elim (miss t ht) (ind l t)) d
    omega

/-- Staller's lower bound for a subdivided double star. -/
lemma tightMove {I : Type} [DecidableEq I] (p : I → V)
    (ind : ∀ i j, ¬ T.Adj (p i) (p j))
    (unique : ∀ v i j, T.Adj v (p i) → T.Adj v (p j) → i = j)
    (R : Finset I) (A : Set V) (free : ∀ i ∈ R, p i ∉ A)
    (win : CanFinish T (2*R.card) true A) (pos : 0 < R.card) :
    ∃ v i, i ∈ R ∧ T.Adj v (p i) ∧
      CanFinish T (2*(R.card-1)+1) false (A ∪ T.neighborSet v) := by
  obtain ⟨j,hj⟩ := Finset.card_pos.mp pos
  rw [show 2*R.card = 2*(R.card-1)+1+1 by omega, CanFinish] at win
  obtain ⟨v,_,s⟩ := win.resolve_left (fun e => free j hj (e.symm ▸ Set.mem_univ _))
  by_cases hit : ∃ i ∈ R, T.Adj v (p i)
  · obtain ⟨i,hi,a⟩ := hit
    exact ⟨v,i,hi,a,s⟩
  have miss (l) (hl : l ∈ R) : p l ∉ A ∪ T.neighborSet v :=
    fun e => e.elim (free l hl) (fun a => hit ⟨l,hl,a⟩)
  rw [CanFinish] at s
  have d := s.resolve_left (fun e => miss j hj (e.symm ▸ Set.mem_univ _)) (p j) (.inl (miss j hj))
  have := packing T p ind unique _ R ((A ∪ T.neighborSet v) ∪ T.neighborSet (p j)) (fun t ht e => e.elim (miss t ht) (ind j t)) d
  omega

lemma sds_lower [Fintype V] [DecidableEq V] {k : ℕ} (f : Fin 3 ⊕ (Fin k × Bool) ≃ V)
    (side : Fin k → Bool) (adj : ∀ a b, T.Adj (f a) (f b) ↔ fw side a b ∨ fw side b a) :
    ¬ CanFinish T (2*k+2) true ∅ := by
  classical
  let L (i : Fin k) := f (.inr (i,true))
  let M (i : Fin k) := f (.inr (i,false))
  let C (b : Bool) := f (if b then .inl 0 else .inl 2)
  let z := f (.inl 1)
  have leaf (v : V) (i) : T.Adj v (L i) ↔ v = M i := by
    obtain ⟨a,rfl⟩ := f.surjective v
    simp [L,M,adj,fw,apply_ite]
  have center (v : V) : T.Adj v z ↔ ∃ b, v = C b := by
    obtain ⟨a,rfl⟩ := f.surjective v
    simp [z,C,adj,fw,Bool.exists_bool,apply_ite,or_comm]
  have mid (i) (v : V) : T.Adj (M i) v ↔ v = C (side i) ∨ v = L i := by
    obtain ⟨a,rfl⟩ := f.surjective v
    simp [M,L,C,adj,fw,apply_ite]
  have mm (i j) : ¬ T.Adj (M i) (M j) := by simp [mid,M,C,L,apply_ite]
  have mc (i b) : T.Adj (M i) (C b) ↔ b = side i := by
    rw [mid]
    cases b <;> cases e : side i <;> simp [C,L]
  have li (i j) : ¬ T.Adj (L i) (L j) := by simp [leaf,L,M]
  have lu (v : V) (i j) (a : T.Adj v (L i)) (b : T.Adj v (L j)) : i = j := by
    simpa [M] using ((leaf v i).mp a).symm.trans ((leaf v j).mp b)
  let P : Option (Fin k) → V := fun o => o.elim z L
  have pi (i j) : ¬ T.Adj (P i) (P j) := by
    cases i <;> cases j <;> simp [P,Option.elim,leaf,center,z,C,L,M,apply_ite]
  have pu (v : V) (i j) (a : T.Adj v (P i)) (b : T.Adj v (P j)) : i = j := by
    cases i <;> cases j <;> simp [P,Option.elim,leaf,center] at *
    all_goals simp_all [C,M,apply_ite]
  let stuck (A : Set V) := ∃ i, M i ∉ A ∧ T.neighborSet (M i) ⊆ A
  let openSide (A : Set V) := ∃ b, C b ∉ A ∧ ∀ i, side i = b → M i ∉ A
  have post (R : Finset (Fin k)) (A : Set V) (free : ∀ i ∈ R, L i ∉ A)
      (state : stuck A ∨ openSide A) :
      ¬ CanFinish T (2*R.card+1) false A := by
    induction R using Finset.strongInductionOn generalizing A with
    | _ R ih =>
      intro s
      have ne : A ≠ Set.univ := by
        rintro rfl
        rcases state with ⟨i,h,_⟩ | ⟨b,h,_⟩ <;> exact h (Set.mem_univ _)
      by_cases pos : 0 < R.card
      swap
      · rw [show 2*R.card+1 = 1 by omega, CanFinish] at s
        obtain ⟨w,hw⟩ := not_forall.mp (show ¬ ∀ w, w ∈ A from
          fun h => ne (Set.eq_univ_of_forall h))
        have e := s.resolve_left ne w (.inl hw)
        rw [CanFinish] at e
        have t : w ∈ A ∪ T.neighborSet w := e.symm ▸ Set.mem_univ _
        exact T.loopless.irrefl w (t.resolve_left hw)
      obtain ⟨B,fb,sb,d⟩ : ∃ B : Set V, (∀ i ∈ R, L i ∉ B) ∧
          (stuck B ∨ openSide B ∨ ∀ i ∈ R, M i ∉ B) ∧ CanFinish T (2*R.card) true B := by
        rcases state with h | h
        · obtain ⟨i,u,t⟩ := h
          exact ⟨A,free,.inl ⟨i,u,t⟩,stall T u t s⟩
        by_cases hit : ∃ i ∈ R, M i ∈ A
        · obtain ⟨i,hi,m⟩ := hit
          exact ⟨A,free,.inr (.inl h),stall T (free i hi)
            (fun v a => (leaf v i).mp (SimpleGraph.Adj.symm a) ▸ m) s⟩
        obtain ⟨b,u,_⟩ := h
        rw [CanFinish] at s
        refine ⟨A ∪ T.neighborSet z, ?_, .inr (.inr ?_),
          s.resolve_left ne z (.inr ⟨C b, ((center _).mpr ⟨b,rfl⟩).symm,u⟩)⟩
        · exact fun i hi e => e.elim (free i hi) (by simp [leaf,z,M])
        · intro i hi e
          rcases e with a | a
          · exact hit ⟨i,hi,a⟩
          have := (center _).mp (SimpleGraph.Adj.symm a)
          simp [M,C,apply_ite] at this
      obtain ⟨v,i,hi,a,w⟩ := tightMove T L li lu R B fb d pos
      obtain rfl := (leaf v i).mp a
      rw [← Finset.card_erase_of_mem hi] at w
      refine ih _ (Finset.erase_ssubset hi) _ ?_ ?_ w
      · intro j hj e
        obtain ⟨neq,mem⟩ := Finset.mem_erase.mp hj
        exact e.elim (fb j mem) (fun a => neq (lu _ _ _ a ((leaf _ i).mpr rfl)))
      have trap (m : M i ∉ B) : stuck (B ∪ T.neighborSet (M i)) :=
        ⟨i,fun e => e.elim m (mm i i), Set.subset_union_right⟩
      rcases sb with ⟨j,u,t⟩ | ⟨b,u,t⟩ | allfree
      · exact .inl ⟨j,fun e => e.elim u (mm i j),t.trans Set.subset_union_left⟩
      · by_cases eq : side i = b
        · exact .inl (trap (t i eq))
        exact .inr ⟨b,fun e => e.elim u (fun a => eq ((mc i b).mp a).symm),
          fun j hj e => e.elim (t j hj) (mm i j)⟩
      exact .inl (trap (allfree i hi))
  have pre (R : Finset (Fin k)) (A : Set V) (free : ∀ i ∈ R, L i ∉ A)
      (mz : z ∉ A) (mf : ∀ i, M i ∉ A)
      (hist : ∀ b, C b ∈ A → ∃ i, side i = b ∧ T.neighborSet (M i) ⊆ A) :
      ¬ CanFinish T (2*(R.card+1)) true A := by
    induction R using Finset.strongInductionOn generalizing A with
    | _ R ih =>
      intro d
      let U := insert (none : Option (Fin k)) (R.image some)
      have card : U.card = R.card+1 := by
        simp [U,Finset.card_image_of_injective _ (show Function.Injective (@some (Fin k)) from fun _ _ e => Option.some.inj e)]
      have uf : ∀ i ∈ U, P i ∉ A := by
        rintro (_ | i) hi
        · exact mz
        · exact free i (by simpa [U] using hi)
      rw [← card] at d
      obtain ⟨v,o,ho,a,s⟩ := tightMove T P pi pu U A uf d (by omega)
      rw [card,Nat.add_sub_cancel] at s
      cases o with
      | none =>
        obtain ⟨b,rfl⟩ := (center v).mp a
        refine post R _ ?_ ?_ s
        · intro i hi e
          exact e.elim (free i hi) (by cases b <;> simp [leaf,C,M])
        have keep (i) (eq : side i = !b) : M i ∉ A ∪ T.neighborSet (C b) := by
          intro e
          have h := (mc i b).mp (SimpleGraph.Adj.symm (e.resolve_left (mf i)))
          rw [eq] at h
          cases b <;> contradiction
        by_cases u : C (!b) ∈ A
        · obtain ⟨i,eq,t⟩ := hist _ u
          exact .inl ⟨i,keep i eq,t.trans Set.subset_union_left⟩
        exact .inr ⟨!b,fun e => e.elim u (by cases b <;> simp [C,adj,fw]),keep⟩
      | some i =>
        have hi : i ∈ R := by simpa [U] using ho
        obtain rfl := (leaf v i).mp a
        have w := (repeat_reply T _ (mf i)).mp s
        rw [← Finset.card_erase_add_one hi] at w
        refine ih _ (Finset.erase_ssubset hi) _ ?_ ?_ ?_ ?_ w
        · intro j hj e
          obtain ⟨neq,mem⟩ := Finset.mem_erase.mp hj
          exact e.elim (free j mem) (fun a => neq (lu _ _ _ a ((leaf _ i).mpr rfl)))
        · intro e
          have := (center _).mp (e.resolve_left mz)
          simp [C,M,apply_ite] at this
        · exact fun j e => e.elim (mf j) (mm i j)
        · rintro b (h|h)
          · obtain ⟨j,eq,t⟩ := hist b h
            exact ⟨j,eq,t.trans Set.subset_union_left⟩
          exact ⟨i,((mc i b).mp h).symm,Set.subset_union_right⟩
  simpa [Nat.mul_add] using pre Finset.univ ∅ (by simp) (by simp) (by simp) (by simp)

/-- Lemma 7: every subdivided double star attains equality. -/
theorem sds_value [Fintype V] (h : SubdividedDoubleStar T) :
    LLValue T (Fintype.card V) := by
  classical
  obtain ⟨k, f, side, adj⟩ := sds_index T h
  have card : Fintype.card V = 2*k+3 := by
    have := Fintype.card_congr f
    simp at this
    omega
  rw [card]
  refine ⟨sds_upper T f side adj, fun b hb => ?_⟩
  by_contra lt
  exact sds_lower T f side adj (extend_le T (show b ≤ 2*k+2 by omega) hb)

end SDS

/-- For any partition respecting the surviving edges, precisely one block
has odd size. In particular the blocks can be the connected components. -/
lemma edge_parity [Fintype V] [DecidableEq V]
    (h : LLValue T (Fintype.card V)) (nb : ∀ s, ∃ t, T.Adj s t)
    {x y : V} (xy : T.Adj x y) (lab : V → ℕ) (L : Finset ℕ)
    (R : Finset V) (rem : R = (Finset.univ.erase x).erase y)
    (mem : ∀ s ∈ R, lab s ∈ L)
    (same : ∀ s ∈ R, ∀ t ∈ R, T.Adj s t → lab t = lab s) :
    (∑ i ∈ L, (R.filter (fun s => lab s = i)).card % 2) = 1 := by
  let A := ((∅ : Set V) ∪ T.neighborSet x) ∪ T.neighborSet y
  have out (t) (ht : t ∉ R) : Dead T A t := by
    have e : t = y ∨ t = x := by
      by_cases eq : t = y
      · exact .inl eq
      exact .inr (by by_contra ne; exact ht (by simp [rem,eq,ne]))
    rcases e with rfl | rfl
    · exact ⟨.inl (.inr xy),Set.subset_union_right⟩
    · exact ⟨.inr xy.symm,fun _ a => .inl (.inr a)⟩
  have inv : CutInv T lab L R A := by
    refine ⟨mem,out,?_,?_⟩
    · intro s hs t a e
      exact (out t (fun ht => e.elim (fun u => u ht) (fun u => u (same s hs t ht a)))).1
    intro s hs
    by_cases p : ∃ t ∈ R, T.Adj s t
    · obtain ⟨t,ht,a⟩ := p
      exact .inr ⟨t,ht,a,same s hs t ht a⟩
    have d (t) (a : T.Adj s t) := out t (fun ht => p ⟨t,ht,a⟩)
    obtain ⟨t,a⟩ := nb s
    exact .inl ⟨(d t a).2 a.symm,fun u b => (d u b).1⟩
  have bound : Fintype.card V ≤ 2 * pot lab L R + 3 := by
    apply h.2
    apply dom_move T _ _ x
    apply (repeat_reply T _ (Set.notMem_empty x)).mpr
    exact dom_move T _ _ y (cut T lab L _ R A inv rfl)
  have count : 2 * pot lab L R +
      (∑ i ∈ L, (R.filter (fun s => lab s = i)).card % 2) = R.card := by
    unfold pot
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact (Finset.sum_congr rfl (fun i _ => Nat.div_add_mod
      (R.filter (fun s => lab s = i)).card 2)).trans
      (Finset.card_eq_sum_card_fiberwise mem).symm
  have uy : y ∈ Finset.univ.erase x := Finset.mem_erase.mpr ⟨xy.ne.symm,Finset.mem_univ _⟩
  have size : R.card + 2 = Fintype.card V := by
    rw [rem, show 2 = 1+1 by rfl, ← Nat.add_assoc, Finset.card_erase_add_one uy,
      Finset.card_erase_add_one (Finset.mem_univ _), Finset.card_univ]
  obtain ⟨k,hk⟩ := odd_value T h (by omega)
  omega

open scoped Classical in
lemma odd_components [Fintype V] [DecidableEq V] (hT : T.IsTree)
    (h : LLValue T (Fintype.card V)) {x y : V} (xy : T.Adj x y)
    (R : Finset V) (rem : R = (Finset.univ.erase x).erase y) :
    let G := T.induce (↑R : Set V)
    letI := Fintype.ofFinite G.ConnectedComponent
    (∑ c : G.ConnectedComponent,
      (R.filter (fun v => ∃ hv : v ∈ R, G.connectedComponentMk ⟨v,hv⟩ = c)).card % 2) = 1 := by
  classical
  letI : Nontrivial V := ⟨x,y,xy.ne⟩
  let G := T.induce (↑R : Set V)
  letI := Fintype.ofFinite G.ConnectedComponent
  let enc := Fintype.equivFin G.ConnectedComponent
  let code (c : G.ConnectedComponent) := (enc c).val
  have inj : Function.Injective code := fun _ _ e => enc.injective (Fin.ext e)
  let lab (v : V) := if hv : v ∈ R then code (G.connectedComponentMk ⟨v,hv⟩) else 0
  have p := edge_parity T h hT.connected.preconnected.exists_adj_of_nontrivial xy lab
    (Finset.univ.image code) R rem (by
      intro v hv
      exact Finset.mem_image.mpr ⟨G.connectedComponentMk ⟨v,hv⟩,Finset.mem_univ _,
        by simp [lab,hv]⟩) (by
      intro v hv w hw a
      simp only [lab,dif_pos hv,dif_pos hw]
      exact congrArg code (SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj
        (show G.Adj ⟨w,hw⟩ ⟨v,hv⟩ from a.symm)))
  rw [Finset.sum_image inj.injOn] at p
  refine Eq.trans (Finset.sum_congr rfl ?_) p
  intro c _
  have eq : R.filter (fun v => ∃ hv : v ∈ R, G.connectedComponentMk ⟨v,hv⟩ = c) =
      R.filter (fun v => lab v = code c) := by
    apply Finset.filter_congr
    intro v hv
    simp [lab,hv,inj.eq_iff]
  exact congrArg (fun S : Finset V => S.card % 2) eq

section Sides
open SimpleGraph
open scoped Classical

def Side (x y v : V) : Prop :=
  (T.deleteEdges {s(x,y)}).Reachable y v

lemma side_self (x y : V) : Side T x y y := Reachable.rfl

lemma side_out (ht : T.IsTree) {x y : V} (a : T.Adj x y) : ¬ Side T x y x :=
  fun r => isBridge_iff.mp (isAcyclic_iff_forall_isBridge.mp ht.isAcyclic
    (show s(x,y) ∈ T.edgeSet from a)) r.symm

lemma side_step {x y u v : V} (a : T.Adj u v) (e : s(u,v) ≠ s(x,y)) :
    Side T x y u ↔ Side T x y v := by
  have b : (T.deleteEdges {s(x,y)}).Adj u v :=
    deleteEdges_adj.mpr ⟨a, e⟩
  exact ⟨fun r => r.trans b.reachable, fun r => r.trans b.symm.reachable⟩

lemma propagate (ht : T.IsTree) (P : V → Prop) (x : V) (hx : P x)
    (step : ∀ u v, T.Adj u v → P u → P v) (v : V) : P v := by
  obtain ⟨w⟩ := ht.connected.preconnected v x
  induction w with
  | nil => exact hx
  | cons a _ ih => exact step _ _ a.symm (ih hx)

lemma opposite (ht : T.IsTree) {x y : V} (a : T.Adj x y) (v : V) :
    Side T x y v ↔ ¬ Side T y x v := by
  have l : Side T x y x ↔ ¬ Side T y x x := iff_of_false
    (side_out T ht a) (not_not.mpr (side_self T y x))
  have r : Side T x y y ↔ ¬ Side T y x y := iff_of_true
    (side_self T x y) (side_out T ht a.symm)
  refine propagate T ht (fun w => Side T x y w ↔ ¬ Side T y x w) x l ?_ v
  intro u w b ih
  by_cases e : s(u,w) = s(x,y)
  · rcases Sym2.eq_iff.mp e with ⟨_,rfl⟩ | ⟨_,rfl⟩
    · exact r
    · exact l
  rw [← side_step T b e, ← side_step T b (show s(u,w) ≠ s(y,x) by
    exact fun h => e (h.trans Sym2.eq_swap))]
  exact ih

lemma unique_side (ht : T.IsTree) (x v : V) (ne : v ≠ x) :
    ∃! y, T.Adj x y ∧ Side T x y v := by
  revert ne
  refine propagate T ht (fun w => w ≠ x → ∃! y, T.Adj x y ∧ Side T x y w)
    x (fun h => (h rfl).elim) ?_ v
  intro u w a ih hw
  by_cases hu : u = x
  · subst u
    refine ⟨w,⟨a,side_self T x w⟩,?_⟩
    rintro y ⟨b,h⟩
    by_contra ne
    exact side_out T ht b ((side_step T a (by simp [Ne.symm ne,hw])).mpr h)
  have eq (y : V) := side_step T (x := x) (y := y) a
    (by simp [hu,hw])
  simp_rw [← eq]
  exact ih hu

variable [Fintype V]

noncomputable def branch (x y : V) : Finset V :=
  Finset.univ.filter (Side T x y)

lemma branch_mem (x y v : V) : v ∈ branch T x y ↔ Side T x y v := by
  simp [branch]

lemma branch_sum (ht : T.IsTree) (x : V) :
    (∑ y ∈ Finset.univ.filter (T.Adj x), (branch T x y).card) + 1 =
      Fintype.card V := by
  let N := Finset.univ.filter (T.Adj x)
  have adj {y} (hy : y ∈ N) := (Finset.mem_filter.mp hy).2
  have eq : N.biUnion (branch T x) = Finset.univ.erase x := by
    ext v
    simp only [Finset.mem_biUnion,branch_mem,Finset.mem_erase,Finset.mem_univ,and_true]
    constructor
    · rintro ⟨y,hy,h⟩ rfl
      exact side_out T ht (adj hy) h
    intro ne
    obtain ⟨y,⟨a,h⟩,_⟩ := unique_side T ht x v ne
    exact ⟨y,Finset.mem_filter.mpr ⟨Finset.mem_univ _,a⟩,h⟩
  have dis : (N : Set V).PairwiseDisjoint (branch T x) := by
    intro y hy z hz ne
    apply Finset.disjoint_left.mpr
    intro v vy vz
    have sy := (branch_mem T x y v).mp vy
    have sz := (branch_mem T x z v).mp vz
    have vx : v ≠ x := by rintro rfl; exact side_out T ht (adj hy) sy
    exact ne ((unique_side T ht x v vx).unique ⟨adj hy,sy⟩ ⟨adj hz,sz⟩)
  rw [← Finset.card_biUnion dis,eq,Finset.card_erase_add_one (Finset.mem_univ _),
    Finset.card_univ]

lemma branch_pair (ht : T.IsTree) {x y : V} (a : T.Adj x y) :
    (branch T x y).card + (branch T y x).card = Fintype.card V := by
  have eq : branch T x y = Finset.univ.filter (fun v => ¬ Side T y x v) := by
    ext v
    simp [branch_mem,opposite T ht a]
  rw [eq, Nat.add_comm]
  exact Finset.card_filter_add_card_filter_not (s := Finset.univ) (Side T y x)

lemma side_split (ht : T.IsTree) {x y : V} (a : T.Adj x y) :
    branch T y x = insert x
      (((Finset.univ.filter (T.Adj x)).erase y).biUnion (branch T x)) := by
  ext v
  rw [branch_mem,Finset.mem_insert,Finset.mem_biUnion]
  constructor
  · intro h
    by_cases e : v = x
    · exact .inl e
    obtain ⟨z,⟨b,r⟩,_⟩ := unique_side T ht x v e
    have ne : z ≠ y := by
      rintro rfl
      exact (opposite T ht a v).mp r h
    exact .inr ⟨z,Finset.mem_erase.mpr ⟨ne,Finset.mem_filter.mpr
      ⟨Finset.mem_univ _,b⟩⟩,(branch_mem T x z v).mpr r⟩
  rintro (eq | ⟨z,hz,r⟩)
  · subst v
    exact side_self T y x
  obtain ⟨ne,m⟩ := Finset.mem_erase.mp hz
  have b := (Finset.mem_filter.mp m).2
  have s := (branch_mem T x z v).mp r
  have vx : v ≠ x := by rintro rfl; exact side_out T ht b s
  by_contra h
  exact ne ((unique_side T ht x v vx).unique ⟨b,s⟩ ⟨a,(opposite T ht a v).mpr h⟩)

end Sides

section Struct
open SimpleGraph
open scoped Classical

/-- A tree has no triangle. -/
lemma no_triangle (ht : T.IsTree) {a b c : V} (ab : T.Adj a b) (bc : T.Adj b c)
    (ca : T.Adj c a) : False := by
  have s1 : Side T a b c := (side_step T bc (by
    intro e
    rcases Sym2.eq_iff.mp e with ⟨h1, _⟩ | ⟨_, h2⟩
    · exact ab.ne h1.symm
    · exact ca.ne h2)).mp (side_self T a b)
  have s2 : Side T a b a := (side_step T ca (by
    intro e
    rcases Sym2.eq_iff.mp e with ⟨_, h2⟩ | ⟨h1, _⟩
    · exact ab.ne h2
    · exact bc.ne h1.symm)).mp s1
  exact side_out T ht ab s2

/-- A tree has no four-cycle. -/
lemma no_square (ht : T.IsTree) {a b c d : V} (ab : T.Adj a b) (bc : T.Adj b c)
    (cd : T.Adj c d) (da : T.Adj d a) (ac : a ≠ c) (bd : b ≠ d) : False := by
  have s1 : Side T a b c := (side_step T bc (by
    intro e
    rcases Sym2.eq_iff.mp e with ⟨h1, _⟩ | ⟨_, h2⟩
    · exact ab.ne h1.symm
    · exact ac h2.symm)).mp (side_self T a b)
  have s2 : Side T a b d := (side_step T cd (by
    intro e
    rcases Sym2.eq_iff.mp e with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact ac h1.symm
    · exact bc.ne h1.symm)).mp s1
  have s3 : Side T a b a := (side_step T da (by
    intro e
    rcases Sym2.eq_iff.mp e with ⟨_, h2⟩ | ⟨h1, _⟩
    · exact ab.ne h2
    · exact bd h1.symm)).mp s2
  exact side_out T ht ab s3

/-- The subdivision structure: `M` is the set of midpoints. -/
structure Subdiv (M : Set V) : Prop where
  bip : ∀ u v, T.Adj u v → (u ∈ M ↔ v ∉ M)
  deg2 : ∀ m ∈ M, ∃ a b, a ≠ b ∧ ∀ w, T.Adj m w ↔ w = a ∨ w = b

variable [Fintype V]

/-- Indicator that the branch from `v` through `y` has odd order. -/
noncomputable def oddInd (v y : V) : ℕ := if Odd (branch T v y).card then 1 else 0

/-- Number of odd branches at `v`. -/
noncomputable def oddCount (v : V) : ℕ := ∑ y ∈ Finset.univ.filter (T.Adj v), oddInd T v y

lemma oddInd_eq (v y : V) : oddInd T v y = (branch T v y).card % 2 := by
  unfold oddInd
  split_ifs with h
  · exact (Nat.odd_iff.mp h).symm
  · exact (Nat.even_iff.mp (Nat.not_odd_iff_even.mp h)).symm

lemma oddCount_even (ht : T.IsTree) (hodd : Odd (Fintype.card V)) (v : V) :
    Even (oddCount T v) := by
  have hs := branch_sum T ht v
  have e : oddCount T v % 2 = (∑ y ∈ Finset.univ.filter (T.Adj v), (branch T v y).card) % 2 := by
    unfold oddCount
    simp only [oddInd_eq]
    exact (Finset.sum_nat_mod _ _ _).symm
  obtain ⟨k, hk⟩ := hodd
  rw [Nat.even_iff, e]
  omega

lemma oddInd_pair (ht : T.IsTree) (hodd : Odd (Fintype.card V)) {x y : V} (a : T.Adj x y) :
    oddInd T x y + oddInd T y x = 1 := by
  have := branch_pair T ht a
  rw [oddInd_eq, oddInd_eq]
  obtain ⟨k, hk⟩ := hodd
  omega

/-- The neighbour of `{x, y}` through which a remaining vertex is reached. -/
noncomputable def first [Nonempty V] (x y s : V) : V :=
  if Side T x y s then Classical.epsilon (fun z => T.Adj y z ∧ Side T y z s)
  else Classical.epsilon (fun z => T.Adj x z ∧ Side T x z s)

lemma first_spec [Nonempty V] (ht : T.IsTree) {x y : V} (a : T.Adj x y) {s : V}
    (sx : s ≠ x) (sy : s ≠ y) :
    (Side T x y s → T.Adj y (first T x y s) ∧ Side T y (first T x y s) s) ∧
    (¬ Side T x y s → T.Adj x (first T x y s) ∧ Side T x (first T x y s) s) := by
  constructor
  · intro h
    rw [first, if_pos h]
    exact Classical.epsilon_spec (unique_side T ht y s sy).exists
  · intro h
    rw [first, if_neg h]
    exact Classical.epsilon_spec (unique_side T ht x s sx).exists

lemma first_eq [Nonempty V] (ht : T.IsTree) {x y : V} (a : T.Adj x y) {s z : V}
    (sx : s ≠ x) (sy : s ≠ y) :
    ((Side T x y s ∧ T.Adj y z ∧ Side T y z s) ∨ (¬ Side T x y s ∧ T.Adj x z ∧ Side T x z s)) →
      first T x y s = z := by
  have sp := first_spec T ht a sx sy
  rintro (⟨h, hz⟩ | ⟨h, hz⟩)
  · exact (unique_side T ht y s sy).unique (sp.1 h) hz
  · exact (unique_side T ht x s sx).unique (sp.2 h) hz

/-- Lemma 3, counting form: across every edge the odd counts add to two. -/
lemma oddCount_edge (ht : T.IsTree) (h : LLValue T (Fintype.card V))
    (hn : 2 ≤ Fintype.card V) {x y : V} (a : T.Adj x y) :
    oddCount T x + oddCount T y = 2 := by
  have : Nonempty V := ⟨x⟩
  have hodd := odd_value T h hn
  have nb : ∀ s, ∃ t, T.Adj s t := by
    have : Nontrivial V := ⟨x, y, a.ne⟩
    exact ht.connected.preconnected.exists_adj_of_nontrivial
  set Nx := (Finset.univ.filter (T.Adj x)).erase y with hNx
  set Ny := (Finset.univ.filter (T.Adj y)).erase x with hNy
  have mNx : ∀ z, z ∈ Nx ↔ z ≠ y ∧ T.Adj x z := fun z => by simp [hNx]
  have mNy : ∀ z, z ∈ Ny ↔ z ≠ x ∧ T.Adj y z := fun z => by simp [hNy]
  have splitx : oddCount T x = oddInd T x y + ∑ z ∈ Nx, oddInd T x z := by
    unfold oddCount
    rw [hNx, Finset.add_sum_erase _ _ (by simpa using a)]
  have splity : oddCount T y = oddInd T y x + ∑ z ∈ Ny, oddInd T y z := by
    unfold oddCount
    rw [hNy, Finset.add_sum_erase _ _ (by simpa using a.symm)]
  -- the labelling for `edge_parity`
  let enc : V → ℕ := fun v => (Fintype.equivFin V v).val
  have inj : Function.Injective enc := fun u v e =>
    (Fintype.equivFin V).injective (Fin.ext e)
  let R : Finset V := (Finset.univ.erase x).erase y
  have mR : ∀ s, s ∈ R ↔ s ≠ y ∧ s ≠ x := fun s => by simp [R]
  let lab : V → ℕ := fun s => enc (first T x y s)
  have disj : Disjoint Nx Ny := by
    rw [Finset.disjoint_left]
    intro z zx zy
    exact no_triangle T ht a ((mNy z).mp zy).2 ((mNx z).mp zx).2.symm
  have fx : ∀ z ∈ Nx, R.filter (fun s => first T x y s = z) = branch T x z := by
    intro z hz
    obtain ⟨zy, xz⟩ := (mNx z).mp hz
    ext s
    rw [Finset.mem_filter, branch_mem, mR]
    constructor
    · rintro ⟨⟨sy, sx⟩, e⟩
      have sp := first_spec T ht a sx sy
      by_cases hs : Side T x y s
      · exact absurd (e ▸ (sp.1 hs).1) fun yz => no_triangle T ht a yz xz.symm
      · exact e ▸ (sp.2 hs).2
    · intro hs
      have sx : s ≠ x := by rintro rfl; exact side_out T ht xz hs
      have sy : s ≠ y := by
        rintro rfl
        exact zy ((unique_side T ht x s a.ne.symm).unique ⟨xz, hs⟩ ⟨a, side_self T x s⟩)
      have nh : ¬ Side T x y s := fun h' =>
        zy ((unique_side T ht x s sx).unique ⟨xz, hs⟩ ⟨a, h'⟩)
      exact ⟨⟨sy, sx⟩, first_eq T ht a sx sy (.inr ⟨nh, xz, hs⟩)⟩
  have fy : ∀ z ∈ Ny, R.filter (fun s => first T x y s = z) = branch T y z := by
    intro z hz
    obtain ⟨zx, yz⟩ := (mNy z).mp hz
    ext s
    rw [Finset.mem_filter, branch_mem, mR]
    constructor
    · rintro ⟨⟨sy, sx⟩, e⟩
      have sp := first_spec T ht a sx sy
      by_cases hs : Side T x y s
      · exact e ▸ (sp.1 hs).2
      · exact absurd (e ▸ (sp.2 hs).1) fun xz => no_triangle T ht a yz xz.symm
    · intro hs
      have sy : s ≠ y := by rintro rfl; exact side_out T ht yz hs
      have sx : s ≠ x := by
        rintro rfl
        exact zx ((unique_side T ht y s a.ne).unique ⟨yz, hs⟩ ⟨a.symm, side_self T y s⟩)
      have h' : Side T x y s := by
        rw [opposite T ht a]
        intro h''
        exact zx ((unique_side T ht y s sy).unique ⟨yz, hs⟩ ⟨a.symm, h''⟩)
      exact ⟨⟨sy, sx⟩, first_eq T ht a sx sy (.inl ⟨h', yz, hs⟩)⟩
  have mem : ∀ s ∈ R, lab s ∈ (Nx ∪ Ny).image enc := by
    intro s hs
    obtain ⟨sy, sx⟩ := (mR s).mp hs
    have sp := first_spec T ht a sx sy
    refine Finset.mem_image.mpr ⟨first T x y s, ?_, rfl⟩
    by_cases h' : Side T x y s
    · refine Finset.mem_union_right _ ((mNy _).mpr ⟨?_, (sp.1 h').1⟩)
      intro e
      exact (opposite T ht a s).mp h' (e ▸ (sp.1 h').2)
    · refine Finset.mem_union_left _ ((mNx _).mpr ⟨?_, (sp.2 h').1⟩)
      intro e
      exact h' (e ▸ (sp.2 h').2)
  have same : ∀ s ∈ R, ∀ t ∈ R, T.Adj s t → lab t = lab s := by
    intro s hs t htR st
    obtain ⟨sy, sx⟩ := (mR s).mp hs
    obtain ⟨ty, tx⟩ := (mR t).mp htR
    have spS := first_spec T ht a sx sy
    have e0 : s(s, t) ≠ s(x, y) := by
      intro e
      rcases Sym2.eq_iff.mp e with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact sx h1
      · exact sy h1
    have side_iff := side_step T (x := x) (y := y) st e0
    show enc (first T x y t) = enc (first T x y s)
    congr 1
    by_cases hS : Side T x y s
    · obtain ⟨yz, zs⟩ := spS.1 hS
      apply first_eq T ht a tx ty (.inl ⟨side_iff.mp hS, yz, ?_⟩)
      refine (side_step T st ?_).mp zs
      intro e
      rcases Sym2.eq_iff.mp e with ⟨h1, _⟩ | ⟨_, h2⟩
      · exact sy h1
      · exact ty h2
    · obtain ⟨xz, zs⟩ := spS.2 hS
      apply first_eq T ht a tx ty (.inr ⟨fun h' => hS (side_iff.mpr h'), xz, ?_⟩)
      refine (side_step T st ?_).mp zs
      intro e
      rcases Sym2.eq_iff.mp e with ⟨h1, _⟩ | ⟨_, h2⟩
      · exact sx h1
      · exact tx h2
  have par := edge_parity T h nb a lab ((Nx ∪ Ny).image enc) R rfl mem same
  rw [Finset.sum_image (fun u _ v _ e => inj e), Finset.sum_union disj] at par
  have px : ∑ z ∈ Nx, (R.filter (fun s => lab s = enc z)).card % 2 =
      ∑ z ∈ Nx, oddInd T x z := by
    apply Finset.sum_congr rfl
    intro z hz
    rw [oddInd_eq, ← fx z hz]
    congr 2
    ext s
    simp only [Finset.mem_filter, lab, inj.eq_iff]
  have py : ∑ z ∈ Ny, (R.filter (fun s => lab s = enc z)).card % 2 =
      ∑ z ∈ Ny, oddInd T y z := by
    apply Finset.sum_congr rfl
    intro z hz
    rw [oddInd_eq, ← fy z hz]
    congr 2
    ext s
    simp only [Finset.mem_filter, lab, inj.eq_iff]
  rw [px, py] at par
  have pr := oddInd_pair T ht hodd a
  omega

/-- Lemma 3: an equality tree is a once-subdivided tree. -/
theorem subdiv_of_value (ht : T.IsTree) (h : LLValue T (Fintype.card V))
    (hn : 2 ≤ Fintype.card V) : Subdiv T {v | oddCount T v ≠ 0} := by
  have hodd := odd_value T h hn
  have ev := oddCount_even T ht hodd
  have pair : ∀ u v, T.Adj u v → (oddCount T u = 0 ∧ oddCount T v = 2) ∨
      (oddCount T u = 2 ∧ oddCount T v = 0) := by
    intro u v a
    have e := oddCount_edge T ht h hn a
    obtain ⟨i, hi⟩ := ev u
    obtain ⟨j, hj⟩ := ev v
    omega
  refine ⟨fun u v a => ?_, fun m hm => ?_⟩
  · simp only [Set.mem_setOf_eq]
    rcases pair u v a with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
  · simp only [Set.mem_setOf_eq] at hm
    have : Nonempty V := ⟨m⟩
    -- every branch at `m` is odd
    have allodd : ∀ u, T.Adj m u → oddInd T m u = 1 := by
      intro u a
      have hu : oddCount T u = 0 := by
        rcases pair m u a with ⟨h1, _⟩ | ⟨_, h2⟩
        · exact absurd h1 hm
        · exact h2
      have zero : oddInd T u m = 0 := by
        unfold oddCount at hu
        exact (Finset.sum_eq_zero_iff.mp hu) m (by simpa using a.symm)
      have := oddInd_pair T ht hodd a
      omega
    obtain ⟨u, a⟩ : ∃ u, T.Adj m u := by
      by_contra no
      push Not at no
      exact hm (by unfold oddCount; simp [no])
    have two : oddCount T m = 2 := by
      rcases pair m u a with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact absurd h1 hm
      · exact h1
    have card : (Finset.univ.filter (T.Adj m)).card = 2 := by
      rw [← two]
      unfold oddCount
      rw [Finset.card_eq_sum_ones]
      apply Finset.sum_congr rfl
      intro y hy
      exact (allodd y (by simpa using hy)).symm
    obtain ⟨p, q, pq, e⟩ := Finset.card_eq_two.mp card
    refine ⟨p, q, pq, fun w => ?_⟩
    have := congrArg (w ∈ ·) e
    simpa using this
end Struct

section Pendant

/-- `x - m - ℓ` is a pendant path: `ℓ` is a leaf whose only neighbour `m` has
neighbours exactly `ℓ` and `x`. -/
structure Pendant (ℓ m x : V) : Prop where
  leaf : ∀ w, T.Adj ℓ w ↔ w = m
  mid : ∀ w, T.Adj m w ↔ w = ℓ ∨ w = x
  ne : x ≠ ℓ

/-- The vertices other than `ℓ` and `m`. -/
def Rest (ℓ m : V) : Set V := {v | v ≠ ℓ ∧ v ≠ m}

variable {T} {ℓ m x : V}

/-- Coverage in the smaller game is contained in the real coverage. -/
def Rel (A' : Set (Rest ℓ m)) (A : Set V) : Prop := ∀ w : Rest ℓ m, w ∈ A' → (w : V) ∈ A

lemma Rel.mono {A' : Set (Rest ℓ m)} {A B : Set V} (r : Rel A' A) (h : A ⊆ B) : Rel A' B :=
  fun w hw => h (r w hw)

lemma Rel.step {A' : Set (Rest ℓ m)} {A : Set V} (r : Rel A' A) (v : Rest ℓ m) :
    Rel (A' ∪ (T.induce (Rest ℓ m)).neighborSet v) (A ∪ T.neighborSet v) := by
  rintro w (hw | hw)
  · exact Or.inl (r w hw)
  · exact Or.inr hw

lemma Rel.univ {A : Set V} (r : Rel (Set.univ : Set (Rest ℓ m)) A) (hℓ : ℓ ∈ A) (hm : m ∈ A) :
    A = Set.univ := by
  apply Set.eq_univ_of_forall
  intro v
  by_cases a : v = ℓ
  · exact a ▸ hℓ
  by_cases b : v = m
  · exact b ▸ hm
  exact r ⟨v, a, b⟩ (Set.mem_univ _)

/-- Once the pendant is finished, the real game is no longer than the smaller one. -/
lemma pend_done (P : Pendant T ℓ m x) (b : ℕ) :
    ∀ (p : Bool) (A' : Set (Rest ℓ m)) (A : Set V), Rel A' A → m ∈ A → ℓ ∈ A → x ∈ A →
      CanFinish (T.induce (Rest ℓ m)) b p A' → CanFinish T b p A := by
  induction b with
  | zero =>
    intro p A' A r hm hl hx h
    rw [CanFinish] at h ⊢
    subst h
    exact r.univ hl hm
  | succ b ih =>
    intro p A' A r hm hl hx h
    cases p
    · rw [CanFinish] at h ⊢
      rcases h with h | h
      · subst h
        exact Or.inl (r.univ hl hm)
      right
      intro v hv
      have vl : v ≠ ℓ := by
        rintro rfl
        rcases hv with hv | ⟨w, a, hw⟩
        · exact hv hl
        · exact hw ((P.leaf w).mp a ▸ hm)
      have vm : v ≠ m := by
        rintro rfl
        rcases hv with hv | ⟨w, a, hw⟩
        · exact hv hm
        · rcases (P.mid w).mp a with rfl | rfl
          · exact hw hl
          · exact hw hx
      have lg : Legal (T.induce (Rest ℓ m)) A' ⟨v, vl, vm⟩ := by
        rcases hv with hv | ⟨w, a, hw⟩
        · exact Or.inl fun e => hv (r _ e)
        · have wl : w ≠ ℓ := by rintro rfl; exact hw hl
          have wm : w ≠ m := by rintro rfl; exact hw hm
          exact Or.inr ⟨⟨w, wl, wm⟩, a, fun e => hw (r _ e)⟩
      exact ih _ _ _ (r.step ⟨v, vl, vm⟩) (Or.inl hm) (Or.inl hl) (Or.inl hx) (h _ lg)
    · rw [CanFinish] at h
      rcases h with h | ⟨v, _, h⟩
      · subst h
        rw [r.univ hl hm]
        exact complete T _ _
      exact dom_move T b A v
        (ih _ _ _ (r.step v) (Or.inl hm) (Or.inl hl) (Or.inl hx) h)

/-- If everything outside the pendant is covered, Staller-start play ends within
one Dominator turn. -/
lemma pend_end (P : Pendant T ℓ m x) {A : Set V} (h : ∀ v, v ≠ ℓ → v ≠ m → v ∈ A) :
    CanFinish T 2 false A := by
  rw [CanFinish]
  right
  intro v hv
  have hx : x ∈ A := h x P.ne (fun e => T.loopless.irrefl m (e ▸ (P.mid x).mpr (Or.inr rfl)))
  -- after Staller's move `v`, Dominator plays `ℓ` if `v = m` and `m` otherwise
  by_cases vm : v = m
  · subst vm
    refine dom_move T 0 _ ℓ ?_
    rw [CanFinish]
    apply Set.eq_univ_of_forall
    intro t
    by_cases a : t = ℓ
    · exact Or.inl (Or.inr ((P.mid t).mpr (Or.inl a)))
    by_cases b : t = v
    · exact Or.inr ((P.leaf t).mpr b)
    exact Or.inl (Or.inl (h t a b))
  · have mB : m ∈ A ∪ T.neighborSet v := by
      by_cases vl : v = ℓ
      · subst vl
        exact Or.inr ((P.leaf m).mpr rfl)
      by_cases mA : m ∈ A
      · exact Or.inl mA
      -- `v` is legal only through an uncovered neighbour, which must be `m`
      have vA : v ∈ A := h v vl vm
      rcases hv with hv | ⟨w, a, hw⟩
      · exact absurd vA hv
      by_cases wl : w = ℓ
      · exact absurd ((P.leaf v).mp (wl ▸ a.symm)) vm
      by_cases wm : w = m
      · exact Or.inr (wm ▸ a)
      exact absurd (h w wl wm) hw
    refine dom_move T 0 _ m ?_
    rw [CanFinish]
    apply Set.eq_univ_of_forall
    intro t
    by_cases a : t = ℓ
    · exact Or.inr ((P.mid t).mpr (Or.inl a))
    by_cases b : t = m
    · exact Or.inl (b ▸ mB)
    exact Or.inl (Or.inl (h t a b))

lemma pend_S0 (P : Pendant T ℓ m x) {A' : Set (Rest ℓ m)} {A : Set V} (r : Rel A' A)
    (h : CanFinish (T.induce (Rest ℓ m)) 0 false A') : CanFinish T 2 false A := by
  rw [CanFinish] at h
  subst h
  exact pend_end P fun v a b => r ⟨v, a, b⟩ (Set.mem_univ _)

lemma pend_D (P : Pendant T ℓ m x) (k : ℕ)
    (hS : ∀ (A' : Set (Rest ℓ m)) (A : Set V), Rel A' A →
      CanFinish (T.induce (Rest ℓ m)) (2*k) false A' → CanFinish T (2*k+2) false A)
    {A' : Set (Rest ℓ m)} {A : Set V} (r : Rel A' A)
    (h : CanFinish (T.induce (Rest ℓ m)) (2*k+1) true A') : CanFinish T (2*k+3) true A := by
  rw [CanFinish] at h
  rcases h with h | ⟨v, _, h⟩
  · subst h
    refine dom_move T _ _ m (extend_le T (show 2 ≤ 2*k+2 by omega) (pend_end P ?_))
    exact fun v a b => Or.inl (r ⟨v, a, b⟩ (Set.mem_univ _))
  exact dom_move T _ _ v (hS _ _ (r.step v) h)

lemma pend_S (P : Pendant T ℓ m x) (k : ℕ)
    (hD : ∀ (A' : Set (Rest ℓ m)) (A : Set V), Rel A' A →
      CanFinish (T.induce (Rest ℓ m)) (2*k+1) true A' → CanFinish T (2*k+3) true A)
    {A' : Set (Rest ℓ m)} {A : Set V} (r : Rel A' A)
    (h : CanFinish (T.induce (Rest ℓ m)) (2*(k+1)) false A') :
    CanFinish T (2*(k+1)+2) false A := by
  rw [show 2*(k+1) = 2*k+1+1 by omega, CanFinish] at h
  rcases h with h | h
  · subst h
    exact extend_le T (by omega) (pend_end P fun v a b => r ⟨v, a, b⟩ (Set.mem_univ _))
  rw [show 2*(k+1)+2 = (2*k+3)+1 by omega, CanFinish]
  right
  intro v hv
  -- a move of the smaller game
  by_cases inner : ∃ (vl : v ≠ ℓ) (vm : v ≠ m),
      Legal (T.induce (Rest ℓ m)) A' ⟨v, vl, vm⟩
  · obtain ⟨vl, vm, lg⟩ := inner
    exact hD _ _ (r.step ⟨v, vl, vm⟩) (h _ lg)
  -- otherwise Dominator completes the pendant and the smaller game resumes
  push Not at inner
  have fin : ∀ w, m ∈ A ∪ T.neighborSet v ∪ T.neighborSet w →
      ℓ ∈ A ∪ T.neighborSet v ∪ T.neighborSet w →
      x ∈ A ∪ T.neighborSet v ∪ T.neighborSet w →
      CanFinish T (2*k+3) true (A ∪ T.neighborSet v) := fun w hm hl hx =>
    dom_move T _ _ w (pend_done P (2*k+2) false A' _
      (r.mono (fun t ht => Or.inl (Or.inl ht))) hm hl hx
      (by rw [show 2*k+2 = 2*k+1+1 by omega, CanFinish]; exact Or.inr h))
  by_cases vm : v = m
  · subst vm
    exact fin ℓ (Or.inr ((P.leaf _).mpr rfl)) (Or.inl (Or.inr ((P.mid ℓ).mpr (Or.inl rfl))))
      (Or.inl (Or.inr ((P.mid x).mpr (Or.inr rfl))))
  refine fin m ?_ (Or.inr ((P.mid ℓ).mpr (Or.inl rfl))) (Or.inr ((P.mid x).mpr (Or.inr rfl)))
  · show m ∈ A ∪ T.neighborSet v ∪ T.neighborSet m
    left
    by_cases vl : v = ℓ
    · subst vl
      exact Or.inr ((P.leaf m).mpr rfl)
    -- `v` is a vertex of the smaller game that is illegal there
    have il := inner vl vm
    have vA : v ∈ A := by
      by_contra e
      exact il (Or.inl fun e' => e (r _ e'))
    rcases hv with hv | ⟨u, a, hu⟩
    · exact absurd vA hv
    by_cases ul : u = ℓ
    · exact absurd ((P.leaf v).mp (ul ▸ a.symm)) vm
    by_cases um : u = m
    · exact Or.inr (um ▸ a)
    exact absurd (Or.inr ⟨⟨u, ul, um⟩, a, fun e => hu (r _ e)⟩) il

/-- Attaching a pendant path of two vertices costs at most two more moves. -/
theorem pendant_bound (P : Pendant T ℓ m x) (k : ℕ)
    (h : CanFinish (T.induce (Rest ℓ m)) (2*k+1) true ∅) : CanFinish T (2*k+3) true ∅ := by
  have both : ∀ k, (∀ (A' : Set (Rest ℓ m)) (A : Set V), Rel A' A →
      CanFinish (T.induce (Rest ℓ m)) (2*k) false A' → CanFinish T (2*k+2) false A) := by
    intro k
    induction k with
    | zero => exact fun A' A r h => pend_S0 P r h
    | succ k ih => exact fun A' A r h => pend_S P k (fun _ _ r' h' => pend_D P k ih r' h') r h
  exact pend_D P k (both k) (fun _ e => e) h

end Pendant

section Transfer

/-- Transport of the game along a graph isomorphism. -/
lemma transfer {W : Type*} (G : SimpleGraph W) (e : W ≃ V)
    (adj : ∀ a b, T.Adj (e a) (e b) ↔ G.Adj a b) (b : ℕ) :
    ∀ (p : Bool) (A : Set W) (B : Set V), (∀ a, a ∈ A ↔ e a ∈ B) →
      CanFinish G b p A → CanFinish T b p B := by
  have legal : ∀ (A : Set W) (B : Set V), (∀ a, a ∈ A ↔ e a ∈ B) →
      ∀ a, Legal T B (e a) → Legal G A a := by
    intro A B hAB a
    rintro (h | ⟨w, aw, hw⟩)
    · exact Or.inl fun h' => h ((hAB a).mp h')
    · obtain ⟨c, rfl⟩ := e.surjective w
      exact Or.inr ⟨c, (adj a c).mp aw, fun h' => hw ((hAB c).mp h')⟩
  have step : ∀ (A : Set W) (B : Set V), (∀ a, a ∈ A ↔ e a ∈ B) → ∀ v,
      ∀ a, a ∈ A ∪ G.neighborSet v ↔ e a ∈ B ∪ T.neighborSet (e v) := by
    intro A B hAB v a
    simp only [Set.mem_union, SimpleGraph.mem_neighborSet, hAB, adj]
  have univ : ∀ (A : Set W) (B : Set V), (∀ a, a ∈ A ↔ e a ∈ B) →
      A = Set.univ → B = Set.univ := by
    intro A B hAB h
    apply Set.eq_univ_of_forall
    intro v
    obtain ⟨a, rfl⟩ := e.surjective v
    exact (hAB a).mp (h ▸ Set.mem_univ a)
  induction b with
  | zero =>
    intro p A B hAB h
    rw [CanFinish] at h ⊢
    exact univ A B hAB h
  | succ b ih =>
    intro p A B hAB h
    cases p
    · rw [CanFinish] at h ⊢
      refine h.imp (univ A B hAB) fun f v hv => ?_
      obtain ⟨a, rfl⟩ := e.surjective v
      exact ih _ _ _ (step A B hAB a) (f a (legal A B hAB a hv))
    · rw [CanFinish] at h
      rcases h with h | ⟨a, _, h⟩
      · rw [univ A B hAB h]
        exact complete T _ _
      exact dom_move T b B (e a) (ih _ _ _ (step A B hAB a) h)

end Transfer

section Nine

/-- The path on nine vertices. -/
def G9 : SimpleGraph (Fin 9) where
  Adj i j := i.val + 1 = j.val ∨ j.val + 1 = i.val
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun _ h => by rcases h with h | h <;> omega⟩

instance : DecidableRel G9.Adj := fun i j => inferInstanceAs (Decidable (_ ∨ _))

/-- Staller to move with two Dominator turns left, written out. -/
lemma four_ply {A : Set V}
    (h : ∀ v, Legal T A v → ∃ w, ∀ v', Legal T (A ∪ T.neighborSet v ∪ T.neighborSet w) v' →
      ∃ w', ∀ t, ((t ∈ A ∨ T.Adj v t) ∨ T.Adj w t) ∨ T.Adj v' t ∨ T.Adj w' t) :
    CanFinish T 4 false A := by
  rw [CanFinish]
  right
  intro v hv
  obtain ⟨w, hw⟩ := h v hv
  refine dom_move T 2 _ w ?_
  rw [CanFinish]
  right
  intro v' hv'
  obtain ⟨w', hw'⟩ := hw v' hv'
  refine dom_move T 0 _ w' ?_
  rw [CanFinish]
  exact Set.eq_univ_of_forall fun t => by
    rcases hw' t with h | h | h
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr h)
    · exact Or.inr h

lemma nine_check : ∀ v : Fin 9, (¬ v.val ≤ 3 ∨ ∃ u, G9.Adj v u ∧ ¬ u.val ≤ 3) →
    ∃ w : Fin 9, ∀ v' : Fin 9,
      (¬ ((v'.val ≤ 3 ∨ G9.Adj v v') ∨ G9.Adj w v') ∨
        ∃ u, G9.Adj v' u ∧ ¬ ((u.val ≤ 3 ∨ G9.Adj v u) ∨ G9.Adj w u)) →
      ∃ w' : Fin 9, ∀ t : Fin 9,
        ((t.val ≤ 3 ∨ G9.Adj v t) ∨ G9.Adj w t) ∨ G9.Adj v' t ∨ G9.Adj w' t := by
  decide +kernel

/-- Dominator finishes the path on nine vertices within seven moves. -/
lemma nine : CanFinish G9 7 true ∅ := by
  apply dom_move G9 6 ∅ 2
  rw [show 6 = 5 + 1 by rfl, repeat_reply G9 5 (Set.notMem_empty _)]
  apply dom_move G9 4 _ 1
  have e : (∅ ∪ G9.neighborSet 2 ∪ G9.neighborSet 1 : Set (Fin 9)) = {t | t.val ≤ 3} := by
    ext t
    simp only [Set.mem_union, Set.mem_empty_iff_false, false_or, SimpleGraph.mem_neighborSet,
      Set.mem_setOf_eq]
    simp only [G9]
    omega
  rw [e]
  exact four_ply G9 nine_check

end Nine

section Peel
open SimpleGraph

universe u

variable {W : Type u} {G : SimpleGraph W}

lemma mid_nbrs {M : Set W} (S : Subdiv G M) {m : W} (hm : m ∈ M) {u v : W} (uv : u ≠ v)
    (mu : G.Adj m u) (mv : G.Adj m v) : ∀ w, G.Adj m w → w = u ∨ w = v := by
  obtain ⟨a, b, _, h⟩ := S.deg2 m hm
  intro w mw
  rcases (h u).mp mu with rfl | rfl <;> rcases (h v).mp mv with rfl | rfl <;>
    rcases (h w).mp mw with rfl | rfl <;> simp_all

/-- A leaf, its neighbour and the neighbour's other neighbour form a pendant path. -/
lemma pendant_of_leaf {M : Set W} (S : Subdiv G M) {ℓ m : W} (leaf : ∀ w, G.Adj ℓ w ↔ w = m) :
    ℓ ∉ M ∧ m ∈ M ∧ ∃ x, Pendant G ℓ m x := by
  have lm : G.Adj ℓ m := (leaf m).mpr rfl
  have hl : ℓ ∉ M := by
    intro h
    obtain ⟨a, b, ab, e⟩ := S.deg2 ℓ h
    have ha := (leaf a).mp ((e a).mpr (Or.inl rfl))
    have hb := (leaf b).mp ((e b).mpr (Or.inr rfl))
    exact ab (ha.trans hb.symm)
  have hm : m ∈ M := by
    by_contra h
    exact hl ((S.bip ℓ m lm).mpr h)
  refine ⟨hl, hm, ?_⟩
  obtain ⟨a, b, ab, e⟩ := S.deg2 m hm
  rcases (e ℓ).mp lm.symm with rfl | rfl
  · exact ⟨b, leaf, fun w => by rw [e w], fun h => ab h.symm⟩
  · exact ⟨a, leaf, fun w => by rw [e w]; tauto, ab⟩

variable [Fintype W] [DecidableEq W]

instance (ℓ m : W) : DecidablePred (· ∈ Rest ℓ m) := fun v =>
  inferInstanceAs (Decidable (v ≠ ℓ ∧ v ≠ m))

lemma card_rest {ℓ m : W} (ne : ℓ ≠ m) : Fintype.card (Rest ℓ m) = Fintype.card W - 2 := by
  classical
  rw [Fintype.card_subtype]
  have : Finset.univ.filter (· ∈ Rest ℓ m) = (Finset.univ.erase ℓ).erase m := by
    ext v
    rw [Finset.mem_filter, Finset.mem_erase, Finset.mem_erase]
    simp only [Finset.mem_univ, true_and, and_true]
    exact ⟨fun h => ⟨h.2, h.1⟩, fun h => ⟨h.2, h.1⟩⟩
  rw [this, Finset.card_erase_of_mem (by simp [ne.symm]), Finset.card_erase_of_mem (by simp),
    Finset.card_univ]
  omega

lemma rest_tree {ℓ m x : W} (ht : G.IsTree) (P : Pendant G ℓ m x) :
    (G.induce (Rest ℓ m)).IsTree := by
  have xm : x ≠ m := fun e => G.loopless.irrefl m (e ▸ (P.mid x).mpr (Or.inr rfl))
  have hx : x ∈ Rest ℓ m := ⟨P.ne, xm⟩
  have : Nonempty (Rest ℓ m) := ⟨⟨x, hx⟩⟩
  refine ⟨⟨fun a b => ?_⟩, ht.isAcyclic.induce _⟩
  · have reach : ∀ v, ∀ hv : v ∈ Rest ℓ m,
        (G.induce (Rest ℓ m)).Reachable ⟨x, hx⟩ ⟨v, hv⟩ := by
      refine propagate G ht (fun v => ∀ hv : v ∈ Rest ℓ m,
        (G.induce (Rest ℓ m)).Reachable ⟨x, hx⟩ ⟨v, hv⟩) x (fun _ => Reachable.rfl) ?_
      intro u v uv hu hv
      by_cases hur : u ∈ Rest ℓ m
      · exact (hu hur).trans (Adj.reachable (show G.Adj u v from uv))
      simp only [Rest, Set.mem_setOf_eq, not_and_or, not_not] at hur
      rcases hur with rfl | rfl
      · exact absurd ((P.leaf v).mp uv) hv.2
      · rcases (P.mid v).mp uv with rfl | rfl
        · exact absurd rfl hv.1
        · exact Reachable.rfl
    exact (reach a a.2).symm.trans (reach b b.2)

lemma rest_subdiv {M : Set W} (S : Subdiv G M) {ℓ m x : W} (P : Pendant G ℓ m x) (hm : m ∈ M) :
    Subdiv (G.induce (Rest ℓ m)) {w | (w : W) ∈ M} := by
  refine ⟨fun a b ab => S.bip a b ab, fun w hw => ?_⟩
  obtain ⟨a, b, ab, e⟩ := S.deg2 w hw
  have good : ∀ c, G.Adj w c → c ∈ Rest ℓ m := by
    intro c wc
    refine ⟨?_, ?_⟩
    · rintro rfl
      exact w.2.2 ((P.leaf w).mp wc.symm)
    · rintro rfl
      exact ((S.bip _ _ wc).mp hw) hm
  have ha := good a ((e a).mpr (Or.inl rfl))
  have hb := good b ((e b).mpr (Or.inr rfl))
  refine ⟨⟨a, ha⟩, ⟨b, hb⟩, fun h => ab (congrArg Subtype.val h), fun c => ?_⟩
  rw [induce_adj, e c]
  constructor
  · rintro (h | h)
    · exact Or.inl (Subtype.ext h)
    · exact Or.inr (Subtype.ext h)
  · rintro (h | h)
    · exact Or.inl (congrArg Subtype.val h)
    · exact Or.inr (congrArg Subtype.val h)

/-- In a finite tree containing a path on nine vertices, some leaf lies off the path
unless the path is everything. -/
lemma leaf_off_path (ht : G.IsTree) (p : Fin 9 → W) (inj : Function.Injective p)
    (chain : ∀ i j : Fin 9, i.val + 1 = j.val → G.Adj (p i) (p j))
    (extra : ∃ v, v ∉ Set.range p) :
    ∃ ℓ, ℓ ∉ Set.range p ∧ ∃ m, ∀ w, G.Adj ℓ w ↔ w = m := by
  classical
  by_contra no
  have nt : Nontrivial W := ⟨p 0, p 1, inj.ne (by decide)⟩
  have pos : ∀ v, 1 ≤ G.degree v := fun v => by
    obtain ⟨w, vw⟩ := ht.connected.preconnected.exists_adj_of_nontrivial v
    exact Finset.card_pos.mpr ⟨w, (mem_neighborFinset _ _ _).mpr vw⟩
  -- every vertex off the path has degree at least two
  have two : ∀ v, v ∉ Set.range p → 2 ≤ G.degree v := by
    intro v hv
    by_contra lt
    have e : G.degree v = 1 := by have := pos v; omega
    obtain ⟨m, hm, uniq⟩ := (degree_eq_one_iff_existsUnique_adj).mp e
    exact no ⟨v, hv, m, fun w => ⟨fun h => uniq w h, fun h => h ▸ hm⟩⟩
  -- an edge from the path to the rest
  obtain ⟨i, u, hu, a⟩ : ∃ i u, u ∉ Set.range p ∧ G.Adj (p i) u := by
    by_contra none
    push Not at none
    obtain ⟨v, hv⟩ := extra
    apply hv
    refine propagate G ht (fun v => v ∈ Set.range p) (p 0) ⟨0, rfl⟩ ?_ v
    rintro _ w jw ⟨j, rfl⟩
    by_contra hw
    exact none j w hw jw
  let f : W → ℕ := fun v => 2 - (if v = p 0 then 1 else 0) - (if v = p 8 then 1 else 0)
  have p08 : p 0 ≠ p 8 := inj.ne (by decide)
  have fsum : ∑ v, f v + 2 = 2 * Fintype.card W := by
    have h1 : ∀ v, f v + (if v = p 0 then 1 else 0) + (if v = p 8 then 1 else 0) = 2 := by
      intro v
      simp only [f]
      split_ifs with h0 h8
      · exact absurd (h0.symm.trans h8) p08
      all_goals omega
    have := Finset.sum_congr (rfl : (Finset.univ : Finset W) = Finset.univ) (fun v _ => h1 v)
    simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true,
      Finset.sum_const, Finset.card_univ, smul_eq_mul] at this
    omega
  have f0 : f (p 0) = 1 := by simp [f, p08]
  have f8 : f (p 8) = 1 := by simp [f, Ne.symm p08]
  have fo : ∀ v, v ≠ p 0 → v ≠ p 8 → f v = 2 := fun v h0 h8 => by simp [f, h0, h8]
  have le : ∀ v ∈ Finset.univ, f v ≤ G.degree v := by
    intro v _
    by_cases hv : v ∈ Set.range p
    · obtain ⟨j, rfl⟩ := hv
      by_cases j0 : j = 0
      · subst j0; rw [f0]; exact pos _
      by_cases j8 : j = 8
      · subst j8; rw [f8]; exact pos _
      -- interior vertices have two path neighbours
      have hj0 : 0 < j.val := Nat.pos_of_ne_zero fun e => j0 (Fin.ext e)
      have hj8 : j.val < 8 := by
        have := j.isLt
        have : j.val ≠ 8 := fun e => j8 (Fin.ext e)
        omega
      let a : Fin 9 := ⟨j.val - 1, by omega⟩
      let b : Fin 9 := ⟨j.val + 1, by omega⟩
      have ja := (chain a j (by simp [a]; omega)).symm
      have jb := chain j b rfl
      have hab : p a ≠ p b := inj.ne (fun e => by simp [a, b, Fin.ext_iff] at e <;> omega)
      have : ({p a, p b} : Finset W) ⊆ G.neighborFinset (p j) := by
        intro c hc
        simp only [Finset.mem_insert, Finset.mem_singleton] at hc
        rcases hc with rfl | rfl <;> simpa
      have := Finset.card_le_card this
      rw [Finset.card_pair hab] at this
      rw [fo _ (inj.ne j0) (inj.ne j8)]
      exact this
    · rw [fo v (fun e => hv ⟨0, e.symm⟩) (fun e => hv ⟨8, e.symm⟩)]
      exact two v hv
  have lt : ∃ v ∈ Finset.univ, f v < G.degree v := by
    refine ⟨p i, Finset.mem_univ _, ?_⟩
    by_cases i0 : i = 0
    · subst i0
      have : ({p 1, u} : Finset W) ⊆ G.neighborFinset (p 0) := by
        intro c hc
        simp only [Finset.mem_insert, Finset.mem_singleton] at hc
        rcases hc with rfl | rfl
        · simpa using chain 0 1 rfl
        · simpa using a
      have := Finset.card_le_card this
      rw [Finset.card_pair (fun e => hu ⟨1, e⟩)] at this
      rw [f0]
      exact this
    by_cases i8 : i = 8
    · subst i8
      have : ({p 7, u} : Finset W) ⊆ G.neighborFinset (p 8) := by
        intro c hc
        simp only [Finset.mem_insert, Finset.mem_singleton] at hc
        rcases hc with rfl | rfl
        · simpa using (chain 7 8 rfl).symm
        · simpa using a
      have := Finset.card_le_card this
      rw [Finset.card_pair (fun e => hu ⟨7, e⟩)] at this
      rw [f8]
      exact this
    have hi0 : 0 < i.val := Nat.pos_of_ne_zero fun e => i0 (Fin.ext e)
    have hi8 : i.val < 8 := by
      have := i.isLt
      have : i.val ≠ 8 := fun e => i8 (Fin.ext e)
      omega
    let a' : Fin 9 := ⟨i.val - 1, by omega⟩
    let b' : Fin 9 := ⟨i.val + 1, by omega⟩
    have ia := (chain a' i (by simp [a']; omega)).symm
    have ib := chain i b' rfl
    have hab : p a' ≠ p b' := inj.ne (fun e => by simp [a', b', Fin.ext_iff] at e <;> omega)
    have : ({p a', p b', u} : Finset W) ⊆ G.neighborFinset (p i) := by
      intro c hc
      simp only [Finset.mem_insert, Finset.mem_singleton] at hc
      rcases hc with rfl | rfl | rfl <;> simpa
    have := Finset.card_le_card this
    rw [Finset.card_insert_of_notMem (by simp [hab]; exact fun e => hu ⟨a', e⟩),
      Finset.card_pair (fun e => hu ⟨b', e⟩)] at this
    rw [fo _ (inj.ne i0) (inj.ne i8)]
    exact this
  have := Finset.sum_lt_sum le lt
  have hs := sum_degrees_eq_twice_card_edges G
  have he := ht.card_edgeFinset
  omega

/-- The case of exactly nine vertices: the tree is the path. -/
lemma nine_case {M : Set W} (S : Subdiv G M) (p : Fin 9 → W) (inj : Function.Injective p)
    (chain : ∀ i j : Fin 9, i.val + 1 = j.val → G.Adj (p i) (p j)) (h0 : p 0 ∉ M)
    (card : Fintype.card W = 9) : CanFinish G 7 true ∅ := by
  have bij : Function.Bijective p :=
    (Fintype.bijective_iff_injective_and_card p).mpr ⟨inj, by simp [card]⟩
  -- the path alternates between originals and midpoints
  have alt : ∀ i : Fin 9, p i ∈ M ↔ i.val % 2 = 1 := by
    intro i
    obtain ⟨k, hk⟩ : ∃ k, i.val = k := ⟨_, rfl⟩
    induction k generalizing i with
    | zero =>
      have : i = 0 := Fin.ext hk
      subst this
      simpa using h0
    | succ k ih =>
      let j : Fin 9 := ⟨k, by omega⟩
      have := S.bip _ _ (chain j i (by simp [j]; omega))
      have hj : (j : ℕ) = k := rfl
      rw [ih j rfl, hj] at this
      rw [hk]
      by_cases hp : p i ∈ M
      · have : ¬ (k % 2 = 1) := fun h' => (this.mp h') hp
        exact ⟨fun _ => by omega, fun _ => hp⟩
      · have : k % 2 = 1 := this.mpr hp
        exact ⟨fun h' => absurd h' hp, fun _ => by omega⟩
  have adj : ∀ i j, G.Adj (p i) (p j) ↔ G9.Adj i j := by
    intro i j
    constructor
    · intro a
      have key : ∀ i j, p i ∈ M → G.Adj (p i) (p j) → G9.Adj i j := by
        intro i j hi a
        have odd := (alt i).mp hi
        have i0 : 0 < i.val := by omega
        have i8 : i.val < 8 := by have := i.isLt; omega
        let a' : Fin 9 := ⟨i.val - 1, by omega⟩
        let b' : Fin 9 := ⟨i.val + 1, by omega⟩
        have ia := (chain a' i (by simp [a']; omega)).symm
        have ib := chain i b' rfl
        have hab : p a' ≠ p b' := inj.ne (fun e => by simp [a', b', Fin.ext_iff] at e <;> omega)
        rcases mid_nbrs S hi hab ia ib (p j) a with e | e
        · have := inj e
          simp only [G9, a', Fin.ext_iff] at this ⊢
          omega
        · have := inj e
          simp only [G9, b', Fin.ext_iff] at this ⊢
          omega
      by_cases hi : p i ∈ M
      · exact key i j hi a
      · exact (key j i ((S.bip _ _ a).not.mp hi |> fun h => by tauto) a.symm).symm
    · rintro (h | h)
      · exact chain i j h
      · exact (chain j i h).symm
  have := transfer G G9 (Equiv.ofBijective p bij) adj 7 true ∅ ∅ (by simp) nine
  exact this

/-- Every structured tree containing a path on nine vertices between originals
has value at most its order minus two. -/
theorem p9_bound (n : ℕ) : ∀ {W : Type u} [Fintype W] [DecidableEq W] (G : SimpleGraph W)
    (M : Set W), Fintype.card W = n → Odd n → G.IsTree → Subdiv G M →
    ∀ p : Fin 9 → W, Function.Injective p →
    (∀ i j : Fin 9, i.val + 1 = j.val → G.Adj (p i) (p j)) → p 0 ∉ M → p 8 ∉ M →
    CanFinish G (n - 2) true ∅ := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro W _ _ G M card odd ht S p inj chain h0 h8
  have n9 : 9 ≤ n := by
    rw [← card]
    simpa using Fintype.card_le_of_injective p inj
  by_cases e9 : n = 9
  · subst e9
    exact nine_case S p inj chain h0 card
  have extra : ∃ v, v ∉ Set.range p := by
    by_contra all
    push Not at all
    have : Fintype.card W ≤ 9 := by
      simpa using Fintype.card_le_of_surjective p (fun v => all v)
    omega
  obtain ⟨ℓ, hl, m, leaf⟩ := leaf_off_path ht p inj chain extra
  obtain ⟨_, hm, x, P⟩ := pendant_of_leaf S leaf
  have mout : m ∉ Set.range p := by
    rintro ⟨i, rfl⟩
    by_cases i0 : i = 0
    · exact h0 (i0 ▸ hm)
    by_cases i8 : i = 8
    · exact h8 (i8 ▸ hm)
    have hi0 : 0 < i.val := Nat.pos_of_ne_zero fun e => i0 (Fin.ext e)
    have hi8 : i.val < 8 := by
      have := i.isLt
      have : i.val ≠ 8 := fun e => i8 (Fin.ext e)
      omega
    let a' : Fin 9 := ⟨i.val - 1, by omega⟩
    let b' : Fin 9 := ⟨i.val + 1, by omega⟩
    have ia := (chain a' i (by simp [a']; omega)).symm
    have ib := chain i b' rfl
    have hab : p a' ≠ p b' := inj.ne (fun e => by simp [a', b', Fin.ext_iff] at e <;> omega)
    rcases mid_nbrs S hm hab ia ib ℓ ((leaf _).mpr rfl).symm with e | e
    · exact hl ⟨a', e.symm⟩
    · exact hl ⟨b', e.symm⟩
  have lm : ℓ ≠ m := (G.ne_of_adj ((leaf m).mpr rfl))
  have inR : ∀ i, p i ∈ Rest ℓ m := fun i =>
    ⟨fun e => hl ⟨i, e⟩, fun e => mout ⟨i, e⟩⟩
  have hc := card_rest (W := W) lm
  obtain ⟨k, hk⟩ := odd
  have ih' := ih (n - 2) (by omega) (G.induce (Rest ℓ m)) {w | (w : W) ∈ M}
    (by rw [hc, card]) ⟨k - 1, by omega⟩ (rest_tree ht P) (rest_subdiv S P hm)
    (fun i => ⟨p i, inR i⟩) (fun i j e => inj (congrArg Subtype.val e))
    (fun i j e => chain i j e) h0 h8
  have := pendant_bound P (k - 2) (by rw [show 2 * (k-2) + 1 = n - 2 - 2 by omega]; exact ih')
  rw [show n - 2 = 2 * (k-2) + 3 by omega]
  exact this

end Peel

section Classify
open SimpleGraph

universe v

variable {W : Type v} {G : SimpleGraph W}

/-- Recognisable form of a subdivided double star: a midpoint `z` between `x` and `y`
such that every other original is a leaf. -/
def SDS' (G : SimpleGraph W) (M : Set W) : Prop :=
  ∃ x z y, z ∈ M ∧ G.Adj x z ∧ G.Adj z y ∧ x ≠ y ∧
    ∀ o, o ∉ M → o ≠ x → o ≠ y → ∀ a b, G.Adj o a → G.Adj o b → a = b

/-- A path on nine vertices whose ends are originals. -/
def HasP9 (G : SimpleGraph W) (M : Set W) : Prop :=
  ∃ p : Fin 9 → W, Function.Injective p ∧
    (∀ i j : Fin 9, i.val + 1 = j.val → G.Adj (p i) (p j)) ∧ p 0 ∉ M ∧ p 8 ∉ M

lemma inj9 {a0 a1 a2 a3 a4 a5 a6 a7 a8 : W}
    (h : [a0, a1, a2, a3, a4, a5, a6, a7, a8].Nodup) :
    Function.Injective ![a0, a1, a2, a3, a4, a5, a6, a7, a8] := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, and_true, not_false_eq_true] at h
  obtain ⟨⟨h01, h02, h03, h04, h05, h06, h07, h08⟩, ⟨h12, h13, h14, h15, h16, h17, h18⟩,
    ⟨h23, h24, h25, h26, h27, h28⟩, ⟨h34, h35, h36, h37, h38⟩, ⟨h45, h46, h47, h48⟩,
    ⟨h56, h57, h58⟩, ⟨h67, h68⟩, h78⟩ := h
  intro i j e
  fin_cases i <;> fin_cases j <;> simp at e <;>
    first | rfl | exact absurd e (by assumption) | exact absurd e.symm (by assumption)

lemma hasP9_lift {M : Set W} {ℓ m : W} (h : HasP9 (G.induce (Rest ℓ m)) {w | (w : W) ∈ M}) :
    HasP9 G M := by
  obtain ⟨p, inj, chain, h0, h8⟩ := h
  exact ⟨fun i => p i, fun i j e => inj (Subtype.ext e), fun i j e => chain i j e, h0, h8⟩

variable [Fintype W] [DecidableEq W]

/-- The double-star form of the smaller tree, read in the bigger one. -/
lemma sds_lift {M : Set W} {ℓ m : W} (h : SDS' (G.induce (Rest ℓ m)) {w | (w : W) ∈ M}) :
    ∃ X Z Y, X ∈ Rest ℓ m ∧ Z ∈ Rest ℓ m ∧ Y ∈ Rest ℓ m ∧ Z ∈ M ∧ G.Adj X Z ∧ G.Adj Z Y ∧
      X ≠ Y ∧ ∀ o ∈ Rest ℓ m, o ∉ M → o ≠ X → o ≠ Y →
        ∀ a ∈ Rest ℓ m, ∀ b ∈ Rest ℓ m, G.Adj o a → G.Adj o b → a = b := by
  obtain ⟨x, z, y, hz, xz, zy, xy, lf⟩ := h
  refine ⟨x, z, y, x.2, z.2, y.2, hz, xz, zy, fun e => xy (Subtype.ext e), ?_⟩
  intro o ho hM ox oy a ha b hb oa ob
  have := lf ⟨o, ho⟩ hM (fun e => ox (congrArg Subtype.val e))
    (fun e => oy (congrArg Subtype.val e)) ⟨a, ha⟩ ⟨b, hb⟩ oa ob
  exact congrArg Subtype.val this

/-- The core step of the classification: the pendant hangs at a leaf `x` of the double
star of the smaller tree, next to the arm midpoint `w` at `X`. -/
lemma classify_step {M : Set W} (ht : G.IsTree) (S : Subdiv G M) {ℓ m x : W}
    (P : Pendant G ℓ m x) (hm : m ∈ M) {X Z Y w : W}
    (hX : X ∈ Rest ℓ m) (hZ : Z ∈ Rest ℓ m) (hY : Y ∈ Rest ℓ m) (hZM : Z ∈ M)
    (XZ : G.Adj X Z) (ZY : G.Adj Z Y) (XY : X ≠ Y)
    (lf : ∀ o ∈ Rest ℓ m, o ∉ M → o ≠ X → o ≠ Y →
      ∀ a ∈ Rest ℓ m, ∀ b ∈ Rest ℓ m, G.Adj o a → G.Adj o b → a = b)
    (xX : x ≠ X) (xY : x ≠ Y) (hw : w ∈ Rest ℓ m) (xw : G.Adj x w) (wX : G.Adj w X)
    (wZ : w ≠ Z) :
    SDS' G M ∨ HasP9 G M := by
  have xm : x ≠ m := fun e => G.loopless.irrefl m (e ▸ (P.mid x).mpr (Or.inr rfl))
  have hx : x ∈ Rest ℓ m := ⟨P.ne, xm⟩
  have hxM : x ∉ M := fun h => ((S.bip m x ((P.mid x).mpr (Or.inr rfl))).mp hm) h
  have hwM : w ∈ M := by
    by_contra h
    exact hxM ((S.bip x w xw).mpr h)
  have hXM : X ∉ M := fun h => (S.bip X Z XZ).mp h hZM
  have hYM : Y ∉ M := fun h => ((S.bip Z Y ZY).mp hZM) h
  have hlM : ℓ ∉ M := fun h => ((S.bip ℓ m ((P.leaf m).mpr rfl)).mp h) hm
  -- neighbours of vertices of the smaller tree other than `x` stay in it
  have inR : ∀ o ∈ Rest ℓ m, o ≠ x → ∀ c, G.Adj o c → c ∈ Rest ℓ m := by
    intro o ho ox c oc
    refine ⟨?_, ?_⟩
    · rintro rfl
      exact ho.2 ((P.leaf o).mp oc.symm)
    · rintro rfl
      rcases (P.mid o).mp oc.symm with rfl | rfl
      · exact ho.1 rfl
      · exact ox rfl
  have wx : w ≠ x := G.ne_of_adj xw |>.symm
  by_cases yarm : ∃ w2, w2 ≠ Z ∧ G.Adj Y w2
  · -- a path on nine vertices
    obtain ⟨w2, w2Z, Yw2⟩ := yarm
    have hYx : Y ≠ x := xY.symm
    have hw2 : w2 ∈ Rest ℓ m := inR Y hY hYx w2 Yw2
    have hw2M : w2 ∈ M := by
      by_contra h
      exact hYM ((S.bip Y w2 Yw2).mpr h)
    obtain ⟨a, b, ab, e2⟩ := S.deg2 w2 hw2M
    obtain ⟨o, Y_ne_o, w2o, w2_nbrs⟩ : ∃ o, Y ≠ o ∧ G.Adj w2 o ∧
        ∀ c, G.Adj w2 c → c = Y ∨ c = o := by
      rcases (e2 Y).mp Yw2.symm with rfl | rfl
      · exact ⟨b, ab, (e2 b).mpr (Or.inr rfl), fun c h => (e2 c).mp h⟩
      · exact ⟨a, ab.symm, (e2 a).mpr (Or.inl rfl), fun c h => ((e2 c).mp h).symm⟩
    have w2x : w2 ≠ x := fun e => hxM (e ▸ hw2M)
    have ho : o ∈ Rest ℓ m := inR w2 hw2 w2x o w2o
    have hoM : o ∉ M := (S.bip w2 o w2o).mp hw2M
    -- `w` has neighbours exactly `x` and `X`
    have w_nbrs := mid_nbrs S hwM (show x ≠ X from xX) xw.symm wX
    have ww2 : w ≠ w2 := by
      rintro rfl
      rcases w_nbrs Y Yw2.symm with e | e
      · exact xY e.symm
      · exact XY e.symm
    have ox : o ≠ x := by
      intro hox
      -- then `w2` is a second neighbour of the leaf `x` in the smaller tree
      exact ww2 (lf x hx hxM xX xY w hw w2 hw2 xw (by rw [← hox]; exact w2o.symm))
    have oX : o ≠ X := by
      rintro rfl
      exact no_square G ht XZ ZY Yw2 w2o XY w2Z.symm
    right
    refine ⟨![ℓ, m, x, w, X, Z, Y, w2, o], inj9 ?_, ?_, hlM, hoM⟩
    · have lR : ∀ c ∈ Rest ℓ m, ℓ ≠ c := fun c hc e => hc.1 e.symm
      have mR : ∀ c ∈ Rest ℓ m, m ≠ c := fun c hc e => hc.2 e.symm
      have MN : ∀ c d, c ∈ M → d ∉ M → c ≠ d := fun c d hc hd e => hd (e ▸ hc)
      have xZ : x ≠ Z := fun e => hxM (e ▸ hZM)
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
        List.nodup_nil, and_true, not_false_eq_true]
      refine ⟨⟨G.ne_of_adj ((P.leaf m).mpr rfl), lR x hx, lR w hw, lR X hX, lR Z hZ, lR Y hY,
        lR w2 hw2, lR o ho⟩, ⟨mR x hx, mR w hw, mR X hX, mR Z hZ, mR Y hY, mR w2 hw2, mR o ho⟩,
        ⟨wx.symm, xX, xZ, xY, w2x.symm, ox.symm⟩,
        ⟨MN w X hwM hXM, wZ, MN w Y hwM hYM, ww2, MN w o hwM hoM⟩,
        ⟨G.ne_of_adj XZ, XY, (MN w2 X hw2M hXM).symm, oX.symm⟩,
        ⟨G.ne_of_adj ZY, w2Z.symm, MN Z o hZM hoM⟩, ⟨G.ne_of_adj Yw2, Y_ne_o⟩,
        G.ne_of_adj w2o⟩
    · intro i j e
      fin_cases i <;> fin_cases j <;> simp at e ⊢
      · exact (P.leaf m).mpr rfl
      · exact (P.mid x).mpr (Or.inr rfl)
      · exact xw
      · exact wX
      · exact XZ
      · exact ZY
      · exact Yw2
      · exact w2o
  · -- recentre: the arm midpoint `w` becomes the middle
    push Not at yarm
    have yZ : ∀ c, G.Adj Y c → c = Z := fun c h => by
      by_contra hc
      exact yarm c hc h
    left
    refine ⟨X, w, x, hwM, wX.symm, xw.symm, xX.symm, ?_⟩
    intro o hoM oX ox a b oa ob
    by_cases ol : o = ℓ
    · subst ol
      exact ((P.leaf a).mp oa).trans ((P.leaf b).mp ob).symm
    have om : o ≠ m := fun e => hoM (e ▸ hm)
    have ho : o ∈ Rest ℓ m := ⟨ol, om⟩
    have ha := inR o ho ox a oa
    have hb := inR o ho ox b ob
    by_cases oY : o = Y
    · subst oY
      exact (yZ a oa).trans (yZ b ob).symm
    exact lf o ho hoM oX oY a ha b hb oa ob

/-- Classification of structured trees: a subdivided double star, or a path on nine
vertices between originals. -/
theorem classify (n : ℕ) : ∀ {W : Type v} [Fintype W] [DecidableEq W] (G : SimpleGraph W)
    (M : Set W), Fintype.card W = n → Odd n → 3 ≤ n → G.IsTree → Subdiv G M →
    SDS' G M ∨ HasP9 G M := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro W _ _ G M card odd n3 ht S
  classical
  have nt : Nontrivial W := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  by_cases e3 : n = 3
  · -- three vertices: a single midpoint between two originals
    subst e3
    obtain ⟨u, v, uv⟩ : ∃ u v, G.Adj u v := by
      obtain ⟨u, v, ne⟩ := exists_pair_ne W
      obtain ⟨w, uw⟩ := ht.connected.preconnected.exists_adj_of_nontrivial u
      exact ⟨u, w, uw⟩
    obtain ⟨z, hz, t, zt⟩ : ∃ z ∈ M, ∃ t, G.Adj z t := by
      by_cases hu : u ∈ M
      · exact ⟨u, hu, v, uv⟩
      · exact ⟨v, by have := (S.bip u v uv); tauto, u, uv.symm⟩
    obtain ⟨a, b, ab, e⟩ := S.deg2 z hz
    have za := (e a).mpr (Or.inl rfl)
    have zb := (e b).mpr (Or.inr rfl)
    left
    refine ⟨a, z, b, hz, za.symm, zb, ab, ?_⟩
    intro o hoM oa ob
    exfalso
    have hz' : o ≠ z := fun h => hoM (h ▸ hz)
    have three : ({a, z, b} : Finset W).card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_pair (G.ne_of_adj zb)]
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨(G.ne_of_adj za).symm, ab⟩
    have all : ({a, z, b} : Finset W) = Finset.univ :=
      Finset.eq_univ_of_card _ (by rw [three, card])
    have := Finset.mem_univ o
    rw [← all] at this
    simp only [Finset.mem_insert, Finset.mem_singleton] at this
    tauto
  -- peel a pendant path
  obtain ⟨ℓ, hl⟩ := ht.exists_vert_degree_one_of_nontrivial
  obtain ⟨m, lm, uniq⟩ := (degree_eq_one_iff_existsUnique_adj).mp hl
  have leaf : ∀ w, G.Adj ℓ w ↔ w = m := fun w => ⟨fun h => uniq w h, fun h => h ▸ lm⟩
  obtain ⟨hlM, hm, x, P⟩ := pendant_of_leaf S leaf
  have hc := card_rest (W := W) (G.ne_of_adj lm)
  obtain ⟨k, hk⟩ := odd
  rcases ih (n - 2) (by omega) (G.induce (Rest ℓ m)) {w | (w : W) ∈ M} (by rw [hc, card])
    ⟨k - 1, by omega⟩ (by omega) (rest_tree ht P) (rest_subdiv S P hm) with h | h
  swap
  · exact Or.inr (hasP9_lift h)
  obtain ⟨X, Z, Y, hX, hZ, hY, hZM, XZ, ZY, XY, lf⟩ := sds_lift h
  have xm : x ≠ m := fun e => G.loopless.irrefl m (e ▸ (P.mid x).mpr (Or.inr rfl))
  have hx : x ∈ Rest ℓ m := ⟨P.ne, xm⟩
  have hxM : x ∉ M := fun h => ((S.bip m x ((P.mid x).mpr (Or.inr rfl))).mp hm) h
  have mx : G.Adj m x := (P.mid x).mpr (Or.inr rfl)
  by_cases cen : x = X ∨ x = Y
  · -- the pendant hangs at a centre: still a double star
    left
    refine ⟨X, Z, Y, hZM, XZ, ZY, XY, ?_⟩
    intro o hoM oX oY a b oa ob
    by_cases ol : o = ℓ
    · subst ol
      exact ((P.leaf a).mp oa).trans ((P.leaf b).mp ob).symm
    have om : o ≠ m := fun e => hoM (e ▸ hm)
    have ho : o ∈ Rest ℓ m := ⟨ol, om⟩
    have ox : o ≠ x := by rintro rfl; tauto
    have inR : ∀ c, G.Adj o c → c ∈ Rest ℓ m := by
      intro c oc
      refine ⟨?_, ?_⟩
      · rintro rfl
        exact om ((P.leaf o).mp oc.symm)
      · rintro rfl
        rcases (P.mid o).mp oc.symm with rfl | rfl
        · exact ol rfl
        · exact ox rfl
    exact lf o ho hoM oX oY a (inR a oa) b (inR b ob) oa ob
  push Not at cen
  obtain ⟨xX, xY⟩ := cen
  -- the neighbour `w` of `x` in the smaller tree
  obtain ⟨w, hw, xw⟩ : ∃ w ∈ Rest ℓ m, G.Adj x w := by
    by_contra none
    push Not at none
    -- then `ℓ, m, x` would be everything
    have closed : ∀ v, v = ℓ ∨ v = m ∨ v = x := by
      intro v
      refine propagate G ht (fun v => v = ℓ ∨ v = m ∨ v = x) ℓ (Or.inl rfl) ?_ v
      rintro u c uc (rfl | rfl | rfl)
      · exact Or.inr (Or.inl ((P.leaf c).mp uc))
      · rcases (P.mid c).mp uc with h | h
        · exact Or.inl h
        · exact Or.inr (Or.inr h)
      · by_cases hc : c ∈ Rest ℓ m
        · exact absurd uc (none c hc)
        simp only [Rest, Set.mem_setOf_eq, not_and_or, not_not] at hc
        tauto
    rcases closed Z with h | h | h
    · exact hZ.1 h
    · exact hZ.2 h
    · exact hxM (h ▸ hZM)
  have hwM : w ∈ M := by
    by_contra h
    exact hxM ((S.bip x w xw).mpr h)
  have wZ : w ≠ Z := by
    rintro rfl
    rcases mid_nbrs S hZM XY XZ.symm ZY x xw.symm with h | h
    · exact xX h
    · exact xY h
  -- the other neighbour `c` of `w`
  obtain ⟨a, b, ab, e2⟩ := S.deg2 w hwM
  obtain ⟨c, xc, wc⟩ : ∃ c, x ≠ c ∧ G.Adj w c := by
    rcases (e2 x).mp xw.symm with rfl | rfl
    · exact ⟨b, ab, (e2 b).mpr (Or.inr rfl)⟩
    · exact ⟨a, ab.symm, (e2 a).mpr (Or.inl rfl)⟩
  have wx : w ≠ x := (G.ne_of_adj xw).symm
  have inRw : ∀ d, G.Adj w d → d ∈ Rest ℓ m := by
    intro d wd
    refine ⟨?_, ?_⟩
    · rintro rfl
      exact hw.2 ((P.leaf w).mp wd.symm)
    · rintro rfl
      exact ((S.bip _ _ wd).mp hwM) hm
  have hcR := inRw c wc
  have hcM : c ∉ M := (S.bip w c wc).mp hwM
  -- `c` is a centre of the smaller double star
  have cXY : c = X ∨ c = Y := by
    by_contra no
    push Not at no
    obtain ⟨cX, cY⟩ := no
    have cx : c ≠ x := xc.symm
    have closed : ∀ v, v = ℓ ∨ v = m ∨ v = x ∨ v = w ∨ v = c := by
      intro v
      refine propagate G ht (fun v => v = ℓ ∨ v = m ∨ v = x ∨ v = w ∨ v = c) ℓ
        (Or.inl rfl) ?_ v
      rintro u d ud (rfl | rfl | rfl | rfl | rfl)
      · exact Or.inr (Or.inl ((P.leaf d).mp ud))
      · rcases (P.mid d).mp ud with h | h
        · exact Or.inl h
        · exact Or.inr (Or.inr (Or.inl h))
      · by_cases hd : d ∈ Rest ℓ m
        · exact Or.inr (Or.inr (Or.inr (Or.inl (lf u hx hxM xX xY d hd w hw ud xw))))
        simp only [Rest, Set.mem_setOf_eq, not_and_or, not_not] at hd
        rcases hd with rfl | rfl
        · exact absurd ((P.leaf u).mp ud.symm) xm
        · exact Or.inr (Or.inl rfl)
      · rcases mid_nbrs S hwM xc xw.symm wc d ud with h | h
        · exact Or.inr (Or.inr (Or.inl h))
        · exact Or.inr (Or.inr (Or.inr (Or.inr h)))
      · have hd : d ∈ Rest ℓ m := by
          refine ⟨?_, ?_⟩
          · rintro rfl
            exact hcR.2 ((P.leaf u).mp ud.symm)
          · rintro rfl
            rcases (P.mid u).mp ud.symm with h | h
            · exact hcR.1 h
            · exact cx h
        exact Or.inr (Or.inr (Or.inr (Or.inl (lf u hcR hcM cX cY d hd w hw ud wc.symm))))
    rcases closed Z with h | h | h | h | h
    · exact hZ.1 h
    · exact hZ.2 h
    · exact hxM (h ▸ hZM)
    · exact wZ h.symm
    · exact hcM (h ▸ hZM)
  rcases cXY with rfl | rfl
  · exact classify_step ht S P hm hX hZ hY hZM XZ ZY XY lf xX xY hw xw wc wZ
  · exact classify_step ht S P hm hY hZ hX hZM ZY.symm XZ.symm XY.symm
      (fun o ho hoM oY oX => lf o ho hoM oX oY) xY xX hw xw wc wZ

end Classify

section Final
open SimpleGraph

/-- The converse of `sds_index`. -/
lemma sds_of_index {k : ℕ} (f : Fin 3 ⊕ (Fin k × Bool) ≃ V) (side : Fin k → Bool)
    (h : ∀ a b, T.Adj (f a) (f b) ↔ fw side a b ∨ fw side b a) : SubdividedDoubleStar T := by
  refine ⟨k, f, side, fun u v => ?_⟩
  obtain ⟨a, rfl⟩ := f.surjective u
  obtain ⟨b, rfl⟩ := f.surjective v
  rw [h a b]
  simp only [fw, eq_ite_iff, Equiv.apply_eq_iff_eq]

/-- Assembling the indexing from the adjacency facts of the arms. -/
lemma sds_build {k : ℕ} {x z y : V} (wv lv : Fin k → V) (side : Fin k → Bool)
    (xz : T.Adj x z) (zy : T.Adj z y) (nxy : ¬ T.Adj x y)
    (zx : z ≠ x) (zy' : z ≠ y) (xy : x ≠ y)
    (wx : ∀ i, wv i ≠ x) (wz : ∀ i, wv i ≠ z) (wy : ∀ i, wv i ≠ y)
    (lx : ∀ i, lv i ≠ x) (lz : ∀ i, lv i ≠ z) (ly : ∀ i, lv i ≠ y)
    (wl : ∀ i j, wv i ≠ lv j) (winj : Function.Injective wv) (linj : Function.Injective lv)
    (a_xw : ∀ j, T.Adj x (wv j) ↔ side j = true)
    (a_yw : ∀ j, T.Adj y (wv j) ↔ side j = false)
    (a_zw : ∀ j, ¬ T.Adj z (wv j))
    (a_xl : ∀ j, ¬ T.Adj x (lv j)) (a_zl : ∀ j, ¬ T.Adj z (lv j)) (a_yl : ∀ j, ¬ T.Adj y (lv j))
    (a_ww : ∀ i j, ¬ T.Adj (wv i) (wv j))
    (a_wl : ∀ i j, T.Adj (wv i) (lv j) ↔ i = j)
    (a_ll : ∀ i j, ¬ T.Adj (lv i) (lv j))
    (cover : ∀ v, v = x ∨ v = z ∨ v = y ∨ (∃ i, v = wv i) ∨ ∃ i, v = lv i) :
    SubdividedDoubleStar T := by
  let F : Fin 3 ⊕ (Fin k × Bool) → V :=
    Sum.elim ![x, z, y] (fun p => cond p.2 (lv p.1) (wv p.1))
  have F0 : F (.inl 0) = x := rfl
  have F1 : F (.inl 1) = z := rfl
  have F2 : F (.inl 2) = y := rfl
  have Fw : ∀ i, F (.inr (i, false)) = wv i := fun _ => rfl
  have Fl : ∀ i, F (.inr (i, true)) = lv i := fun _ => rfl
  have inj : Function.Injective F := by
    intro a b hab
    rcases a with a | ⟨i, p⟩ <;> rcases b with b | ⟨j, q⟩
    · fin_cases a <;> fin_cases b <;>
        simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, F0, F1, F2] at hab ⊢ <;>
        first | rfl | exact absurd hab (by assumption) | exact absurd hab.symm (by assumption)
    · exfalso
      fin_cases a <;> cases q <;>
        simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, F0, F1, F2, Fw, Fl] at hab
      · exact wx j hab.symm
      · exact lx j hab.symm
      · exact wz j hab.symm
      · exact lz j hab.symm
      · exact wy j hab.symm
      · exact ly j hab.symm
    · exfalso
      fin_cases b <;> cases p <;>
        simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, F0, F1, F2, Fw, Fl] at hab
      · exact wx i hab
      · exact lx i hab
      · exact wz i hab
      · exact lz i hab
      · exact wy i hab
      · exact ly i hab
    · cases p <;> cases q <;> simp only [Fw, Fl] at hab
      · rw [winj hab]
      · exact absurd hab (wl i j)
      · exact absurd hab.symm (wl j i)
      · rw [linj hab]
  have surj : Function.Surjective F := by
    intro v
    rcases cover v with rfl | rfl | rfl | ⟨i, rfl⟩ | ⟨i, rfl⟩
    · exact ⟨_, F0⟩
    · exact ⟨_, F1⟩
    · exact ⟨_, F2⟩
    · exact ⟨_, Fw i⟩
    · exact ⟨_, Fl i⟩
  have nyx : ¬ T.Adj y x := fun h => nxy h.symm
  have adj : ∀ a b, T.Adj (F a) (F b) ↔ fw side a b ∨ fw side b a := by
    intro a b
    rcases a with a | ⟨i, p⟩ <;> rcases b with b | ⟨j, q⟩
    · fin_cases a <;> fin_cases b <;>
        simp [F, fw, xz, zy, xz.symm, zy.symm, nxy, nyx]
    · fin_cases a <;> cases q <;> cases hs : side j <;>
        simp [F, fw, hs, a_xw, a_yw, a_zw, a_xl, a_zl, a_yl]
    · rw [adj_comm, or_comm]
      fin_cases b <;> cases p <;> cases hs : side i <;>
        simp [F, fw, hs, a_xw, a_yw, a_zw, a_xl, a_zl, a_yl]
    · have a_lw : ∀ i j, T.Adj (lv i) (wv j) ↔ i = j := fun i j => by
        rw [adj_comm, a_wl, eq_comm]
      have hne : ∀ (r : Fin k × Bool) (c : Bool),
          ((Sum.inr r : Fin 3 ⊕ (Fin k × Bool)) = if c = true then .inl 0 else .inl 2) ↔ False :=
        fun r c => by cases c <;> simp
      cases p <;> cases q <;> simp [F, fw, a_ww, a_wl, a_lw, a_ll, hne]
      all_goals exact eq_comm
  exact sds_of_index T (Equiv.ofBijective F ⟨inj, surj⟩) side adj

variable [Fintype V]

/-- The recognisable form gives the explicit indexing of a subdivided double star. -/
theorem sds_of_sds' (ht : T.IsTree) {M : Set V} (S : Subdiv T M) (h : SDS' T M) :
    SubdividedDoubleStar T := by
  classical
  obtain ⟨x, z, y, hz, xz, zy, xy, lf⟩ := h
  have hxM : x ∉ M := fun h => (S.bip x z xz).mp h hz
  have hyM : y ∉ M := (S.bip z y zy).mp hz
  -- each midpoint other than `z` is an arm: one centre and one leaf
  have arm : ∀ w, w ∈ M ∧ w ≠ z → ∃ c l, (c = x ∨ c = y) ∧ (l ≠ x ∧ l ≠ y ∧ l ∉ M) ∧
      (∀ t, T.Adj w t ↔ t = c ∨ t = l) ∧ (∀ t, T.Adj l t ↔ t = w) := by
    rintro w ⟨hw, wz⟩
    obtain ⟨a, b, ab, e⟩ := S.deg2 w hw
    have wa := (e a).mpr (Or.inl rfl)
    have wb := (e b).mpr (Or.inr rfl)
    have haM : a ∉ M := (S.bip w a wa).mp hw
    have hbM : b ∉ M := (S.bip w b wb).mp hw
    -- not both ends are centres
    have notboth : ¬ ((a = x ∨ a = y) ∧ (b = x ∨ b = y)) := by
      rintro ⟨ha, hb⟩
      have wx : T.Adj w x ∧ T.Adj w y := by
        rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
        · exact absurd rfl ab
        · exact ⟨wa, wb⟩
        · exact ⟨wb, wa⟩
        · exact absurd rfl ab
      exact no_square T ht xz zy wx.2.symm wx.1 xy (Ne.symm wz)
    -- a leaf end: its only neighbour is `w`
    have leafend : ∀ l, T.Adj w l → l ∉ M → l ≠ x → l ≠ y → ∀ t, T.Adj l t ↔ t = w :=
      fun l wl hlM lx ly t => ⟨fun lt => lf l hlM lx ly t w lt wl.symm, fun e => e ▸ wl.symm⟩
    -- at least one end is a centre
    have one : (a = x ∨ a = y) ∨ (b = x ∨ b = y) := by
      by_contra no
      push Not at no
      obtain ⟨⟨ax, ay⟩, bx, by'⟩ := no
      have closed : ∀ v, v = a ∨ v = w ∨ v = b := by
        intro v
        refine propagate T ht (fun v => v = a ∨ v = w ∨ v = b) w (Or.inr (Or.inl rfl)) ?_ v
        rintro u t ut (rfl | rfl | rfl)
        · exact Or.inr (Or.inl ((leafend u wa haM ax ay t).mp ut))
        · rcases (e t).mp ut with h | h
          · exact Or.inl h
          · exact Or.inr (Or.inr h)
        · exact Or.inr (Or.inl ((leafend u wb hbM bx by' t).mp ut))
      rcases closed z with h | h | h
      · exact haM (h ▸ hz)
      · exact wz h.symm
      · exact hbM (h ▸ hz)
    rcases one with ha | hb
    · have hb : b ≠ x ∧ b ≠ y := by
        constructor <;> intro h' <;> exact notboth ⟨ha, by tauto⟩
      exact ⟨a, b, ha, ⟨hb.1, hb.2, hbM⟩, e, leafend b wb hbM hb.1 hb.2⟩
    · have ha : a ≠ x ∧ a ≠ y := by
        constructor <;> intro h' <;> exact notboth ⟨by tauto, hb⟩
      exact ⟨b, a, hb, ⟨ha.1, ha.2, haM⟩, fun t => by rw [e t]; tauto,
        leafend a wa haM ha.1 ha.2⟩
  -- enumerate the arm midpoints
  let Mid : Finset V := Finset.univ.filter (fun w => w ∈ M ∧ w ≠ z)
  let e : Fin Mid.card ≃ Mid := Mid.equivFin.symm
  let wv : Fin Mid.card → V := fun i => (e i).val
  have hwv : ∀ i, wv i ∈ M ∧ wv i ≠ z := fun i => (Finset.mem_filter.mp (e i).2).2
  let cen : Fin Mid.card → V := fun i => (arm (wv i) (hwv i)).choose
  let lv : Fin Mid.card → V := fun i => (arm (wv i) (hwv i)).choose_spec.choose
  have spec : ∀ i, (cen i = x ∨ cen i = y) ∧ (lv i ≠ x ∧ lv i ≠ y ∧ lv i ∉ M) ∧
      (∀ t, T.Adj (wv i) t ↔ t = cen i ∨ t = lv i) ∧ (∀ t, T.Adj (lv i) t ↔ t = wv i) :=
    fun i => (arm (wv i) (hwv i)).choose_spec.choose_spec
  let side : Fin Mid.card → Bool := fun i => decide (cen i = x)
  have winj : Function.Injective wv := fun i j h => e.injective (Subtype.ext h)
  have linj : Function.Injective lv := by
    intro i j h
    apply winj
    exact ((spec j).2.2.2 (wv i)).mp (h ▸ ((spec i).2.2.2 (wv i)).mpr rfl)
  have zx : z ≠ x := fun h => hxM (h ▸ hz)
  have zy' : z ≠ y := fun h => hyM (h ▸ hz)
  have wx : ∀ i, wv i ≠ x := fun i h => hxM (h ▸ (hwv i).1)
  have wy : ∀ i, wv i ≠ y := fun i h => hyM (h ▸ (hwv i).1)
  have wl : ∀ i j, wv i ≠ lv j := fun i j h => (spec j).2.1.2.2 (h ▸ (hwv i).1)
  have lz : ∀ i, lv i ≠ z := fun i h => (spec i).2.1.2.2 (h ▸ hz)
  have nadjMM : ∀ u v, u ∈ M → v ∈ M → ¬ T.Adj u v := fun u v hu hv a => (S.bip u v a).mp hu hv
  have nadjNN : ∀ u v, u ∉ M → v ∉ M → ¬ T.Adj u v := fun u v hu hv a =>
    hu ((S.bip u v a).mpr hv)
  have a_xw : ∀ j, T.Adj x (wv j) ↔ side j = true := by
    intro j
    rw [adj_comm, (spec j).2.2.1 x]
    simp only [side, decide_eq_true_eq]
    constructor
    · rintro (h | h)
      · exact h.symm
      · exact absurd h.symm (spec j).2.1.1
    · exact fun h => Or.inl h.symm
  have a_yw : ∀ j, T.Adj y (wv j) ↔ side j = false := by
    intro j
    rw [adj_comm, (spec j).2.2.1 y]
    simp only [side, decide_eq_false_iff_not]
    constructor
    · rintro (h | h)
      · rw [← h]; exact Ne.symm xy
      · exact absurd h.symm (spec j).2.1.2.1
    · intro h
      rcases (spec j).1 with h' | h'
      · exact absurd h' h
      · exact Or.inl h'.symm
  have a_lfix : ∀ j t, T.Adj t (lv j) → t = wv j := fun j t h => ((spec j).2.2.2 t).mp h.symm
  refine sds_build T wv lv side xz zy (nadjNN x y hxM hyM) zx zy' xy wx (fun i => (hwv i).2) wy
    (fun i => (spec i).2.1.1) lz (fun i => (spec i).2.1.2.1) wl winj linj a_xw a_yw
    (fun j => nadjMM z (wv j) hz (hwv j).1)
    (fun j h => wx j (a_lfix j x h).symm) (fun j h => (hwv j).2 (a_lfix j z h).symm)
    (fun j h => wy j (a_lfix j y h).symm)
    (fun i j => nadjMM _ _ (hwv i).1 (hwv j).1)
    (fun i j => by
      constructor
      · intro h
        exact winj (a_lfix j (wv i) h)
      · rintro rfl
        exact ((spec i).2.2.2 (wv i)).mpr rfl |>.symm)
    (fun i j => nadjNN _ _ (spec i).2.1.2.2 (spec j).2.1.2.2) ?_
  -- every vertex is a centre, `z`, an arm midpoint or an arm leaf
  intro v
  by_cases hv : v ∈ M
  · by_cases vz : v = z
    · exact Or.inr (Or.inl vz)
    have mem : v ∈ Mid := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv, vz⟩
    refine Or.inr (Or.inr (Or.inr (Or.inl ⟨e.symm ⟨v, mem⟩, ?_⟩)))
    simp [wv]
  by_cases vx : v = x
  · exact Or.inl vx
  by_cases vy : v = y
  · exact Or.inr (Or.inr (Or.inl vy))
  -- a leaf: its neighbour is an arm midpoint
  have nt : Nontrivial V := ⟨x, z, T.ne_of_adj xz⟩
  obtain ⟨c, vc⟩ := ht.connected.preconnected.exists_adj_of_nontrivial v
  have hc : c ∈ M := by
    by_contra h'
    exact hv ((S.bip v c vc).mpr h')
  have cz : c ≠ z := by
    rintro rfl
    rcases mid_nbrs S hz xy xz.symm zy v vc.symm with h' | h'
    · exact vx h'
    · exact vy h'
  have mem : c ∈ Mid := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc, cz⟩
  refine Or.inr (Or.inr (Or.inr (Or.inr ⟨e.symm ⟨c, mem⟩, ?_⟩)))
  have wvi : wv (e.symm ⟨c, mem⟩) = c := by simp [wv]
  have vc' : T.Adj (wv (e.symm ⟨c, mem⟩)) v := by rw [wvi]; exact vc.symm
  rcases ((spec (e.symm ⟨c, mem⟩)).2.2.1 v).mp vc' with h' | h'
  · rcases (spec (e.symm ⟨c, mem⟩)).1 with h'' | h''
    · exact absurd (h'.trans h'') vx
    · exact absurd (h'.trans h'') vy
  · exact h'

end Final

/-- Equality holds exactly for trees obtained by attaching any number of leaves
to each endpoint of an edge and then subdividing every edge once. -/
theorem main_theorem [Fintype V] (hT : T.IsTree) (hn : 2 ≤ Fintype.card V) :
    LLValue T (Fintype.card V) ↔ SubdividedDoubleStar T := by
  by_cases parity : Odd (Fintype.card V)
  · refine ⟨fun h => ?_, sds_value T⟩
    classical
    have S := subdiv_of_value T hT h hn
    have n3 : 3 ≤ Fintype.card V := by
      obtain ⟨k, hk⟩ := parity
      omega
    rcases classify (Fintype.card V) T _ rfl parity n3 hT S with h' | ⟨p, inj, chain, h0, h8⟩
    · exact sds_of_sds' T hT S h'
    · have b := p9_bound (Fintype.card V) T _ rfl parity hT S p inj chain h0 h8
      have := h.2 b
      omega
  constructor
  · exact fun h => (parity (odd_value T h hn)).elim
  · rintro ⟨k, f, _⟩
    have e := Fintype.card_congr f
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_bool,
      Fintype.card_fin] at e
    exact (parity ⟨k+1, by omega⟩).elim

lemma hypotheses_realized :
    ∃ G : SimpleGraph (Fin 3), G.IsTree ∧ 2 ≤ Fintype.card (Fin 3) := by
  exact ⟨SimpleGraph.pathGraph 3, SimpleGraph.isTree_pathGraph_add_one 2, by simp⟩

lemma single_edge :
    LLValue (SimpleGraph.pathGraph 2) 3 ∧
    ¬ SubdividedDoubleStar (SimpleGraph.pathGraph 2) := by
  constructor
  · apply adjacent_pair _ 0 1
    · simp [SimpleGraph.pathGraph_adj]
    · intro w
      fin_cases w <;> simp [SimpleGraph.pathGraph_adj]
  · rintro ⟨k, f, _⟩
    have e := Fintype.card_congr f
    simp at e
    omega

lemma path_three :
    LLValue (SimpleGraph.pathGraph 3) 3 ∧
    SubdividedDoubleStar (SimpleGraph.pathGraph 3) := by
  have h : LLValue (SimpleGraph.pathGraph 3) 3 := by
    apply adjacent_pair _ 0 1
    · simp [SimpleGraph.pathGraph_adj]
    · intro w
      fin_cases w <;> simp [SimpleGraph.pathGraph_adj]
  exact ⟨h, (main_theorem _ (SimpleGraph.isTree_pathGraph_add_one 2) (by simp)).mp
    (by simpa using h)⟩

lemma path_seven :
    LLValue (SimpleGraph.pathGraph 7) 7 ∧
    SubdividedDoubleStar (SimpleGraph.pathGraph 7) := by
  suffices h : SubdividedDoubleStar (SimpleGraph.pathGraph 7) from
    ⟨by simpa using (main_theorem _ (SimpleGraph.isTree_pathGraph_add_one 6)
      (by simp)).mpr h, h⟩
  let f : Fin 3 ⊕ (Fin 2 × Bool) ≃ Fin 7 :=
    { toFun := Sum.elim ![2,3,4] (fun p =>
        if p.1 = 0 then (if p.2 then 0 else 1) else (if p.2 then 6 else 5))
      invFun := ![.inr (0,true), .inr (0,false), .inl 0, .inl 1, .inl 2,
        .inr (1,false), .inr (1,true)]
      left_inv := by
        rintro (i | ⟨i,b⟩)
        · fin_cases i <;> rfl
        · fin_cases i <;> cases b <;> rfl
      right_inv := by intro i; fin_cases i <;> rfl }
  refine ⟨2, f, fun i => decide (i = 0), ?_⟩
  dsimp only
  simp only [SimpleGraph.pathGraph_adj, Fin.exists_fin_succ, Fin.exists_fin_zero]
  unfold f
  decide +kernel

lemma path_nine :
    ¬ LLValue (SimpleGraph.pathGraph 9) 9 ∧
    ¬ SubdividedDoubleStar (SimpleGraph.pathGraph 9) := by
  suffices h : ¬ SubdividedDoubleStar (SimpleGraph.pathGraph 9) from
    ⟨fun e => h ((main_theorem _ (SimpleGraph.isTree_pathGraph_add_one 8)
      (by simp)).mp (by simpa using e)), h⟩
  rintro ⟨k, f, side, edges⟩
  dsimp only at edges
  simp only [SimpleGraph.pathGraph_adj] at edges
  let z := f (.inl 1)
  have hx := (edges (f (.inl 0)) z).mpr (.inl (.inl ⟨rfl,rfl⟩))
  have hy := (edges z (f (.inl 2))).mpr (.inl (.inr (.inl ⟨rfl,rfl⟩)))
  have near (v : Fin 9) : v.val ≤ z.val + 3 ∧ z.val ≤ v.val + 3 := by
    obtain ⟨i,rfl⟩ := f.surjective v
    rcases i with i | ⟨i,b⟩
    · fin_cases i <;> simp only [Fin.zero_eta, Fin.reduceFinMk] <;> unfold z at * <;> omega
    · have hm := (edges (f (.inr (i,false)))
        (if side i then f (.inl 0) else f (.inl 2))).mpr
        (.inl (.inr (.inr ⟨i,rfl,.inl rfl⟩)))
      have hl := (edges (f (.inr (i,false))) (f (.inr (i,true)))).mpr
        (.inl (.inr (.inr ⟨i,rfl,.inr rfl⟩)))
      split at hm <;> cases b <;> omega
  have a := near 0
  have b := near 8
  simp at a b
  omega

end P032
