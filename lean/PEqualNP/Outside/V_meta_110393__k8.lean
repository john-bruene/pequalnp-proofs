import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_110393__k8

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def stepW (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

lemma wires_eq_foldl (C : Circuit) (x : List Bool) :
    C.wires x = C.gates.foldl stepW x := rfl

def evalN (n : ℕ) (C : Circuit) (x : ℕ → Bool) : Bool :=
  C.eval ((List.range n).map x)

def upd (x : ℕ → Bool) (i : ℕ) (v : Bool) : ℕ → Bool :=
  fun k => if k = i then v else x k

def contractF (a b : ℕ) (f : (ℕ → Bool) → Bool) : (ℕ → Bool) → Bool :=
  fun y => f (fun k => if k < b then y k else if k = b then y a else y (k - 1))

def allEss (n : ℕ) (f : (ℕ → Bool) → Bool) : Bool :=
  (List.range n).all fun i =>
    (List.range (2 ^ n)).any fun r =>
      f r.testBit != f (upd r.testBit i (!(r.testBit i)))

def isTwin (isOr : Bool) (n a b : ℕ) (f : (ℕ → Bool) → Bool) : Bool :=
  (List.range (2 ^ n)).all fun r =>
    let x := r.testBit
    (f (upd (upd x a false) b true) == f (upd (upd x a isOr) b isOr)) &&
    (f (upd (upd x a true) b false) == f (upd (upd x a isOr) b isOr))

def canReduce : ℕ → ((ℕ → Bool) → Bool) → Bool
  | 0, _ => true
  | 1, _ => true
  | m + 2, f =>
    if !(allEss (m + 2) f) then true
    else
      (List.range (m + 2)).any fun a =>
        (List.range (m + 2)).any fun b =>
          decide (a < b) &&
          (isTwin false (m + 2) a b f || isTwin true (m + 2) a b f) &&
          canReduce (m + 1) (contractF a b f)

def effIn (m : ℕ) (g : Gate) : Finset ℕ :=
  match g.op with
  | GateOp.not => (g.inputs.take 1).toFinset.filter (· < m)
  | _ => g.inputs.toFinset.filter (· < m)

def back (n : ℕ) : List Gate → Finset ℕ → Finset ℕ
  | [], S => S.filter (· < n)
  | g :: gs, S =>
    let S₁ := back (n + 1) gs S
    if n ∈ S₁ then (S₁.erase n) ∪ effIn n g else S₁

lemma back_sub (n : ℕ) (gs : List Gate) (S : Finset ℕ) :
    back n gs S ⊆ Finset.range n := by
  induction gs generalizing n with
  | nil =>
    intro x hx
    simp only [back, Finset.mem_filter] at hx
    exact Finset.mem_range.mpr hx.2
  | cons g gs ih =>
    intro x hx
    have hsub := ih (n + 1)
    simp only [back] at hx
    split_ifs at hx with hn
    · rcases Finset.mem_union.mp hx with hx1 | hx2
      · have h1 := Finset.mem_erase.mp hx1
        have h2 := Finset.mem_range.mp (hsub h1.2)
        exact Finset.mem_range.mpr (by omega)
      · unfold effIn at hx2
        rcases hg : g.op <;>
        · rw [hg] at hx2
          simp only [Finset.mem_filter] at hx2
          exact Finset.mem_range.mpr hx2.2
    · have h2 := Finset.mem_range.mp (hsub hx)
      have hne : x ≠ n := fun e => hn (e ▸ hx)
      exact Finset.mem_range.mpr (by omega)

lemma effIn_card (m : ℕ) (g : Gate)
    (hg : g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2) :
    (effIn m g).card ≤ 2 := by
  unfold effIn
  cases hop : g.op with
  | not =>
    calc ((g.inputs.take 1).toFinset.filter (· < m)).card
      _ ≤ (g.inputs.take 1).toFinset.card := Finset.card_filter_le _ _
      _ ≤ (g.inputs.take 1).length := List.toFinset_card_le _
      _ ≤ 2 := by simp
  | _ =>
    calc (g.inputs.toFinset.filter (· < m)).card
      _ ≤ g.inputs.toFinset.card := Finset.card_filter_le _ _
      _ ≤ g.inputs.length := List.toFinset_card_le _
      _ ≤ 2 := hg.2

lemma back_card (n : ℕ) (gs : List Gate)
    (hfan : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2)
    (S : Finset ℕ) :
    (back n gs S).card ≤ S.card + gs.length := by
  induction gs generalizing n with
  | nil =>
    simp only [back, List.length_nil, Nat.add_zero]
    exact Finset.card_filter_le _ _
  | cons g gs ih =>
    have ih1 := ih (n + 1) (fun h hh => hfan h (List.mem_cons_of_mem _ hh))
    simp only [back, List.length_cons]
    set S₁ := back (n + 1) gs S
    split_ifs with hn
    · have hc1 : (S₁.erase n ∪ effIn n g).card ≤ (S₁.erase n).card + (effIn n g).card :=
        Finset.card_union_le _ _
      have hc2 : (S₁.erase n).card + 1 = S₁.card := Finset.card_erase_add_one hn
      have hc3 := effIn_card n g (hfan g List.mem_cons_self)
      omega
    · omega

lemma getD_ge_false (w : List Bool) (i : ℕ) (hi : w.length ≤ i) :
    w.getD i false = false := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none hi]
  rfl

lemma eval_gate_congr (g : Gate)
    (hg : g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2)
    (x y : List Bool) (hlen : x.length = y.length)
    (heq : ∀ i ∈ effIn x.length g, x.getD i false = y.getD i false) :
    g.op.eval (g.inputs.map fun i => x.getD i false) =
      g.op.eval (g.inputs.map fun i => y.getD i false) := by
  have helper : ∀ i ∈ g.inputs, g.op ≠ GateOp.not → x.getD i false = y.getD i false := by
    intro i hi hnot
    by_cases hlt : i < x.length
    · apply heq i
      unfold effIn
      cases hop : g.op with
      | not => exact absurd hop hnot
      | _ => exact Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hi, hlt⟩
    · rw [getD_ge_false x i (by omega), getD_ge_false y i (by omega)]
  rcases hg.1 with hop | hop | hop
  · rw [hop]
    congr 1
    exact List.map_congr_left fun i hi => helper i hi (by simp [hop])
  · rw [hop]
    congr 1
    exact List.map_congr_left fun i hi => helper i hi (by simp [hop])
  · simp only [Set.mem_singleton_iff] at hop
    rw [hop]
    cases hinp : g.inputs with
    | nil => rfl
    | cons a rest =>
      simp only [List.map_cons, GateOp.eval, List.headD_cons]
      congr 1
      by_cases hlt : a < x.length
      · apply heq a
        simp [effIn, hop, hinp, hlt]
      · rw [getD_ge_false x a (by omega), getD_ge_false y a (by omega)]

lemma back_congr (gs : List Gate)
    (hfan : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2)
    (x y : List Bool) (hlen : x.length = y.length) (S : Finset ℕ)
    (hxy : ∀ i ∈ back x.length gs S, x.getD i false = y.getD i false) :
    ∀ w ∈ S, (gs.foldl stepW x).getD w false = (gs.foldl stepW y).getD w false := by
  induction gs generalizing x y with
  | nil =>
    intro w hw
    simp only [List.foldl_nil]
    by_cases hlt : w < x.length
    · exact hxy w (Finset.mem_filter.mpr ⟨hw, hlt⟩)
    · rw [getD_ge_false x w (by omega), getD_ge_false y w (by omega)]
  | cons g gs ih =>
    set bx := g.op.eval (g.inputs.map fun i => x.getD i false)
    set by_ := g.op.eval (g.inputs.map fun i => y.getD i false)
    simp only [List.foldl_cons]
    apply ih (fun h hh => hfan h (List.mem_cons_of_mem _ hh)) (x ++ [bx]) (y ++ [by_])
      (by simp [hlen])
    intro k hk
    have hk_len : (x ++ [bx]).length = x.length + 1 := by simp
    rw [hk_len] at hk
    have hk_lt : k < x.length + 1 := Finset.mem_range.mp (back_sub (x.length + 1) gs S hk)
    by_cases hkn : k < x.length
    · rw [List.getD_append x [bx] false k hkn,
          List.getD_append y [by_] false k (by omega)]
      apply hxy k
      simp only [back]
      split_ifs with hn
      · exact Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨by omega, hk⟩)
      · exact hk
    · have hkeq : k = x.length := by omega
      subst hkeq
      rw [List.getD_append_right x [bx] false x.length (le_refl _),
          Nat.sub_self,
          List.getD_append_right y [by_] false x.length (by omega),
          hlen, Nat.sub_self]
      simp only [List.getD_cons_zero]
      apply eval_gate_congr g (hfan g List.mem_cons_self) x y hlen
      intro i hi
      apply hxy i
      simp only [back, hk, ↓reduceIte]
      exact Finset.mem_union_right _ hi

lemma effIn_eq_two (m : ℕ) (g : Gate)
    (hg : g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2)
    (hc : (effIn m g).card = 2) :
    (g.op = GateOp.and ∨ g.op = GateOp.or) ∧
    ∃ u v : ℕ, u ≠ v ∧ u < m ∧ v < m ∧ g.inputs = [u, v] ∧ effIn m g = {u, v} := by
  have hnot : g.op ≠ GateOp.not := by
    intro hn
    have : (effIn m g).card ≤ 1 := by
      unfold effIn
      rw [hn]
      calc ((g.inputs.take 1).toFinset.filter (· < m)).card
        _ ≤ (g.inputs.take 1).toFinset.card := Finset.card_filter_le _ _
        _ ≤ (g.inputs.take 1).length := List.toFinset_card_le _
        _ ≤ 1 := by simp
    omega
  have hop : g.op = GateOp.and ∨ g.op = GateOp.or := by
    rcases hg.1 with h | h | h
    · exact Or.inl h
    · exact Or.inr h
    · exact absurd h hnot
  refine ⟨hop, ?_⟩
  have heff : effIn m g = g.inputs.toFinset.filter (· < m) := by
    rcases hop with h | h <;> simp [effIn, h]
  rw [heff] at hc
  cases hl : g.inputs with
  | nil => simp [hl] at hc
  | cons u rest =>
    cases rest with
    | nil =>
      rw [hl] at hc
      have hle : ([u].toFinset.filter (· < m)).card ≤ ([u].toFinset).card := Finset.card_filter_le _ _
      rw [hc] at hle
      simp at hle
    | cons v rest2 =>
      have hr2 : rest2 = [] := by
        have := hg.2
        rw [hl] at this
        cases rest2 <;> simp at this ⊢
      subst hr2
      rw [hl] at hc heff
      by_cases huv : u = v
      · subst huv
        have hle : ([u, u].toFinset.filter (· < m)).card ≤ ([u, u].toFinset).card := Finset.card_filter_le _ _
        rw [hc] at hle
        simp at hle
      by_cases hu : u < m
      · by_cases hv : v < m
        · refine ⟨u, v, huv, hu, hv, rfl, ?_⟩
          rw [heff]
          ext z
          simp only [List.toFinset_cons, List.toFinset_nil, insert_empty_eq,
            Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨ rfl | rfl, _ ⟩ <;> simp
          · rintro (rfl | rfl)
            · exact ⟨Or.inl rfl, hu⟩
            · exact ⟨Or.inr rfl, hv⟩
        · have hsub : ([u, v].toFinset.filter (· < m)) ⊆ {u} := by
            intro z hz
            simp only [List.toFinset_cons, List.toFinset_nil, Finset.mem_filter,
              Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty, or_false] at hz ⊢
            rcases hz.1 with rfl | rfl
            · rfl
            · exact absurd hz.2 hv
          have hle := Finset.card_le_card hsub
          simp only [Finset.card_singleton] at hle
          omega
      · have hsub : ([u, v].toFinset.filter (· < m)) ⊆ {v} := by
          intro z hz
          simp only [List.toFinset_cons, List.toFinset_nil, Finset.mem_filter,
            Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty, or_false] at hz ⊢
          rcases hz.1 with rfl | rfl
          · exact absurd hz.2 hu
          · rfl
        have hle := Finset.card_le_card hsub
        simp only [Finset.card_singleton] at hle
        omega

def remapW (a b n w : ℕ) : ℕ :=
  if w < b then w
  else if w = b then a
  else if w < n then w - 1
  else if w = n then a
  else w - 2

lemma remap_sim (a b n : ℕ) (hab : a < b) (hbn : b < n)
    (gs : List Gate) (x y : List Bool)
    (hlenx : n + 1 ≤ x.length)
    (hleny : y.length + 2 = x.length)
    (hag : ∀ w, y.getD (remapW a b n w) false = x.getD w false) :
    ∀ w, ((gs.map fun g => Gate.mk g.op (g.inputs.map (remapW a b n))).foldl stepW y).getD
        (remapW a b n w) false =
      (gs.foldl stepW x).getD w false := by
  induction gs generalizing x y with
  | nil => exact hag
  | cons g gs ih =>
    simp only [List.map_cons, List.foldl_cons]
    set bx := g.op.eval (g.inputs.map fun i => x.getD i false)
    have hby : (Gate.mk g.op (g.inputs.map (remapW a b n))).op.eval
        ((Gate.mk g.op (g.inputs.map (remapW a b n))).inputs.map fun i => y.getD i false) = bx := by
      simp only [List.map_map, Function.comp_def, hag, bx]
    change ∀ w, ((gs.map fun g => Gate.mk g.op (g.inputs.map (remapW a b n))).foldl stepW
        (y ++ [_])).getD (remapW a b n w) false = (gs.foldl stepW (x ++ [bx])).getD w false
    rw [hby]
    apply ih (x ++ [bx]) (y ++ [bx]) (by simp; omega) (by simp; omega)
    intro w
    by_cases hwx : w < x.length
    · have hwy : remapW a b n w < y.length := by
        unfold remapW
        split_ifs <;> omega
      rw [List.getD_append y [bx] false _ hwy, List.getD_append x [bx] false w hwx]
      exact hag w
    · have hwgt : n < w := by omega
      have hrw : remapW a b n w = w - 2 := by
        unfold remapW
        split_ifs <;> omega
      rw [hrw]
      by_cases hweq : w = x.length
      · subst hweq
        have hy_eq : x.length - 2 = y.length := by omega
        rw [hy_eq,
            List.getD_append_right y [bx] false y.length (le_refl _),
            Nat.sub_self,
            List.getD_append_right x [bx] false x.length (le_refl _),
            Nat.sub_self]
      · rw [getD_ge_false (y ++ [bx]) (w - 2) (by simp; omega),
            getD_ge_false (x ++ [bx]) w (by simp; omega)]

theorem canReduce_of_circuit :
    ∀ (n : ℕ) (f : (ℕ → Bool) → Bool) (C : Circuit),
      FanInTwo C → C.size + 1 ≤ n →
      (∀ x : ℕ → Bool, evalN n C x = f x) →
      canReduce n f = true
  | 0, _, _, _, _, _ => rfl
  | 1, _, _, _, _, _ => rfl
  | m + 2, f, C, hfan, hsz, hev => by
    unfold canReduce
    by_cases hess : allEss (m + 2) f = true
    · rw [hess]; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      set n := m + 2
      have hall_in : Finset.range n ⊆ back n C.gates {C.output} := by
        intro i hi
        have hil : i ∈ List.range n := List.mem_range.mpr (Finset.mem_range.mp hi)
        have hex := List.all_eq_true.mp hess i hil
        rw [List.any_eq_true] at hex
        obtain ⟨r, _, hne⟩ := hex
        rw [bne_iff_ne] at hne
        by_contra hni
        apply hne
        rw [← hev r.testBit, ← hev (upd r.testBit i (!(r.testBit i)))]
        unfold evalN Circuit.eval
        rw [wires_eq_foldl, wires_eq_foldl]
        apply back_congr C.gates hfan
          ((List.range n).map r.testBit)
          ((List.range n).map (upd r.testBit i (!(r.testBit i))))
          (by simp) {C.output} ?_ C.output (Finset.mem_singleton_self _)
        intro k hk
        have hkn : k < n := Finset.mem_range.mp (back_sub n C.gates {C.output} (by simpa using hk))
        have hki : k ≠ i := fun e => hni (e ▸ by simpa using hk)
        rw [List.getD_eq_getElem _ _ (by simpa using hkn),
            List.getD_eq_getElem _ _ (by simpa using hkn)]
        simp [upd, hki]
      have hcard_ge : n ≤ (back n C.gates {C.output}).card := by
        simpa using Finset.card_le_card hall_in
      cases hgs : C.gates with
      | nil =>
        have hc := back_card n [] (by simp) {C.output}
        rw [hgs] at hcard_ge
        simp at hc
        omega
      | cons g rest =>
        have hrest_len : rest.length ≤ m := by
          unfold Circuit.size at hsz
          rw [hgs, List.length_cons] at hsz
          omega
        have hfan_g := hfan g (by simp [hgs])
        have hfan_rest : ∀ h ∈ rest, h.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ h.inputs.length ≤ 2 :=
          fun h hh => hfan h (by simp [hgs, hh])
        set S₁ := back (n + 1) rest {C.output}
        have hS1_card : S₁.card ≤ 1 + rest.length := by
          simpa using back_card (n + 1) rest hfan_rest {C.output}
        rw [hgs] at hcard_ge
        simp only [back] at hcard_ge
        change n ≤ (if n ∈ S₁ then S₁.erase n ∪ effIn n g else S₁).card at hcard_ge
        have hn_mem : n ∈ S₁ := by
          by_contra hnm
          rw [ite_cond_eq_false _ _ (eq_false hnm)] at hcard_ge
          omega
        rw [ite_cond_eq_true _ _ (eq_true hn_mem)] at hcard_ge
        have hunion := Finset.card_union_add_card_inter (S₁.erase n) (effIn n g)
        have herase : (S₁.erase n).card + 1 = S₁.card := Finset.card_erase_add_one hn_mem
        have heff_le := effIn_card n g hfan_g
        have heff_eq : (effIn n g).card = 2 := by omega
        have hinter_eq : ((S₁.erase n) ∩ effIn n g).card = 0 := by omega
        have hinter_empty : (S₁.erase n) ∩ effIn n g = ∅ := Finset.card_eq_zero.mp hinter_eq
        obtain ⟨hop, u, v, huv, hu, hv, hinp, heff_set⟩ := effIn_eq_two n g hfan_g heff_eq
        set a := min u v
        set b := max u v
        have hab : a < b := by
          rcases Nat.lt_or_gt_of_ne huv with h | h
          · simp [a, b, Nat.min_eq_left (le_of_lt h), Nat.max_eq_right (le_of_lt h), h]
          · simp [a, b, Nat.min_eq_right (le_of_lt h), Nat.max_eq_left (le_of_lt h), h]
        have hbn : b < n := Nat.max_lt.mpr ⟨hu, hv⟩
        have han : a < n := lt_trans hab hbn
        have ha_nin : a ∉ S₁.erase n := by
          intro hm
          have hmem : a ∈ effIn n g := by
            rw [heff_set]
            rcases min_choice u v with h | h <;> simp [a, h]
          have : a ∈ (S₁.erase n) ∩ effIn n g := Finset.mem_inter.mpr ⟨hm, hmem⟩
          rw [hinter_empty] at this; exact Finset.notMem_empty _ this
        have hb_nin : b ∉ S₁.erase n := by
          intro hm
          have hmem : b ∈ effIn n g := by
            rw [heff_set]
            rcases max_choice u v with h | h <;> simp [b, h]
          have : b ∈ (S₁.erase n) ∩ effIn n g := Finset.mem_inter.mpr ⟨hm, hmem⟩
          rw [hinter_empty] at this; exact Finset.notMem_empty _ this
        have pair_congr : ∀ x₁ x₂ : ℕ → Bool,
            (∀ k < n, k ≠ a → k ≠ b → x₁ k = x₂ k) →
            g.op.eval [x₁ u, x₁ v] = g.op.eval [x₂ u, x₂ v] →
            f x₁ = f x₂ := by
          intro x₁ x₂ hout hgate
          rw [← hev x₁, ← hev x₂]
          unfold evalN Circuit.eval
          rw [wires_eq_foldl, wires_eq_foldl, hgs]
          simp only [List.foldl_cons]
          have hbx1 : stepW ((List.range n).map x₁) g =
              ((List.range n).map x₁) ++ [g.op.eval [x₁ u, x₁ v]] := by
            unfold stepW
            rw [hinp]
            have gu : ((List.range n).map x₁).getD u false = x₁ u := by
              rw [List.getD_eq_getElem ((List.range n).map x₁) false (by simpa using hu)]
              simp
            have gv : ((List.range n).map x₁).getD v false = x₁ v := by
              rw [List.getD_eq_getElem ((List.range n).map x₁) false (by simpa using hv)]
              simp
            simp only [List.map_cons, List.map_nil, gu, gv]
          have hbx2 : stepW ((List.range n).map x₂) g =
              ((List.range n).map x₂) ++ [g.op.eval [x₂ u, x₂ v]] := by
            unfold stepW
            rw [hinp]
            have gu : ((List.range n).map x₂).getD u false = x₂ u := by
              rw [List.getD_eq_getElem ((List.range n).map x₂) false (by simpa using hu)]
              simp
            have gv : ((List.range n).map x₂).getD v false = x₂ v := by
              rw [List.getD_eq_getElem ((List.range n).map x₂) false (by simpa using hv)]
              simp
            simp only [List.map_cons, List.map_nil, gu, gv]
          rw [hbx1, hbx2, hgate]
          set bg := g.op.eval [x₂ u, x₂ v]
          apply back_congr rest hfan_rest
            (((List.range n).map x₁) ++ [bg])
            (((List.range n).map x₂) ++ [bg])
            (by simp) {C.output} ?_ C.output (Finset.mem_singleton_self _)
          intro k hk
          have hk_len : (((List.range n).map x₁) ++ [bg]).length = n + 1 := by simp
          rw [hk_len] at hk
          have hk_lt : k < n + 1 := Finset.mem_range.mp (back_sub (n + 1) rest {C.output} hk)
          by_cases hkn : k < n
          · have hke : k ∈ S₁.erase n := Finset.mem_erase.mpr ⟨by omega, hk⟩
            have hka : k ≠ a := fun e => ha_nin (e ▸ hke)
            have hkb : k ≠ b := fun e => hb_nin (e ▸ hke)
            rw [List.getD_append _ [bg] false k (by simpa using hkn),
                List.getD_append _ [bg] false k (by simpa using hkn),
                List.getD_eq_getElem _ _ (by simpa using hkn),
                List.getD_eq_getElem _ _ (by simpa using hkn)]
            simp [hout k hkn hka hkb]
          · have hkeq : k = n := by omega
            subst hkeq
            rw [List.getD_append_right _ [bg] false n (by simp),
                List.getD_append_right _ [bg] false n (by simp)]
            simp
        have htwin : (isTwin false n a b f || isTwin true n a b f) = true := by
          have hab_ne : a ≠ b := ne_of_lt hab
          have huv_cases : (u = a ∧ v = b) ∨ (u = b ∧ v = a) := by
            rcases Nat.lt_or_gt_of_ne huv with h | h
            · exact Or.inl ⟨(Nat.min_eq_left (le_of_lt h)).symm, (Nat.max_eq_right (le_of_lt h)).symm⟩
            · exact Or.inr ⟨(Nat.max_eq_left (le_of_lt h)).symm, (Nat.min_eq_right (le_of_lt h)).symm⟩
          rcases hop with hand | hor
          · apply Bool.or_inl
            unfold isTwin
            rw [List.all_eq_true]
            intro r _
            rw [Bool.and_eq_true, beq_iff_eq, beq_iff_eq]
            constructor
            · apply pair_congr
              · intro k _ hka hkb; simp [upd, hka, hkb]
              · rw [hand]; rcases huv_cases with ⟨hua, hvb⟩ | ⟨hub, hva⟩
                · rw [hua, hvb]; simp [upd, hab_ne, Ne.symm hab_ne, GateOp.eval]
                · rw [hub, hva]; simp [upd, hab_ne, Ne.symm hab_ne, GateOp.eval]
            · apply pair_congr
              · intro k _ hka hkb; simp [upd, hka, hkb]
              · rw [hand]; rcases huv_cases with ⟨hua, hvb⟩ | ⟨hub, hva⟩
                · rw [hua, hvb]; simp [upd, hab_ne, Ne.symm hab_ne, GateOp.eval]
                · rw [hub, hva]; simp [upd, hab_ne, Ne.symm hab_ne, GateOp.eval]
          · apply Bool.or_inr
            unfold isTwin
            rw [List.all_eq_true]
            intro r _
            rw [Bool.and_eq_true, beq_iff_eq, beq_iff_eq]
            constructor
            · apply pair_congr
              · intro k _ hka hkb; simp [upd, hka, hkb]
              · rw [hor]; rcases huv_cases with ⟨hua, hvb⟩ | ⟨hub, hva⟩
                · rw [hua, hvb]; simp [upd, hab_ne, Ne.symm hab_ne, GateOp.eval]
                · rw [hub, hva]; simp [upd, hab_ne, Ne.symm hab_ne, GateOp.eval]
            · apply pair_congr
              · intro k _ hka hkb; simp [upd, hka, hkb]
              · rw [hor]; rcases huv_cases with ⟨hua, hvb⟩ | ⟨hub, hva⟩
                · rw [hua, hvb]; simp [upd, hab_ne, Ne.symm hab_ne, GateOp.eval]
                · rw [hub, hva]; simp [upd, hab_ne, Ne.symm hab_ne, GateOp.eval]
        let C' : Circuit :=
          ⟨rest.map fun h => Gate.mk h.op (h.inputs.map (remapW a b n)), remapW a b n C.output⟩
        have hfan' : FanInTwo C' := by
          intro h hh
          obtain ⟨h0, hh0, rfl⟩ := List.mem_map.mp hh
          exact ⟨(hfan_rest h0 hh0).1, by simpa using (hfan_rest h0 hh0).2⟩
        have hsz' : C'.size + 1 ≤ m + 1 := by
          unfold Circuit.size
          simp only [C', List.length_map]
          omega
        have hev' : ∀ y : ℕ → Bool, evalN (m + 1) C' y = contractF a b f y := by
          intro y
          unfold contractF
          set x : ℕ → Bool := fun k => if k < b then y k else if k = b then y a else y (k - 1)
          rw [← hev x]
          unfold evalN Circuit.eval
          rw [wires_eq_foldl, wires_eq_foldl, hgs]
          simp only [List.foldl_cons, C']
          have hx_ab : x a = y a ∧ x b = y a := by
            refine ⟨?_, ?_⟩
            · simp [x, hab]
            · simp [x]
          have hbg : g.op.eval [x u, x v] = y a := by
            have huv_eq : x u = y a ∧ x v = y a := by
              rcases Nat.lt_or_gt_of_ne huv with h | h
              · have hu_a : u = a := (Nat.min_eq_left (le_of_lt h)).symm
                have hv_b : v = b := (Nat.max_eq_right (le_of_lt h)).symm
                exact ⟨hu_a ▸ hx_ab.1, hv_b ▸ hx_ab.2⟩
              · have hu_b : u = b := (Nat.max_eq_left (le_of_lt h)).symm
                have hv_a : v = a := (Nat.min_eq_right (le_of_lt h)).symm
                exact ⟨hu_b ▸ hx_ab.2, hv_a ▸ hx_ab.1⟩
            rw [huv_eq.1, huv_eq.2]
            rcases hop with h | h <;> simp [h, GateOp.eval]
          have hstep : stepW ((List.range n).map x) g = ((List.range n).map x) ++ [y a] := by
            unfold stepW
            rw [hinp]
            have gu : ((List.range n).map x).getD u false = x u := by
              rw [List.getD_eq_getElem ((List.range n).map x) false (by simpa using hu)]
              simp
            have gv : ((List.range n).map x).getD v false = x v := by
              rw [List.getD_eq_getElem ((List.range n).map x) false (by simpa using hv)]
              simp
            simp only [List.map_cons, List.map_nil, gu, gv, hbg]
          rw [hstep]
          apply remap_sim a b n hab hbn rest (((List.range n).map x) ++ [y a]) ((List.range (m + 1)).map y)
            (by simp) (by simp [n]) ?_ C.output
          intro w
          have ha_lt : a < m + 1 := by omega
          by_cases hwb : w < b
          · have hwm : w < m + 1 := by omega
            have hwn : w < n := by omega
            have hrw : remapW a b n w = w := by simp [remapW, hwb]
            rw [hrw,
                List.getD_eq_getElem ((List.range (m + 1)).map y) false (by simpa using hwm),
                List.getD_append _ [y a] false w (by simpa using hwn),
                List.getD_eq_getElem ((List.range n).map x) false (by simpa using hwn)]
            simp [x, hwb]
          · by_cases hweqb : w = b
            · rw [hweqb]
              have hrw : remapW a b n b = a := by simp [remapW]
              rw [hrw,
                  List.getD_eq_getElem ((List.range (m + 1)).map y) false (by simpa using ha_lt),
                  List.getD_append _ [y a] false b (by simpa using hbn),
                  List.getD_eq_getElem ((List.range n).map x) false (by simpa using hbn)]
              simp [x]
            · by_cases hwn : w < n
              · have hw1 : w - 1 < m + 1 := by omega
                have hrw : remapW a b n w = w - 1 := by
                  unfold remapW; split_ifs <;> omega
                rw [hrw,
                    List.getD_eq_getElem ((List.range (m + 1)).map y) false (by simpa using hw1),
                    List.getD_append _ [y a] false w (by simpa using hwn),
                    List.getD_eq_getElem ((List.range n).map x) false (by simpa using hwn)]
                simp [x, hwb, hweqb]
              · by_cases hweqn : w = n
                · rw [hweqn]
                  have hrw : remapW a b n n = a := by
                    unfold remapW; split_ifs <;> omega
                  rw [hrw,
                      List.getD_eq_getElem ((List.range (m + 1)).map y) false (by simpa using ha_lt),
                      List.getD_append_right _ [y a] false n (by simp)]
                  simp
                · rw [getD_ge_false ((List.range (m + 1)).map y) (remapW a b n w)
                        (by unfold remapW; split_ifs <;> simp <;> omega),
                      getD_ge_false (((List.range n).map x) ++ [y a]) w (by simp; omega)]
        have hrec := canReduce_of_circuit (m + 1) (contractF a b f) C' hfan' hsz' hev'
        rw [List.any_eq_true]
        refine ⟨a, List.mem_range.mpr han, ?_⟩
        rw [List.any_eq_true]
        refine ⟨b, List.mem_range.mpr hbn, ?_⟩
        simp [hab, htwin, hrec]
    · simp [hess]

def fn (x : Fin 8 → Bool) : Bool :=
  (0xeaeaaaaae0e0a0a0eaaaaaaae0a0a0a0eaaaaaaae0a0a0a0eaaaaaaae0a0a0a0 : ℕ).testBit
    (PEqualNP.MetaComplexity.tableIndex x)

def f0 (x : ℕ → Bool) : Bool := fn (fun i : Fin 8 => x i.val)

def wit : Circuit :=
  Circuit.mk
    [Gate.mk GateOp.and [0, 5],
     Gate.mk GateOp.and [6, 7],
     Gate.mk GateOp.or [3, 9],
     Gate.mk GateOp.and [1, 10],
     Gate.mk GateOp.or [2, 8],
     Gate.mk GateOp.and [4, 11],
     Gate.mk GateOp.or [0, 13],
     Gate.mk GateOp.and [12, 14]]
    15

theorem upper : HasCircuitSize 8 fn 8 :=
  ⟨wit, by simp [wit, FanInTwo], by decide, by decide +kernel⟩

lemma map_range_eq_ofFn (n : ℕ) (x : ℕ → Bool) :
    (List.range n).map x = List.ofFn (fun i : Fin n => x i.val) := by
  apply List.ext_getElem (by simp)
  intro i h1 h2
  simp

set_option maxHeartbeats 2000000 in
theorem not_reduce : canReduce 8 f0 = false := by decide +kernel

theorem lower : ∀ t : ℕ, HasCircuitSize 8 fn t → 8 ≤ t := by
  rintro t ⟨C, hfan, hsz, hev⟩
  by_contra hlt
  have hle : C.size + 1 ≤ 8 := by omega
  have hevN : ∀ x : ℕ → Bool, evalN 8 C x = f0 x := by
    intro x
    unfold evalN f0
    rw [map_range_eq_ofFn]
    exact hev (fun i : Fin 8 => x i.val)
  have htrue := canReduce_of_circuit 8 f0 C hfan hle hevN
  rw [not_reduce] at htrue
  contradiction

end PEqualNP.Outside.V_meta_110393__k8

theorem PEqualNP.Outside.V_meta_110393__k8 : (PEqualNP.MetaComplexity.HasCircuitSize 8 (fun x : Fin 8 → Bool => (0xEAEAAAAAE0E0A0A0EAAAAAAAE0A0A0A0EAAAAAAAE0A0A0A0EAAAAAAAE0A0A0A0 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 8 (fun x : Fin 8 → Bool => (0xEAEAAAAAE0E0A0A0EAAAAAAAE0A0A0A0EAAAAAAAE0A0A0A0EAAAAAAAE0A0A0A0 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 8 ≤ t) := by
  exact ⟨PEqualNP.Outside.V_meta_110393__k8.upper, PEqualNP.Outside.V_meta_110393__k8.lower⟩
