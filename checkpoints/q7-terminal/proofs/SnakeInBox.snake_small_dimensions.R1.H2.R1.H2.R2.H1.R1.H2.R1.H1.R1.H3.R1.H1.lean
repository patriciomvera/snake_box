import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H2_R1_H1_R1_H3_R1
import Mathlib
section
namespace SnakeCut
abbrev Graph (V : Type) := V → V → Prop
def Undirected (g : Graph V) : Prop := ∀ ⦃a b⦄, g a b → g b a
inductive Reach (g : Graph V) : V → V → Prop where
  | refl (a) : Reach g a a
  | edge {a b} : g a b → Reach g a b
  | trans {a b c} : Reach g a b → Reach g b c → Reach g a c
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem Reach.mono {g h : Graph V} (inc : ∀ ⦃x y⦄, g x y → h x y)
    {x y} (p : Reach g x y) : Reach h x y := by
  induction p with
  | refl x => exact .refl x
  | edge e => exact .edge (inc e)
  | trans _ _ h₁ h₂ => exact .trans h₁ h₂
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem Reach.reverse {g : Graph V} (sym : Undirected g)
    {x y} (p : Reach g x y) : Reach g y x := by
  induction p with
  | refl x => exact .refl x
  | edge e => exact .edge (sym e)
  | trans _ _ h₁ h₂ => exact .trans h₂ h₁
def PairEdge (a b : V) : Graph V :=
  fun x y => (x = a ∧ y = b) ∨ (x = b ∧ y = a)
def insert (g : Graph V) (a b : V) : Graph V :=
  fun x y => g x y ∨ PairEdge a b x y
def erase (g : Graph V) (a b : V) : Graph V :=
  fun x y => g x y ∧ ¬ PairEdge a b x y
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem pair_reverse {a b x y : V} (e : PairEdge a b x y) :
    PairEdge a b y x := by
  rcases e with e | e
  · exact Or.inr ⟨e.2,e.1⟩
  · exact Or.inl ⟨e.2,e.1⟩
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem insert_sym {g : Graph V} (s : Undirected g) (a b : V) :
    Undirected (insert g a b) := by
  intro x y e
  exact e.elim (fun h => Or.inl (s h)) (fun h => Or.inr (pair_reverse h))
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem erase_sym {g : Graph V} (s : Undirected g) (a b : V) :
    Undirected (erase g a b) := by
  intro x y e
  exact ⟨s e.1, fun h => e.2 (pair_reverse h)⟩
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem reach_insert {g : Graph V} (_s : Undirected g) (a b x y : V) :
    Reach (insert g a b) x y ↔
    Reach g x y ∨ (Reach g x a ∧ Reach g b y) ∨ (Reach g x b ∧ Reach g a y) := by
  constructor
  · intro p
    induction p with
    | refl z => exact Or.inl (.refl z)
    | edge e =>
      rcases e with h | (⟨rfl,rfl⟩ | ⟨rfl,rfl⟩)
      · exact Or.inl (.edge h)
      · exact Or.inr (Or.inl ⟨.refl _, .refl _⟩)
      · exact Or.inr (Or.inr ⟨.refl _, .refl _⟩)
    | trans _ _ P Q =>
      rcases P with p | ⟨p,q⟩ | ⟨p,q⟩ <;> rcases Q with r | ⟨r,t⟩ | ⟨r,t⟩
      · exact Or.inl (p.trans r)
      · exact Or.inr (Or.inl ⟨p.trans r,t⟩)
      · exact Or.inr (Or.inr ⟨p.trans r,t⟩)
      · exact Or.inr (Or.inl ⟨p,q.trans r⟩)
      · exact Or.inr (Or.inl ⟨p,t⟩)
      · exact Or.inl (p.trans t)
      · exact Or.inr (Or.inr ⟨p,q.trans r⟩)
      · exact Or.inl (p.trans t)
      · exact Or.inr (Or.inr ⟨p,t⟩)
  · have lift {u v} (p : Reach g u v) : Reach (insert g a b) u v :=
      p.mono (fun {_ _} e => Or.inl e)
    rintro (p | ⟨p,q⟩ | ⟨p,q⟩)
    · exact lift p
    · exact (lift p).trans ((Reach.edge (g := insert g a b) (Or.inr (Or.inl ⟨rfl,rfl⟩))).trans (lift q))
    · exact (lift p).trans ((Reach.edge (g := insert g a b) (Or.inr (Or.inr ⟨rfl,rfl⟩))).trans (lift q))
def Forest (g : Graph V) : Prop :=
  ∀ a b, g a b → ¬ Reach (erase g a b) a b
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem forest_mono {g h : Graph V}
    (inc : ∀ ⦃a b⦄, g a b → h a b) (hf : Forest h) : Forest g := by
  intro a b e p
  exact hf a b (inc e) (p.mono fun {_ _} f => ⟨inc f.1, f.2⟩)
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem forest_insert {g : Graph V} (s : Undirected g) (a b : V) (fresh : ¬ g a b) :
    Forest (insert g a b) ↔ Forest g ∧ ¬ Reach g a b := by
  constructor
  · intro h
    refine ⟨forest_mono (g := g) (fun {_ _} e => Or.inl e) h, ?_⟩
    intro p
    apply h a b (Or.inr (Or.inl ⟨rfl,rfl⟩))
    apply p.mono
    intro x y e
    refine ⟨Or.inl e, ?_⟩
    rintro (⟨rfl,rfl⟩ | ⟨rfl,rfl⟩)
    · exact fresh e
    · exact fresh (s e)
  · rintro ⟨hf, disconnected⟩ x y (old | new) p
    · have inc : ∀ ⦃u v⦄, erase (insert g a b) x y u v →
          insert (erase g x y) a b u v := by
        rintro u v ⟨h | h, d⟩
        · exact Or.inl ⟨h,d⟩
        · exact Or.inr h
      rcases (reach_insert (erase_sym s x y) a b x y).mp (p.mono inc) with
        h | ⟨q,r⟩ | ⟨q,r⟩
      · exact hf x y old h
      · apply disconnected
        have Q := q.mono (h := g) (fun {_ _} e => e.1)
        have R := r.mono (h := g) (fun {_ _} e => e.1)
        exact (Q.reverse s).trans ((Reach.edge old).trans (R.reverse s))
      · apply disconnected
        have Q := q.mono (h := g) (fun {_ _} e => e.1)
        have R := r.mono (h := g) (fun {_ _} e => e.1)
        exact R.trans ((Reach.edge (s old)).trans Q)
    · rcases new with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · apply disconnected
        exact p.mono (fun {_ _} e => e.1.resolve_right e.2)
      · apply disconnected
        have q := p.mono (h := g) (fun {_ _} e => e.1.resolve_right (fun f => by
          rcases f with ⟨h,k⟩ | ⟨h,k⟩
          · exact e.2 (Or.inr ⟨h,k⟩)
          · exact e.2 (Or.inl ⟨h,k⟩)))
        exact q.reverse s
def insertAll (g : Graph V) : List (V × V) → Graph V
  | [] => g
  | (a,b) :: es => insertAll (insert g a b) es
def Safe (g : Graph V) : List (V × V) → Prop
  | [] => True
  | (a,b) :: es => (¬ Reach g a b) ∧ Safe (insert g a b) es
def Fresh (g : Graph V) : List (V × V) → Prop
  | [] => True
  | (a,b) :: es => (¬ g a b) ∧ Fresh (insert g a b) es
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem exact_forest {g : Graph V} (s : Undirected g) (es : List (V × V))
    (fresh : Fresh g es) :
    Forest (insertAll g es) ↔ Forest g ∧ Safe g es := by
  induction es generalizing g with
  | nil => simp [insertAll, Safe]
  | cons e es ih =>
    obtain ⟨a,b⟩ := e
    obtain ⟨h₁,h₂⟩ := fresh
    change Forest (insertAll (insert g a b) es) ↔
      Forest g ∧ ((¬ Reach g a b) ∧ Safe (insert g a b) es)
    rw [ih (insert_sym s a b) h₂, forest_insert s a b h₁, and_assoc]
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem reach_quotient_insert {g : Graph V} {q : Graph W}
    (sg : Undirected g) (sq : Undirected q) (label : V → W)
    (classify : ∀ a b, Reach g a b ↔ Reach q (label a) (label b))
    (a b : V) :
    ∀ x y, Reach (insert g a b) x y ↔
      Reach (insert q (label a) (label b)) (label x) (label y) := by
  intro x y
  rw [reach_insert sg, reach_insert sq, classify x y, classify x a,
    classify b y, classify x b, classify a y]
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem quotient_exact {g : Graph V} {q : Graph W}
    (sg : Undirected g) (sq : Undirected q) (label : V → W)
    (classify : ∀ a b, Reach g a b ↔ Reach q (label a) (label b))
    (es : List (V × V)) :
    (Safe g es ↔ Safe q (es.map fun (a,b) => (label a,label b))) ∧
    (∀ x y, Reach (insertAll g es) x y ↔
      Reach (insertAll q (es.map fun (a,b) => (label a,label b))) (label x) (label y)) := by
  induction es generalizing g q with
  | nil => exact ⟨Iff.rfl, classify⟩
  | cons e es ih =>
    obtain ⟨a,b⟩ := e
    have h := ih (insert_sym sg a b) (insert_sym sq (label a) (label b))
      (reach_quotient_insert sg sq label classify a b)
    refine ⟨?_, h.2⟩
    change ((¬ Reach g a b) ∧ Safe (insert g a b) es) ↔
      ((¬ Reach q (label a) (label b)) ∧
        Safe (insert q (label a) (label b)) (es.map fun (a,b) => (label a,label b)))
    rw [classify, h.1]
def EmptyGraph (W : Type) : Graph W := fun _ _ => False
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem empty_reach {a b : W} : Reach (EmptyGraph W) a b ↔ a = b := by
  constructor
  · intro p
    induction p with
    | refl _ => rfl
    | edge h => exact False.elim h
    | trans _ _ h₁ h₂ => exact h₁.trans h₂
  · rintro rfl
    exact .refl _
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem gluing {g : Graph V} (sg : Undirected g) (hf : Forest g)
    (label : V → W) (classes : ∀ a b, Reach g a b ↔ label a = label b)
    (crossings : List (V × V)) (fresh : Fresh g crossings) :
    let bridges := crossings.map fun (a,b) => (label a,label b)
    (Forest (insertAll g crossings) ↔ Safe (EmptyGraph W) bridges) ∧
    ((∀ a b, Reach (insertAll g crossings) a b) ↔
      ∀ a b, Reach (insertAll (EmptyGraph W) bridges) (label a) (label b)) := by
  have h := quotient_exact sg (q := EmptyGraph W) (fun {_ _} e => False.elim e)
    label (fun a b => (classes a b).trans empty_reach.symm) crossings
  exact ⟨(exact_forest sg crossings fresh).trans ((and_iff_right hf).trans h.1),
    ⟨fun p a b => (h.2 a b).mp (p a b), fun p a b => (h.2 a b).mpr (p a b)⟩⟩
def productAdj (adj : Graph V) : Graph (Bool × V) :=
  fun a b => (a.1 = b.1 ∧ adj a.2 b.2) ∨ (a.1 ≠ b.1 ∧ a.2 = b.2)
set_option maxHeartbeats 600000000 in
theorem crossing_iff_same_site (adj : Graph V) {a b : Bool × V} (h : a.1 ≠ b.1) :
    productAdj adj a b ↔ a.2 = b.2 := by simp [productAdj, h]
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem insertAll_iff (g : Graph V) (es : List (V × V)) (x y : V) :
    insertAll g es x y ↔ g x y ∨ ∃ e ∈ es, PairEdge e.1 e.2 x y := by
  induction es generalizing g with
  | nil => simp [insertAll]
  | cons e es ih =>
    obtain ⟨a,b⟩ := e
    rw [insertAll, ih]
    simp only [insert, List.mem_cons]
    constructor
    · rintro ((h | h) | ⟨f,hf,h⟩)
      · exact Or.inl h
      · exact Or.inr ⟨(a,b),Or.inl rfl,h⟩
      · exact Or.inr ⟨f,Or.inr hf,h⟩
    · rintro (h | ⟨f,rfl | hf,h⟩)
      · exact Or.inl (Or.inl h)
      · exact Or.inl (Or.inr h)
      · exact Or.inr ⟨f,hf,h⟩
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem fresh_of_nodup {g : Graph V} (es : List (V × V)) (unique : es.Nodup)
    (base : ∀ e ∈ es, ¬ g e.1 e.2)
    (indep : ∀ e ∈ es, ∀ f ∈ es, PairEdge e.1 e.2 f.1 f.2 → e = f) :
    Fresh g es := by
  induction es generalizing g with
  | nil => trivial
  | cons e es ih =>
    obtain ⟨a,b⟩ := e
    obtain ⟨new, nad⟩ := List.nodup_cons.mp unique
    refine ⟨base (a,b) (by simp), ih nad ?_ ?_⟩
    · intro e he
      rintro (h | h)
      · exact base e (by simp [he]) h
      · have eq := indep (a,b) (by simp) e (by simp [he]) h
        exact new (eq.symm ▸ he)
    · intro e he f hf h
      exact indep e (by simp [he]) f (by simp [hf]) h
abbrev Selected (P : Bool → V → Prop) := { v : Bool × V // P v.1 v.2 }
def layerGraph (P : Bool → V → Prop) (adj : Graph V) : Graph (Selected P) :=
  fun a b => a.val.1 = b.val.1 ∧ adj a.val.2 b.val.2
def fullGraph (P : Bool → V → Prop) (adj : Graph V) : Graph (Selected P) :=
  fun a b => productAdj adj a.val b.val
def Rung (P : Bool → V → Prop) (e : Selected P × Selected P) : Prop :=
  e.1.val.1 = false ∧ e.2.val.1 = true ∧ e.1.val.2 = e.2.val.2
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem layer_sym {P : Bool → V → Prop} {adj : Graph V} (s : Undirected adj) :
    Undirected (layerGraph P adj) := by
  intro a b h
  exact ⟨h.1.symm,s h.2⟩
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem exact_cube_edges {P : Bool → V → Prop} (adj : Graph V)
    (crossings : List (Selected P × Selected P))
    (complete : ∀ e, e ∈ crossings ↔ Rung P e) :
    insertAll (layerGraph P adj) crossings = fullGraph P adj := by
  funext x y
  apply propext
  rw [insertAll_iff]
  change (layerGraph P adj x y ∨ ∃ e ∈ crossings, PairEdge e.1 e.2 x y) ↔
    (layerGraph P adj x y ∨ (x.val.1 ≠ y.val.1 ∧ x.val.2 = y.val.2))
  constructor
  · rintro (h | ⟨⟨a,b⟩,he,h⟩)
    · exact Or.inl h
    · obtain ⟨ha,hb,hs⟩ := (complete (a,b)).mp he
      apply Or.inr
      rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · exact ⟨by rw [ha,hb]; decide, hs⟩
      · exact ⟨by rw [ha,hb]; decide, hs.symm⟩
  · rintro (h | ⟨h,s⟩)
    · exact Or.inl h
    · cases hx : x.val.1 <;> cases hy : y.val.1
      · exact False.elim (h (hx.trans hy.symm))
      · exact Or.inr ⟨(x,y),(complete (x,y)).mpr ⟨hx,hy,s⟩,Or.inl ⟨rfl,rfl⟩⟩
      · exact Or.inr ⟨(y,x),(complete (y,x)).mpr ⟨hy,hx,s.symm⟩,Or.inr ⟨rfl,rfl⟩⟩
      · exact False.elim (h (hx.trans hy.symm))
set_option maxHeartbeats 600000000 in
theorem cube_gluing {P : Bool → V → Prop} {adj : Graph V}
    (s : Undirected adj) (hf : Forest (layerGraph P adj))
    (label : Selected P → W)
    (classes : ∀ a b, Reach (layerGraph P adj) a b ↔ label a = label b)
    (crossings : List (Selected P × Selected P)) (unique : crossings.Nodup)
    (complete : ∀ e, e ∈ crossings ↔ Rung P e) :
    let bridges := crossings.map fun (a,b) => (label a,label b)
    (Forest (fullGraph P adj) ↔ Safe (EmptyGraph W) bridges) ∧
    ((∀ a b, Reach (fullGraph P adj) a b) ↔
      ∀ a b, Reach (insertAll (EmptyGraph W) bridges) (label a) (label b)) := by
  have fresh : Fresh (layerGraph P adj) crossings := by
    apply fresh_of_nodup crossings unique
    · intro e h base
      obtain ⟨ha,hb,_⟩ := (complete e).mp h
      have hxy := base.1
      rw [ha,hb] at hxy
      cases hxy
    · rintro ⟨a,b⟩ e ⟨c,d⟩ f h
      have ha := ((complete (a,b)).mp e).1
      have hd := ((complete (c,d)).mp f).2.1
      rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · rfl
      · have x := ha.symm.trans hd
        cases x
  have result := gluing (layer_sym s) hf label classes crossings fresh
  rw [exact_cube_edges adj crossings complete] at result
  exact result
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem reach_classes {g : Graph V} (s : Undirected g) (a b : V) :
    Reach g a b ↔ (fun v => Reach g a v) = (fun v => Reach g b v) := by
  constructor
  · intro p
    funext x
    exact propext ⟨fun q => (p.reverse s).trans q, fun q => p.trans q⟩
  · intro h
    have h₁ := congrFun h b
    exact h₁.symm ▸ Reach.refl b
set_option maxHeartbeats 600000000 in
theorem cube_gluing_canonical {P : Bool → V → Prop} {adj : Graph V}
    (s : Undirected adj) (hf : Forest (layerGraph P adj))
    (crossings : List (Selected P × Selected P)) (unique : crossings.Nodup)
    (complete : ∀ e, e ∈ crossings ↔ Rung P e) :
    let label := fun a b => Reach (layerGraph P adj) a b
    let bridges := crossings.map fun (a,b) => (label a,label b)
    (Forest (fullGraph P adj) ↔ Safe (EmptyGraph (Selected P → Prop)) bridges) ∧
    ((∀ a b, Reach (fullGraph P adj) a b) ↔
      ∀ a b, Reach (insertAll (EmptyGraph (Selected P → Prop)) bridges) (label a) (label b)) :=
  cube_gluing s hf (fun a b => Reach (layerGraph P adj) a b)
    (reach_classes (layer_sym s)) crossings unique complete
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem rung_sites_independent {P : Bool → V → Prop} {adj : Graph V}
    (sym : Undirected adj) (loopless : ∀ v, ¬ adj v v)
    (forest : Forest (fullGraph P adj))
    {a b c d : Selected P} (ab : Rung P (a,b)) (cd : Rung P (c,d)) :
    ¬ adj a.val.2 c.val.2 := by
  intro ac
  obtain ⟨a0,b1,sab⟩ := ab
  obtain ⟨c0,d1,scd⟩ := cd
  have different : a.val.2 ≠ c.val.2 := by
    intro eq
    exact loopless _ (eq ▸ ac)
  have neq_ab : a ≠ b := by
    intro eq
    have eq' := congrArg (fun (x : Selected P) => x.val.1) eq
    rw [a0,b1] at eq'
    cases eq'
  have neq_ac : a ≠ c := fun h => different (congrArg (fun (x : Selected P) => x.val.2) h)
  have neq_bd : b ≠ d := by
    intro eq
    exact different (sab.trans ((congrArg (fun (x : Selected P) => x.val.2) eq).trans scd.symm))
  have eab : fullGraph P adj a b := Or.inr
    ⟨by rw [a0,b1]; decide,sab⟩
  have eac : fullGraph P adj a c := Or.inl ⟨a0.trans c0.symm,ac⟩
  have ecd : fullGraph P adj c d := Or.inr
    ⟨by rw [c0,d1]; decide,scd⟩
  have edb : fullGraph P adj d b := Or.inl
    ⟨d1.trans b1.symm, by rw [← sab, ← scd]; exact sym ac⟩
  have qac : erase (fullGraph P adj) a b a c := ⟨eac, by
    rintro (⟨_,h⟩ | ⟨h,_⟩)
    · have ha' := congrArg (fun (x : Selected P) => x.val.1) h
      rw [c0,b1] at ha'
      cases ha'
    · exact neq_ab h⟩
  have qcd : erase (fullGraph P adj) a b c d := ⟨ecd, by
    rintro (⟨h,_⟩ | ⟨_,h⟩)
    · exact neq_ac h.symm
    · have hd := congrArg (fun (x : Selected P) => x.val.1) h
      rw [d1,a0] at hd
      cases hd⟩
  have qdb : erase (fullGraph P adj) a b d b := ⟨edb, by
    rintro (⟨h,_⟩ | ⟨h,_⟩)
    · have hd := congrArg (fun (x : Selected P) => x.val.1) h
      rw [d1,a0] at hd
      cases hd
    · exact neq_bd h.symm⟩
  exact forest _ _ eab ((Reach.edge qac).trans ((Reach.edge qcd).trans (Reach.edge qdb)))
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem degree_bound (internal : Nat) (otherSelected : Bool) :
    internal + otherSelected.toNat ≤ 2 ↔
      internal ≤ 2 ∧ (otherSelected = true → internal ≤ 1) := by
  cases otherSelected <;> simp <;> omega
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem sum_lower_of_all (counts : List Nat) (k : Nat)
    (h : ∀ c ∈ counts, k ≤ c) : k * counts.length ≤ counts.sum := by
  induction counts with
  | nil => simp
  | cons c cs ih =>
    have h₁ := h c (by simp)
    have h₂ := ih (fun x hx => h x (by simp [hx]))
    simp only [List.length_cons, List.sum_cons, Nat.mul_add, Nat.mul_one]
    omega
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem seven_dim_cut_budget (counts : List Nat) (dim : counts.length = 7)
    (steps : counts.sum = 51) : ∃ c ∈ counts, c ≤ 7 := by
  apply Classical.byContradiction
  intro no
  have h := sum_lower_of_all counts 8 (fun c hc => by
    have h₁ : ¬ c ≤ 7 := fun le => no ⟨c,hc,le⟩
    omega)
  omega
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem sum_pointwise_add (keys : List Nat) (f g : Nat → Nat) :
    (keys.map fun i => f i + g i).sum = (keys.map f).sum + (keys.map g).sum := by
  induction keys with
  | nil => simp
  | cons a tail ih => simp only [List.map_cons, List.sum_cons, ih]; omega
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem indicators_count (keys : List Nat) (i : Nat) :
    (keys.map fun j => if i = j then 1 else 0).sum = keys.count i := by
  induction keys with
  | nil => simp
  | cons j js ih =>
    by_cases h : i = j
    · subst j
      simp [List.count_cons_self, ih, Nat.add_comm]
    · simp [h, List.count_cons_of_ne (Ne.symm h), ih]
set_option maxHeartbeats 600000000 in
theorem count_once (keys : List Nat) (a : Nat) (uniq : keys.Nodup)
    (has : a ∈ keys) : keys.count a = 1 := by
  induction keys with
  | nil => simp at has
  | cons k ks ih =>
    obtain ⟨notin,nodup⟩ := List.nodup_cons.mp uniq
    rcases List.mem_cons.mp has with rfl | mem
    · simp [List.count_cons_self, List.count_eq_zero_of_not_mem notin]
    · have ne : k ≠ a := fun e => notin (e.symm ▸ mem)
      rw [List.count_cons_of_ne ne, ih nodup mem]
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem tally_total (keys flips : List Nat)
    (keysUnique : keys.Nodup) (covered : ∀ a ∈ flips, a ∈ keys) :
    (keys.map fun i => flips.count i).sum = flips.length := by
  induction flips with
  | nil => induction keys <;> simp_all
  | cons a rest ih =>
    have ha := covered a (by simp)
    have hRest := ih (fun x hx => covered x (by simp [hx]))
    have once : keys.count a = 1 := count_once keys a keysUnique ha
    simp only [List.count_cons, beq_iff_eq, List.length_cons]
    rw [sum_pointwise_add, hRest, indicators_count, once]
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem exists_sparse_coordinate (flips : List Nat) (len : flips.length = 51)
    (valid : ∀ i ∈ flips, i < 7) : ∃ i < 7, flips.count i ≤ 7 := by
  let keys := List.range 7
  let counts := keys.map fun i => flips.count i
  have hsum : counts.sum = 51 :=
    (tally_total keys flips List.nodup_range
      (fun i hi => List.mem_range.mpr (valid i hi))).trans len
  have hlen : counts.length = 7 := by simp [counts, keys]
  obtain ⟨c, mem, le⟩ := seven_dim_cut_budget counts hlen hsum
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp mem
  exact ⟨i, List.mem_range.mp hi, le⟩
abbrev Word (n : Nat) := Fin n → Bool
def FlipAt {n : Nat} (a b : Word n) (i : Fin n) : Prop :=
  a i ≠ b i ∧ ∀ j, j ≠ i → a j = b j
def wordAdj {n : Nat} (a b : Word n) : Prop :=
  ∃ i, FlipAt a b i
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem wordAdj_sym (n : Nat) : Undirected (@wordAdj n) := by
  rintro a b ⟨i, h, same⟩
  exact ⟨i, Ne.symm h, fun j neq => (same j neq).symm⟩
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem wordAdj_loopless (n : Nat) (a : Word n) : ¬ wordAdj a a := by
  rintro ⟨i, h, _⟩
  exact h rfl
def splitWord {n : Nat} (a : Word (n+1)) : Bool × Word n :=
  (a 0, fun i => a i.succ)
def joinWord {n : Nat} (a : Bool × Word n) : Word (n+1) :=
  Fin.cases a.1 a.2
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem split_join {n : Nat} (a : Bool × Word n) : splitWord (joinWord a) = a := by
  obtain ⟨b, x⟩ := a
  simp [splitWord, joinWord]
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem join_split {n : Nat} (a : Word (n+1)) : joinWord (splitWord a) = a := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i <;> simp [joinWord, splitWord]
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem split_word_adj {n : Nat} (a b : Word (n+1)) :
    wordAdj a b ↔ productAdj (@wordAdj n) (splitWord a) (splitWord b) := by
  change (∃ i, FlipAt a b i) ↔
    (a 0 = b 0 ∧ ∃ i : Fin n, FlipAt (fun j => a j.succ) (fun j => b j.succ) i) ∨
    (a 0 ≠ b 0 ∧ (fun j : Fin n => a j.succ) = (fun j : Fin n => b j.succ))
  constructor
  · rintro ⟨i,h⟩
    revert h
    refine Fin.cases ?_ (fun j => ?_) i
    · intro ⟨neq,same⟩
      exact Or.inr ⟨neq, funext fun j => same j.succ j.succ_ne_zero⟩
    · intro ⟨neq,same⟩
      exact Or.inl ⟨same 0 j.succ_ne_zero.symm, j, neq,
        fun k h => same k.succ (fun eq => h (Fin.succ_inj.mp eq))⟩
  · rintro (⟨same, i, neq, rest⟩ | ⟨neq, same⟩)
    · refine ⟨i.succ,neq,fun j => ?_⟩
      refine Fin.cases (fun _ => same) (fun k h => ?_) j
      exact rest k (fun eq => h (congrArg Fin.succ eq))
    · refine ⟨0,neq,fun j => ?_⟩
      refine Fin.cases (fun h => False.elim (h rfl)) (fun k _ => ?_) j
      exact congrFun same k
def swapZero {n : Nat} (i j : Fin (n+1)) : Fin (n+1) :=
  if j = 0 then i else if j = i then 0 else j
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem swapZero_invol {n : Nat} (i j : Fin (n+1)) :
    swapZero i (swapZero i j) = j := by
  by_cases j0 : j = 0
  · subst j
    by_cases i0 : i = 0 <;> simp [swapZero, i0]
  · by_cases ji : j = i
    · subst j; simp [swapZero, j0]
    · simp [swapZero, j0, ji]
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem swapZero_inj {n : Nat} (i : Fin (n+1)) {j k : Fin (n+1)}
    (h : swapZero i j = swapZero i k) : j = k := by
  simpa only [swapZero_invol] using congrArg (swapZero i) h
def swapWord {n : Nat} (i : Fin (n+1)) (a : Word (n+1)) : Word (n+1) :=
  fun j => a (swapZero i j)
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem swap_flip {n : Nat} (i : Fin (n+1)) {a b : Word (n+1)} {j : Fin (n+1)}
    (h : FlipAt a b j) : FlipAt (swapWord i a) (swapWord i b) (swapZero i j) := by
  constructor
  · simpa [swapWord, swapZero_invol] using h.1
  · intro k neq
    apply h.2
    intro eq
    apply neq
    apply swapZero_inj i
    simpa only [swapZero_invol] using eq
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem swapWord_invol {n : Nat} (i : Fin (n+1)) (a : Word (n+1)) :
    swapWord i (swapWord i a) = a := by
  funext k
  simp [swapWord, swapZero_invol]
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem swap_adj {n : Nat} (i : Fin (n+1)) (a b : Word (n+1)) :
    wordAdj (swapWord i a) (swapWord i b) ↔ wordAdj a b := by
  constructor
  · rintro ⟨j,h⟩
    refine ⟨swapZero i j, ?_⟩
    simpa only [swapWord_invol] using swap_flip i h
  · rintro ⟨j,h⟩
    exact ⟨swapZero i j,swap_flip i h⟩
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem arbitrary_cut_adj {n : Nat} (i : Fin (n+1)) (a b : Word (n+1)) :
    wordAdj a b ↔
      productAdj (@wordAdj n) (splitWord (swapWord i a)) (splitWord (swapWord i b)) :=
  (swap_adj i a b).symm.trans (split_word_adj _ _)
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem unique_flip {n : Nat} {a b : Word n} {i j : Fin n}
    (hi : FlipAt a b i) (hj : FlipAt a b j) : i = j := by
  apply Classical.byContradiction
  intro neq
  exact hi.1 (hj.2 i neq)
inductive WalkFlips (n : Nat) : Word n → List (Word n) → List Nat → Prop where
  | nil (a) : WalkFlips n a [] []
  | cons {a b tail flips} (i : Fin n) (h : FlipAt a b i)
      (rest : WalkFlips n b tail flips) : WalkFlips n a (b :: tail) (i.val :: flips)
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem WalkFlips.length_and_range {n : Nat} {a : Word n}
    {tail : List (Word n)} {flips : List Nat} (w : WalkFlips n a tail flips) :
    flips.length = tail.length ∧ ∀ i ∈ flips, i < n := by
  induction w with
  | nil _ => simp
  | cons j h _ ih =>
    refine ⟨by simp [ih.1], ?_⟩
    intro i original
    rcases List.mem_cons.mp original with rfl | mem
    · exact j.isLt
    · exact ih.2 i mem
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem q7_walk_cut {a : Word 7} {tail : List (Word 7)} {flips : List Nat}
    (w : WalkFlips 7 a tail flips) (len : tail.length = 51) :
    ∃ i < 7, flips.count i ≤ 7 :=
  exists_sparse_coordinate flips (w.length_and_range.1.trans len) w.length_and_range.2
def changes : Bool → List Bool → Nat
  | _, [] => 0
  | b, c :: rest => (if b = c then 0 else 1) + changes c rest
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem WalkFlips.crosses {n : Nat} {a : Word n}
    {tail : List (Word n)} {flips : List Nat} (w : WalkFlips n a tail flips) (i : Fin n) :
    changes (a i) (tail.map fun x => x i) = flips.count i.val := by
  induction w with
  | nil _ => rfl
  | @cons a b rest fs j h _ ih =>
    by_cases eq : j = i
    · subst j
      simp [changes, h.1, ih, List.count_cons_self, Nat.add_comm]
    · have nv : j.val ≠ i.val := fun h => eq (Fin.ext h)
      simp [changes, h.2 i (Ne.symm eq), ih, List.count_cons_of_ne nv]
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem q7_walk_crossings {a : Word 7} {tail : List (Word 7)} {flips : List Nat}
    (w : WalkFlips 7 a tail flips) (len : tail.length = 51) :
    ∃ i : Fin 7, changes (a i) (tail.map fun x => x i) ≤ 7 := by
  obtain ⟨i, bound, count⟩ := q7_walk_cut w len
  exact ⟨⟨i,bound⟩, (w.crosses ⟨i,bound⟩).symm ▸ count⟩
def newRuns (side : Bool) : Bool → List Bool → Nat
  | _, [] => 0
  | b, c :: rest => (if b ≠ c ∧ c = side then 1 else 0) + newRuns side c rest
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem run_balance (b : Bool) (tail : List Bool) :
    newRuns b b tail ≤ newRuns (!b) b tail ∧
    newRuns (!b) b tail ≤ newRuns b b tail + 1 := by
  induction tail generalizing b with
  | nil => simp [newRuns]
  | cons c rest ih =>
    cases b <;> cases c
    · simpa [newRuns] using ih false
    · have h := ih true
      simp [newRuns] at h ⊢
      omega
    · have h := ih false
      simp [newRuns] at h ⊢
      omega
    · simpa [newRuns] using ih true
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem run_sum (b : Bool) (tail : List Bool) :
    newRuns b b tail + newRuns (!b) b tail = changes b tail := by
  induction tail generalizing b with
  | nil => simp [newRuns, changes]
  | cons c rest ih =>
    cases b <;> cases c
    · simpa [newRuns, changes] using ih false
    · have h := ih true
      simp [newRuns, changes] at h ⊢
      omega
    · have h := ih false
      simp [newRuns, changes] at h ⊢
      omega
    · simpa [newRuns, changes] using ih true
def runs (side b : Bool) (tail : List Bool) : Nat :=
  (if side = b then 1 else 0) + newRuns side b tail
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem at_most_four_runs (b : Bool) (tail : List Bool) (k : changes b tail ≤ 7) :
    ∀ side, runs side b tail ≤ 4 := by
  intro side
  have h := run_sum b tail
  obtain ⟨le₁,le₂⟩ := run_balance b tail
  cases b <;> cases side <;> simp [runs] at * <;> omega
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem q7_at_most_four_runs_per_side
    {a : Word 7} {tail : List (Word 7)} {flips : List Nat}
    (w : WalkFlips 7 a tail flips) (len : tail.length = 51) :
    ∃ i : Fin 7, ∀ side, runs side (a i) (tail.map fun x => x i) ≤ 4 := by
  obtain ⟨i,hi⟩ := q7_walk_crossings w len
  exact ⟨i, at_most_four_runs _ _ hi⟩
end SnakeCut
end
section
namespace SnakeOneCrossing
open SnakeCut
def Ordered {V : Type} (g : Graph V) {edges : Nat} (p : Fin (edges+1) → V) : Prop :=
  Function.Injective p ∧ ∀ i j, g (p i) (p j) ↔ i.val+1=j.val ∨ j.val+1=i.val
def leftIndex {a b : Nat} (i : Fin (a+1)) : Fin (a+1+b+1) := ⟨i.val,by omega⟩
def rightIndex {a b : Nat} (j : Fin (b+1)) : Fin (a+1+b+1) := ⟨a+1+j.val,by omega⟩
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem decompose {V : Type} {g : Graph V} {a b : Nat}
    (p : Fin (a+1+b+1) → Bool × V)
    (snake : Ordered (productAdj g) p)
    (side : Bool)
    (leftSide : ∀ i : Fin (a+1), (p (leftIndex i)).1 = side)
    (rightSide : ∀ j : Fin (b+1), (p (rightIndex j)).1 = !side) :
    let l := fun i : Fin (a+1) => (p (leftIndex i)).2
    let r := fun j : Fin (b+1) => (p (rightIndex j)).2
    Ordered g l ∧ Ordered g r ∧
      ∀ i j, l i = r j ↔ i.val=a ∧ j.val=0 := by
  dsimp
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,?_⟩
  · intro i j h
    have he := Prod.ext ((leftSide i).trans (leftSide j).symm) h
    have indices := snake.1 he
    apply Fin.ext
    exact congrArg (fun i : Fin (a+1+b+1) => i.val) indices
  · intro i j
    have adj := snake.2 (leftIndex i) (leftIndex j)
    rw [productAdj,leftSide i,leftSide j] at adj
    simpa [leftIndex] using adj
  · intro i j h
    have he := Prod.ext ((rightSide i).trans (rightSide j).symm) h
    have indices := congrArg Fin.val (snake.1 he)
    simp only [rightIndex] at indices
    apply Fin.ext
    omega
  · intro i j
    have adj := snake.2 (rightIndex i) (rightIndex j)
    rw [productAdj,rightSide i,rightSide j] at adj
    simp [rightIndex] at adj
    constructor
    · intro x
      have e := adj.mp x
      omega
    · intro x
      exact adj.mpr (by omega)
  · intro i j
    have adj := snake.2 (leftIndex i) (rightIndex j)
    rw [productAdj,leftSide i,rightSide j] at adj
    have notSame : side ≠ !side := by cases side <;> decide
    simp only [notSame, false_and, false_or, leftIndex, rightIndex] at adj
    constructor
    · intro h
      have ns := adj.mp ⟨notSame,h⟩
      have bound := i.isLt
      omega
    · intro h
      exact (adj.mpr (by omega)).2
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem possible_lengths (a b : Nat)
    (total : a+b+1=51) (ha : a≤26) (hb : b≤26) (orient : a ≤ b) :
    (a=24 ∧ b=26) ∨ (a=25 ∧ b=25) := by omega
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem no_change_constant (side : Bool) (tail : List Bool) :
    changes side tail = 0 ↔ ∀ b ∈ tail, b=side := by
  induction tail generalizing side with
  | nil => simp [changes]
  | cons b tail ih =>
    by_cases eq : side=b
    · subst b
      simp [changes,ih]
    · simp [changes,eq,Ne.symm eq]
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem replicate_of_constant (side : Bool) (tail : List Bool)
    (constant : ∀ x ∈ tail, x=side) : tail = List.replicate tail.length side := by
  induction tail with
  | nil => rfl
  | cons x tail ih =>
    have e : x = side := constant x (by simp)
    have f := ih (fun x hx => constant x (by simp [hx]))
    rw [List.length_cons,List.replicate_succ,e,←f]
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem one_change_split (side : Bool) (tail : List Bool)
    (h : changes side tail = 1) :
    ∃ m k, tail = List.replicate m side ++ List.replicate (k+1) (!side) := by
  induction tail generalizing side with
  | nil => simp [changes] at h
  | cons b tail ih =>
    by_cases eq : side=b
    · subst b
      obtain ⟨m,k,shape⟩ := ih side (by simpa [changes] using h)
      exact ⟨m+1,k,by simp [List.replicate_succ,shape]⟩
    · have other : b = !side := by cases side <;> cases b <;> simp_all
      subst b
      have z : changes (!side) tail = 0 := by cases side <;> simp [changes] at h ⊢ <;> omega
      have const := (no_change_constant (!side) tail).mp z
      have rep := replicate_of_constant (!side) tail const
      exact ⟨0,tail.length,by simp only [List.replicate_zero,List.nil_append,List.replicate_succ,←rep]⟩
def sideSequence {V : Type} {e : Nat} (p : Fin (e+1) → Bool × V) : List Bool :=
  List.ofFn fun i : Fin e => (p ⟨i.val+1,by omega⟩).1
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem split_of_unique_crossing {V : Type} {g : Graph V} {e : Nat}
    (p : Fin (e+1) → Bool × V) (snake : Ordered (productAdj g) p)
    (one : changes (p 0).1 (sideSequence p) = 1) :
    ∃ a b : Nat, e = a+1+b ∧
      ∃ (l : Fin (a+1) → V) (r : Fin (b+1) → V),
        Ordered g l ∧ Ordered g r ∧
        ∀ i j, l i = r j ↔ i.val=a ∧ j.val=0 := by
  obtain ⟨a,b,shape⟩ := one_change_split _ _ one
  have len := congrArg List.length shape
  simp only [sideSequence,List.length_ofFn,List.length_append,List.length_replicate] at len
  let q : Fin (a+1+b+1) → Bool × V := fun i => p ⟨i.val,by omega⟩
  have oq : Ordered (productAdj g) q := by
    constructor
    · intro i j eq
      apply Fin.ext
      have h := snake.1 eq
      exact congrArg (fun t : Fin (e+1) => t.val) h
    · intro i j
      exact snake.2 ⟨i.val,by omega⟩ ⟨j.val,by omega⟩
  have front : ∀ i : Fin (a+1), (q (leftIndex i)).1 = (p 0).1 := by
    intro i
    have bound := i.isLt
    cases n : i.val with
    | zero =>
      have h : (⟨i.val,by omega⟩ : Fin (e+1)) = 0 := Fin.ext n
      change (p ⟨i.val,by omega⟩).1 = (p 0).1
      rw [h]
    | succ d =>
      have ld : d < a := by omega
      have de : d < e := by omega
      have atPos := congrArg (fun xs : List Bool => xs[d]?) shape
      simp only [sideSequence,List.getElem?_ofFn,dif_pos de] at atPos
      rw [List.getElem?_append_left (by simpa only [List.length_replicate] using ld),
        List.getElem?_replicate,if_pos ld] at atPos
      change (p ⟨i.val,by omega⟩).1 = (p 0).1
      have eq : (⟨i.val,by omega⟩ : Fin (e+1)) = ⟨d+1,by omega⟩ := Fin.ext n
      rw [eq]
      exact Option.some.inj atPos
  have back : ∀ j : Fin (b+1), (q (rightIndex j)).1 = !(p 0).1 := by
    intro j
    have bound := j.isLt
    have ae : a+j.val < e := by omega
    have atPos := congrArg (fun xs : List Bool => xs[a+j.val]?) shape
    simp only [sideSequence,List.getElem?_ofFn,dif_pos ae] at atPos
    rw [List.getElem?_append_right (by simp),
      List.length_replicate,List.getElem?_replicate] at atPos
    have trimmed : a + j.val - a < b+1 := by omega
    rw [if_pos trimmed] at atPos
    change (p ⟨a+1+j.val,by omega⟩).1 = !(p 0).1
    have eq : (⟨a+1+j.val,by omega⟩ : Fin (e+1)) = ⟨a+j.val+1,by omega⟩ := Fin.ext (by change a+1+j.val = a+j.val+1; omega)
    rw [eq]
    exact Option.some.inj atPos
  exact ⟨a,b,by omega,_,_,decompose q oq _ front back⟩
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem word_split_of_unique_crossing {n e : Nat}
    (axis : Fin (n+1)) (w : Fin (e+1) → Word (n+1))
    (snake : Ordered (@wordAdj (n+1)) w)
    (one : changes (splitWord (swapWord axis (w 0))).1
      (sideSequence (fun i => splitWord (swapWord axis (w i)))) = 1) :
    ∃ a b : Nat, e=a+1+b ∧
      ∃ (l : Fin (a+1) → Word n) (r : Fin (b+1) → Word n),
        Ordered (@wordAdj n) l ∧ Ordered (@wordAdj n) r ∧
        ∀ i j, l i = r j ↔ i.val=a ∧ j.val=0 := by
  let p := fun i => splitWord (swapWord axis (w i))
  have ordered : Ordered (productAdj (@wordAdj n)) p := by
    constructor
    · intro i j eq
      apply snake.1
      have eq' := congrArg (@joinWord n) eq
      change joinWord (splitWord (swapWord axis (w i))) =
        joinWord (splitWord (swapWord axis (w j))) at eq'
      simp only [join_split] at eq'
      simpa only [swapWord_invol] using congrArg (swapWord axis) eq'
    · intro i j
      exact (arbitrary_cut_adj axis (w i) (w j)).symm.trans (snake.2 i j)
  exact split_of_unique_crossing p ordered one
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem reverse_ordered {V : Type} {g : Graph V} {e : Nat} {p : Fin (e+1) → V}
    (h : Ordered g p) : Ordered g (fun i => p i.rev) := by
  constructor
  · intro i j eq
    exact Fin.rev_inj.mp (h.1 eq)
  · intro i j
    refine (h.2 i.rev j.rev).trans ?_
    rw [Fin.val_rev, Fin.val_rev]
    have hi := i.isLt
    have hj := j.isLt
    omega
def RootedPair (n a b : Nat) : Prop :=
  ∃ (l : Fin (a+1) → Word n) (r : Fin (b+1) → Word n),
    Ordered (@wordAdj n) l ∧ Ordered (@wordAdj n) r ∧
      ∀ i j, l i = r j ↔ i.val=0 ∧ j.val=0
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem reverse_for_pair {n a b : Nat} (l : Fin (a+1) → Word n) (r : Fin (b+1) → Word n)
    (hl : Ordered (@wordAdj n) l) (hr : Ordered (@wordAdj n) r)
    (overlap : ∀ i j, l i = r j ↔ i.val=a ∧ j.val=0) : RootedPair n a b := by
  refine ⟨fun i => l i.rev, r, reverse_ordered hl, hr, ?_⟩
  intro i j
  apply (overlap i.rev j).trans
  rw [Fin.val_rev]
  have bound := i.isLt
  omega
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem rooted_pair_swap {n a b : Nat} : RootedPair n a b → RootedPair n b a := by
  rintro ⟨l,r,hl,hr,h⟩
  exact ⟨r,l,hr,hl,fun i j => by rw [eq_comm,h j i,and_comm]⟩
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem q7_one_crossing_of_no_pairs
    (cap : ∀ k (x : Fin (k+1) → Word 6), Ordered (@wordAdj 6) x → k≤26)
    (no24_26 : ¬ RootedPair 6 24 26) (no25_25 : ¬ RootedPair 6 25 25)
    (axis : Fin 7) (w : Fin 52 → Word 7) (snake : Ordered (@wordAdj 7) w) :
    changes (splitWord (swapWord axis (w 0))).1
      (sideSequence (fun i => splitWord (swapWord axis (w i)))) ≠ 1 := by
  intro one
  obtain ⟨a,b,len,l,r,hl,hr,overlap⟩ := word_split_of_unique_crossing axis w snake one
  have ha := cap a l hl
  have hb := cap b r hr
  have pair := reverse_for_pair l r hl hr overlap
  by_cases ordered : a ≤ b
  · rcases possible_lengths a b (by omega) ha hb ordered with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact no24_26 pair
    · exact no25_25 pair
  · have swap := rooted_pair_swap pair
    rcases possible_lengths b a (by omega) hb ha (by omega) with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact no24_26 swap
    · exact no25_25 swap
end SnakeOneCrossing
end
section
namespace SnakeCrossingCaps
open SnakeCut SnakeOneCrossing
abbrev CapSix := ∀ k (x : Fin (k+1) → Word 6), Ordered (@wordAdj 6) x → k≤26
set_option maxHeartbeats 600000000 in
theorem cap_from_no_27 (excluded : ¬ RootedPair 6 27 0) : CapSix := by
  intro k x good
  apply Decidable.byContradiction
  intro h
  let front : Fin 28 → Fin (k+1) := fun i => ⟨i.val,by omega⟩
  apply excluded
  refine ⟨x ∘ front, fun _ => x 0, ⟨?_,?_⟩, ⟨?_,?_⟩, ?_⟩
  · intro a b he
    have e := good.1 he
    exact Fin.ext (congrArg (fun j : Fin (k+1) => j.val) e)
  · intro a b
    exact good.2 (front a) (front b)
  · intro a b _
    have ha := a.isLt
    have hb := b.isLt
    exact Fin.ext (by omega)
  · intro a b
    have ha := a.isLt
    have hb := b.isLt
    simp only [wordAdj_loopless, false_iff]
    omega
  · intro a b
    constructor
    · intro he
      have e := good.1 he
      have ea : (front a).val = 0 := congrArg Fin.val e
      have hb := b.isLt
      exact ⟨ea,by omega⟩
    · rintro ⟨ha,_⟩
      have e : front a = 0 := Fin.ext ha
      exact congrArg x e
def count (axis : Fin 7) (w : Fin 52 → Word 7) : Nat :=
  changes (splitWord (swapWord axis (w 0))).1
    (sideSequence (fun i => splitWord (swapWord axis (w i))))
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem excludes_zero (cap : CapSix) (axis : Fin 7) (w : Fin 52 → Word 7)
    (snake : Ordered (@wordAdj 7) w) : count axis w ≠ 0 := by
  intro hz
  let p : Fin 52 → Bool × Word 6 := fun i => splitWord (swapWord axis (w i))
  have allSide := (no_change_constant (p 0).1 (sideSequence p)).mp hz
  have side (i : Fin 52) : (p i).1 = (p 0).1 := by
    by_cases e : i.val = 0
    · have same : i = 0 := Fin.ext e
      exact congrArg (fun j => (p j).1) same
    · have hi := i.isLt
      let j : Fin 51 := ⟨i.val-1,by omega⟩
      apply allSide
      unfold sideSequence
      apply List.mem_ofFn.mpr
      refine ⟨j,?_⟩
      have eq : (⟨j.val+1,by omega⟩ : Fin 52) = i := Fin.ext (by dsimp [j]; omega)
      rw [eq]
  have ordered : Ordered (@wordAdj 6) (fun i => (p i).2) := by
    constructor
    · intro i j he
      apply snake.1
      have e : p i = p j := Prod.ext ((side i).trans (side j).symm) he
      have joined := congrArg (@joinWord 6) e
      simp only [p,join_split] at joined
      simpa only [swapWord_invol] using congrArg (swapWord axis) joined
    · intro i j
      have adj := (arbitrary_cut_adj axis (w i) (w j)).symm.trans (snake.2 i j)
      change productAdj (@wordAdj 6) (p i) (p j) ↔ _ at adj
      simpa [productAdj,side] using adj
  have impossible := cap 51 (fun i => (p i).2) ordered
  omega
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem excludes_one (cap : CapSix)
    (no26_24 : ¬ RootedPair 6 26 24) (no25_25 : ¬ RootedPair 6 25 25)
    (axis : Fin 7) (w : Fin 52 → Word 7) (snake : Ordered (@wordAdj 7) w) :
    count axis w ≠ 1 :=
  q7_one_crossing_of_no_pairs cap (fun h => no26_24 (rooted_pair_swap h)) no25_25 axis w snake
end SnakeCrossingCaps
end
section
namespace SnakeAllCrossings
open SnakeCut SnakeOneCrossing SnakeCrossingCaps
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem actual_walk {n e : Nat} (w : Fin (e+1) → Word n)
    (good : Ordered (@wordAdj n) w) (k offset : Nat) (bound : offset+k ≤ e) :
    ∃ fs, WalkFlips n (w ⟨offset,by omega⟩)
      (List.ofFn fun j : Fin k => w ⟨offset+j.val+1,by omega⟩) fs := by
  induction k generalizing offset with
  | zero => exact ⟨[],by simpa using WalkFlips.nil (w ⟨offset,by omega⟩)⟩
  | succ k ih =>
    obtain ⟨i,step⟩ := (good.2 ⟨offset,by omega⟩ ⟨offset+1,by omega⟩).mpr (.inl rfl)
    have hk : offset+1+k ≤ e := by omega
    obtain ⟨fs,trace⟩ := ih (offset+1) hk
    refine ⟨i.val::fs,?_⟩
    rw [List.ofFn_succ]
    exact WalkFlips.cons i step (by
      have same : (List.ofFn fun j : Fin k => w ⟨offset+j.succ.val+1,by omega⟩) =
          (List.ofFn fun j : Fin k => w ⟨offset+1+j.val+1,by omega⟩) := by
        apply congrArg List.ofFn
        funext j
        apply congrArg w
        exact Fin.ext (by simp; omega)
      simpa only [same, Fin.val_zero, Nat.add_zero] using trace)
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem few_crossings (w : Fin 52 → Word 7)
    (good : Ordered (@wordAdj 7) w) : ∃ axis, count axis w ≤ 7 := by
  obtain ⟨fs,walk⟩ := actual_walk w good 51 0 (by decide)
  obtain ⟨axis,low⟩ := q7_walk_crossings walk List.length_ofFn
  refine ⟨axis,?_⟩
  simpa [count, sideSequence, splitWord, swapWord, swapZero, List.map_ofFn] using low
def CaseWitness (c : Nat) :=
  ∃ (axis : Fin 7) (w : Fin 52 → Word 7), Ordered (@wordAdj 7) w ∧ count axis w = c
set_option maxHeartbeats 600000000 in
theorem certificateReduction
    (cap : CapSix) (no26_24 : ¬ RootedPair 6 26 24) (no25_25 : ¬ RootedPair 6 25 25)
    (rest : ∀ c,2 ≤ c → c ≤ 7 → ¬ CaseWitness c) :
    ¬ ∃ w : Fin 52 → Word 7, Ordered (@wordAdj 7) w := by
  rintro ⟨w,ordered⟩
  obtain ⟨axis,low⟩ := few_crossings w ordered
  have not0 := excludes_zero cap axis w ordered
  have not1 := excludes_one cap no26_24 no25_25 axis w ordered
  exact rest (count axis w) (by omega) low ⟨axis,w,ordered,rfl⟩
end SnakeAllCrossings
end
section
namespace SnakeTwoCrossings
open SnakeCut SnakeOneCrossing SnakeCrossingCaps SnakeAllCrossings
structure ThreeRuns (g : Graph V) (a b c : Nat) where
  left : Fin (a+1) → V
  middle : Fin (b+1) → V
  right : Fin (c+1) → V
  leftOrdered : Ordered g left
  middleOrdered : Ordered g middle
  rightOrdered : Ordered g right
  leftOverlap : ∀ i j, left i = middle j ↔ i.val=a ∧ j.val=0
  rightOverlap : ∀ j k, middle j = right k ↔ j.val=b ∧ k.val=0
  separated : ∀ i k, left i ≠ right k ∧ ¬ g (left i) (right k)
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem two_change_shape (s : Bool) (xs : List Bool) (h : changes s xs = 2) :
    ∃ a b c, xs = List.replicate a s ++ List.replicate (b+1) (!s) ++ List.replicate (c+1) s := by
  induction xs generalizing s with
  | nil => simp [changes] at h
  | cons x xs ih =>
    by_cases hx : s=x
    · subst x
      obtain ⟨a,b,c,shape⟩ := ih s (by simpa [changes] using h)
      exact ⟨a+1,b,c,by simp [List.replicate_succ,shape]⟩
    · have other : x = !s := by cases s <;> cases x <;> simp_all
      subst x
      have htail : changes (!s) xs = 1 := by
        have adj : s ≠ !s := by cases s <;> decide
        simp only [changes,adj,if_false] at h
        omega
      obtain ⟨b,c,shape⟩ := one_change_split (!s) xs htail
      exact ⟨0,b,c,by simp [shape,List.replicate_succ]⟩
def atRun {e : Nat} (offset len : Nat) (bound : offset+len ≤ e)
    (i : Fin (len+1)) : Fin (e+1) := ⟨offset+i.val,by omega⟩
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem same_run {V : Type} {g : Graph V} {e len offset : Nat}
    (p : Fin (e+1) → Bool × V) (good : Ordered (productAdj g) p)
    (bound : offset+len ≤ e) (s : Bool)
    (same : ∀ i : Fin (len+1), (p (atRun offset len bound i)).1=s) :
    Ordered g (fun i : Fin (len+1) => (p (atRun offset len bound i)).2) := by
  constructor
  · intro i j eq
    have all : p (atRun offset len bound i)=p (atRun offset len bound j) :=
      Prod.ext ((same i).trans (same j).symm) eq
    have ix := congrArg (fun j : Fin (e+1) => j.val) (good.1 all)
    change offset+i.val = offset+j.val at ix
    exact Fin.ext (by omega)
  · intro i j
    have rel := good.2 (atRun offset len bound i) (atRun offset len bound j)
    rw [productAdj,same i,same j] at rel
    simp [atRun] at rel
    exact rel.trans (by omega)
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem neighbor_runs {V : Type} {g : Graph V} {e a b offset : Nat}
    (p : Fin (e+1) → Bool × V) (good : Ordered (productAdj g) p)
    (leftBound : offset+a ≤ e) (rightBound : offset+a+1+b ≤ e)
    (s : Bool)
    (leftSide : ∀ i : Fin (a+1), (p (atRun offset a leftBound i)).1=s)
    (rightSide : ∀ j : Fin (b+1), (p (atRun (offset+a+1) b rightBound j)).1= !s)
    (i : Fin (a+1)) (j : Fin (b+1)) :
    (p (atRun offset a leftBound i)).2 = (p (atRun (offset+a+1) b rightBound j)).2 ↔
      i.val=a ∧ j.val=0 := by
  have rel := good.2 (atRun offset a leftBound i) (atRun (offset+a+1) b rightBound j)
  have diff : s ≠ !s := by cases s <;> decide
  rw [productAdj,leftSide i,rightSide j] at rel
  simp [diff, atRun] at rel
  exact rel.trans (by have hi := i.isLt; omega)
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem apart_runs {V : Type} {g : Graph V} {e a c left right : Nat}
    (p : Fin (e+1) → Bool × V) (good : Ordered (productAdj g) p)
    (lb : left+a ≤ e) (rb : right+c ≤ e) (gap : left+a+1 < right)
    (s : Bool)
    (sameL : ∀ i : Fin (a+1), (p (atRun left a lb i)).1=s)
    (sameR : ∀ k : Fin (c+1), (p (atRun right c rb k)).1=s)
    (i : Fin (a+1)) (k : Fin (c+1)) :
    (p (atRun left a lb i)).2 ≠ (p (atRun right c rb k)).2 ∧
      ¬ g (p (atRun left a lb i)).2 (p (atRun right c rb k)).2 := by
  have hi := i.isLt
  constructor
  · intro h
    have both : p (atRun left a lb i) = p (atRun right c rb k) :=
      Prod.ext ((sameL i).trans (sameR k).symm) h
    have eq := congrArg (fun j : Fin (e+1) => j.val) (good.1 both)
    change left+i.val = right+k.val at eq
    omega
  · intro h
    have edge : productAdj g (p (atRun left a lb i)) (p (atRun right c rb k)) := by
      rw [productAdj,sameL i,sameR k]
      exact Or.inl ⟨rfl,h⟩
    have v := (good.2 _ _).mp edge
    change left+i.val+1=right+k.val ∨ right+k.val+1=left+i.val at v
    omega
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem get_side {V : Type} {e : Nat} (p : Fin (e+1) → Bool × V)
    (u : Fin (e+1)) (j : Nat) (hj : j+1=u.val)
    {b : Bool} (lookup : (sideSequence p)[j]? = some b) : (p u).1=b := by
  have h : j<e := by have := u.isLt; omega
  rw [sideSequence,List.getElem?_ofFn,dif_pos h] at lookup
  have eq : (⟨j+1,by omega⟩ : Fin (e+1)) = u := Fin.ext hj
  rw [eq] at lookup
  exact Option.some.inj lookup
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem split_two {V : Type} {g : Graph V} {e : Nat}
    (p : Fin (e+1) → Bool × V) (good : Ordered (productAdj g) p)
    (two : changes (p 0).1 (sideSequence p) = 2) :
    ∃ a b c : Nat, e=a+b+c+2 ∧ Nonempty (ThreeRuns g a b c) := by
  let side := (p 0).1
  obtain ⟨a,b,c,shape⟩ := two_change_shape side (sideSequence p) two
  have count := congrArg List.length shape
  simp only [sideSequence,List.length_ofFn,List.length_append,List.length_replicate] at count
  have lb : 0+a ≤ e := by omega
  have mb : 0+a+1+b ≤ e := by omega
  have rb : (0+a+1)+b+1+c ≤ e := by omega
  let l := fun i => (p (atRun 0 a lb i)).2
  let m := fun j => (p (atRun (0+a+1) b mb j)).2
  let r := fun k => (p (atRun ((0+a+1)+b+1) c rb k)).2
  have leftSide (i : Fin (a+1)) : (p (atRun 0 a lb i)).1=side := by
    cases h : i.val with
    | zero =>
      have eq : atRun 0 a lb i = 0 := Fin.ext (by simp [atRun,h])
      simp [eq,side]
    | succ j =>
      have small : j<a := by have := i.isLt; omega
      apply get_side p _ j (by simp [atRun,h])
      rw [shape,List.getElem?_append_left (by simp; omega),
        List.getElem?_append_left (by simp; omega),List.getElem?_replicate,if_pos small]
  have middleSide (j : Fin (b+1)) : (p (atRun (0+a+1) b mb j)).1= !side := by
    apply get_side p _ (a+j.val) (by simp [atRun]; omega)
    have small : a+j.val < a+(b+1) := by have := j.isLt; omega
    rw [shape,List.getElem?_append_left (by simpa using small),
      List.getElem?_append_right (by simp),List.length_replicate]
    have eq : a+j.val-a=j.val := by omega
    rw [eq,List.getElem?_replicate,if_pos j.isLt]
  have rightSide (k : Fin (c+1)) :
      (p (atRun ((0+a+1)+b+1) c rb k)).1=side := by
    apply get_side p _ (a+(b+1)+k.val) (by simp [atRun]; omega)
    rw [shape,List.getElem?_append_right (by simp),List.length_append,
      List.length_replicate,List.length_replicate]
    have eq : a+(b+1)+k.val-(a+(b+1))=k.val := by omega
    rw [eq,List.getElem?_replicate,if_pos k.isLt]
  have rm (k : Fin (c+1)) :
      (p (atRun ((0+a+1)+b+1) c rb k)).1= !(!side) := by rw [rightSide k, Bool.not_not]
  refine ⟨a,b,c,by omega,⟨⟨l,m,r,same_run p good lb side leftSide,
    same_run p good mb (!side) middleSide,same_run p good rb side rightSide,
    neighbor_runs p good lb mb side leftSide middleSide,
    neighbor_runs p good mb rb (!side) middleSide rm,
    apart_runs p good lb rb (by omega) side leftSide rightSide⟩⟩⟩
set_option maxHeartbeats 600000000 in
theorem cube_three_runs {axis : Fin 7} {w : Fin 52 → Word 7}
    (good : Ordered (@wordAdj 7) w) (two : count axis w = 2) :
    ∃ a b c : Nat, a+b+c=49 ∧ Nonempty (ThreeRuns (@wordAdj 6) a b c) := by
  let p : Fin 52 → Bool × Word 6 := fun i => splitWord (swapWord axis (w i))
  have order : Ordered (productAdj (@wordAdj 6)) p := by
    constructor
    · intro i j eq
      apply good.1
      have e := congrArg (@joinWord 6) eq
      simp only [p,join_split] at e
      simpa only [swapWord_invol] using congrArg (swapWord axis) e
    · intro i j
      exact (arbitrary_cut_adj axis (w i) (w j)).symm.trans (good.2 i j)
  obtain ⟨a,b,c,len,t⟩ := split_two p order two
  exact ⟨a,b,c,by omega,t⟩
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem middle_bounds {a b c : Nat} (t : ThreeRuns (@wordAdj 6) a b c)
    (cap : CapSix) : 2 ≤ b ∧ b ≤ 26 := by
  let lEnd : Fin (a+1) := ⟨a,by omega⟩
  let mEnd : Fin (b+1) := ⟨b,by omega⟩
  have left := (t.leftOverlap lEnd 0).mpr ⟨rfl,rfl⟩
  have right := (t.rightOverlap mEnd 0).mpr ⟨rfl,rfl⟩
  have equalEnd := (t.separated lEnd 0).1
  have noEdge := (t.separated lEnd 0).2
  refine ⟨?_,cap b t.middle t.middleOrdered⟩
  by_cases zero : b=0
  · have eq : (0 : Fin (b+1)) = mEnd := Fin.ext (by simp [mEnd,zero])
    exact False.elim (equalEnd (left.trans ((congrArg t.middle eq).trans right)))
  · by_cases one : b=1
    · have adj := (t.middleOrdered.2 0 mEnd).mpr (Or.inl (by simp [mEnd,one]))
      rw [←left,right] at adj
      exact False.elim (noEdge adj)
    · omega
def reverse_three {V : Type} {g : Graph V} (sym : Undirected g)
    {a b c : Nat} (t : ThreeRuns g a b c) : ThreeRuns g c b a := by
  refine ⟨fun i => t.right i.rev,fun j => t.middle j.rev,fun k => t.left k.rev,
    reverse_ordered t.rightOrdered,reverse_ordered t.middleOrdered,
    reverse_ordered t.leftOrdered,?_,?_,?_⟩
  · intro i j
    rw [eq_comm,t.rightOverlap]
    have hi := i.isLt
    have hj := j.isLt
    simp only [Fin.val_rev]
    omega
  · intro j k
    rw [eq_comm,t.leftOverlap]
    have hj := j.isLt
    have hk := k.isLt
    simp only [Fin.val_rev]
    omega
  · intro i k
    exact ⟨fun e => (t.separated k.rev i.rev).1 e.symm,
      fun e => (t.separated k.rev i.rev).2 (sym e)⟩
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem needs_only_short_left
    (cap : CapSix)
    (reject : ∀ a b c, a+b+c=49 → a ≤ c → (2 ≤ b ∧ b ≤ 26) →
      a≤26 → c≤26 → ¬ Nonempty (ThreeRuns (@wordAdj 6) a b c)) :
    ¬ CaseWitness 2 := by
  rintro ⟨axis,w,valid,two⟩
  obtain ⟨a,b,c,sum,⟨t⟩⟩ := cube_three_runs valid two
  have left := cap a t.left t.leftOrdered
  have right := cap c t.right t.rightOrdered
  have center := middle_bounds t cap
  by_cases h : a ≤ c
  · exact reject a b c sum h center left right ⟨t⟩
  · exact reject c b a (by omega) (by omega) center right left ⟨reverse_three (wordAdj_sym 6) t⟩
end SnakeTwoCrossings
end
section
namespace SnakeTwoForest
open SnakeCut SnakeOneCrossing SnakeCrossingCaps SnakeTwoCrossings
structure Separate (g : Graph V) (a c : Nat) where
  left : Fin (a+1) → V
  right : Fin (c+1) → V
  leftOrdered : Ordered g left
  rightOrdered : Ordered g right
  apart : ∀ i j, left i ≠ right j ∧ ¬ g (left i) (right j)
def prefixIndex {a c : Nat} (h : a ≤ c) (i : Fin (a+1)) : Fin (c+1) :=
  ⟨i.val,by have := i.isLt; omega⟩
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem prefix_ordered {g : Graph V} {a c : Nat} {f : Fin (c+1) → V}
    (ordered : Ordered g f) (h : a ≤ c) :
    Ordered g (f ∘ prefixIndex h) := by
  constructor
  · intro i j he
    have hi := ordered.1 he
    exact Fin.ext (congrArg (fun k : Fin (c+1) => k.val) hi)
  · intro i j
    exact ordered.2 (prefixIndex h i) (prefixIndex h j)
def truncate {g : Graph V} {a c a' c' : Nat} (w : Separate g a c)
    (ha : a' ≤ a) (hc : c' ≤ c) : Separate g a' c' :=
  ⟨w.left ∘ prefixIndex ha,w.right ∘ prefixIndex hc,
    prefix_ordered w.leftOrdered ha,prefix_ordered w.rightOrdered hc,
    fun i j => w.apart (prefixIndex ha i) (prefixIndex hc j)⟩
set_option maxHeartbeats 600000000 in
theorem cap_from_splits (pathCap : CapSix)
    (excluded : ∀ a c : Nat, a+c=27 → 1 ≤ a → a ≤ c → c≤26 →
      ¬ Nonempty (Separate (@wordAdj 6) a c)) :
    ∀ a c : Nat, Separate (@wordAdj 6) a c → a+c≤26 := by
  intro a c w
  have ha := pathCap a w.left w.leftOrdered
  have hc := pathCap c w.right w.rightOrdered
  by_cases h : a+c≤26
  · exact h
  · let a' := 27-c
    have aPos : 1 ≤ a' := by dsimp [a']; omega
    have aFits : a' ≤ a := by dsimp [a']; omega
    have length : a'+c=27 := by dsimp [a']; omega
    have tr := truncate w aFits (Nat.le_refl c)
    exfalso
    by_cases short : a' ≤ c
    · exact excluded a' c length aPos short hc ⟨tr⟩
    · have cPos : 1 ≤ c := by omega
      exact excluded c a' (by omega) cPos (by omega) (by omega)
        ⟨⟨tr.right,tr.left,tr.rightOrdered,tr.leftOrdered,fun i j =>
          ⟨fun e => (tr.apart j i).1 e.symm,fun e =>
            (tr.apart j i).2 (wordAdj_sym 6 e)⟩⟩⟩
set_option maxHeartbeats 600000000 in
theorem central_four_choices (pathCap : CapSix)
    (forestCap : ∀ a c : Nat, Separate (@wordAdj 6) a c → a+c≤26)
    (a b c : Nat) (total : a+b+c=49)
    (triplet : ThreeRuns (@wordAdj 6) a b c) : 23 ≤ b ∧ b≤26 := by
  have mid := pathCap b triplet.middle triplet.middleOrdered
  have outside := forestCap a c ⟨triplet.left,triplet.right,triplet.leftOrdered,
    triplet.rightOrdered,triplet.separated⟩
  omega
end SnakeTwoForest
end
section
namespace SnakePairSymmetry
open SnakeCut SnakeOneCrossing
def swapIdx {n : Nat} (i j k : Fin n) : Fin n :=
  if k=i then j else if k=j then i else k
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem swapIdx_invol {n : Nat} (i j k : Fin n) :
    swapIdx i j (swapIdx i j k) = k := by
  by_cases h : i=j
  · subst j; by_cases e : k=i <;> simp [swapIdx,e]
  · by_cases ki : k=i
    · subst k; simp [swapIdx,Ne.symm h]
    · by_cases kj : k=j
      · subst k; simp [swapIdx,Ne.symm h]
      · simp [swapIdx,ki,kj]
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem swapIdx_inj {n : Nat} (i j : Fin n) : Function.Injective (swapIdx i j) := by
  intro x y he
  simpa only [swapIdx_invol] using congrArg (swapIdx i j) he
def swap {n : Nat} (i j : Fin n) (w : Word n) : Word n :=
  fun k => w (swapIdx i j k)
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem swap_invol {n : Nat} (i j : Fin n) (w : Word n) :
    swap i j (swap i j w) = w := by
  funext k
  simp [swap,swapIdx_invol]
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem swap_flip {n : Nat} (i j : Fin n) {a b : Word n} {k : Fin n}
    (h : FlipAt a b k) : FlipAt (swap i j a) (swap i j b) (swapIdx i j k) := by
  constructor
  · simpa [swap,swapIdx_invol] using h.1
  · intro t neq
    apply h.2
    intro e
    apply neq
    apply swapIdx_inj i j
    simpa only [swapIdx_invol] using e
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem swap_preserves_adjacency {n : Nat} (i j : Fin n) (a b : Word n) :
    wordAdj (swap i j a) (swap i j b) ↔ wordAdj a b := by
  constructor
  · rintro ⟨k,h⟩
    refine ⟨swapIdx i j k,?_⟩
    simpa only [swap_invol] using swap_flip i j h
  · rintro ⟨k,h⟩
    exact ⟨_,swap_flip i j h⟩
def useBelow {n : Nat} (u : Nat) (w : Word n) : Prop :=
  ∀ t : Fin n, u ≤ t.val → w t = false
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem unused_swap_fixed {n u : Nat} (i j : Fin n)
    (hu : u ≤ i.val) (hv : u ≤ j.val) {w : Word n} (h : useBelow u w) :
    swap i j w = w := by
  funext k
  by_cases ki : k=i
  · subst k
    simp [swap,swapIdx,h i hu,h j hv]
  · by_cases kj : k=j
    · subst k
      simp [swap,swapIdx,ki,h i hu,h j hv]
    · simp [swap,swapIdx,ki,kj]
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem introduce_axis {n u : Nat} {a b : Word n} {k : Fin n} (h : FlipAt a b k) :
    ∃ (f : Word n → Word n) (i : Fin n), i.val ≤ u ∧
      (∀ z, useBelow u z → f z=z) ∧ FlipAt (f a) (f b) i ∧
      Function.Injective f ∧ (∀ x y, wordAdj (f x) (f y) ↔ wordAdj x y) := by
  by_cases old : k.val ≤ u
  · exact ⟨id,k,old,fun _ _ => rfl,h,fun _ _ h => h,fun _ _ => Iff.rfl⟩
  · let j : Fin n := ⟨u,by have B := k.isLt; omega⟩
    have hj : j.val ≤ k.val := by change u ≤ k.val; omega
    refine ⟨swap k j,j,Nat.le_refl _,fun _ hz => unused_swap_fixed k j hj (Nat.le_refl _) hz,?_,?_,?_⟩
    · simpa [swapIdx] using swap_flip k j h
    · intro x y eq
      simpa only [swap_invol] using congrArg (swap k j) eq
    · exact swap_preserves_adjacency k j
set_option maxHeartbeats 600000000 in
theorem common_renaming {n a b : Nat} {f : Word n → Word n}
    (inj : Function.Injective f) (adj : ∀ x y, wordAdj (f x) (f y) ↔ wordAdj x y)
    (l : Fin (a+1) → Word n) (r : Fin (b+1) → Word n)
    (hl : Ordered (@wordAdj n) l) (hr : Ordered (@wordAdj n) r)
    (overlap : ∀ i j, l i = r j ↔ i.val=0 ∧ j.val=0) :
    Ordered (@wordAdj n) (fun i => f (l i)) ∧
    Ordered (@wordAdj n) (fun j => f (r j)) ∧
    ∀ i j, f (l i) = f (r j) ↔ i.val=0 ∧ j.val=0 := by
  refine ⟨⟨fun _ _ h => hl.1 (inj h), fun i j => (adj _ _).trans (hl.2 i j)⟩,
    ⟨fun _ _ h => hr.1 (inj h), fun i j => (adj _ _).trans (hr.2 i j)⟩,?_⟩
  intro i j
  exact (Iff.intro (fun he => inj he) (congrArg f)).trans (overlap i j)
end SnakePairSymmetry
end
section
namespace SnakeJointNormal
open SnakeCut SnakePairSymmetry SnakeOneCrossing
def Isometry {n : Nat} (f : Word n → Word n) : Prop :=
  Function.Injective f ∧ ∀ x y, wordAdj (f x) (f y) ↔ wordAdj x y
def AdjSeq {n : Nat} : Word n → List (Word n) → Prop
  | _,[] => True
  | a,b::bs => wordAdj a b ∧ AdjSeq b bs
def NormalSeq {n : Nat} : Nat → Word n → List (Word n) → Prop
  | _,_,[] => True
  | used,a,b::bs => ∃ i : Fin n, i.val ≤ used ∧
      FlipAt a b i ∧ NormalSeq (max (i.val+1) used) b bs
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem adjacency_map {n : Nat} {a : Word n} {xs : List (Word n)}
    {f : Word n → Word n} (iso : Isometry f) (adj : AdjSeq a xs) :
    AdjSeq (f a) (xs.map f) := by
  induction xs generalizing a with
  | nil => trivial
  | cons b bs ih => exact ⟨(iso.2 a b).mpr adj.1, ih adj.2⟩
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem used_mono {n : Nat} {u v : Nat} {x : Word n}
    (h : u ≤ v) (support : useBelow u x) : useBelow v x :=
  fun i hi => support i (Nat.le_trans h hi)
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem next_support {n u : Nat} {a b : Word n} {i : Fin n}
    (first : useBelow u a) (flip : FlipAt a b i) :
    useBelow (max (i.val+1) u) b := by
  intro t ht
  have not_i : t ≠ i := by
    intro e
    subst t
    have hh : i.val+1 ≤ i.val := Nat.le_trans (Nat.le_max_left ..) ht
    omega
  exact (flip.2 t not_i).symm.trans (first t (Nat.le_trans (Nat.le_max_right ..) ht))
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem normal_form {n : Nat} (xs : List (Word n)) (u : Nat) (a : Word n)
    (ha : useBelow u a) (path : AdjSeq a xs) :
    ∃ f : Word n → Word n,
      Isometry f ∧ (∀ z, useBelow u z → f z=z) ∧ NormalSeq u (f a) (xs.map f) := by
  cases xs with
  | nil =>
    exact ⟨id,⟨fun _ _ h => h,fun _ _ => Iff.rfl⟩,fun _ _ => rfl,trivial⟩
  | cons b bs =>
    obtain ⟨i,flip⟩ := path.1
    obtain ⟨f,j,juse,fix,move,inj,iso⟩ := introduce_axis (u := u) flip
    have ia : Isometry f := ⟨inj,iso⟩
    have suppA : useBelow u (f a) := by simpa only [fix a ha] using ha
    have suppB := next_support suppA move
    obtain ⟨g,ig,gfix,normalTail⟩ := normal_form (bs.map f) (max (j.val+1) u) (f b) suppB
      (adjacency_map ia path.2)
    refine ⟨g∘f,⟨ig.1.comp ia.1,fun x y => (ig.2 (f x) (f y)).trans (ia.2 x y)⟩,?_ ,?_⟩
    · intro z hz
      change g (f z) = z
      rw [fix z hz,gfix z (used_mono (Nat.le_max_right ..) hz)]
    · change ∃ i : Fin n, i.val ≤ u ∧ FlipAt (g (f a)) (g (f b)) i ∧
        NormalSeq (max (i.val+1) u) (g (f b)) (bs.map (g∘f))
      refine ⟨j,juse,?_ ,?_⟩
      · rw [gfix (f a) (used_mono (Nat.le_max_right ..) suppA),gfix (f b) suppB]
        exact move
      · simpa only [List.map_map] using normalTail
termination_by xs.length
decreasing_by subst_vars; simp
def translate {n : Nat} (root w : Word n) : Word n := fun i => (w i).xor (root i)
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem translate_root {n : Nat} (r : Word n) : translate r r = (fun _ => false) := by
  funext i
  simp [translate]
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem translate_isometry {n : Nat} (r : Word n) : Isometry (translate r) := by
  have bitInj (i : Fin n) : Function.Injective (fun b : Bool => b.xor (r i)) := by
    intro a b h
    cases hr : r i <;> cases a <;> cases b <;> simp_all
  constructor
  · intro a b h
    funext i
    exact bitInj i (congrFun h i)
  · intro a b
    constructor
    · rintro ⟨i,ne,other⟩
      exact ⟨i,fun eq => ne (by simp [translate,eq]),
        fun k h => bitInj k (other k h)⟩
    · rintro ⟨i,ne,other⟩
      exact ⟨i,fun eq => ne (bitInj i eq),
        fun k h => by simp [translate,other k h]⟩
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem root_and_normalize {n : Nat} (r : Word n) (xs : List (Word n))
    (path : AdjSeq r xs) :
    ∃ f : Word n → Word n, Isometry f ∧ f r = (fun _ => false) ∧
      NormalSeq 0 (f r) (xs.map f) := by
  have tr := translate_isometry r
  have rootSupport : useBelow 0 (translate r r) := by
    rw [translate_root]; exact fun _ _ => rfl
  obtain ⟨g,ig,fix,hn⟩ := normal_form (xs.map (translate r)) 0 (translate r r)
    rootSupport (adjacency_map tr path)
  refine ⟨g∘translate r,⟨ig.1.comp tr.1,fun x y => (ig.2 _ _).trans (tr.2 x y)⟩,?_,?_⟩
  · change g (translate r r) = _
    rw [fix _ rootSupport,translate_root]
  · simpa only [List.map_map,Function.comp_apply] using hn
end SnakeJointNormal
end
section
namespace SPP
def oneBit (x : Nat) := 1 <<< x
def popByte (x : Nat) : Nat :=
  (0x8776766576656554766565546554544376656554655454436554544354434332766565546554544365545443544343326554544354434332544343324332322176656554655454436554544354434332655454435443433254434332433232216554544354434332544343324332322154434332433232214332322132212110 >>> (4 * (x % 256))) % 16
def popBytes : Nat → Nat → Nat
  | 0,_ => 0
  | k+1,x => popByte x + popBytes k (x >>> 8)
def parity (d x : Nat) : Bool :=
  (List.range d).foldl (fun p i => p.xor (x.testBit i)) false
structure Config where
  dim : Nat
  all : Nat
  adj : Array Nat
  odd : Nat
  even : Nat
  grid : List (Nat × Nat)
  bytes : Nat
deriving DecidableEq
def configure (n : Nat) : Config :=
  let vs := List.range (2^n)
  let all := 2^(2^n)-1
  let odd := vs.foldl (fun m v => if parity n v then m ||| oneBit v else m) 0
  let adj := vs.map (fun v => (List.range n).foldl
    (fun m i => m ||| oneBit (v ^^^ (2^i))) 0)
  let grid := (List.range n).map fun i =>
    (2^i,vs.foldl (fun m v => if v.testBit i then m else m ||| oneBit v) 0)
  ⟨n,all,adj.toArray,odd,all ^^^ odd,grid,(2^n+7)/8⟩
def parityBudget (cfg : Config) (x free rem : Nat) : Bool :=
  let color := cfg.odd.testBit x
  let me := if color then cfg.odd else cfg.even
  let other := if color then cfg.even else cfg.odd
  (rem/2 ≤ popBytes cfg.bytes (free &&& me)) &&
    ((rem+1)/2 ≤ popBytes cfg.bytes (free &&& other))
def spread (cfg : Config) (x free : Nat) : Nat → Nat → Nat
  | 0,reach => reach
  | fuel+1,reach =>
    let grow := cfg.grid.foldl (fun acc (d,grid) =>
      acc ||| ((reach &&& grid) <<< d) ||| ((reach &&& (cfg.all ^^^ grid)) >>> d)) reach
    let ext := (grow &&& free) ||| oneBit x
    if ext=reach then reach else spread cfg x free fuel ext
def second (cfg : Config) : Nat → Nat → Nat → Bool
  | 0,_,_ => true
  | k+1,x,free =>
    if !parityBudget cfg x free (k+1) then false
    else if (k+1)%4=0 &&
        !parityBudget cfg x ((spread cfg x free (2^cfg.dim) (oneBit x)) &&& free) (k+1) then false
    else
      let keep := free &&& (cfg.all ^^^ cfg.adj[x]!)
      (List.range cfg.dim).any fun i =>
        let y := x ^^^ 2^i
        free.testBit y && second cfg k y keep
structure State where
  x : Nat
  free : Nat
  selected : Nat
  used : Nat
deriving Repr, Inhabited, DecidableEq
def starting (cfg : Config) : State :=
  ⟨0,cfg.all ^^^ 1,1,0⟩
def next (cfg : Config) (s : State) : List State :=
  let keep := s.free &&& (cfg.all ^^^ cfg.adj[s.x]!)
  (List.range (min cfg.dim (s.used+1))).filterMap fun i =>
    let y := s.x ^^^ 2^i
    if s.free.testBit y then
      some ⟨y,keep,s.selected ||| oneBit y,max (i+1) s.used⟩
    else none
def candidates (cfg : Config) : Nat → State → List Nat
  | 0,s => [s.selected]
  | k+1,s =>
    if parityBudget cfg s.x s.free (k+1) then
      (next cfg s).flatMap (candidates cfg k)
    else []
def passes (cfg : Config) (otherLen mask : Nat) : Bool :=
  !second cfg otherLen 0 (cfg.all ^^^ mask)
def runPair (dim leftLen rightLen : Nat) : Nat × Bool :=
  let cfg := configure dim
  let masks := candidates cfg leftLen (starting cfg)
  (masks.length,masks.all (passes cfg rightLen))
end SPP
end
section
namespace SnakePairClosure
open SnakeCut SPP
def legalEdge (cfg : Config) (free : Nat) : Graph Nat :=
  fun u v => u < 2^cfg.dim ∧ ∃ i < cfg.dim, v = u ^^^ 2^i ∧ free.testBit v = true
def closedMask (cfg : Config) (start free region : Nat) : Bool :=
  region.testBit start &&
    (List.range (2^cfg.dim)).all fun u =>
      !region.testBit u || (List.range cfg.dim).all fun i =>
        let v := u ^^^ 2^i
        !free.testBit v || region.testBit v
set_option maxHeartbeats 600000000 in
theorem closedMask_sound (cfg : Config) (start free region : Nat)
    (cert : closedMask cfg start free region = true) {goal : Nat}
    (route : Reach (legalEdge cfg free) start goal) :
    region.testBit goal = true := by
  have closed := Bool.and_eq_true_iff.mp cert
  have step {u v} (edge : legalEdge cfg free u v) (inside : region.testBit u = true) :
      region.testBit v = true := by
    obtain ⟨hu,i,hi,rfl,hf⟩ := edge
    have atU := List.all_eq_true.mp closed.2 u (List.mem_range.mpr hu)
    rw [inside] at atU
    simp only [Bool.not_true,Bool.false_or] at atU
    have atI := List.all_eq_true.mp atU i (List.mem_range.mpr hi)
    simpa only [hf,Bool.not_true,Bool.false_or] using atI
  have lifts {a b} (walk : Reach (legalEdge cfg free) a b) :
      region.testBit a = true → region.testBit b = true := by
    induction walk with
    | refl _ => exact id
    | edge h => exact step h
    | trans _ _ ha hb => exact fun startOfRoute => hb (ha startOfRoute)
  exact lifts route closed.1
def guardedRegion (cfg : Config) (start free proposal : Nat) : Nat :=
  if closedMask cfg start free proposal then proposal else cfg.all
end SnakePairClosure
end
section
namespace SnakePairCounts
open SPP
def countBits (x n : Nat) : Nat := (List.range n).countP fun i => x.testBit i
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem byteTable : ∀ x : Fin 256, popByte x.val = countBits x.val 8 := by decide +kernel
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem popByte_exact (x : Nat) : popByte x = countBits x 8 := by
  let y : Fin 256 := ⟨x%256,Nat.mod_lt _ (by decide)⟩
  calc
    popByte x = popByte y.val := by simp [popByte,y,Nat.mod_mod]
    _ = countBits y.val 8 := byteTable y
    _ = countBits x 8 := by
      apply List.countP_congr
      intro i hi
      have small := List.mem_range.mp hi
      change (x % 2^8).testBit i = true ↔ x.testBit i = true
      rw [Nat.testBit_mod_two_pow]
      simp [small]
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem popBytes_exact (k x : Nat) : popBytes k x = countBits x (8*k) := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    rw [popBytes,popByte_exact,ih,Nat.mul_succ,Nat.add_comm (8*k)]
    simp only [countBits,List.range_add,List.countP_append,List.countP_map]
    congr 1
    apply List.countP_congr
    intro i _
    simp only [Function.comp_apply,Nat.testBit_shiftRight]
end SnakePairCounts
end
section
namespace LeftToSolvePilot
def Alternates : Bool → List Bool → Prop
  | _, [] => True
  | c, x :: xs => x = !c ∧ Alternates x xs
def countColor (c : Bool) : List Bool → Nat
  | [] => 0
  | x :: xs => (if x = c then 1 else 0) + countColor c xs
set_option maxHeartbeats 600000000 in
theorem colorBudget (c : Bool) (xs : List Bool) (h : Alternates c xs) :
    countColor (!c) xs = (xs.length + 1) / 2 ∧
    countColor c xs = xs.length / 2 := by
  induction xs generalizing c with
  | nil => simp [countColor]
  | cons x xs ih =>
    change (x = !c ∧ Alternates x xs) at h
    obtain ⟨rfl, ht⟩ := h
    have hh := ih (!c) ht
    cases c <;> simp [countColor] at hh ⊢ <;> omega
set_option maxHeartbeats 600000000 in
theorem countColor_sublist {a b : List Bool} (c : Bool) (h : a.Sublist b) :
    countColor c a ≤ countColor c b := by
  induction h with
  | slnil => simp [countColor]
  | cons z h ih => simp only [countColor]; omega
  | cons_cons z h ih => simp only [countColor]; omega
set_option maxHeartbeats 600000000 in
theorem colorCut_sound (c : Bool) (tail available : List Bool)
    (h : Alternates c tail) (alloc : tail.Sublist available) :
    (tail.length + 1) / 2 ≤ countColor (!c) available ∧
    tail.length / 2 ≤ countColor c available := by
  obtain ⟨h₁, h₂⟩ := colorBudget c tail h
  exact ⟨h₁ ▸ countColor_sublist (!c) alloc, h₂ ▸ countColor_sublist c alloc⟩
def parity : Nat → Nat → Bool
  | 0, _ => false
  | n+1, x => (x.testBit n).xor (parity n x)
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem parity_xor (n x y : Nat) :
    parity n (x ^^^ y) = (parity n x).xor (parity n y) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [parity, Nat.testBit_xor, ih]
    cases x.testBit n <;> cases y.testBit n <;>
      cases parity n x <;> cases parity n y <;> rfl
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem parity_power (n i : Nat) :
    parity n (2^i) = decide (i < n) := by
  induction n with
  | zero => simp [parity]
  | succ n ih =>
    simp only [parity, Nat.testBit_two_pow, ih]
    rcases Nat.lt_trichotomy i n with h | h | h
    · simp [Nat.ne_of_lt h, h, Nat.lt_succ_of_lt h]
    · subst i
      simp
    · simp [Nat.ne_of_gt h, Nat.not_lt.mpr (Nat.le_of_lt h), Nat.not_lt.mpr h]
def singleFlip (n x y : Nat) : Bool :=
  (List.range n).any (fun i => x ^^^ (1 <<< i) == y)
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem singleFlip_changesParity {n x y : Nat} (h : singleFlip n x y = true) :
    parity n y = !(parity n x) := by
  obtain ⟨i, hi, hxy⟩ := List.any_eq_true.mp h
  have hi' := List.mem_range.mp hi
  have hxy' : x ^^^ (1 <<< i) = y := beq_iff_eq.mp hxy
  rw [← hxy', Nat.shiftLeft_eq, Nat.one_mul, parity_xor, parity_power]
  simp [hi']
def induced (n : Nat) : List Nat → Bool
  | [] => true
  | x :: xs =>
    match xs with
    | [] => x < 2^n
    | y :: ys =>
      x < 2^n && singleFlip n x y &&
        ys.all (fun z => x != z && !singleFlip n x z) &&
        induced n xs
def q3Witness : List Nat := [0,1,3,7,6]
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem q3Witness_checked :
    induced 3 q3Witness = true ∧ q3Witness.length = 5 := by decide
def q7Witness : List Nat := [0,1,3,7,6,14,12,13,29,25,27,26,18,50,51,49,53,37,36,100,68,69,85,81,80,88,72,73,75,79,95,94,86,118,119,103,99,98,106,122,123,121,125,124,60,56,40,41,43,47,63]
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem q7Witness_checked :
    induced 7 q7Witness = true ∧ q7Witness.length = 51 := by decide
def allowed (n x y : Nat) (prev : List Nat) : Bool :=
  y < 2^n && singleFlip n x y && prev.all (fun z => z != y && !singleFlip n z y)
inductive Extends (n : Nat) : Nat → Nat → List Nat → Prop where
  | done (x prev) : Extends n 0 x prev
  | step {k x y prev} : allowed n x y prev = true →
      Extends n k y (x :: prev) → Extends n (k + 1) x prev
def search (n : Nat) : Nat → Nat → List Nat → Bool
  | 0, _, _ => true
  | k + 1, x, prev => (List.range (2^n)).any
      (fun y => allowed n x y prev && search n k y (x :: prev))
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem search_correct (n k x : Nat) (prev : List Nat) :
    search n k x prev = true ↔ Extends n k x prev := by
  induction k generalizing x prev with
  | zero => constructor
            · intro _
              exact .done x prev
            · intro _
              rfl
  | succ k ih =>
    rw [search, List.any_eq_true]
    constructor
    · rintro ⟨y, _, hy⟩
      obtain ⟨ha, hh⟩ := Bool.and_eq_true_iff.mp hy
      exact .step ha ((ih y (x :: prev)).mp hh)
    · intro h
      cases h with
      | @step _ _ y _ ha ht =>
        have hy : y < 2^n := by
          simp [allowed] at ha
          exact ha.1.1
        exact ⟨y, List.mem_range.mpr hy,
          Bool.and_eq_true_iff.mpr ⟨ha, (ih y (x :: prev)).mpr ht⟩⟩
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem noFiveFromZero : ¬ Extends 3 5 0 [] := by
  intro h
  have hh := (search_correct 3 5 0 []).mpr h
  have no : search 3 5 0 [] = false := by decide
  rw [no] at hh
  contradiction
end LeftToSolvePilot
end
section
namespace SnakePairParity
open SPP SnakePairCounts LeftToSolvePilot
def color (x : Nat) : Bool := (configure 6).odd.testBit x
def palette (b : Bool) : Nat := if b then (configure 6).odd else (configure 6).even
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem palette_lookup : ∀ v : Fin 64, ∀ b : Bool,
    (palette b).testBit v.val = (color v.val == b) := by decide +kernel
set_option maxHeartbeats 600000000 in
theorem color_lookup : ∀ v : Fin 64, color v.val = LeftToSolvePilot.parity 6 v.val := by decide +kernel
set_option maxHeartbeats 600000000 in
theorem count_filtered (xs : List Nat) (b : Bool) :
    countColor b (xs.map color) = (xs.filter fun x => color x == b).length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    by_cases e : color x = b <;> simp [countColor,List.filter_cons,e,ih,Nat.add_comm]
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem fits_color (xs : List Nat) (free : Nat) (b : Bool)
    (nd : xs.Nodup) (fits : ∀ v ∈ xs, v < 64 ∧ free.testBit v = true) :
    countColor b (xs.map color) ≤ countBits (free &&& palette b) 64 := by
  rw [count_filtered,countBits,List.countP_eq_length_filter]
  apply (nd.sublist (List.filter_sublist)).length_le_of_subset
  intro v hv
  obtain ⟨hx,correct⟩ := List.mem_filter.mp hv
  have bounds := fits v hx
  refine List.mem_filter.mpr ⟨List.mem_range.mpr bounds.1,?_⟩
  rw [Nat.testBit_and,bounds.2]
  simpa only [Bool.true_and,palette_lookup ⟨v,bounds.1⟩ b] using correct
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem budget_sound (x free : Nat) (xs : List Nat)
    (nd : xs.Nodup) (fit : ∀ v ∈ xs, v < 64 ∧ free.testBit v = true)
    (alt : Alternates (color x) (xs.map color)) :
    parityBudget (configure 6) x free xs.length = true := by
  have c0 := fits_color xs free (color x) nd fit
  have c1 := fits_color xs free (!color x) nd fit
  obtain ⟨n1,n0⟩ := colorBudget (color x) (xs.map color) alt
  simp only [List.length_map] at n0 n1
  rw [n0] at c0
  rw [n1] at c1
  simp only [parityBudget,Bool.and_eq_true,decide_eq_true_eq]
  have cfgBytes : (configure 6).bytes = 8 := rfl
  rw [cfgBytes,popBytes_exact,popBytes_exact]
  constructor
  · exact c0
  · change (xs.length+1)/2 ≤ countBits (free &&&
      (if color x then (configure 6).even else (configure 6).odd)) 64
    have e : palette (!color x) = (if color x then (configure 6).even else (configure 6).odd) := by
      cases color x <;> rfl
    simpa only [e] using c1
end SnakePairParity
end
section
namespace SnakePairSecond
open SnakeCut SPP SnakePairClosure SnakePairParity LeftToSolvePilot
def cfg := configure 6
def trim (x free : Nat) := free &&& (cfg.all ^^^ cfg.adj[x]!)
def Good (x free : Nat) (xs : List Nat) : Prop :=
  xs.Nodup ∧ (∀ v ∈ xs, v < 64 ∧ free.testBit v = true) ∧
    Alternates (color x) (xs.map color)
inductive Tail : Nat → Nat → List Nat → Prop
  | nil (x free : Nat) : Tail x free []
  | cons {x free y : Nat} {xs : List Nat} (i : Nat) (bound : i < 6)
      (xBound : x < 64) (step : y = x ^^^ 2^i)
      (good : Good x free (y::xs))
      (rest : Tail y (trim x free) xs) : Tail x free (y::xs)
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem trace_reaches {x free : Nat} {xs : List Nat} (tail : Tail x free xs) :
    ∀ y ∈ xs, Reach (legalEdge cfg free) x y := by
  induction tail with
  | nil => simp
  | @cons x free y xs i b h step good _ ih =>
    intro z member
    have go : legalEdge cfg free x y := ⟨h,i,b,step,(good.2.1 y (by simp)).2⟩
    rcases List.mem_cons.mp member with rfl | rest
    · exact .edge go
    · apply Reach.trans (.edge go)
      apply (ih z rest).mono
      intro a b e
      obtain ⟨ha,j,bj,eq,fit⟩ := e
      have pf : free.testBit b = true := by
        simp only [trim,Nat.testBit_and,Bool.and_eq_true] at fit
        exact fit.1
      exact ⟨ha,j,bj,eq,pf⟩
def safeSecond : Nat → Nat → Nat → Bool
  | 0,_,_ => true
  | k+1,x,free =>
    if !parityBudget cfg x free (k+1) then false
    else
      let region := spread cfg x free 64 (oneBit x)
      if (k+1)%4=0 &&
          !parityBudget cfg x (region &&& free) (k+1) &&
            closedMask cfg x free region then false
      else
        (List.range 6).any fun i =>
          let y := x ^^^ 2^i
          free.testBit y && safeSecond k y (trim x free)
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem safeSecond_complete {x free : Nat} {xs : List Nat} (tail : Tail x free xs) :
    safeSecond xs.length x free = true := by
  induction tail with
  | nil => rfl
  | @cons x free y xs i bound xb move good tail ih =>
    have ok := budget_sound x free (y::xs) good.1 good.2.1 good.2.2
    simp only [List.length_cons] at ok
    have hfree := (good.2.1 y (by simp)).2
    let region := spread cfg x free 64 (oneBit x)
    have noPrune : ((xs.length+1)%4=0 &&
        !parityBudget cfg x (region &&& free) (xs.length+1) &&
          closedMask cfg x free region) = false := by
      apply Bool.eq_false_iff.mpr
      intro h
      obtain ⟨bad,cl⟩ := Bool.and_eq_true_iff.mp h
      have ok₂ := budget_sound x (region &&& free) (y::xs) good.1 (by
        intro v hv
        have bounds := good.2.1 v hv
        have reach := trace_reaches (Tail.cons i bound xb move good tail) v hv
        have marked := closedMask_sound cfg x free region cl reach
        exact ⟨bounds.1,by simp [Nat.testBit_and,marked,bounds.2]⟩) good.2.2
      have wrong := (Bool.and_eq_true_iff.mp bad).2
      simp only [List.length_cons] at ok₂
      change parityBudget cfg x (region &&& free) (xs.length+1) = true at ok₂
      rw [ok₂] at wrong
      contradiction
    change safeSecond (xs.length+1) x free = true
    unfold safeSecond
    change (if !parityBudget cfg x free (xs.length+1) then false
      else if ((xs.length+1)%4=0 &&
          !parityBudget cfg x (region &&& free) (xs.length+1) &&
            closedMask cfg x free region) then false
      else (List.range 6).any (fun i => free.testBit (x ^^^ 2^i) &&
        safeSecond xs.length (x ^^^ 2^i) (trim x free))) = true
    change parityBudget cfg x free (xs.length+1) = true at ok
    rw [ok,noPrune]
    simp only [Bool.not_true,Bool.false_eq_true,if_false,List.any_eq_true]
    exact ⟨i,List.mem_range.mpr bound,by simpa only [←move,hfree,ih, Bool.true_and]⟩
end SnakePairSecond
end
section
namespace SnakePairTail
open SPP SnakePairSecond SnakePairParity LeftToSolvePilot
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem oneBitTest (x y : Nat) : (oneBit x).testBit y = decide (x=y) := by
  simp [oneBit,Nat.shiftLeft_eq,Nat.testBit_two_pow]
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem bitFoldTest (xs : List Nat) (acc y : Nat) :
    (xs.foldl (fun m x => m ||| oneBit x) acc).testBit y =
      (acc.testBit y || xs.any (fun x => x==y)) := by
  induction xs generalizing acc with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons,ih,Nat.testBit_or,oneBitTest,List.any_cons]
    simp only [BEq.beq, Bool.or_assoc]
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem indexFoldTest (xs : List Nat) (f : Nat → Nat) (acc y : Nat) :
    (xs.foldl (fun m x => m ||| oneBit (f x)) acc).testBit y =
      (acc.testBit y || xs.any (fun x => f x==y)) := by
  have h : xs.foldl (fun m x => m ||| oneBit (f x)) acc =
      (xs.map f).foldl (fun m x => m ||| oneBit x) acc := by
    induction xs generalizing acc with
    | nil => rfl
    | cons x xs ih => exact ih _
  rw [h,bitFoldTest,List.any_map]
  rfl
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem neighbors_exact {x y : Nat} (hx : x<64) :
    (cfg.adj[x]!).testBit y = singleFlip 6 x y := by
  have adjAt : cfg.adj[x]! =
      (List.range 6).foldl (fun m i => m ||| oneBit (x ^^^ 2^i)) 0 := by
    unfold cfg configure
    have h : x < (((List.range (2^6)).map (fun v =>
      (List.range 6).foldl (fun m i => m ||| oneBit (v ^^^ 2^i)) 0)).toArray).size := by
      simpa using hx
    simp [getElem!_pos,h,List.getElem_range,List.getElem?_range hx]
  rw [adjAt,indexFoldTest]
  simp [singleFlip,Nat.shiftLeft_eq]
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem remains_free {x y free : Nat} (hx : x<64) (hy : y<64)
    (hf : free.testBit y = true) (no : singleFlip 6 x y=false) :
    (trim x free).testBit y = true := by
  have all : cfg.all.testBit y = true := by
    change ((2^64)-1).testBit y = true
    rw [Nat.testBit_two_pow_sub_one]; exact decide_eq_true hy
  simp only [trim,Nat.testBit_and,hf,Nat.testBit_xor,all,neighbors_exact hx,no]
  decide
def InducedSuffix : Nat → List Nat → Prop
  | _,[] => True
  | x,y::ys =>
    singleFlip 6 x y = true ∧ (∀ v ∈ ys, singleFlip 6 x v=false) ∧ InducedSuffix y ys
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem induced_alternates {x : Nat} {xs : List Nat} (h : InducedSuffix x xs)
    (hx : x<64) (bound : ∀ v ∈ xs, v<64) :
    Alternates (color x) (xs.map color) := by
  induction xs generalizing x with
  | nil => trivial
  | cons y ys ih =>
    have hy := bound y (by simp)
    have hFlip := singleFlip_changesParity h.1
    constructor
    · rw [color_lookup ⟨y,hy⟩, color_lookup ⟨x,hx⟩]
      exact hFlip
    · exact ih h.2.2 hy (fun z hz => bound z (by simp [hz]))
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem suffix_has_trace {x free : Nat} {xs : List Nat}
    (hx : x<64) (route : InducedSuffix x xs) (nodup : xs.Nodup)
    (fit : ∀ v ∈ xs, v<64 ∧ free.testBit v = true) :
    Tail x free xs := by
  induction xs generalizing x free with
  | nil => exact .nil _ _
  | cons y ys ih =>
    have adj := route.1
    obtain ⟨i,hi,move⟩ := List.any_eq_true.mp adj
    have iv := List.mem_range.mp hi
    have value : y = x ^^^ 2^i := by simpa [Nat.shiftLeft_eq] using (beq_iff_eq.mp move).symm
    have alt := induced_alternates route hx (fun v hv => (fit v hv).1)
    apply Tail.cons i iv hx value ⟨nodup,fit,alt⟩
    apply ih (fit y (by simp)).1 route.2.2 (List.nodup_cons.mp nodup).2
    intro v hv
    have old := fit v (by simp [hv])
    exact ⟨old.1,remains_free hx old.1 old.2 (route.2.1 v hv)⟩
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem safeSecond_accepts_induced {x free : Nat} {xs : List Nat}
    (hx : x<64) (route : InducedSuffix x xs) (nodup : xs.Nodup)
    (fit : ∀ v ∈ xs, v<64 ∧ free.testBit v = true) :
    safeSecond xs.length x free=true :=
  safeSecond_complete (suffix_has_trace hx route nodup fit)
end SnakePairTail
end
section
namespace SnakePairFirst
open SPP SnakePairSecond SnakePairParity SnakePairTail
def drawn : List Nat → Nat
  | [] => 0
  | x::xs => oneBit x ||| drawn xs
inductive NormalTail : Nat → Nat → List Nat → Prop
  | nil (used x : Nat) : NormalTail used x []
  | cons {used x y : Nat} {ys : List Nat} (i : Nat)
      (bound : i < 6) (canonical : i ≤ used)
      (flip : y = x ^^^ 2^i) (rest : NormalTail (max (i+1) used) y ys) :
      NormalTail used x (y::ys)
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem normal_candidates {x free used selected : Nat} {xs : List Nat}
    (route : Tail x free xs) (normal : NormalTail used x xs) :
    selected ||| drawn xs ∈ candidates cfg xs.length ⟨x,free,selected,used⟩ := by
  induction normal generalizing free selected with
  | nil => simp [drawn,candidates]
  | @cons used x y ys i bound canonical flip nrm ih =>
    cases route with
    | @cons _ _ _ _ j hj xb step good tail =>
      have bud := budget_sound x free (y::ys) good.1 good.2.1 good.2.2
      change parityBudget cfg x free (ys.length+1) = true at bud
      have stepGood := (good.2.1 y (by simp)).2
      simp only [List.length_cons,candidates,bud,if_true,List.mem_flatMap]
      refine ⟨⟨y,trim x free,selected ||| oneBit y,max (i+1) used⟩,?_,?_⟩
      · apply List.mem_filterMap.mpr
        refine ⟨i,?_,?_⟩
        · apply List.mem_range.mpr
          change i < min 6 (used+1)
          omega
        · simp [flip.symm,stepGood,next,trim]
      · simpa only [drawn,Nat.or_assoc] using (ih tail (selected := selected ||| oneBit y))
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem all_candidates_required {xs : List Nat} (trace : Tail 0 (starting cfg).free xs)
    (norm : NormalTail 0 0 xs) :
    (1 ||| drawn xs) ∈ candidates cfg xs.length (starting cfg) :=
  normal_candidates trace norm
end SnakePairFirst
end
section
namespace SnakePairLink
open SPP SnakePairSecond SnakePairTail SnakePairFirst
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem drawn_spec (p : List Nat) (x : Nat) :
    (drawn p).testBit x = true ↔ x ∈ p := by
  induction p with
  | nil => simp [drawn]
  | cons h p ih =>
    simp only [drawn,Nat.testBit_or,Bool.or_eq_true,oneBitTest,decide_eq_true_eq,ih,List.mem_cons]
    exact ⟨fun h => h.elim (fun e => Or.inl e.symm) Or.inr,
      fun h => h.elim (fun e => Or.inl e.symm) Or.inr⟩
def safePass (rlen mask : Nat) : Bool :=
  !safeSecond rlen 0 (cfg.all ^^^ mask)
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem passes_contradicted_by_right (l r : List Nat)
    (rightSeq : InducedSuffix 0 r) (rightNodup : r.Nodup)
    (clean : ∀ v ∈ r, v<64 ∧ v≠0 ∧ v ∉ l) :
    safePass r.length (1 ||| drawn l) = false := by
  let occ := 1 ||| drawn l
  have possible : safeSecond r.length 0 (cfg.all ^^^ occ) = true := by
    apply safeSecond_accepts_induced (by decide) rightSeq rightNodup
    intro v hv
    obtain ⟨bound,nonzero,apart⟩ := clean v hv
    have inside : cfg.all.testBit v = true := by
      change (2^64-1).testBit v=true
      rw [Nat.testBit_two_pow_sub_one]
      exact decide_eq_true bound
    have outside : occ.testBit v = false := by
      apply Bool.eq_false_iff.mpr
      intro bad
      change ((1 : Nat) ||| drawn l).testBit v = true at bad
      rw [Nat.testBit_or,Bool.or_eq_true] at bad
      rcases bad with h | h
      · have hh := oneBitTest 0 v
        change (1 : Nat).testBit v = decide (0=v) at hh
        rw [hh] at h
        exact nonzero (decide_eq_true_eq.mp h).symm
      · exact apart ((drawn_spec l v).mp h)
    exact ⟨bound,by simp [Nat.testBit_xor,inside,outside]⟩
  simp [safePass,occ,possible]
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem excludes_normalized_pair (l r : List Nat)
    (all : (candidates cfg l.length (starting cfg)).all (safePass r.length) = true)
    (leftTrace : Tail 0 (starting cfg).free l) (leftCanonical : NormalTail 0 0 l)
    (rightSeq : InducedSuffix 0 r) (rightNodup : r.Nodup)
    (clean : ∀ v ∈ r, v<64 ∧ v≠0 ∧ v ∉ l) : False := by
  let occ := 1 ||| drawn l
  have reachesLeaf : occ ∈ candidates cfg l.length (starting cfg) :=
    all_candidates_required leftTrace leftCanonical
  have checked := List.all_eq_true.mp all occ reachesLeaf
  rw [passes_contradicted_by_right l r rightSeq rightNodup clean] at checked
  cases checked
end SnakePairLink
end
section
namespace SnakePairPacking
open SnakeCut SnakeOneCrossing SnakeJointNormal SnakePairSecond SnakePairTail
  SnakePairFirst SPP SnakePairLink LeftToSolvePilot
def pack {n : Nat} (w : Word n) : Nat := (BitVec.ofBoolListLE (List.ofFn w)).toNat
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem pack_lt {n : Nat} (w : Word n) : pack w < 2^n := by
  simpa only [pack,List.length_ofFn] using (BitVec.ofBoolListLE (List.ofFn w)).isLt
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem pack_bit {n : Nat} (w : Word n) (i : Fin n) : (pack w).testBit i.val = w i := by
  change (BitVec.ofBoolListLE (List.ofFn w)).getLsbD i.val = w i
  rw [BitVec.getLsbD_ofBoolListLE,List.getD_eq_getElem?_getD,List.getD_getElem?]
  rw [dif_pos (by simp [i.isLt]),List.getElem_ofFn]
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem pack_injective {n : Nat} : Function.Injective (@pack n) := by
  intro a b he
  funext i
  rw [←pack_bit a i,←pack_bit b i,he]
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem pack_zero (n : Nat) : pack (fun (_ : Fin n) => false) = 0 := by
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [Nat.zero_testBit]
  by_cases hi : i < n
  · exact pack_bit (fun _ => false) ⟨i,hi⟩
  · have le : 2^n ≤ 2^i := Nat.pow_le_pow_right (by decide) (by omega)
    exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (pack_lt (fun (_ : Fin n) => false)) le)
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem flip_pack {n : Nat} {a b : Word n} {i : Fin n} :
    FlipAt a b i ↔ pack a ^^^ 2^i.val = pack b := by
  constructor
  · intro h
    apply Nat.eq_of_testBit_eq
    intro k
    rw [Nat.testBit_xor,Nat.testBit_two_pow]
    by_cases hk : k < n
    · let j : Fin n := ⟨k,hk⟩
      change ((pack a).testBit j.val ^^ decide (i.val=j.val)) = (pack b).testBit j.val
      rw [pack_bit a j,pack_bit b j]
      by_cases eq : i.val=j.val
      · have eql : i=j := Fin.ext eq
        subst j
        have ne := h.1
        cases ha : a i <;> cases hb : b i <;> simp_all
      · have ne : j≠i := fun e => eq (congrArg Fin.val e).symm
        simp [eq,h.2 j ne]
    · have le : 2^n ≤ 2^k := Nat.pow_le_pow_right (by decide) (by omega)
      have ha := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (pack_lt a) le)
      have hb := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (pack_lt b) le)
      have ne : i.val ≠ k := by have h := i.isLt; omega
      simp [ha,hb,ne]
  · intro he
    constructor
    · have e := congrArg (fun v : Nat => v.testBit i.val) he
      simp only [Nat.testBit_xor,Nat.testBit_two_pow,decide_true,pack_bit] at e
      intro same
      rw [same] at e
      cases b i <;> simp_all
    · intro j neq
      have ne : i.val≠j.val := fun h => neq (Fin.ext h.symm)
      have e := congrArg (fun v : Nat => v.testBit j.val) he
      simpa only [Nat.testBit_xor,Nat.testBit_two_pow,decide_eq_false ne,Bool.xor_false,pack_bit] using e
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem packAdj {n : Nat} (a b : Word n) :
    singleFlip n (pack a) (pack b) = true ↔ wordAdj a b := by
  rw [singleFlip,List.any_eq_true]
  constructor
  · rintro ⟨j,mem,e⟩
    have h := List.mem_range.mp mem
    refine ⟨⟨j,h⟩,flip_pack.mpr ?_⟩
    simpa [Nat.shiftLeft_eq] using beq_iff_eq.mp e
  · rintro ⟨i,h⟩
    refine ⟨i.val,List.mem_range.mpr i.isLt,beq_iff_eq.mpr ?_⟩
    simpa [Nat.shiftLeft_eq] using flip_pack.mp h
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem normal_pack {u : Nat} {a : Word 6} {xs : List (Word 6)}
    (h : NormalSeq u a xs) : NormalTail u (pack a) (xs.map pack) := by
  induction xs generalizing u a with
  | nil => exact .nil _ _
  | cons b bs ih =>
    obtain ⟨i, hi, hf, hr⟩ := h
    exact .cons i.val i.isLt hi (flip_pack.mp hf).symm (ih hr)
end SnakePairPacking
end
section
namespace SnakePairRoute
open SnakeCut SnakeOneCrossing SnakeJointNormal SnakePairSecond SnakePairTail
  SPP SnakePairFirst SnakePairLink SnakePairPacking LeftToSolvePilot
def getW {n k : Nat} (p : Fin (k+1) → Word n) (i : Nat) : Word n :=
  if valid : i < k+1 then p ⟨i,valid⟩ else fun _ => false
def q7Segment {n k : Nat} (p : Fin (k+1) → Word n) (off count : Nat) : List (Word n) :=
  List.ofFn (fun t : Fin count => getW p (off+1+t.val))
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem segment_cons {n k : Nat} (p : Fin (k+1) → Word n) (off count : Nat) :
    q7Segment p off (count+1) = getW p (off+1) :: q7Segment p (off+1) count := by
  simp only [q7Segment,List.ofFn_succ,Fin.val_zero,Nat.add_zero]
  congr 2
  funext i
  congr 1
  change off+1+(i.val+1) = off+1+1+i.val
  omega
def WordSuffix {n : Nat} : Word n → List (Word n) → Prop
  | _,[] => True
  | a,b::bs => wordAdj a b ∧ (∀ t ∈ bs, ¬wordAdj a t) ∧ WordSuffix b bs
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem ordered_segment {n k : Nat} {p : Fin (k+1) → Word n} (h : Ordered (@wordAdj n) p)
    (count off : Nat) (fits : off+count ≤ k) :
    WordSuffix (getW p off) (q7Segment p off count) := by
  induction count generalizing off with
  | zero => trivial
  | succ count ih =>
    rw [segment_cons]
    refine ⟨?_,?_,ih (off+1) (by omega)⟩
    · have a : off < k+1 := by omega
      have b : off+1 < k+1 := by omega
      simp only [getW,dif_pos a,dif_pos b]
      exact (h.2 ⟨off,a⟩ ⟨off+1,b⟩).mpr (Or.inl rfl)
    · intro y hy adj
      obtain ⟨t,rfl⟩ := List.mem_ofFn.mp hy
      have v := t.isLt
      have a : off < k+1 := by omega
      have b : off+1+1+t.val < k+1 := by omega
      change wordAdj (getW p off) (getW p (off+1+1+t.val)) at adj
      simp only [getW,dif_pos a,dif_pos b] at adj
      have false' := (h.2 ⟨off,a⟩ ⟨_,b⟩).mp adj
      change off+1=off+1+1+t.val ∨ off+1+1+t.val+1=off at false'
      omega
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem suffix_adj {n : Nat} {x : Word n} {xs : List (Word n)}
    (h : WordSuffix x xs) : AdjSeq x xs := by
  induction xs generalizing x with
  | nil => trivial
  | cons y ys ih => exact ⟨h.1,ih h.2.2⟩
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem packed_suffix {x : Word 6} {xs : List (Word 6)} (h : WordSuffix x xs) :
    InducedSuffix (pack x) (xs.map pack) := by
  induction xs generalizing x with
  | nil => trivial
  | cons y ys ih =>
    refine ⟨(packAdj x y).mpr h.1,?_,ih h.2.2⟩
    intro v hv
    obtain ⟨w,m,rfl⟩ := List.mem_map.mp hv
    exact Bool.eq_false_iff.mpr (fun p => h.2.1 w m ((packAdj x w).mp p))
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem segment_maps {n k : Nat} (p : Fin (k+1) → Word n) (f : Word n → Word n) :
    q7Segment (f∘p) 0 k = (q7Segment p 0 k).map f := by
  simp only [q7Segment,List.map_ofFn]
  congr 1
  funext i
  have h : 0+1+i.val < k+1 := by have hh := i.isLt; omega
  simp only [getW,dif_pos h,Function.comp_apply]
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem numeric_segment_nodup {n k : Nat} {p : Fin (k+1) → Word n}
    (h : Ordered (@wordAdj n) p) (count off : Nat) (bound : off+count ≤ k) :
    ((q7Segment p off count).map pack).Nodup := by
  induction count generalizing off with
  | zero => simp [q7Segment]
  | succ count ih =>
    rw [segment_cons,List.map_cons,List.nodup_cons]
    refine ⟨?_, ih (off+1) (by omega)⟩
    intro eq
    obtain ⟨word,mem,matchPack⟩ := List.mem_map.mp eq
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp mem
    have iBound := j.isLt
    have ha : off+1 < k+1 := by omega
    have hb : off+1+1+j.val < k+1 := by omega
    change pack (getW p (off+1+1+j.val)) = pack (getW p (off+1)) at matchPack
    simp only [getW,dif_pos ha,dif_pos hb] at matchPack
    have key := congrArg Fin.val (h.1 (pack_injective matchPack))
    change off+1+1+j.val=off+1 at key
    omega
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem numeric_member {n k : Nat} (p : Fin (k+1) → Word n) {v : Nat}
    (h : v ∈ (q7Segment p 0 k).map pack) :
    ∃ i : Fin (k+1),0 < i.val ∧ v=pack (p i) := by
  obtain ⟨w,mem,rfl⟩ := List.mem_map.mp h
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp mem
  have used := i.isLt
  have hi : 0+1+i.val < k+1 := by omega
  refine ⟨⟨0+1+i.val,hi⟩,by change 0 < 0+1+i.val; omega,?_⟩
  simp only [getW,dif_pos hi]
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem numeric_zero_avoided {k : Nat} {p : Fin (k+1) → Word 6}
    (h : Ordered (@wordAdj 6) p) (zero : pack (p 0)=0)
    {v : Nat} (mem : v ∈ (q7Segment p 0 k).map pack) : v<64 ∧ v≠0 := by
  obtain ⟨i,lt,rfl⟩ := numeric_member p mem
  refine ⟨pack_lt _,?_⟩
  intro t
  rw [←zero] at t
  have was := congrArg Fin.val (h.1 (pack_injective t))
  change i.val=0 at was
  omega
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem rooted_pair_of_normalized_exclusion {a b : Nat}
    (exclusion : ∀ l r : List Nat, l.length=a → r.length=b →
      Tail 0 (starting cfg).free l → NormalTail 0 0 l →
      InducedSuffix 0 r → r.Nodup → (∀ v ∈ r, v<64 ∧ v≠0 ∧ v ∉ l) → False) :
    ¬ RootedPair 6 a b := by
  rintro ⟨left,right,hL,hR,overlap⟩
  have root := (overlap 0 0).mpr ⟨rfl,rfl⟩
  have Lword := ordered_segment hL a 0 (by omega)
  have adj : AdjSeq (left 0) (q7Segment left 0 a) := by
    simpa [getW] using suffix_adj Lword
  obtain ⟨f,iso,fRoot,norm⟩ := root_and_normalize (left 0) (q7Segment left 0 a) adj
  let l := f∘left
  let r := f∘right
  obtain ⟨ol,orr,hBoth⟩ := SnakePairSymmetry.common_renaming iso.1 iso.2 left right hL hR overlap
  have zerol : pack (l 0)=0 := by
    change pack (f (left 0))=0
    rw [fRoot,pack_zero]
  have zeror : pack (r 0)=0 := by
    change pack (f (right 0))=0
    rw [←root,fRoot,pack_zero]
  let ll := (q7Segment l 0 a).map pack
  let rr := (q7Segment r 0 b).map pack
  have llen : ll.length=a := by simp [ll,q7Segment]
  have rlen : rr.length=b := by simp [rr,q7Segment]
  have lzero : pack (getW l 0)=0 := by simpa [getW] using zerol
  have rzero : pack (getW r 0)=0 := by simpa [getW] using zeror
  have hll : InducedSuffix 0 ll := by
    have test := packed_suffix (ordered_segment ol a 0 (by omega))
    change InducedSuffix (pack (getW l 0)) ll at test
    rwa [lzero] at test
  have hrr : InducedSuffix 0 rr := by
    have test := packed_suffix (ordered_segment orr b 0 (by omega))
    change InducedSuffix (pack (getW r 0)) rr at test
    rwa [rzero] at test
  have pathL : Tail 0 (starting cfg).free ll := by
    apply suffix_has_trace (by decide) hll (numeric_segment_nodup ol a 0 (by omega))
    intro v hv
    obtain ⟨bound,nz⟩ := numeric_zero_avoided ol zerol hv
    have first : cfg.all.testBit v=true := by
      change (2^64-1).testBit v=true
      rw [Nat.testBit_two_pow_sub_one]
      exact decide_eq_true bound
    have zeroBit : (1:Nat).testBit v=false := by
      simpa [oneBit] using (oneBitTest 0 v).trans (decide_eq_false (Ne.symm nz))
    exact ⟨bound,by simp [starting,Nat.testBit_xor,first,zeroBit]⟩
  have normL : NormalTail 0 0 ll := by
    have e : q7Segment l 0 a = (q7Segment left 0 a).map f := segment_maps left f
    have h : NormalSeq 0 (l 0) (q7Segment l 0 a) := by
      rw [e]; exact norm
    simpa only [zerol,ll] using normal_pack h
  apply exclusion ll rr llen rlen pathL normL hrr (numeric_segment_nodup orr b 0 (by omega))
  intro v hv
  obtain ⟨bound,nz⟩ := numeric_zero_avoided orr zeror hv
  refine ⟨bound,nz,?_⟩
  intro both
  obtain ⟨i,iPos,il⟩ := numeric_member l both
  obtain ⟨j,jPos,jr⟩ := numeric_member r hv
  have eq : f (left i)=f (right j) := pack_injective (il.symm.trans jr)
  have not := iPos
  rw [(hBoth i j).mp eq |>.1] at not
  omega
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem rooted_pair_of_guarded_check {a b : Nat}
    (cert : (candidates cfg a (starting cfg)).all (safePass b) = true) :
    ¬ RootedPair 6 a b := by
  apply rooted_pair_of_normalized_exclusion
  intro l r la rb
  apply excludes_normalized_pair l r
  simpa only [la,rb] using cert
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem q7_one_cut_from_checks
    (cap : ∀ k (x : Fin (k+1) → Word 6), Ordered (@wordAdj 6) x → k≤26)
    (first : (candidates cfg 24 (starting cfg)).all (safePass 26) = true)
    (second : (candidates cfg 25 (starting cfg)).all (safePass 25) = true)
    (axis : Fin 7) (w : Fin 52 → Word 7) (snake : Ordered (@wordAdj 7) w) :
    changes (splitWord (swapWord axis (w 0))).1
      (sideSequence (fun i => splitWord (swapWord axis (w i)))) ≠ 1 :=
  q7_one_crossing_of_no_pairs cap (rooted_pair_of_guarded_check first)
    (rooted_pair_of_guarded_check second) axis w snake
end SnakePairRoute
end
section
namespace SPL
open SPP
def l6 : Config :=
  ⟨6,18446744073709551615, #[4295033110,8590066217,17180132425,34360264838,68720529505,137441058962,274882117780,549764235368,1099528410625,2199056820482,4398113638660,8796227274248,17592454504720,35184908997152,70369817957440,140739635865728,281474994929665,562949989662722,1125899978735620,2251799956684808,4503599902162960,9007199801180192,18014399592923200,36028799173263488,72057594407092480,144115188763853312,288230377376711680,576460754552096768,1152921506235289600,2305843011665272832,4611686020914626560,9223372038608027648,282668977618945,565325070336002,1130611485966340,2261171432325128,4521608425242640,9043010692055072,18085402908819520,36169981183918208,72081787588706560,144160276642529792,288310657680409600,576608121221285888,1153028225954222080,2306003675350310912,4611849021026222080,9223486935819911168,78250047820595200,155655670711058432,308778066631720960,614178433542914048,1180224646068305920,2346938493254500352,4653344589862666240,9252645984196886528,1585549643339530240,2954926504565276672,5261334662789201920,9657978197123268608,6994107813760860160,10529451113701179392,10682608685940736000,7530159316599308288],7608434000728254870,10838310072981296745, [(1,6148914691236517205),(2,3689348814741910323),(4,1085102592571150095),(8,71777214294589695),(16,281470681808895),(32,4294967295)],8⟩
set_option maxHeartbeats 600000000 in
theorem configure6_exact : configure 6 = l6 := by decide +kernel
end SPL
end
section
namespace SnakePairPrunedFirst
open SPP SnakePairSecond SnakePairFirst SnakePairTail SnakePairParity SnakePairClosure
open SnakePairRoute SnakePairSymmetry SnakeCut LeftToSolvePilot
def regionReject (c : Config) (rem x free : Nat) : Bool :=
  if rem % 4 = 0 then
    let region := spread c x free 64 (oneBit x)
    !parityBudget c x (region &&& free) rem && closedMask c x free region
  else false
def stay (c : Config) (rem : Nat) (s : State) : Bool :=
  parityBudget c s.x s.free rem && !regionReject c rem s.x s.free
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem stays {x free sel used : Nat} {xs : List Nat}
    (t : Tail x free (xs)) (h : Good x free xs) :
    stay cfg xs.length ⟨x,free,sel,used⟩ = true := by
  have all := budget_sound x free xs h.1 h.2.1 h.2.2
  let region := spread cfg x free 64 (oneBit x)
  have no : regionReject cfg xs.length x free = false := by
    unfold regionReject
    split
    · change (!parityBudget cfg x (region &&& free) xs.length &&
        closedMask cfg x free region) = false
      apply Bool.eq_false_iff.mpr
      intro bad
      obtain ⟨neg,cl⟩ := Bool.and_eq_true_iff.mp bad
      have ok := budget_sound x (region &&& free) xs h.1 (by
        intro v hv
        have fit := h.2.1 v hv
        have marked := closedMask_sound cfg x free region cl (trace_reaches t v hv)
        exact ⟨fit.1,by simp [Nat.testBit_and,marked,fit.2]⟩) h.2.2
      change parityBudget cfg x (region &&& free) xs.length = true at ok
      simp [ok] at neg
    · rfl
  change parityBudget cfg x free xs.length = true at all
  simp [stay,all,no]
def candidates (c : Config) : Nat → State → List Nat
  | 0,s => [s.selected]
  | k+1,s => if stay c (k+1) s then (next c s).flatMap (candidates c k) else []
def q7Frontier (c : Config) (tail : Nat) : Nat → State → List State
  | 0,s => [s]
  | k+1,s => if stay c (tail+k+1) s then (next c s).flatMap (q7Frontier c tail k) else []
set_option maxHeartbeats 600000000 in
theorem coverage (c : Config) (tail cut : Nat) (s : State) :
    candidates c (tail+cut) s = (q7Frontier c tail cut s).flatMap (candidates c tail) := by
  induction cut generalizing s with
  | zero => simp [q7Frontier]
  | succ k ih =>
    change candidates c (tail+k+1) s = _
    rw [candidates,q7Frontier]
    by_cases h : stay c (tail+k+1) s = true
    · simp only [h,if_true,List.flatMap_assoc]
      exact congrArg (fun f => (next c s).flatMap f) (funext ih)
    · simp [h]
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem traced {x free used selected : Nat} {xs : List Nat}
    (route : Tail x free xs) (normal : NormalTail used x xs) :
    selected ||| drawn xs ∈ candidates cfg xs.length ⟨x,free,selected,used⟩ := by
  induction normal generalizing free selected with
  | nil => simp [drawn,candidates]
  | @cons used x y ys i bound canonical flip nrm ih =>
    cases route with
    | @cons _ _ _ _ j hj xb step good tail =>
      have keep := stays (Tail.cons j hj xb step good tail) good (sel := selected) (used := used)
      simp only [List.length_cons] at keep
      have stepGood := (good.2.1 y (by simp)).2
      simp only [List.length_cons,candidates,keep,if_true,List.mem_flatMap]
      refine ⟨⟨y,trim x free,selected ||| oneBit y,max (i+1) used⟩,?_,?_⟩
      · apply List.mem_filterMap.mpr
        refine ⟨i,?_,?_⟩
        · apply List.mem_range.mpr
          change i < min 6 (used+1)
          omega
        · simp [flip.symm,stepGood,trim]
      · simpa only [drawn,Nat.or_assoc] using (ih tail (selected := selected ||| oneBit y))
set_option maxHeartbeats 600000000 in
theorem covered_pool {c : Config} {tail cut : Nat} {s : State}
    {pool : List State} {masks : List Nat}
    (cover : q7Frontier c tail cut s = pool)
    (includes : ∀ v ∈ pool, ∀ m ∈ candidates c tail v, m ∈ masks) :
    ∀ m ∈ candidates c (tail+cut) s, m ∈ masks := by
  rw [coverage,cover]
  intro m hm
  obtain ⟨v,hv,hvm⟩ := List.mem_flatMap.mp hm
  exact includes v hv m hvm
end SnakePairPrunedFirst
end
section
namespace SnakePairUnfolded
open SPP SnakePairSecond SnakePairFirst SnakePairTail
open SnakePairRoute SnakePairLink SnakePairPrunedFirst SPL
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem unfold_frontier (c : Config) (tail d inner : Nat) (s : State) :
    q7Frontier c tail (inner+d) s =
      (q7Frontier c (tail+inner) d s).flatMap (q7Frontier c tail inner) := by
  induction d generalizing s with
  | zero => simp [q7Frontier]
  | succ k ih =>
    change (if stay c (tail+(inner+k)+1) s then (next c s).flatMap (q7Frontier c tail (inner+k)) else []) =
      (if stay c ((tail+inner)+k+1) s then (next c s).flatMap (q7Frontier c (tail+inner) k) else []).flatMap
        (q7Frontier c tail inner)
    rw [Nat.add_assoc tail inner k]
    by_cases h : stay c (tail+(inner+k)+1) s = true
    · simp only [h,if_true,List.flatMap_assoc]
      exact congrArg (fun f => (next c s).flatMap f) (funext ih)
    · simp [h]
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem unfolded {a b d : Nat} {s : State} {children : List State}
    (edges : q7Frontier l6 a d s = children)
    (leaves : ∀ t ∈ children,
      (SnakePairPrunedFirst.candidates l6 a t).all (safePass b) = true) :
    (SnakePairPrunedFirst.candidates l6 (a+d) s).all (safePass b) = true := by
  rw [coverage,edges,List.all_flatMap]
  exact List.all_eq_true.mpr leaves
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem excluded_by_sheet {a b : Nat} {s : State} {masks : List Nat}
    (coverage : SnakePairPrunedFirst.candidates l6 a s = masks)
    (checked : masks.all (safePass b) = true) :
    (SnakePairPrunedFirst.candidates l6 a s).all (safePass b) = true :=
  coverage ▸ checked
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem rooted_pair_of_unfolded {a b : Nat}
    (complete : (SnakePairPrunedFirst.candidates l6 a (starting l6)).all
      (safePass b) = true) :
    ¬ SnakeOneCrossing.RootedPair 6 a b := by
  apply rooted_pair_of_normalized_exclusion
  intro l r llen rlen path norm right nodup clean
  have m := traced path norm (selected := 1)
  change 1 ||| drawn l ∈ SnakePairPrunedFirst.candidates cfg l.length (starting cfg) at m
  rw [llen,show cfg=l6 by exact configure6_exact] at m
  have passed := List.all_eq_true.mp complete _ m
  have fail := passes_contradicted_by_right l r right nodup clean
  rw [rlen] at fail
  rw [fail] at passed
  cases passed
end SnakePairUnfolded
end
section
namespace SnakePairFastSecond
open SPP SnakePairSecond SnakePairClosure SPL SnakePairLink
def safeSecondOn (c : Config) : Nat → Nat → Nat → Bool
  | 0,_,_ => true
  | k+1,x,free =>
    if !parityBudget c x free (k+1) then false
    else if SnakePairPrunedFirst.regionReject c (k+1) x free then false
    else
      let trimmed := free &&& (c.all ^^^ c.adj[x]!)
      (List.range c.dim).any fun i =>
        let y := x ^^^ 2^i
        free.testBit y && safeSecondOn c k y trimmed
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem on_cfg (k x free : Nat) : safeSecondOn cfg k x free = safeSecond k x free := by
  induction k generalizing x free with
  | zero => rfl
  | succ k ih =>
    by_cases cadence : (k+1)%4=0 <;>
      simp only [safeSecondOn, safeSecond, SnakePairPrunedFirst.regionReject,
        cadence, decide_true, decide_false, if_true, if_false, Bool.false_and, Bool.true_and, Bool.false_eq_true,
        show cfg.dim=6 from rfl, trim, ih]
def fastPass (rlen mask : Nat) : Bool :=
  !safeSecondOn l6 rlen 0 (l6.all ^^^ mask)
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem fastPass_eq (rlen mask : Nat) : fastPass rlen mask = safePass rlen mask := by
  have same : cfg = l6 := configure6_exact
  rw [fastPass,←same,on_cfg,safePass]
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem same_check (r : Nat) (xs : List Nat) (checked : xs.all (fastPass r) = true) :
    xs.all (safePass r) = true := by
  rwa [show fastPass r = safePass r from funext (fastPass_eq r)] at checked
end SnakePairFastSecond
end
section
namespace SnakePairUnfoldedRight
open SPP SPL SnakePairFastSecond SnakePairPrunedFirst
def nextRight (c : Config) (x free : Nat) : List (Nat × Nat) :=
  let trim := free &&& (c.all ^^^ c.adj[x]!)
  (List.range c.dim).filterMap fun i =>
    let y := x ^^^ 2^i
    if free.testBit y then some (y,trim) else none
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
private theorem filtering {α β : Type} (xs : List α) (keep : α → Bool)
    (make : α → β) (p : β → Bool) :
    (xs.filterMap (fun a => if keep a then some (make a) else none)).any p =
      xs.any (fun a => keep a && p (make a)) := by
  induction xs with
  | nil => rfl
  | cons a xs ih => cases h : keep a <;> simp [h,ih]
def permit (c : Config) (r x free : Nat) : Bool :=
  parityBudget c x free r && !regionReject c r x free
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem expand (c : Config) (k x free : Nat) :
    safeSecondOn c (k+1) x free =
      if permit c (k+1) x free then (nextRight c x free).any
        (fun t => safeSecondOn c k t.1 t.2) else false := by
  rw [safeSecondOn]
  unfold permit nextRight
  rw [filtering]
  cases h : parityBudget c x free (k+1) <;>
    cases j : regionReject c (k+1) x free <;> simp [h,j]
def rightFrontier (c : Config) (tail : Nat) : Nat → Nat → Nat → List (Nat × Nat)
  | 0,x,free => [(x,free)]
  | d+1,x,free =>
    if permit c (tail+d+1) x free then (nextRight c x free).flatMap
      (fun t => rightFrontier c tail d t.1 t.2)
    else []
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem exact_right_frontier (c : Config) (tail depth x free : Nat) :
    safeSecondOn c (tail+depth) x free =
      (rightFrontier c tail depth x free).any (fun t => safeSecondOn c tail t.1 t.2) := by
  induction depth generalizing x free with
  | zero => simp [rightFrontier]
  | succ d ih =>
    change safeSecondOn c (tail+d+1) x free = _
    rw [expand,rightFrontier]
    by_cases h : permit c (tail+d+1) x free = true
    · simp only [h,if_true,List.any_flatMap,ih]
    · simp [h]
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem right_batch {tail depth x free : Nat} {rows : List (Nat × Nat)}
    (record : rightFrontier l6 tail depth x free = rows)
    (leaves : ∀ t ∈ rows, safeSecondOn l6 tail t.1 t.2 = false) :
    safeSecondOn l6 (tail+depth) x free = false := by
  rw [exact_right_frontier,record]
  exact List.any_eq_false.mpr (fun t ht => by simp [leaves t ht])
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem fastPass_from_false {r m : Nat}
    (h : safeSecondOn l6 r 0 (l6.all ^^^ m) = false) : fastPass r m = true := by
  simp [fastPass,h]
end SnakePairUnfoldedRight
end
section
namespace SFS
open SPP SnakePairCounts SnakePairParity SnakePairTail SnakePairSecond
  SnakePairPrunedFirst SnakePairFirst SnakeCut SnakeOneCrossing LeftToSolvePilot
def xS (c : Config) (x available : Nat) : Nat :=
  available &&& (c.all ^^^ (c.adj[x]! ||| oneBit x))
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem excludeSite_preserves {x v mask : Nat} (hx : x<64) (hv : v<64)
    (prev : mask.testBit v = true) (notSame : v≠x) (apart : singleFlip 6 x v = false) :
    (xS cfg x mask).testBit v = true := by
  have inside : cfg.all.testBit v=true := by
    change (2^64-1).testBit v=true
    rw [Nat.testBit_two_pow_sub_one]
    exact decide_eq_true hv
  have noBit : (oneBit x).testBit v=false := by
    rw [oneBitTest]
    exact decide_eq_false (Ne.symm notSame)
  simp only [xS,Nat.testBit_and,Nat.testBit_xor,Nat.testBit_or,
    prev,inside,noBit,neighbors_exact hx,apart]
  decide
def extraBudget (c : Config) (r available : Nat) : Bool :=
  (r+1)/2 ≤ popBytes c.bytes (available &&& c.even) &&
    (r+1)/2 ≤ popBytes c.bytes (available &&& c.odd) &&
      ((r+2)/2 ≤ popBytes c.bytes (available &&& c.even) ||
       (r+2)/2 ≤ popBytes c.bytes (available &&& c.odd))
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem extraBudget_sound {r x available : Nat} {ys : List Nat}
    (hlen : ys.length=r) (alt : Alternates (color x) (ys.map color))
    (nd : (x::ys).Nodup) (good : ∀ v ∈ x::ys, v<64 ∧ available.testBit v=true) :
    extraBudget cfg r available = true := by
  have alt' : Alternates (!(color x)) ((x::ys).map color) := by
    change (color x = !(!(color x))) ∧ Alternates (color x) (ys.map color)
    exact ⟨by simp,alt⟩
  obtain ⟨hbig,hsmall⟩ := colorBudget (!(color x)) ((x::ys).map color) alt'
  simp only [List.length_map,List.length_cons,hlen,Bool.not_not] at hbig hsmall
  have lb := fits_color (x::ys) available (color x) nd good
  have ls := fits_color (x::ys) available (!(color x)) nd good
  rw [hbig] at lb
  rw [hsmall] at ls
  have bytes : cfg.bytes=8 := rfl
  have sub : (r+1)/2 ≤ (r+1+1)/2 := by omega
  simp only [extraBudget,bytes,popBytes_exact, Bool.and_eq_true, Bool.or_eq_true,decide_eq_true_eq]
  cases h : color x with
  | false =>
    rw [h] at lb ls
    change (r+1+1)/2 ≤ countBits (available &&& cfg.even) 64 at lb
    change (r+1)/2 ≤ countBits (available &&& cfg.odd) 64 at ls
    exact ⟨⟨Nat.le_trans sub lb,ls⟩,Or.inl lb⟩
  | true =>
    rw [h] at lb ls
    change (r+1+1)/2 ≤ countBits (available &&& cfg.odd) 64 at lb
    change (r+1)/2 ≤ countBits (available &&& cfg.even) 64 at ls
    exact ⟨⟨ls,Nat.le_trans sub lb⟩,Or.inr lb⟩
def forestFailed (c : Config) (rightLen : Nat) : Nat → State → Nat → Bool
  | 0,_,available =>
    !extraBudget c rightLen available ||
    !(List.range (2^c.dim)).any (fun root =>
      available.testBit root &&
      SnakePairFastSecond.safeSecondOn c rightLen root (available &&& (c.all ^^^ oneBit root)))
  | k+1,s,available =>
    if extraBudget c rightLen available && stay c (k+1) s then
      (next c s).all (fun t =>
        forestFailed c rightLen k t (xS c t.x available))
    else true
structure OtherPath (r : Nat) where
  root : Nat
  suffix : List Nat
  length : suffix.length=r
  induced : InducedSuffix root suffix
  nodup : (root::suffix).Nodup
def Fits {r : Nat} (p : OtherPath r) (available : Nat) : Prop :=
  ∀ v ∈ p.root::p.suffix, v<64 ∧ available.testBit v=true
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem available_can_host {r available : Nat} (p : OtherPath r) (fits : Fits p available) :
    extraBudget cfg r available=true ∧
    (List.range 64).any (fun root => available.testBit root &&
      SnakePairFastSecond.safeSecondOn cfg r root (available &&& (cfg.all ^^^ oneBit root))) = true := by
  have start := fits p.root (by simp)
  have alt := induced_alternates p.induced start.1 (fun v h => (fits v (by simp [h])).1)
  refine ⟨extraBudget_sound p.length alt p.nodup fits,List.any_eq_true.mpr ⟨p.root,List.mem_range.mpr start.1,?_⟩⟩
  simp only [start.2,Bool.true_and,SnakePairFastSecond.on_cfg,←p.length]
  apply safeSecond_accepts_induced start.1 p.induced (List.nodup_cons.mp p.nodup).2
  intro v h
  have original := fits v (by simp [h])
  have new : (oneBit p.root).testBit v=false := by
    rw [oneBitTest]
    exact decide_eq_false (fun e => (List.nodup_cons.mp p.nodup).1 (e ▸ h))
  have inside : cfg.all.testBit v=true := by
    change (2^64-1).testBit v=true
    rw [Nat.testBit_two_pow_sub_one]
    exact decide_eq_true original.1
  exact ⟨original.1,by simp [Nat.testBit_and,Nat.testBit_xor,original.2,inside,new]⟩
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem rejects_no_separated_trace {x free selected used r available : Nat} {xs : List Nat}
    (path : Tail x free xs) (normal : NormalTail used x xs)
    (other : OtherPath r) (fit : Fits other available)
    (future_separation : ∀ u ∈ xs, ∀ v ∈ other.root::other.suffix,
      v≠u ∧ singleFlip 6 u v=false) :
    forestFailed cfg r xs.length ⟨x,free,selected,used⟩ available=false := by
  induction normal generalizing free selected available with
  | nil =>
    obtain ⟨budget,otherOK⟩ := available_can_host other fit
    have n : 2^cfg.dim=64 := rfl
    simp [forestFailed,budget,otherOK,n]
  | @cons used x y ys i dim canonical flip nrm ih =>
    cases path with
    | @cons _ _ _ _ j jdim hb mv good rest =>
      have allowed := stays (Tail.cons j jdim hb mv good rest) good (sel := selected) (used := used)
      simp only [List.length_cons] at allowed
      have budget := (available_can_host other fit).1
      simp only [List.length_cons,forestFailed,allowed,budget,Bool.and_self,if_true]
      apply Bool.eq_false_iff.mpr
      intro checked
      let t : State := ⟨y,trim x free,selected ||| oneBit y,max (i+1) used⟩
      have nextT : t ∈ next cfg ⟨x,free,selected,used⟩ := by
        apply List.mem_filterMap.mpr
        refine ⟨i,List.mem_range.mpr (by change i < min 6 (used+1); omega),?_⟩
        have freeY := (good.2.1 y (by simp)).2
        simp [flip.symm,freeY,trim,t]
      have ex := List.all_eq_true.mp checked t nextT
      have newFit : Fits other (xS cfg y available) := by
        intro v hv
        have old := fit v hv
        have apart := future_separation y (by simp) v hv
        have bound := (good.2.1 y (by simp)).1
        exact ⟨old.1,excludeSite_preserves bound old.1 old.2 apart.1 apart.2⟩
      have kept := ih rest (selected:=selected ||| oneBit y) newFit
        (fun u hu v hv => future_separation u (by simp [hu]) v hv)
      change forestFailed cfg r ys.length t (xS cfg y available) = true at ex
      rw [kept] at ex
      cases ex
end SFS
end
section
namespace SnakeForestJointBudget
open SPP SnakePairCounts SnakePairParity LeftToSolvePilot
  SFS SnakePairSecond SnakePairTail
def jointBudget (c : Config) (edges pool : Nat) : Bool :=
  edges+2 ≤ popBytes c.bytes pool &&
    (edges/2 ≤ popBytes c.bytes (pool &&& c.even) &&
      edges/2 ≤ popBytes c.bytes (pool &&& c.odd))
set_option maxHeartbeats 600000000 in
theorem color_at_least_half {xs : List Nat} {start : Bool}
    (alt : Alternates start (xs.map color)) (b : Bool) :
    xs.length / 2 ≤ countColor b (xs.map color) := by
  obtain ⟨a, c⟩ := colorBudget start (xs.map color) alt
  simp only [List.length_map] at a c
  by_cases h : b=start
  · subst b
    omega
  · have e : b = !start := by cases b <;> cases start <;> simp_all
    rw [e]
    omega
set_option maxHeartbeats 600000000 in
theorem count_append_color (xs ys : List Nat) (b : Bool) :
    countColor b ((xs++ys).map color) =
      countColor b (xs.map color) + countColor b (ys.map color) := by
  simp only [count_filtered,List.filter_append,List.length_append]
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem jointBudget_sound {edges pool : Nat} {xs ys : List Nat} {sx sy : Bool}
    (len : xs.length + ys.length = edges + 2) (nd : (xs++ys).Nodup)
    (fit : ∀ v ∈ xs++ys, v<64 ∧ pool.testBit v = true)
    (ax : Alternates sx (xs.map color)) (ay : Alternates sy (ys.map color)) :
    jointBudget (configure 6) edges pool = true := by
  have bits : edges+2 ≤ countBits pool 64 := by
    rw [←len,←List.length_append,countBits,List.countP_eq_length_filter]
    exact nd.length_le_of_subset (fun v h =>
      List.mem_filter.mpr ⟨List.mem_range.mpr (fit v h).1,(fit v h).2⟩)
  have colors (b : Bool) :
      edges/2 ≤ countBits (pool &&& palette b) 64 := by
    have lowerX := color_at_least_half ax b
    have lowerY := color_at_least_half ay b
    have upper := fits_color (xs++ys) pool b nd fit
    rw [count_append_color] at upper
    omega
  have ev := colors false
  have od := colors true
  change edges/2 ≤ countBits (pool &&& (configure 6).even) 64 at ev
  change edges/2 ≤ countBits (pool &&& (configure 6).odd) 64 at od
  have bytes : (configure 6).bytes=8 := rfl
  simp only [jointBudget, Bool.and_eq_true, decide_eq_true_eq, bytes,popBytes_exact]
  exact ⟨bits,ev,od⟩
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem tail_fits {x free : Nat} {xs : List Nat} (t : Tail x free xs) :
    ∀ v ∈ xs, v<64 ∧ free.testBit v = true := by
  cases t with
  | nil => simp
  | cons i b hx step good rest => exact good.2.1
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem prefix_pool_sound {edges x selected free side : Nat}
    {pre xs ys : List Nat} {sx sy : Bool}
    (t : Tail x free xs)
    (selectedPrefix : ∀ v ∈ pre, v<64 ∧ selected.testBit v = true)
    (fitOther : ∀ v ∈ ys, v<64 ∧ side.testBit v = true)
    (sideSubset : ∀ v < 64, side.testBit v=true → free.testBit v=true)
    (len : (pre++xs).length + ys.length = edges+2)
    (nd : ((pre++xs)++ys).Nodup)
    (ax : Alternates sx ((pre++xs).map color)) (ay : Alternates sy (ys.map color)) :
    jointBudget cfg edges (selected ||| free) = true := by
  apply jointBudget_sound len nd _ ax ay
  intro v hv
  rcases List.mem_append.mp hv with h | h
  · rcases List.mem_append.mp h with h | h
    · obtain ⟨small,bit⟩ := selectedPrefix v h
      exact ⟨small,by simp [Nat.testBit_or,bit]⟩
    · obtain ⟨small,bit⟩ := tail_fits t v h
      exact ⟨small,by simp [Nat.testBit_or,bit]⟩
  · obtain ⟨small,bit⟩ := fitOther v h
    exact ⟨small,by simp [Nat.testBit_or,sideSubset v small bit]⟩
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem excludeSite_subset {x available v : Nat}
    (h : (xS cfg x available).testBit v=true) :
    available.testBit v=true := by
  simp only [xS,Nat.testBit_and,Bool.and_eq_true] at h
  exact h.1
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem excludeSite_nonadjacent {x available v : Nat} (hx : x<64) (hv : v<64)
    (h : (xS cfg x available).testBit v=true) : singleFlip 6 x v=false := by
  have all : cfg.all.testBit v=true := by
    change (2^64-1).testBit v=true
    rw [Nat.testBit_two_pow_sub_one]
    exact decide_eq_true hv
  simp only [xS,Nat.testBit_and,Nat.testBit_xor,Nat.testBit_or,
    Bool.and_eq_true,all,neighbors_exact hx] at h
  cases e : singleFlip 6 x v <;> simp_all
set_option maxHeartbeats 600000000 in
theorem child_side_subset {parent child av free : Nat} (hp : parent<64)
    (hsub : ∀ v < 64, (xS cfg parent av).testBit v=true → free.testBit v=true) :
    ∀ v < 64, (xS cfg child (xS cfg parent av)).testBit v=true →
      (trim parent free).testBit v=true := by
  intro v hv h
  have prev := excludeSite_subset h
  exact remains_free hp hv (hsub v hv prev) (excludeSite_nonadjacent hp hv prev)
end SnakeForestJointBudget
end
section
namespace SnakeForestExtremal
open SnakeForestJointBudget SFS SPP SnakePairParity
  SnakePairSecond SnakePairTail SnakePairFirst SnakePairPrunedFirst SnakePairUnfoldedRight
  SPL LeftToSolvePilot
def sideMasks (c : Config) : Nat → Nat → Nat → List Nat
  | 0,x,_ => [oneBit x]
  | k+1,x,free =>
    if parityBudget c x free (k+1) then
      (nextRight c x free).flatMap (fun t =>
        (sideMasks c k t.1 t.2).map (fun m => oneBit x ||| m))
    else []
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem side_masks_sound {x free : Nat} {xs : List Nat} (t : Tail x free xs) :
    oneBit x ||| drawn xs ∈ sideMasks cfg xs.length x free := by
  induction t with
  | nil => simp [sideMasks,drawn]
  | @cons x free y ys i dim xb step good rest ih =>
    have allowed := budget_sound x free (y::ys) good.1 good.2.1 good.2.2
    change parityBudget cfg x free (ys.length+1)=true at allowed
    simp only [List.length_cons,sideMasks,allowed,if_true,List.mem_flatMap]
    refine ⟨(y,trim x free),?_,?_⟩
    · apply List.mem_filterMap.mpr
      exact ⟨i,List.mem_range.mpr dim,by simp [step.symm,trim,(good.2.1 y (by simp)).2]⟩
    · exact List.mem_map.mpr ⟨oneBit y ||| drawn ys,ih,rfl⟩
def companions (c : Config) (r av : Nat) : List Nat :=
  (List.range (2^c.dim)).flatMap (fun z =>
    if av.testBit z then sideMasks c r z (av &&& (c.all ^^^ oneBit z)) else [])
set_option maxHeartbeats 600000000 in
theorem companions_sound {r av : Nat} (o : OtherPath r) (fit : Fits o av) :
    oneBit o.root ||| drawn o.suffix ∈ companions cfg r av := by
  have root := fit o.root (by simp)
  have n : 2^cfg.dim=64 := rfl
  unfold companions
  rw [n]
  apply List.mem_flatMap.mpr
  refine ⟨o.root,List.mem_range.mpr root.1,?_⟩
  simp only [root.2,if_true,←o.length]
  apply side_masks_sound
  apply suffix_has_trace root.1 o.induced (List.nodup_cons.mp o.nodup).2
  intro v h
  obtain ⟨bound,bit⟩ := fit v (by simp [h])
  have new : (oneBit o.root).testBit v=false := by
    rw [oneBitTest]
    exact decide_eq_false (fun e => (List.nodup_cons.mp o.nodup).1 (e ▸ h))
  have inside : cfg.all.testBit v=true := by
    change (2^64-1).testBit v=true
    rw [Nat.testBit_two_pow_sub_one]
    exact decide_eq_true bound
  exact ⟨bound,by simp [Nat.testBit_and,Nat.testBit_xor,bit,inside,new]⟩
def eM (c : Config) (r edges : Nat) : Nat → State → Nat → List Nat
  | 0,s,av =>
    if extraBudget c r av then (companions c r av).map (fun m => s.selected ||| m) else []
  | k+1,s,av =>
    if (extraBudget c r av && parityBudget c s.x s.free (k+1)) && jointBudget c edges (s.selected ||| s.free) then
      (next c s).flatMap (fun t => eM c r edges k t (xS c t.x av))
    else []
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem extremal_masks_sound {edges x free selected used av : Nat}
    {xs : List Nat}
    (normal : NormalTail used x xs)
    (trace : Tail x free xs) {r : Nat} (o : OtherPath r)
    (fit : Fits o av)
    (sub : ∀ v < 64, av.testBit v=true → free.testBit v=true)
    (separate : ∀ u ∈ xs, ∀ v ∈ o.root::o.suffix, v≠u ∧ singleFlip 6 u v=false)
    (nonadjacent : ∀ v < 64, av.testBit v=true → singleFlip 6 x v=false)
    {pre : List Nat} {start : Bool}
    (prefixBits : ∀ v ∈ pre, v<64 ∧ selected.testBit v=true)
    (len : (pre++xs).length + (o.root::o.suffix).length = edges+2)
    (nd : ((pre++xs)++(o.root::o.suffix)).Nodup)
    (alt : Alternates start ((pre++xs).map color)) :
    (selected ||| drawn xs) ||| (oneBit o.root ||| drawn o.suffix) ∈
      eM cfg r edges xs.length ⟨x,free,selected,used⟩ av := by
  induction normal generalizing free selected av pre with
  | nil =>
    have budget := (available_can_host o fit).1
    simp only [List.length_nil,eM,budget,if_true,drawn,Nat.or_zero]
    exact List.mem_map.mpr ⟨oneBit o.root ||| drawn o.suffix,companions_sound o fit,rfl⟩
  | @cons used x y ys i dim canonical flip norm ih =>
    cases trace with
    | @cons _ _ _ _ j jdim hx step good rest =>
      have ob := fit o.root (by simp)
      have oalt := induced_alternates o.induced ob.1 (fun v h => (fit v (by simp [h])).1)
      have oalt' : Alternates (!color o.root) ((o.root::o.suffix).map color) := by
        change (color o.root = !(!color o.root)) ∧ _
        exact ⟨by simp,oalt⟩
      have joint := prefix_pool_sound (Tail.cons j jdim hx step good rest)
        prefixBits fit sub len nd alt oalt'
      have ok := budget_sound x free (y::ys) good.1 good.2.1 good.2.2
      change parityBudget cfg x free (ys.length+1)=true at ok
      have budget := (available_can_host o fit).1
      simp only [List.length_cons,eM,budget,ok,joint,Bool.and_self,if_true]
      let t : State := ⟨y,trim x free,selected ||| oneBit y,max (i+1) used⟩
      apply List.mem_flatMap.mpr
      refine ⟨t,?_,?_⟩
      · apply List.mem_filterMap.mpr
        refine ⟨i,List.mem_range.mpr (by change i < min 6 (used+1); omega),?_⟩
        simp [flip.symm,trim,t,(good.2.1 y (by simp)).2]
      · let av' := xS cfg y av
        have hy := (good.2.1 y (by simp)).1
        have fit' : Fits o av' := by
          intro v hv
          have h := fit v hv
          have sep := separate y (by simp) v hv
          exact ⟨h.1,excludeSite_preserves hy h.1 h.2 sep.1 sep.2⟩
        have sub' : ∀ v < 64, av'.testBit v=true → (trim x free).testBit v=true := by
          intro v hv h
          have prev := excludeSite_subset h
          exact remains_free hx hv (sub v hv prev) (nonadjacent v hv prev)
        have p' : ∀ v ∈ pre++[y], v<64 ∧ (selected ||| oneBit y).testBit v=true := by
          intro v h
          rcases List.mem_append.mp h with h | h
          · have b := prefixBits v h
            exact ⟨b.1,by simp [Nat.testBit_or,b.2]⟩
          · have same : v=y := by simpa using h
            subst v
            exact ⟨hy,by simp [Nat.testBit_or,oneBitTest]⟩
        have same : (pre++[y])++ys = pre++(y::ys) := by simp [List.append_assoc]
        have done := ih rest fit' sub'
          (fun u hu v hv => separate u (by simp [hu]) v hv)
          (fun v hv h => excludeSite_nonadjacent hy hv h)
          p' (by rw [same]; exact len) (by rw [same]; exact nd) (by rw [same]; exact alt)
        simpa only [drawn,Nat.or_assoc,t,av'] using done
end SnakeForestExtremal
end
section
namespace SnakeForestCert
open SnakePairRoute SnakePairPacking SnakeJointNormal SnakePairSecond SnakePairTail
  SPP SnakePairFirst SnakePairParity SPL SnakePairPrunedFirst
  SFS SnakeTwoForest SnakeCut SnakeOneCrossing LeftToSolvePilot
def startAvailable (c : Config) : Nat := xS c 0 c.all
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem split_impossible {a b : Nat}
    (checked : forestFailed l6 b a (starting l6) (startAvailable l6)=true) :
    ¬ Nonempty (Separate (@wordAdj 6) a b) := by
  rintro ⟨w⟩
  have firstWord := ordered_segment w.leftOrdered a 0 (by omega)
  have adj : AdjSeq (w.left 0) (q7Segment w.left 0 a) := by
    simpa [getW] using suffix_adj firstWord
  obtain ⟨f,iso,origin,norm⟩ := root_and_normalize (w.left 0) (q7Segment w.left 0 a) adj
  let l := f ∘ w.left
  let r := f ∘ w.right
  have orderedL : Ordered (@wordAdj 6) l :=
    ⟨fun _ _ h => w.leftOrdered.1 (iso.1 h),fun i j => (iso.2 _ _).trans (w.leftOrdered.2 i j)⟩
  have orderedR : Ordered (@wordAdj 6) r :=
    ⟨fun _ _ h => w.rightOrdered.1 (iso.1 h),fun i j => (iso.2 _ _).trans (w.rightOrdered.2 i j)⟩
  have lzero : pack (l 0) = 0 := by
    change pack (f (w.left 0)) = 0
    rw [origin,pack_zero]
  let ll := (q7Segment l 0 a).map pack
  let rr := (q7Segment r 0 b).map pack
  have lenL : ll.length = a := by simp [ll,q7Segment]
  have lenR : rr.length = b := by simp [rr,q7Segment]
  have lSuffix : InducedSuffix 0 ll := by
    have proof := packed_suffix (ordered_segment orderedL a 0 (by omega))
    change InducedSuffix (pack (getW l 0)) ll at proof
    have z : pack (getW l 0)=0 := by simpa [getW] using lzero
    rwa [z] at proof
  have rSuffix : InducedSuffix (pack (r 0)) rr := by
    have proof := packed_suffix (ordered_segment orderedR b 0 (by omega))
    change InducedSuffix (pack (getW r 0)) rr at proof
    have z : pack (getW r 0)=pack (r 0) := by simp [getW]
    rwa [z] at proof
  have lTrace : Tail 0 (starting cfg).free ll := by
    apply suffix_has_trace (by decide) lSuffix (numeric_segment_nodup orderedL a 0 (by omega))
    intro v hv
    obtain ⟨bound,nz⟩ := numeric_zero_avoided orderedL lzero hv
    have first : cfg.all.testBit v=true := by
      change (2^64-1).testBit v=true
      rw [Nat.testBit_two_pow_sub_one]
      exact decide_eq_true bound
    have zeroBit : (1:Nat).testBit v=false := by
      simpa [oneBit] using (oneBitTest 0 v).trans (decide_eq_false (Ne.symm nz))
    exact ⟨bound,by simp [starting,Nat.testBit_xor,first,zeroBit]⟩
  have lNorm : NormalTail 0 0 ll := by
    have h : NormalSeq 0 (l 0) (q7Segment l 0 a) := by
      rw [show q7Segment l 0 a = (q7Segment w.left 0 a).map f from segment_maps w.left f]
      exact norm
    simpa only [lzero,ll] using normal_pack h
  have rNoRepeat : (pack (r 0)::rr).Nodup := by
    refine List.nodup_cons.mpr ⟨?_,numeric_segment_nodup orderedR b 0 (by omega)⟩
    intro repeated
    obtain ⟨j,pos,e⟩ := numeric_member r repeated
    have e' := orderedR.1 (pack_injective e)
    have zero := congrArg Fin.val e'
    change 0=j.val at zero
    omega
  let other : OtherPath b := ⟨pack (r 0),rr,lenR,rSuffix,rNoRepeat⟩
  have member (v : Nat) (hv : v ∈ other.root::other.suffix) :
      ∃ j, v=pack (r j) := by
    change v ∈ pack (r 0)::rr at hv
    rcases List.mem_cons.mp hv with same | rest
    · exact ⟨0,same⟩
    · obtain ⟨j,_,eq⟩ := numeric_member r rest
      exact ⟨j,eq⟩
  have apart (i : Fin (a+1)) (v : Nat) (hv : v ∈ other.root::other.suffix) :
      v≠pack (l i) ∧ singleFlip 6 (pack (l i)) v=false := by
    obtain ⟨j,rfl⟩ := member v hv
    constructor
    · intro e
      exact (w.apart i j).1 ((iso.1 (pack_injective e)).symm)
    · apply Bool.eq_false_iff.mpr
      intro e
      exact (w.apart i j).2 ((iso.2 _ _).mp ((packAdj _ _).mp e))
  have fit : Fits other (startAvailable cfg) := by
    intro v hv
    obtain ⟨j,eq⟩ := member v hv
    have bound : v<64 := eq ▸ pack_lt _
    have present : cfg.all.testBit v=true := by
      change (2^64-1).testBit v=true
      rw [Nat.testBit_two_pow_sub_one]
      exact decide_eq_true bound
    obtain ⟨different,notAdj⟩ := apart 0 v hv
    rw [lzero] at different notAdj
    exact ⟨bound,excludeSite_preserves (by decide) bound present different notAdj⟩
  have safe := rejects_no_separated_trace (selected:=1) lTrace lNorm other fit (by
    intro u hu v hv
    obtain ⟨i,_,rfl⟩ := numeric_member l hu
    exact apart i v hv)
  change forestFailed cfg b ll.length (starting cfg) (startAvailable cfg) = false at safe
  rw [lenL,show cfg=l6 from configure6_exact] at safe
  rw [safe] at checked
  cases checked
abbrev Node := State × Nat
def descend (c : Config) (n : Node) : List Node :=
  (next c n.1).map (fun t => (t,xS c t.x n.2))
def forestFrontier (c : Config) (r tail : Nat) : Nat → Node → List Node
  | 0,n => [n]
  | d+1,n =>
    if extraBudget c r n.2 && stay c (tail+d+1) n.1 then
      (descend c n).flatMap (forestFrontier c r tail d)
    else []
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem exact_forest_frontier (c : Config) (r tail depth : Nat) (n : Node) :
    forestFailed c r (tail+depth) n.1 n.2 =
     (forestFrontier c r tail depth n).all (fun t => forestFailed c r tail t.1 t.2) := by
  induction depth generalizing n with
  | zero => simp [forestFrontier]
  | succ d ih =>
    change forestFailed c r (tail+d+1) n.1 n.2 = _
    rw [forestFailed,forestFrontier]
    by_cases h : (extraBudget c r n.2 && stay c (tail+d+1) n.1) = true
    · simp only [h,if_true,descend,List.all_flatMap,List.all_map]
      exact congrArg ((next c n.1).all) (funext fun i => ih (i,xS c i.x n.2))
    · simp [h]
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem forest_blocks {c : Config} {r tail depth : Nat} {n : Node} {rows : List Node}
    (listed : forestFrontier c r tail depth n = rows)
    (checked : ∀ x ∈ rows, forestFailed c r tail x.1 x.2=true) :
    forestFailed c r (tail+depth) n.1 n.2 = true := by
  rw [exact_forest_frontier,listed]
  exact List.all_eq_true.mpr checked
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem forest_layers (c : Config) (r tail d inner : Nat) (n : Node) :
    forestFrontier c r tail (inner+d) n =
    (forestFrontier c r (tail+inner) d n).flatMap (forestFrontier c r tail inner) := by
  induction d generalizing n with
  | zero => simp [forestFrontier]
  | succ k ih =>
    change (if extraBudget c r n.2 && stay c (tail+(inner+k)+1) n.1
      then (descend c n).flatMap (forestFrontier c r tail (inner+k)) else []) =
      (if extraBudget c r n.2 && stay c ((tail+inner)+k+1) n.1
        then (descend c n).flatMap (forestFrontier c r (tail+inner) k) else []).flatMap
          (forestFrontier c r tail inner)
    rw [Nat.add_assoc tail inner k]
    by_cases h : (extraBudget c r n.2 && stay c (tail+(inner+k)+1) n.1) = true
    · simp only [h,if_true,List.flatMap_assoc]
      exact congrArg (fun f => (descend c n).flatMap f) (funext ih)
    · simp [h]
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem separated_symmetric {a b : Nat} (h : Separate (@wordAdj 6) a b) :
    Nonempty (Separate (@wordAdj 6) b a) :=
  ⟨⟨h.right,h.left,h.rightOrdered,h.leftOrdered,fun j i => ⟨
    fun e => (h.apart i j).1 e.symm,
    fun e => (h.apart i j).2 (wordAdj_sym 6 e)⟩⟩⟩
end SnakeForestCert
end
section
namespace SnakeTwoJoin
open SPP SnakePairSecond SnakePairTail SnakePairParity SnakePairPrunedFirst
  SnakePairFastSecond SnakePairUnfoldedRight SFS LeftToSolvePilot
def retire (c : Config) (u free : Nat) : Nat := free &&& (c.all ^^^ oneBit u)
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem retire_keeps {u v free : Nat} (bound : v < 64) (ne : v ≠ u)
    (fit : free.testBit v=true) : (retire cfg u free).testBit v=true := by
  have inside : cfg.all.testBit v=true := by
    change (2^64-1).testBit v=true
    rw [Nat.testBit_two_pow_sub_one]
    exact decide_eq_true bound
  have out : (oneBit u).testBit v=false := by
    rw [oneBitTest]
    exact decide_eq_false (Ne.symm ne)
  simp [retire,Nat.testBit_and,Nat.testBit_xor,inside,out,fit]
def rejectOuter (c : Config) (rootR r : Nat) : Nat → Nat → Nat → Nat → Bool
  | 0,_,_,q => !safeSecondOn c r rootR q
  | k+1,x,p,q =>
    if permit c (k+1) x p then
      (nextRight c x p).all (fun t => rejectOuter c rootR r k t.1 t.2 (xS c t.1 q))
    else true
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem outer_sound {x p q y : Nat} {l r : List Nat}
    (path : Tail x p l) (hy : y<64) (right : InducedSuffix y r) (nd : r.Nodup)
    (fit : ∀ v ∈ r, v<64 ∧ q.testBit v=true)
    (apart : ∀ u ∈ l, ∀ v ∈ r, v≠u ∧ singleFlip 6 u v=false) :
    rejectOuter cfg y r.length l.length x p q=false := by
  induction path generalizing q with
  | nil =>
    have yes := safeSecond_accepts_induced hy right nd fit
    simp [rejectOuter,on_cfg,yes]
  | @cons x p z l i bound hx step good rest ih =>
    have ok := stays (Tail.cons i bound hx step good rest) good (sel:=0) (used:=0)
    change permit cfg (l.length+1) x p=true at ok
    simp only [List.length_cons,rejectOuter,ok, if_true]
    apply Bool.eq_false_iff.mpr
    intro all
    have next : (z,trim x p) ∈ nextRight cfg x p := by
      apply List.mem_filterMap.mpr
      refine ⟨i,List.mem_range.mpr bound,?_⟩
      simp [step.symm,trim,(good.2.1 z (by simp)).2]
    have inside := List.all_eq_true.mp all _ next
    have kept : ∀ v ∈ r, v<64 ∧ (xS cfg z q).testBit v=true := by
      intro v hv
      have existing := fit v hv
      obtain ⟨different,noEdge⟩ := apart z (by simp) v hv
      exact ⟨existing.1,excludeSite_preserves (good.2.1 z (by simp)).1 existing.1
        existing.2 different noEdge⟩
    have false' := ih kept (fun u hu v hv => apart u (by simp [hu]) v hv)
    simp [false'] at inside
def armCheck (c : Config) (total mask endpoint a : Nat) : Bool :=
  let unused := c.all ^^^ mask
  rejectOuter c endpoint (total-a) a 0
    (xS c endpoint unused) (xS c 0 unused)
def endpointCheck (c : Config) (total mask endpoint : Nat) : Bool :=
  if endpoint=0 || !mask.testBit endpoint then true
  else (List.range (total+1)).all (armCheck c total mask endpoint)
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem endpoint_from_arms {c : Config} {total mask endpoint : Nat}
    (arms : (List.range (total+1)).all (armCheck c total mask endpoint)=true) :
    endpointCheck c total mask endpoint=true := by
  simp [endpointCheck,arms]
def middlePass (c : Config) (total mask : Nat) : Bool :=
  (List.range (2^c.dim)).all (endpointCheck c total mask)
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem endpoint_sound_at {a rem mask y : Nat} {l r : List Nat}
    (hy : y<64) (nz : y≠0) (inside : mask.testBit y=true)
    (lenL : l.length=a) (lenR : l.length+r.length=rem)
    (left : Tail 0 (xS cfg y (cfg.all ^^^ mask)) l)
    (right : InducedSuffix y r) (nd : r.Nodup)
    (geo : ∀ v ∈ r, v<64 ∧ (xS cfg 0 (cfg.all ^^^ mask)).testBit v=true)
    (apart : ∀ u ∈ l, ∀ v ∈ r, v≠u ∧ singleFlip 6 u v=false) :
    endpointCheck cfg rem mask y=false := by
  apply Bool.eq_false_iff.mpr
  intro ep
  simp only [endpointCheck,nz,decide_false,inside,Bool.not_true,Bool.false_or,
    Bool.false_eq_true,if_false] at ep
  have bad := List.all_eq_true.mp ep a (List.mem_range.mpr (by omega))
  have no := outer_sound left hy right nd geo apart
  have v : rem-a=r.length := by omega
  unfold armCheck at bad
  rw [v,←lenL,no] at bad
  cases bad
end SnakeTwoJoin
end
section
namespace SnakeCenter
open SPP SnakePairSecond SnakePairPrunedFirst SnakePairFirst SnakePairTail
  SPL
def endpoints (c : Config) : Nat → State → List (Nat × Nat)
  | 0,s => [(s.selected,s.x)]
  | k+1,s =>
    if stay c (k+1) s then (next c s).flatMap (endpoints c k) else []
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem split_centers (c : Config) (tail cut : Nat) (s : State) :
    endpoints c (tail+cut) s = (q7Frontier c tail cut s).flatMap (endpoints c tail) := by
  induction cut generalizing s with
  | zero => simp [q7Frontier]
  | succ k ih =>
    change endpoints c (tail+k+1) s = _
    rw [endpoints,q7Frontier]
    by_cases h : stay c (tail+k+1) s = true
    · simp only [h,if_true,List.flatMap_assoc]
      exact congrArg (fun f => (next c s).flatMap f) (funext ih)
    · simp [h]
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem has_endpoint {x free used selected : Nat} {xs : List Nat}
    (path : Tail x free xs) (normal : NormalTail used x xs) :
    (selected ||| drawn xs, xs.getLastD x) ∈ endpoints cfg xs.length ⟨x,free,selected,used⟩ := by
  induction normal generalizing free selected with
  | nil => simp [drawn,endpoints]
  | @cons used x y ys i bound canonical flip nrm ih =>
    cases path with
    | @cons _ _ _ _ j hj xb step good tail =>
      have keep := stays (Tail.cons j hj xb step good tail) good (sel:=selected) (used:=used)
      simp only [List.length_cons] at keep
      have early := (good.2.1 y (by simp)).2
      simp only [List.length_cons,endpoints,keep,if_true,List.mem_flatMap]
      refine ⟨⟨y,trim x free,selected ||| oneBit y,max (i+1) used⟩,?_,?_⟩
      · apply List.mem_filterMap.mpr
        refine ⟨i,List.mem_range.mpr (by change i < min 6 (used+1); omega),?_⟩
        simp [flip.symm,early,trim]
      · have last : (y::ys).getLastD x = ys.getLastD y := List.getLastD_cons
        simpa only [drawn,Nat.or_assoc,last] using (ih tail (selected:=selected ||| oneBit y))
set_option maxHeartbeats 600000000 in
theorem checked_centers {a d : Nat} {s : State} {rows : List State}
    {pass : Nat × Nat → Bool}
    (cover : q7Frontier l6 a d s = rows)
    (checks : ∀ t ∈ rows, (endpoints l6 a t).all pass=true) :
    (endpoints l6 (a+d) s).all pass=true := by
  rw [split_centers,cover,List.all_flatMap]
  exact List.all_eq_true.mpr checks
end SnakeCenter
end
section
namespace SnakeCenterCert
open SnakeCut SnakeOneCrossing SnakeTwoCrossings SnakePairRoute SnakePairPacking
  SnakeJointNormal SnakePairSecond SnakePairTail SnakePairFirst SPP
  SnakePairPrunedFirst SnakePairLink SPL SnakeCenter SnakeTwoJoin
  SFS LeftToSolvePilot
def pathList {n : Nat} (p : Fin (n+1) → Word 6) : List Nat :=
  (q7Segment p 0 n).map pack
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem pathList_length {n : Nat} (p : Fin (n+1) → Word 6) :
    (pathList p).length=n := by simp [pathList,q7Segment]
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem pathList_suffix {n : Nat} {p : Fin (n+1) → Word 6}
    (good : Ordered (@wordAdj 6) p) : InducedSuffix (pack (p 0)) (pathList p) := by
  have packed := packed_suffix (ordered_segment good n 0 (by omega))
  have z : getW p 0=p 0 := by simp [getW]
  rwa [z] at packed
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem pathList_last {n : Nat} {p : Fin (n+1) → Word 6} (pos : 0<n) :
    (pathList p).getLastD (pack (p 0)) = pack (p ⟨n,by omega⟩) := by
  have getNe : n-1<n := by omega
  have last (xs : List Nat) (d : Nat) : xs.getLastD d = xs.getLast?.getD d := by
    cases xs with
    | nil => rfl
    | cons x xs => rw [List.getLast?_eq_some_getLast (by simp),List.getLastD.eq_def]; rfl
  rw [last,List.getLast?_eq_getElem?,pathList_length]
  unfold pathList q7Segment
  rw [List.getElem?_map,List.getElem?_ofFn,dif_pos getNe]
  simp only [Option.map_some,Option.getD_some,getW]
  rw [dif_pos (by omega)]
  exact congrArg pack (congrArg p (Fin.ext (by change 0+1+(n-1)=n; omega)))
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem occupied_is_site {n : Nat} {p : Fin (n+1) → Word 6} (zero : pack (p 0)=0) {v : Nat} :
    ((1 : Nat) ||| drawn (pathList p)).testBit v=true ↔ ∃ i, v=pack (p i) := by
  rw [Nat.testBit_or,Bool.or_eq_true,drawn_spec]
  have zz : (1:Nat).testBit v=decide (0=v) := oneBitTest 0 v
  rw [zz,decide_eq_true_eq]
  constructor
  · rintro (eq|inside)
    · exact ⟨0,eq.symm.trans zero.symm⟩
    · obtain ⟨i,_,eq⟩ := numeric_member p inside
      exact ⟨i,eq⟩
  · rintro ⟨i,rfl⟩
    by_cases h : i.val=0
    · left
      rw [show i=0 from Fin.ext h,zero]
    · right
      unfold pathList q7Segment
      apply List.mem_map.mpr
      refine ⟨p i, List.mem_ofFn.mpr ?_,rfl⟩
      have hlt := i.isLt
      let j : Fin n := ⟨i.val-1,by omega⟩
      refine ⟨j,?_⟩
      have bound : 0+1+j.val<n+1 := by dsimp [j]; omega
      simp only [getW,dif_pos bound]
      congr 1
      exact Fin.ext (by dsimp [j]; omega)
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem zero_starts {n : Nat} {p : Fin (n+1) → Word 6}
    (good : Ordered (@wordAdj 6) p) (zero : pack (p 0)=0) :
    Tail 0 (starting cfg).free (pathList p) := by
  have h := pathList_suffix good
  rw [zero] at h
  apply suffix_has_trace (by decide) h (numeric_segment_nodup good n 0 (by omega))
  intro v hv
  obtain ⟨bound,nz⟩ := numeric_zero_avoided good zero hv
  have vb : cfg.all.testBit v=true := by
    change (2^64-1).testBit v=true
    rw [Nat.testBit_two_pow_sub_one]
    exact decide_eq_true bound
  have zb : (1:Nat).testBit v=false :=
    (oneBitTest 0 v).trans (decide_eq_false (Ne.symm nz))
  exact ⟨bound,by simp [starting,Nat.testBit_xor,vb,zb]⟩
set_option maxHeartbeats 600000000 in
theorem complement_has {mask v : Nat} (bound : v<64) (notIn : mask.testBit v=false) :
    (cfg.all ^^^ mask).testBit v=true := by
  have vb : cfg.all.testBit v=true := by
    change (2^64-1).testBit v=true
    rw [Nat.testBit_two_pow_sub_one]
    exact decide_eq_true bound
  simp [Nat.testBit_xor,vb,notIn]
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem no_center_length {b : Nat} (pos : 0<b)
    (checked : (endpoints l6 b (starting l6)).all
      (fun pair => endpointCheck l6 (49-b) pair.1 pair.2)=true)
    {a c : Nat} (size : a+b+c=49) : ¬ Nonempty (ThreeRuns (@wordAdj 6) a b c) := by
  rintro ⟨t⟩
  let aLast : Fin (a+1) := ⟨a,by omega⟩
  let bLast : Fin (b+1) := ⟨b,by omega⟩
  have middleAdj : AdjSeq (t.middle 0) (q7Segment t.middle 0 b) := by
    simpa [getW] using suffix_adj (ordered_segment t.middleOrdered b 0 (by omega))
  obtain ⟨f,iso,origin,normal⟩ := root_and_normalize (t.middle 0) (q7Segment t.middle 0 b) middleAdj
  let m := f ∘ t.middle
  let l := fun i : Fin (a+1) => f (t.left i.rev)
  let r := f ∘ t.right
  have preserved {k : Nat} {g' : Fin (k+1) → Word 6} (o : Ordered (@wordAdj 6) g') :
      Ordered (@wordAdj 6) (f ∘ g') :=
    ⟨fun _ _ h => o.1 (iso.1 h),fun i j => (iso.2 _ _).trans (o.2 i j)⟩
  have mo : Ordered (@wordAdj 6) m := preserved t.middleOrdered
  have lo : Ordered (@wordAdj 6) l := preserved (reverse_ordered t.leftOrdered)
  have ro : Ordered (@wordAdj 6) r := preserved t.rightOrdered
  have mzero : pack (m 0)=0 := by change pack (f (t.middle 0))=0; rw [origin,pack_zero]
  have mstart : l 0 = m 0 := by
    apply congrArg f
    apply (t.leftOverlap _ 0).mpr
    simp
  have mend : m bLast = r 0 :=
    congrArg f ((t.rightOverlap bLast 0).mpr ⟨rfl,rfl⟩)
  let tailM := pathList m
  let mask := 1 ||| drawn tailM
  let endpoint := pack (m bLast)
  have mNorm : NormalTail 0 0 tailM := by
    have h : NormalSeq 0 (m 0) (q7Segment m 0 b) := by
      rw [show q7Segment m 0 b = (q7Segment t.middle 0 b).map f from segment_maps t.middle f]
      exact normal
    simpa only [mzero,tailM,pathList] using normal_pack h
  have terminal := has_endpoint (zero_starts mo mzero) mNorm (selected:=1)
  have lastEq := pathList_last (p:=m) pos
  rw [mzero] at lastEq
  rw [pathList_length m,lastEq] at terminal
  change (mask,endpoint) ∈ endpoints cfg b (starting cfg) at terminal
  have literal : cfg=l6 := configure6_exact
  rw [literal] at terminal
  have yes := List.all_eq_true.mp checked _ terminal
  change endpointCheck l6 (49-b) mask endpoint=true at yes
  rw [←literal] at yes
  have endBound : endpoint<64 := pack_lt _
  have endNz : endpoint≠0 := by
    intro e
    have ix := mo.1 (pack_injective (e.trans mzero.symm))
    have ev := congrArg Fin.val ix
    change b=0 at ev
    omega
  have endInside : mask.testBit endpoint=true :=
    (occupied_is_site mzero).mpr ⟨bLast,rfl⟩
  have leftApart (u : Nat) (h : u ∈ pathList l) :
      u<64 ∧ (xS cfg endpoint (cfg.all ^^^ mask)).testBit u=true := by
    obtain ⟨i,ipos,rfl⟩ := numeric_member l h
    have vb := pack_lt (l i)
    have notIn : mask.testBit (pack (l i))=false := by
      apply Bool.eq_false_iff.mpr
      intro hit
      obtain ⟨j,eq⟩ := (occupied_is_site mzero).mp hit
      have h' := ((t.leftOverlap i.rev j).mp (iso.1 (pack_injective eq))).1
      simp [Fin.val_rev] at h'
      omega
    have sep := t.separated i.rev 0
    have sameEnd : endpoint = pack (r 0) := congrArg pack mend
    have different : pack (l i) ≠ endpoint := by
      rw [sameEnd]
      intro x
      exact sep.1 (iso.1 (pack_injective x))
    have noEdge : singleFlip 6 endpoint (pack (l i))=false := by
      rw [sameEnd]
      apply Bool.eq_false_iff.mpr
      intro x
      exact sep.2 (wordAdj_sym 6 ((iso.2 _ _).mp ((packAdj _ _).mp x)))
    exact ⟨vb,excludeSite_preserves endBound vb (complement_has vb notIn) different noEdge⟩
  have rightApart (u : Nat) (h : u ∈ pathList r) :
      u<64 ∧ (xS cfg 0 (cfg.all ^^^ mask)).testBit u=true := by
    obtain ⟨i,ipos,rfl⟩ := numeric_member r h
    have vb := pack_lt (r i)
    have notIn : mask.testBit (pack (r i))=false := by
      apply Bool.eq_false_iff.mpr
      intro hit
      obtain ⟨j,eq⟩ := (occupied_is_site mzero).mp hit
      have h' := ((t.rightOverlap j i).mp (iso.1 (pack_injective eq.symm))).2
      omega
    have sep := t.separated aLast i
    have rootWord : f (t.left aLast)=m 0 :=
      congrArg f ((t.leftOverlap aLast 0).mpr ⟨rfl,rfl⟩)
    have root : pack (f (t.left aLast))=0 := (congrArg pack rootWord).trans mzero
    have different : pack (r i) ≠ 0 := by
      intro x
      exact sep.1 (iso.1 (pack_injective (root.trans x.symm)))
    have noEdge : singleFlip 6 0 (pack (r i))=false := by
      apply Bool.eq_false_iff.mpr
      intro x
      rw [← root] at x
      exact sep.2 ((iso.2 _ _).mp ((packAdj _ _).mp x))
    exact ⟨vb,excludeSite_preserves (by decide) vb (complement_has vb notIn) different noEdge⟩
  have leftTrail : Tail 0 (xS cfg endpoint (cfg.all ^^^ mask)) (pathList l) := by
    apply suffix_has_trace (by decide) _ (numeric_segment_nodup lo a 0 (by omega)) leftApart
    have h := pathList_suffix lo
    rwa [mstart,mzero] at h
  have rightTrail : InducedSuffix endpoint (pathList r) := by
    have h := pathList_suffix ro
    rwa [←mend] at h
  have between (u : Nat) (hu : u ∈ pathList l) (v : Nat) (hv : v ∈ pathList r) :
      v≠u ∧ singleFlip 6 u v=false := by
    obtain ⟨i,_,rfl⟩ := numeric_member l hu
    obtain ⟨j,_,rfl⟩ := numeric_member r hv
    have sep := t.separated i.rev j
    exact ⟨fun e => sep.1 (iso.1 (pack_injective e.symm)),
      Bool.eq_false_iff.mpr (fun e => sep.2 ((iso.2 _ _).mp ((packAdj _ _).mp e)))⟩
  have no := endpoint_sound_at (rem:=49-b) endBound endNz endInside (pathList_length l)
    (by rw [pathList_length l,pathList_length r]; omega) leftTrail rightTrail
    (numeric_segment_nodup ro c 0 (by omega)) rightApart between
  rw [no] at yes
  cases yes
end SnakeCenterCert
end
section
namespace SnakeCenterExtend
open SnakeCenter SnakeCenterCert SPP SnakePairSecond SnakePairFirst
  SnakePairLink SnakePairTail SPL LeftToSolvePilot
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem alternate_prefix {c : Bool} {xs ys : List Bool}
    (h : Alternates c (xs ++ ys)) : Alternates c xs := by
  induction xs generalizing c with
  | nil => trivial
  | cons x xs ih => exact ⟨h.1,ih h.2⟩
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem tail_prefix {x f : Nat} {xs : List Nat} {z : Nat}
    (h : Tail x f (xs ++ [z])) : Tail x f xs := by
  induction xs generalizing x f with
  | nil => exact .nil _ _
  | cons u us ih =>
    cases h with
    | cons i b hx st good rest =>
      refine .cons i b hx st ⟨?_,?_,?_⟩ (ih rest)
      · exact (List.nodup_append.mp good.1).1
      · exact fun v hv => good.2.1 v (List.mem_append_left _ hv)
      · apply alternate_prefix (ys:=[SnakePairParity.color z])
        have a := good.2.2
        change Alternates (SnakePairParity.color x) (((u::us)++[z]).map SnakePairParity.color) at a
        simpa only [List.map_append,List.map_cons,List.map_nil] using a
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem normal_prefix {x used : Nat} {xs : List Nat} {z : Nat}
    (h : NormalTail used x (xs ++ [z])) : NormalTail used x xs := by
  induction xs generalizing x used with
  | nil => exact .nil _ _
  | cons u us ih =>
    cases h with
    | cons i b canonical st rest => exact .cons i b canonical st (ih rest)
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem induced_snoc {x : Nat} {xs : List Nat} {z : Nat}
    (h : InducedSuffix x (xs ++ [z])) :
    singleFlip 6 (xs.getLastD x) z = true ∧
      ∀ v ∈ x::xs, v ≠ xs.getLastD x → singleFlip 6 v z = false := by
  induction xs generalizing x with
  | nil => exact ⟨h.1, by simp⟩
  | cons u us ih =>
    obtain ⟨h1,h2⟩ := ih h.2.2
    rw [List.getLastD_cons]
    constructor
    · exact h1
    · intro v hv hn
      rcases List.mem_cons.mp hv with rfl | hv
      · exact h.2.1 z (List.mem_append_right _ (by simp))
      · exact h2 v hv hn
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem drawn_snoc (xs : List Nat) (z : Nat) :
    drawn (xs ++ [z]) = drawn xs ||| oneBit z := by
  induction xs with
  | nil => simp [drawn]
  | cons x xs ih => simp [drawn,ih,Nat.or_assoc]
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem traced_prefix_row {xs : List Nat} {z : Nat}
    (tr : Tail 0 (starting cfg).free (xs ++ [z]))
    (no : NormalTail 0 0 (xs ++ [z])) :
    ((1 ||| drawn xs), xs.getLastD 0) ∈ endpoints l6 xs.length (starting l6) := by
  rw [← configure6_exact]
  exact has_endpoint (tail_prefix tr) (normal_prefix no) (selected:=1)
def extendRow (row : Nat × Nat) : List (Nat × Nat) :=
  (List.range 6).filterMap fun i =>
    let z := row.2 ^^^ 2^i
    if !row.1.testBit z && (l6.adj[z]! &&& row.1 == oneBit row.2) then
      some (row.1 ||| oneBit z,z)
    else none
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem flip_swap {x y : Nat} (h : singleFlip 6 x y = true) :
    singleFlip 6 y x = true := by
  obtain ⟨i,hi,he⟩ := List.any_eq_true.mp h
  apply List.any_eq_true.mpr
  refine ⟨i,hi,?_⟩
  have e : x ^^^ 2 ^ i = y := by simpa [Nat.shiftLeft_eq] using (beq_iff_eq.mp he)
  have e' : y ^^^ 2 ^ i = x := by rw [←e,Nat.xor_assoc,Nat.xor_self,Nat.xor_zero]
  simpa [Nat.shiftLeft_eq] using (beq_iff_eq.mpr e')
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem last_mem_head (a : Nat) (xs : List Nat) : xs.getLastD a ∈ a::xs := by
  induction xs generalizing a with
  | nil => simp
  | cons u us ih =>
    rw [List.getLastD_cons]
    exact List.mem_cons_of_mem a (ih u)
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem snoc_in_extensions {xs : List Nat} {z : Nat} (bound : z<64)
    (route : InducedSuffix 0 (xs ++ [z])) (fresh : z ∉ (0::xs)) :
    (1 ||| drawn (xs ++ [z]),z) ∈ extendRow (1 ||| drawn xs,xs.getLastD 0) := by
  let m := 1 ||| drawn xs
  let h := xs.getLastD 0
  have occ (v : Nat) : m.testBit v = true ↔ v ∈ 0::xs := by
    have root := oneBitTest 0 v
    change (1:Nat).testBit v = _ at root
    rw [show m=1 ||| drawn xs from rfl,Nat.testBit_or,Bool.or_eq_true,root,
      drawn_spec,decide_eq_true_eq,List.mem_cons,eq_comm (a:=0)]
  have nz : m.testBit z=false := Bool.eq_false_iff.mpr (fun hz => fresh ((occ z).mp hz))
  obtain ⟨step,no⟩ := induced_snoc route
  change singleFlip 6 h z=true at step
  have mx : l6.adj[z]! &&& m = oneBit h := by
    apply Nat.eq_of_testBit_eq
    intro v
    rw [Nat.testBit_and,oneBitTest,←configure6_exact]
    change (cfg.adj[z]!.testBit v && m.testBit v) = decide (h=v)
    rw [neighbors_exact bound]
    by_cases eq : h=v
    · subst v
      rw [show decide (h=h)=true by simp,flip_swap step,(occ h).mpr (last_mem_head 0 xs)]
      decide
    · rw [decide_eq_false eq]
      cases hv : m.testBit v
      · simp
      · have bad : singleFlip 6 z v=false := Bool.eq_false_iff.mpr
            (fun e => by
              have hh := no v ((occ v).mp hv) (Ne.symm eq)
              rw [flip_swap e] at hh
              cases hh)
        simp [bad]
  obtain ⟨i,hi,he⟩ := List.any_eq_true.mp step
  have e : h ^^^ 2 ^ i = z := by simpa [Nat.shiftLeft_eq] using (beq_iff_eq.mp he)
  unfold extendRow
  apply List.mem_filterMap.mpr
  refine ⟨i,hi,?_⟩
  change (if !(m.testBit (h ^^^ 2^i)) && (l6.adj[h ^^^ 2^i]! &&& m == oneBit h)
      then some (m ||| oneBit (h ^^^ 2^i),h ^^^ 2^i) else none) =
    some (1 ||| drawn (xs ++ [z]),z)
  rw [e,nz,mx,drawn_snoc]
  simp [m,Nat.or_assoc]
set_option maxHeartbeats 600000000 in
theorem covered_by_extension {n : Nat} {xs : List Nat} {z : Nat} {known : Nat × Nat → Bool}
    (len : xs.length=n) (bound : z<64)
    (trace : Tail 0 (starting cfg).free (xs ++ [z]))
    (norm : NormalTail 0 0 (xs ++ [z]))
    (route : InducedSuffix 0 (xs ++ [z])) (fresh : z ∉ (0::xs))
    (closed : ∀ p ∈ endpoints l6 n (starting l6), ∀ q ∈ extendRow p, known q=true) :
    known (1 ||| drawn (xs ++ [z]),z) = true := by
  have preRow := traced_prefix_row trace norm
  rw [len] at preRow
  exact closed _ preRow _ (snoc_in_extensions bound route fresh)
end SnakeCenterExtend
end
section
namespace SnakeForestInterior
open SFS SPP SnakePairCounts SnakePairParity
  SnakePairSecond SnakePairTail LeftToSolvePilot
def eligible (c : Config) (av x : Nat) : Bool :=
  av.testBit x && (2 ≤ popBytes c.bytes (av &&& c.adj[x]!))
def enoughInterior (c : Config) (r av : Nat) : Bool :=
  if r < 2 then true
  else r-1 ≤ (List.range (2^c.dim)).countP (eligible c av)
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem has_two {av x a b : Nat} (hx : x<64) (ha : a<64) (hb : b<64)
    (distinct : a≠b) (ax : singleFlip 6 x a=true) (bx : singleFlip 6 x b=true)
    (af : av.testBit a=true) (bf : av.testBit b=true) (xf : av.testBit x=true) :
    eligible cfg av x = true := by
  have c8 : cfg.bytes=8 := rfl
  simp only [eligible,xf,Bool.true_and,decide_eq_true_eq,c8,popBytes_exact]
  change 2 ≤ countBits (av &&& cfg.adj[x]!) 64
  rw [countBits,List.countP_eq_length_filter]
  have nd : ([a,b] : List Nat).Nodup := by simp [distinct]
  apply nd.length_le_of_subset
  intro v hv
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl | rfl
  · exact List.mem_filter.mpr ⟨List.mem_range.mpr ha, by
      rw [Nat.testBit_and,af,neighbors_exact hx,ax]; rfl⟩
  · exact List.mem_filter.mpr ⟨List.mem_range.mpr hb, by
      rw [Nat.testBit_and,bf,neighbors_exact hx,bx]; rfl⟩
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem interior_ok {av x : Nat} {xs : List Nat}
    (ind : InducedSuffix x xs) (nd : (x::xs).Nodup)
    (fit : ∀ v ∈ x::xs, v<64 ∧ av.testBit v=true) :
    ∀ v ∈ xs.dropLast, eligible cfg av v = true := by
  induction xs generalizing x with
  | nil => simp
  | cons y ys ih =>
    cases ys with
    | nil => simp
    | cons z zs =>
      intro v hv
      change v ∈ y :: (z::zs).dropLast at hv
      have fitY := fit y (by simp)
      rcases List.mem_cons.mp hv with e | h
      · subst v
        have fitX := fit x (by simp)
        have fitZ := fit z (by simp)
        have nxz : x≠z := fun e => (List.nodup_cons.mp nd).1 (by simp [e])
        have d1 : singleFlip 6 y x=true := SnakeCenterExtend.flip_swap ind.1
        have d2 : singleFlip 6 y z=true := ind.2.2.1
        exact has_two fitY.1 fitX.1 fitZ.1 nxz d1 d2 fitX.2 fitZ.2 fitY.2
      · exact ih ind.2.2 (List.nodup_cons.mp nd).2
          (fun u hu => fit u (List.mem_cons_of_mem x hu)) v h
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem enoughInterior_sound {r av : Nat} (o : OtherPath r) (fit : Fits o av) :
    enoughInterior cfg r av=true := by
  unfold enoughInterior
  by_cases h : r<2
  · simp [h]
  · simp only [h,if_false,decide_eq_true_eq]
    have n : 2^cfg.dim=64 := rfl
    rw [n,List.countP_eq_length_filter]
    rw [←o.length,←List.length_dropLast]
    apply ((List.nodup_cons.mp o.nodup).2.sublist (List.dropLast_sublist o.suffix)).length_le_of_subset
    intro v hv
    exact List.mem_filter.mpr ⟨List.mem_range.mpr ((fit v
      (List.mem_cons_of_mem _ ((List.dropLast_sublist o.suffix).subset hv))).1),interior_ok o.induced o.nodup fit v hv⟩
end SnakeForestInterior
end
section
namespace SnakeInteriorFast
open SFS SPP SnakePairCounts SnakePairParity SnakePairSecond
  SnakePairTail LeftToSolvePilot
def lo (i : Nat) : Nat :=
  (#[6148914691236517205,3689348814741910323,1085102592571150095,
     71777214294589695,281470681808895,4294967295] : Array Nat)[i]?.getD 0
def shiftAxis (i av : Nat) : Nat :=
  ((av &&& lo i) <<< 2^i) ||| ((av &&& (18446744073709551615 ^^^ lo i)) >>> 2^i)
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem axis_exact {i x av : Nat} (hi : i<6) (hx : x<64) :
    (shiftAxis i av).testBit x = av.testBit (x ^^^ 2^i) := by
  have side :
      ∀ (j : Fin 6) (z : Fin 64),
        if z.val.testBit j.val then
          2^j.val ≤ z.val ∧ (lo j.val).testBit (z.val-2^j.val)=true ∧
            z.val ^^^ 2^j.val=z.val-2^j.val ∧
            (18446744073709551615 ^^^ lo j.val).testBit (2^j.val+z.val)=false
        else
          (18446744073709551615 ^^^ lo j.val).testBit (2^j.val+z.val)=true ∧
            z.val ^^^ 2^j.val=2^j.val+z.val ∧
            (z.val < 2^j.val ∨ (lo j.val).testBit (z.val-2^j.val)=false) := by
    decide +kernel
  have h := side ⟨i,hi⟩ ⟨x,hx⟩
  simp only [shiftAxis,Nat.testBit_or,Nat.testBit_shiftLeft,Nat.testBit_shiftRight,
    Nat.testBit_and]
  cases b : x.testBit i with
  | false =>
    simp only [b,Bool.false_eq_true,if_false] at h
    obtain ⟨hit,eq,miss⟩ := h
    rw [eq,hit]
    rcases miss with lt | z
    · simp [decide_eq_false (Nat.not_le.mpr lt)]
    · simp [z]
  | true =>
    simp only [b,if_true] at h
    obtain ⟨bound,hit,eq,miss⟩ := h
    simp [eq,hit,miss,bound]
def seen (av : Nat) : List Nat → Nat × Nat
  | [] => (0,0)
  | i::xs =>
    let old := seen av xs
    let dir := shiftAxis i av
    (old.1 ||| dir, old.2 ||| (old.1 &&& dir))
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem seen_one {av x i : Nat} {xs : List Nat} (mem : i∈xs)
    (bit : (shiftAxis i av).testBit x=true) :
    (seen av xs).1.testBit x = true := by
  induction xs with
  | nil => cases mem
  | cons j js ih =>
    rcases List.mem_cons.mp mem with e | h
    · subst j
      simp [seen,Nat.testBit_or,bit]
    · simp [seen,Nat.testBit_or,ih h]
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem seen_two {av x i j : Nat} {xs : List Nat}
    (mi : i∈xs) (mj : j∈xs) (neq : i≠j)
    (bi : (shiftAxis i av).testBit x=true) (bj : (shiftAxis j av).testBit x=true) :
    (seen av xs).2.testBit x = true := by
  induction xs with
  | nil => cases mi
  | cons k ks ih =>
    rcases List.mem_cons.mp mi with ei | hi <;>
      rcases List.mem_cons.mp mj with ej | hj
    · exact False.elim (neq (ei.trans ej.symm))
    · subst k
      simp [seen,Nat.testBit_or,Nat.testBit_and,seen_one hj bj,bi]
    · subst k
      simp [seen,Nat.testBit_or,Nat.testBit_and,seen_one hi bi,bj]
    · simp [seen,Nat.testBit_or,ih hi hj]
def innerMask (c : Config) (av : Nat) : Nat := av &&& (seen av (List.range c.dim)).2
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem two_in_mask {av x a b : Nat} (hx : x<64)
    (distinct : a≠b) (ax : singleFlip 6 x a=true) (bx : singleFlip 6 x b=true)
    (af : av.testBit a=true) (bf : av.testBit b=true) (xf : av.testBit x=true) :
    (innerMask cfg av).testBit x = true := by
  obtain ⟨i,hi,ia⟩ := List.any_eq_true.mp ax
  obtain ⟨j,hj,jb⟩ := List.any_eq_true.mp bx
  have e1 : x ^^^ 2^i = a := by simpa [Nat.shiftLeft_eq] using beq_iff_eq.mp ia
  have e2 : x ^^^ 2^j = b := by simpa [Nat.shiftLeft_eq] using beq_iff_eq.mp jb
  have ne : i≠j := fun e => distinct (e1.symm.trans (e ▸ e2))
  have bi : (shiftAxis i av).testBit x=true := by rw [axis_exact (List.mem_range.mp hi) hx,e1,af]
  have bj : (shiftAxis j av).testBit x=true := by rw [axis_exact (List.mem_range.mp hj) hx,e2,bf]
  change (av &&& (seen av (List.range 6)).2).testBit x=true
  simp [Nat.testBit_and,xf,seen_two hi hj ne bi bj]
def enoughFast (c : Config) (r av : Nat) : Bool :=
  if r<2 then true else
    let inner := innerMask c av
    r-1 ≤ popBytes c.bytes inner &&
      ((r-1)/2 ≤ popBytes c.bytes (inner &&& c.even) &&
        (r-1)/2 ≤ popBytes c.bytes (inner &&& c.odd))
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem enoughFast_sound {r av : Nat} (o : OtherPath r) (fit : Fits o av) :
    enoughFast cfg r av=true := by
  have covers {x : Nat} {xs : List Nat}
      (ind : InducedSuffix x xs) (nd : (x::xs).Nodup)
      (ft : ∀ v ∈ x::xs, v<64 ∧ av.testBit v=true) :
      ∀ v ∈ xs.dropLast, (innerMask cfg av).testBit v = true := by
    induction xs generalizing x with
    | nil => simp
    | cons y ys ih =>
      cases ys with
      | nil => simp
      | cons z zs =>
        intro v hv
        change v ∈ y :: (z::zs).dropLast at hv
        rcases List.mem_cons.mp hv with e | h
        · subst v
          have fitX := ft x (by simp)
          have fitY := ft y (by simp)
          have fitZ := ft z (by simp)
          have nxz : x≠z := fun e => (List.nodup_cons.mp nd).1 (by simp [e])
          exact two_in_mask fitY.1 nxz (SnakeCenterExtend.flip_swap ind.1) ind.2.2.1 fitX.2 fitZ.2 fitY.2
        · exact ih ind.2.2 (List.nodup_cons.mp nd).2
            (fun u hu => ft u (List.mem_cons_of_mem x hu)) v h
  unfold enoughFast
  by_cases h : r<2
  · simp [h]
  · have bytes : cfg.bytes=8 := rfl
    simp only [h,if_false,Bool.and_eq_true,decide_eq_true_eq,bytes,popBytes_exact]
    let inner := innerMask cfg av
    have sub := List.dropLast_sublist o.suffix
    have nd := (List.nodup_cons.mp o.nodup).2.sublist sub
    have inside : ∀ v ∈ o.suffix.dropLast, v<64 ∧ inner.testBit v=true := by
      intro v hv
      exact ⟨(fit v (List.mem_cons_of_mem _ (sub.subset hv))).1,covers o.induced o.nodup fit v hv⟩
    have cap : r-1 ≤ countBits inner 64 := by
      rw [←o.length,←List.length_dropLast,countBits,List.countP_eq_length_filter]
      exact nd.length_le_of_subset (fun v hv =>
        List.mem_filter.mpr ⟨List.mem_range.mpr (inside v hv).1,(inside v hv).2⟩)
    have alt := induced_alternates o.induced (fit o.root (by simp)).1 (fun v hv => (fit v (by simp [hv])).1)
    have alt' : Alternates (color o.root) (o.suffix.dropLast.map color) := by
      rw [List.map_dropLast,List.dropLast_eq_take]
      apply SnakeCenterExtend.alternate_prefix (ys:=(o.suffix.map color).drop ((o.suffix.map color).length-1))
      simpa only [List.take_append_drop] using alt
    have each (b : Bool) : (r-1)/2 ≤ countBits (inner &&& palette b) 64 := by
      rw [←o.length,←List.length_dropLast]
      exact Nat.le_trans (SnakeForestJointBudget.color_at_least_half alt' b) (fits_color _ inner b nd inside)
    exact ⟨cap,each false,each true⟩
end SnakeInteriorFast
end
section
namespace SFE
open SnakeInteriorFast SnakeForestJointBudget SFS SPP SnakePairParity
  SnakePairSecond SnakePairTail SnakePairFirst SnakePairPrunedFirst SnakePairUnfoldedRight
  SPL LeftToSolvePilot
def sideMasks (c : Config) : Nat → Nat → Nat → List Nat
  | 0,x,_ => [oneBit x]
  | k+1,x,free =>
    if permit c (k+1) x free then
      (nextRight c x free).flatMap (fun t =>
        (sideMasks c k t.1 t.2).map (fun m => oneBit x ||| m))
    else []
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem side_masks_sound {x free : Nat} {xs : List Nat} (t : Tail x free xs) :
    oneBit x ||| drawn xs ∈ sideMasks cfg xs.length x free := by
  induction t with
  | nil => simp [sideMasks,drawn]
  | @cons x free y ys i dim xb step good rest ih =>
    have allowed := stays (Tail.cons i dim xb step good rest) good (sel:=0) (used:=0)
    change permit cfg (ys.length+1) x free=true at allowed
    simp only [List.length_cons,sideMasks,allowed,if_true,List.mem_flatMap]
    refine ⟨(y,trim x free),?_,?_⟩
    · apply List.mem_filterMap.mpr
      exact ⟨i,List.mem_range.mpr dim,by simp [step.symm,trim,(good.2.1 y (by simp)).2]⟩
    · exact List.mem_map.mpr ⟨oneBit y ||| drawn ys,ih,rfl⟩
def companions (c : Config) (r av : Nat) : List Nat :=
  (List.range (2^c.dim)).flatMap (fun z =>
    if av.testBit z then sideMasks c r z (av &&& (c.all ^^^ oneBit z)) else [])
set_option maxHeartbeats 600000000 in
theorem companions_sound {r av : Nat} (o : OtherPath r) (fit : Fits o av) :
    oneBit o.root ||| drawn o.suffix ∈ companions cfg r av := by
  have root := fit o.root (by simp)
  have n : 2^cfg.dim=64 := rfl
  unfold companions
  rw [n]
  apply List.mem_flatMap.mpr
  refine ⟨o.root,List.mem_range.mpr root.1,?_⟩
  simp only [root.2,if_true,←o.length]
  apply side_masks_sound
  apply suffix_has_trace root.1 o.induced (List.nodup_cons.mp o.nodup).2
  intro v h
  obtain ⟨bound,bit⟩ := fit v (by simp [h])
  have new : (oneBit o.root).testBit v=false := by
    rw [oneBitTest]
    exact decide_eq_false (fun e => (List.nodup_cons.mp o.nodup).1 (e ▸ h))
  have inside : cfg.all.testBit v=true := by
    change (2^64-1).testBit v=true
    rw [Nat.testBit_two_pow_sub_one]
    exact decide_eq_true bound
  exact ⟨bound,by simp [Nat.testBit_and,Nat.testBit_xor,bit,inside,new]⟩
def eM (c : Config) (r edges : Nat) : Nat → State → Nat → List Nat
  | 0,s,av =>
    if jointBudget c edges (s.selected ||| s.free) && extraBudget c r av && enoughFast c r av then (companions c r av).map (fun m => s.selected ||| m) else []
  | k+1,s,av =>
    if (extraBudget c r av && enoughFast c r av && permit c (k+1) s.x s.free) && jointBudget c edges (s.selected ||| s.free) then
      (next c s).flatMap (fun t => eM c r edges k t (xS c t.x av))
    else []
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem extremal_masks_sound {edges x free selected used av : Nat}
    {xs : List Nat}
    (normal : NormalTail used x xs)
    (trace : Tail x free xs) {r : Nat} (o : OtherPath r)
    (fit : Fits o av)
    (sub : ∀ v < 64, av.testBit v=true → free.testBit v=true)
    (separate : ∀ u ∈ xs, ∀ v ∈ o.root::o.suffix, v≠u ∧ singleFlip 6 u v=false)
    (nonadjacent : ∀ v < 64, av.testBit v=true → singleFlip 6 x v=false)
    {pre : List Nat} {start : Bool}
    (prefixBits : ∀ v ∈ pre, v<64 ∧ selected.testBit v=true)
    (len : (pre++xs).length + (o.root::o.suffix).length = edges+2)
    (nd : ((pre++xs)++(o.root::o.suffix)).Nodup)
    (alt : Alternates start ((pre++xs).map color)) :
    (selected ||| drawn xs) ||| (oneBit o.root ||| drawn o.suffix) ∈
      eM cfg r edges xs.length ⟨x,free,selected,used⟩ av := by
  induction normal generalizing free selected av pre with
  | nil =>
    have budget := (available_can_host o fit).1
    have goodInterior := enoughFast_sound o fit
    have ob := fit o.root (by simp)
    have oalt := induced_alternates o.induced ob.1 (fun v h => (fit v (by simp [h])).1)
    have oalt' : Alternates (!color o.root) ((o.root::o.suffix).map color) := by
      change (color o.root = !(!color o.root)) ∧ _
      exact ⟨by simp,oalt⟩
    have joint := prefix_pool_sound trace prefixBits fit sub len nd alt oalt'
    simp only [List.length_nil,eM,joint,budget,goodInterior,Bool.and_self,if_true,drawn,Nat.or_zero]
    exact List.mem_map.mpr ⟨oneBit o.root ||| drawn o.suffix,companions_sound o fit,rfl⟩
  | @cons used x y ys i dim canonical flip norm ih =>
    cases trace with
    | @cons _ _ _ _ j jdim hx step good rest =>
      have ob := fit o.root (by simp)
      have oalt := induced_alternates o.induced ob.1 (fun v h => (fit v (by simp [h])).1)
      have oalt' : Alternates (!color o.root) ((o.root::o.suffix).map color) := by
        change (color o.root = !(!color o.root)) ∧ _
        exact ⟨by simp,oalt⟩
      have joint := prefix_pool_sound (Tail.cons j jdim hx step good rest)
        prefixBits fit sub len nd alt oalt'
      have ok := stays (Tail.cons j jdim hx step good rest) good (sel:=0) (used:=0)
      change permit cfg (ys.length+1) x free=true at ok
      have budget := (available_can_host o fit).1
      have interior := enoughFast_sound o fit
      simp only [List.length_cons,eM,budget,interior,ok,joint,Bool.and_self,if_true]
      let t : State := ⟨y,trim x free,selected ||| oneBit y,max (i+1) used⟩
      apply List.mem_flatMap.mpr
      refine ⟨t,?_,?_⟩
      · apply List.mem_filterMap.mpr
        refine ⟨i,List.mem_range.mpr (by change i < min 6 (used+1); omega),?_⟩
        simp [flip.symm,trim,t,(good.2.1 y (by simp)).2]
      · let av' := xS cfg y av
        have hy := (good.2.1 y (by simp)).1
        have fit' : Fits o av' := by
          intro v hv
          have h := fit v hv
          have sep := separate y (by simp) v hv
          exact ⟨h.1,excludeSite_preserves hy h.1 h.2 sep.1 sep.2⟩
        have sub' : ∀ v < 64, av'.testBit v=true → (trim x free).testBit v=true := by
          intro v hv h
          have prev := excludeSite_subset h
          exact remains_free hx hv (sub v hv prev) (nonadjacent v hv prev)
        have p' : ∀ v ∈ pre++[y], v<64 ∧ (selected ||| oneBit y).testBit v=true := by
          intro v h
          rcases List.mem_append.mp h with h | h
          · have b := prefixBits v h
            exact ⟨b.1,by simp [Nat.testBit_or,b.2]⟩
          · have same : v=y := by simpa using h
            subst v
            exact ⟨hy,by simp [Nat.testBit_or,oneBitTest]⟩
        have same : (pre++[y])++ys = pre++(y::ys) := by simp [List.append_assoc]
        have done := ih rest fit' sub'
          (fun u hu v hv => separate u (by simp [hu]) v hv)
          (fun v hv h => excludeSite_nonadjacent hy hv h)
          p' (by rw [same]; exact len) (by rw [same]; exact nd) (by rw [same]; exact alt)
        simpa only [drawn,Nat.or_assoc,t,av'] using done
end SFE
end
section
namespace C3Geometry
open SFE SnakeForestJointBudget SnakeForestCert
open SnakePairRoute SnakePairPacking SnakeJointNormal SnakePairSecond SnakePairTail
  SPP SnakePairFirst SnakePairParity SPL SnakePairPrunedFirst
  SFS SnakeTwoForest SnakeCut SnakeOneCrossing LeftToSolvePilot
set_option maxHeartbeats 600000000 in
theorem cover_separate {a b edges : Nat} (w : Separate (@wordAdj 6) a b)
    (total : a+b=edges) :
    ∃ f : Word 6 → Word 6,
      (∀ x y, @wordAdj 6 (f x) (f y) ↔ @wordAdj 6 x y) ∧ Function.Injective f ∧
      let l := f ∘ w.left
      let r := f ∘ w.right
      let vs := pack (l 0) :: (q7Segment l 0 a).map pack
      let ws := pack (r 0) :: (q7Segment r 0 b).map pack
      drawn (vs++ws) ∈ eM l6 b edges a (starting l6) (startAvailable l6) := by
  have firstWord := ordered_segment w.leftOrdered a 0 (by omega)
  have adj : AdjSeq (w.left 0) (q7Segment w.left 0 a) := by
    simpa [getW] using suffix_adj firstWord
  obtain ⟨f,iso,origin,norm⟩ := root_and_normalize (w.left 0) (q7Segment w.left 0 a) adj
  let l := f ∘ w.left
  let r := f ∘ w.right
  have orderedL : Ordered (@wordAdj 6) l :=
    ⟨fun _ _ h => w.leftOrdered.1 (iso.1 h),fun i j => (iso.2 _ _).trans (w.leftOrdered.2 i j)⟩
  have orderedR : Ordered (@wordAdj 6) r :=
    ⟨fun _ _ h => w.rightOrdered.1 (iso.1 h),fun i j => (iso.2 _ _).trans (w.rightOrdered.2 i j)⟩
  have lzero : pack (l 0) = 0 := by
    change pack (f (w.left 0)) = 0
    rw [origin,pack_zero]
  let ll := (q7Segment l 0 a).map pack
  let rr := (q7Segment r 0 b).map pack
  have lenL : ll.length = a := by simp [ll,q7Segment]
  have lenR : rr.length = b := by simp [rr,q7Segment]
  have lSuffix : InducedSuffix 0 ll := by
    have proof := packed_suffix (ordered_segment orderedL a 0 (by omega))
    change InducedSuffix (pack (getW l 0)) ll at proof
    have z : pack (getW l 0)=0 := by simpa [getW] using lzero
    rwa [z] at proof
  have rSuffix : InducedSuffix (pack (r 0)) rr := by
    have proof := packed_suffix (ordered_segment orderedR b 0 (by omega))
    change InducedSuffix (pack (getW r 0)) rr at proof
    have z : pack (getW r 0)=pack (r 0) := by simp [getW]
    rwa [z] at proof
  have lTrace : Tail 0 (starting cfg).free ll := by
    apply suffix_has_trace (by decide) lSuffix (numeric_segment_nodup orderedL a 0 (by omega))
    intro v hv
    obtain ⟨bound,nz⟩ := numeric_zero_avoided orderedL lzero hv
    have first : cfg.all.testBit v=true := by
      change (2^64-1).testBit v=true
      rw [Nat.testBit_two_pow_sub_one]
      exact decide_eq_true bound
    have zeroBit : (1:Nat).testBit v=false := by
      simpa [oneBit] using (oneBitTest 0 v).trans (decide_eq_false (Ne.symm nz))
    exact ⟨bound,by simp [starting,Nat.testBit_xor,first,zeroBit]⟩
  have lNorm : NormalTail 0 0 ll := by
    have h : NormalSeq 0 (l 0) (q7Segment l 0 a) := by
      rw [show q7Segment l 0 a = (q7Segment w.left 0 a).map f from segment_maps w.left f]
      exact norm
    simpa only [lzero,ll] using normal_pack h
  have rNoRepeat : (pack (r 0)::rr).Nodup := by
    refine List.nodup_cons.mpr ⟨?_,numeric_segment_nodup orderedR b 0 (by omega)⟩
    intro repeated
    obtain ⟨j,pos,e⟩ := numeric_member r repeated
    have e' := orderedR.1 (pack_injective e)
    have zero := congrArg Fin.val e'
    change 0=j.val at zero
    omega
  let other : OtherPath b := ⟨pack (r 0),rr,lenR,rSuffix,rNoRepeat⟩
  have member (v : Nat) (hv : v ∈ other.root::other.suffix) :
      ∃ j, v=pack (r j) := by
    change v ∈ pack (r 0)::rr at hv
    rcases List.mem_cons.mp hv with same | rest
    · exact ⟨0,same⟩
    · obtain ⟨j,_,eq⟩ := numeric_member r rest
      exact ⟨j,eq⟩
  have apart (i : Fin (a+1)) (v : Nat) (hv : v ∈ other.root::other.suffix) :
      v≠pack (l i) ∧ singleFlip 6 (pack (l i)) v=false := by
    obtain ⟨j,rfl⟩ := member v hv
    constructor
    · intro e
      exact (w.apart i j).1 ((iso.1 (pack_injective e)).symm)
    · apply Bool.eq_false_iff.mpr
      intro e
      exact (w.apart i j).2 ((iso.2 _ _).mp ((packAdj _ _).mp e))
  have fit : Fits other (startAvailable cfg) := by
    intro v hv
    obtain ⟨j,eq⟩ := member v hv
    have bound : v<64 := eq ▸ pack_lt _
    have present : cfg.all.testBit v=true := by
      change (2^64-1).testBit v=true
      rw [Nat.testBit_two_pow_sub_one]
      exact decide_eq_true bound
    obtain ⟨different,notAdj⟩ := apart 0 v hv
    rw [lzero] at different notAdj
    exact ⟨bound,excludeSite_preserves (by decide) bound present different notAdj⟩
  have lNoRepeat : (0::ll).Nodup := by
    refine List.nodup_cons.mpr ⟨?_,numeric_segment_nodup orderedL a 0 (by omega)⟩
    intro mem
    exact (numeric_zero_avoided orderedL lzero mem).2 rfl
  have joined : ((0::ll)++(other.root::other.suffix)).Nodup := by
    apply List.nodup_append.mpr
    refine ⟨lNoRepeat,other.nodup,?_⟩
    intro u hu v hv same
    rcases List.mem_cons.mp hu with h | h
    · have bad := (apart 0 v hv).1
      rw [lzero] at bad
      exact bad (same.symm.trans h)
    · obtain ⟨i,_,e⟩ := numeric_member l h
      exact (apart i v hv).1 (same.symm.trans e)
  have startSubset : ∀ v < 64, (startAvailable cfg).testBit v=true →
      (starting cfg).free.testBit v=true := by
    intro v hv h
    change (xS cfg 0 cfg.all).testBit v = true at h
    have all : cfg.all.testBit v=true := by
      change (2^64-1).testBit v=true
      rw [Nat.testBit_two_pow_sub_one]
      exact decide_eq_true hv
    change (cfg.all ^^^ 1).testBit v=true
    simp only [xS,Nat.testBit_and,Nat.testBit_xor,Nat.testBit_or,all,
      Bool.and_eq_true] at h
    cases b : (1:Nat).testBit v <;> simp_all [oneBit]
  have len : ([0]++ll).length + (other.root::other.suffix).length=edges+2 := by
    simp [lenL,other,lenR]
    omega
  have tailAlt := induced_alternates lSuffix (by decide)
    (fun v h => (tail_fits lTrace v h).1)
  have fullAlt : Alternates (!color 0) (([0]++ll).map color) := by
    change (color 0 = !(!color 0)) ∧ _
    exact ⟨by simp,tailAlt⟩
  have h := extremal_masks_sound (edges:=edges) (selected:=1) lNorm lTrace other fit startSubset
    (fun u hu v hv => by
      obtain ⟨i,_,rfl⟩ := numeric_member l hu
      exact apart i v hv)
    (fun v hv h => excludeSite_nonadjacent (by decide : 0<64) hv h)
    (pre:=[0]) (by
      intro v hv
      have e : v=0 := List.mem_singleton.mp hv
      subst v
      decide)
    len joined fullAlt
  refine ⟨f,fun x y => iso.2 x y,fun _ _ e => iso.1 e,?_⟩
  change drawn ((pack (l 0)::ll)++(other.root::other.suffix)) ∈
    eM l6 b edges a (starting l6) (startAvailable l6)
  have append_draw (p q : List Nat) : drawn (p++q)=drawn p ||| drawn q := by
    induction p with
    | nil => simp [drawn]
    | cons u us ih => simp [drawn,ih,Nat.or_assoc]
  rw [append_draw,lzero]
  simp only [drawn]
  change (1 ||| drawn ll) ||| (oneBit other.root ||| drawn other.suffix) ∈ _
  change _ ∈ eM cfg b edges ll.length (starting cfg) (startAvailable cfg) at h
  rwa [lenL,show cfg=l6 from configure6_exact] at h
end C3Geometry
end
section
namespace SnakeCross45
open SnakeCut
def render (s : Bool) : List Nat → List Bool
  | [] => []
  | a::as => List.replicate (a+1) s ++ render (!s) as
set_option maxHeartbeats 600000000 in
theorem change_shape (s : Bool) (xs : List Bool) :
    ∃ a lengths, lengths.length = changes s xs ∧
      xs = List.replicate a s ++ render (!s) lengths := by
  induction xs generalizing s with
  | nil => exact ⟨0, [], rfl, rfl⟩
  | cons b bs ih =>
    by_cases h : s=b
    · subst b
      obtain ⟨a, ls, hlen, hshape⟩ := ih s
      exact ⟨a+1, ls, by simpa [changes] using hlen, by simp [List.replicate_succ, hshape]⟩
    · have hb : b = !s := by cases s <;> cases b <;> simp_all
      subst b
      obtain ⟨a, ls, hlen, hshape⟩ := ih (!s)
      refine ⟨0, a::ls, ?_, ?_⟩
      · simp [changes, h, hlen, Nat.add_comm]
      · simp [render, List.replicate_succ, hshape]
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem list4 {α : Type} (ls : List α) (h : ls.length=4) :
    ∃ a b c d, ls=[a,b,c,d] := by
  cases ls with
  | nil => simp at h
  | cons a ls =>
    cases ls with
    | nil => simp at h
    | cons b ls =>
      cases ls with
      | nil => simp at h
      | cons c ls =>
        cases ls with
        | nil => simp at h
        | cons d ls =>
          have hz : ls.length=0 := by simp only [List.length_cons] at h; omega
          rw [List.length_eq_zero_iff] at hz
          exact ⟨a,b,c,d,by rw [hz]⟩
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem list5 {α : Type} (ls : List α) (h : ls.length=5) :
    ∃ a b c d e, ls=[a,b,c,d,e] := by
  cases ls with
  | nil => simp at h
  | cons a ls =>
    obtain ⟨b,c,d,e,rfl⟩ := list4 ls (by simp only [List.length_cons] at h; omega)
    exact ⟨a,b,c,d,e,rfl⟩
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem shape4 (s : Bool) (xs : List Bool) (h : changes s xs=4) :
    ∃ a b c d e, xs = List.replicate a s ++ List.replicate (b+1) (!s) ++
      List.replicate (c+1) s ++ List.replicate (d+1) (!s) ++ List.replicate (e+1) s := by
  obtain ⟨a, ls, hl, he⟩ := change_shape s xs
  obtain ⟨b,c,d,e,rfl⟩ := list4 ls (hl.trans h)
  exact ⟨a,b,c,d,e,by simpa [render,List.append_assoc] using he⟩
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem shape5 (s : Bool) (xs : List Bool) (h : changes s xs=5) :
    ∃ a b c d e f, xs = List.replicate a s ++ List.replicate (b+1) (!s) ++
      List.replicate (c+1) s ++ List.replicate (d+1) (!s) ++ List.replicate (e+1) s ++
      List.replicate (f+1) (!s) := by
  obtain ⟨a, ls, hl, he⟩ := change_shape s xs
  obtain ⟨b,c,d,e,f,rfl⟩ := list5 ls (hl.trans h)
  exact ⟨a,b,c,d,e,f,by simpa [render,List.append_assoc] using he⟩
end SnakeCross45
end
section
namespace SnakeCross45
open SnakeCut SnakeOneCrossing SnakeCrossingCaps SnakeAllCrossings SnakeTwoCrossings SnakeTwoForest
def RunSide {V : Type} {e : Nat} (p : Fin (e+1) → Bool × V)
    (off len : Nat) (bound : off+len ≤ e) (side : Bool) : Prop :=
  ∀ i : Fin (len+1), (p (atRun off len bound i)).1=side
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem initial_run {V : Type} {e a : Nat} (p : Fin (e+1) → Bool × V)
    (bound : 0+a ≤ e) (R : List Bool)
    (shape : sideSequence p = List.replicate a (p 0).1 ++ R) :
    RunSide p 0 a bound (p 0).1 := by
  intro i
  cases j : i.val with
  | zero =>
    have eq : atRun 0 a bound i = 0 := Fin.ext (by simp [atRun,j])
    rw [eq]
  | succ k =>
    have small : k<a := by have := i.isLt; omega
    apply get_side p _ k (by simp [atRun,j])
    rw [shape, List.getElem?_append_left (by simpa), List.getElem?_replicate, if_pos small]
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem later_run {V : Type} {e off len : Nat} (p : Fin (e+1) → Bool × V)
    (bound : off+len ≤ e) (L R : List Bool) (side : Bool)
    (offset : L.length+1=off)
    (shape : sideSequence p = L ++ List.replicate (len+1) side ++ R) :
    RunSide p off len bound side := by
  intro i
  apply get_side p _ (L.length+i.val) (by simp [atRun]; omega)
  rw [shape,List.getElem?_append_left (by simp only [List.length_append,List.length_replicate]; omega),
    List.getElem?_append_right (by omega)]
  rw [show L.length+i.val-L.length=i.val by omega,List.getElem?_replicate,if_pos i.isLt]
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem interior_min {e a b c off : Nat} (p : Fin (e+1) → Bool × Word 6)
    (good : Ordered (productAdj (@wordAdj 6)) p) (s : Bool)
    (lb : off+a ≤ e) (mb : off+a+1+b ≤ e) (rb : (off+a+1)+b+1+c ≤ e)
    (l : RunSide p off a lb s) (m : RunSide p (off+a+1) b mb (!s))
    (r : RunSide p ((off+a+1)+b+1) c rb s) :
    2 ≤ b := by
  have rb' : RunSide p ((off+a+1)+b+1) c rb (!(!s)) := by simpa using r
  let i : Fin (a+1) := ⟨a,by omega⟩
  let j : Fin (b+1) := ⟨b,by omega⟩
  have left := (neighbor_runs p good lb mb s l m i 0).mpr ⟨rfl,rfl⟩
  have right := (neighbor_runs p good mb rb (!s) m rb' j 0).mpr ⟨rfl,rfl⟩
  have no := apart_runs p good lb rb (by omega) s l r i 0
  rw [left, ←right] at no
  have h := same_run p good mb (!s) m
  apply Decidable.byContradiction
  intro bad
  have cases : b=0 ∨ b=1 := by omega
  rcases cases with h0 | h1
  · have ij : (0 : Fin (b+1)) = j := Fin.ext (by simp [j,h0])
    exact no.1 (congrArg (fun t => (p (atRun (off+a+1) b mb t)).2) ij)
  · exact no.2 ((h.2 0 j).mpr (.inl (by simp [j,h1])))
end SnakeCross45
end
section
namespace SnakeCross3
open SnakeCut SnakeOneCrossing SnakeCrossingCaps SnakeAllCrossings SnakeTwoCrossings
open SnakeCross45 SnakeTwoForest
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem shape3 (s : Bool) (xs : List Bool) (h : changes s xs=3) :
    ∃ a b c d, xs = List.replicate a s ++ List.replicate (b+1) (!s) ++
      List.replicate (c+1) s ++ List.replicate (d+1) (!s) := by
  obtain ⟨a,ls,len,shape⟩ := change_shape s xs
  have len' : ls.length=3 := len.trans h
  obtain ⟨_,b,c,d,ls'⟩ := list4 (0::ls) (by simp [len'])
  have eq := (List.cons.inj ls').2
  subst ls
  exact ⟨a,b,c,d,by simpa [render,List.append_assoc] using shape⟩
set_option maxHeartbeats 600000000 in
theorem cut_order (axis : Fin 7) (w : Fin 52 → Word 7) (good : Ordered (@wordAdj 7) w) :
    Ordered (productAdj (@wordAdj 6)) (fun i => splitWord (swapWord axis (w i))) := by
  constructor
  · intro i j eq
    apply good.1
    have e := congrArg (@joinWord 6) eq
    simp only [join_split] at e
    simpa only [swapWord_invol] using congrArg (swapWord axis) e
  · intro i j
    exact (arbitrary_cut_adj axis (w i) (w j)).symm.trans (good.2 i j)
end SnakeCross3
end
section
namespace SnakeCross3Completion
open SnakeCut SnakeOneCrossing SnakeTwoForest SnakeCross45 SnakeTwoCrossings
  SnakeCrossingCaps SnakeAllCrossings SnakeForestCert
def Shape (axis : Fin 7) (w : Fin 52 → Word 7) (a b c d : Nat) : Prop :=
  let p : Fin 52 → Bool × Word 6 := fun i => splitWord (swapWord axis (w i))
  let s := (p 0).1
  sideSequence p = List.replicate a s ++ List.replicate (b+1) (!s) ++
    List.replicate (c+1) s ++ List.replicate (d+1) (!s)
structure WindowData (p : Fin 52 → Bool × Word 6) (a b c d : Nat) where
  total : a+b+c+d=48
  ha : 0+a≤51
  hb : 0+a+1+b≤51
  hc : 0+a+1+b+1+c≤51
  hd : 0+a+1+b+1+c+1+d≤51
  ra : RunSide p 0 a ha (p 0).1
  rb : RunSide p (0+a+1) b hb (!(p 0).1)
  rc : RunSide p (0+a+1+b+1) c hc (p 0).1
  rd : RunSide p (0+a+1+b+1+c+1) d hd (!(p 0).1)
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem windows (p : Fin 52 → Bool × Word 6) (a b c d : Nat)
    (shape : let s := (p 0).1
      sideSequence p = List.replicate a s ++ List.replicate (b+1) (!s) ++
        List.replicate (c+1) s ++ List.replicate (d+1) (!s)) : WindowData p a b c d := by
  let s := (p 0).1
  have shapeLen := congrArg List.length shape
  simp only [sideSequence,List.length_ofFn,List.length_append,List.length_replicate] at shapeLen
  have len : a+b+c+d=48 := by omega
  have ha : 0+a≤51 := by omega
  have hb : 0+a+1+b≤51 := by omega
  have hc : 0+a+1+b+1+c≤51 := by omega
  have hd : 0+a+1+b+1+c+1+d≤51 := by omega
  refine ⟨len,ha,hb,hc,hd,?_,?_,?_,?_⟩
  · exact initial_run p ha (List.replicate (b+1) (!s) ++ List.replicate (c+1) s ++
      List.replicate (d+1) (!s)) (by simpa only [List.append_assoc] using shape)
  · apply later_run p hb (List.replicate a s) (List.replicate (c+1) s ++ List.replicate (d+1) (!s)) (!s)
    · simp
    · simpa only [List.append_assoc] using shape
  · apply later_run p hc (List.replicate a s ++ List.replicate (b+1) (!s)) (List.replicate (d+1) (!s)) s
    · simp only [List.length_append,List.length_replicate]; omega
    · simpa only [List.append_assoc] using shape
  · apply later_run p hd (List.replicate a s ++ List.replicate (b+1) (!s) ++ List.replicate (c+1) s) [] (!s)
    · simp only [List.length_append,List.length_replicate]; omega
    · simpa only [List.append_assoc,List.append_nil] using shape
def SingletonBlocked : Prop :=
  ∀ (p : Fin 52 → Bool × Word 6) (ord : Ordered (productAdj (@wordAdj 6)) p)
    (s : Bool) (k : Nat) (short : k≤22)
    (hb : 0+0+1+k≤51) (hc : 0+0+1+k+1+26≤51)
    (hd : 0+0+1+k+1+26+1+(22-k)≤51),
    RunSide p 0 0 (by decide) s → RunSide p (0+0+1) k hb (!s) →
    RunSide p (0+0+1+k+1) 26 hc s → RunSide p (0+0+1+k+1+26+1) (22-k) hd (!s) → False
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
private theorem singleton_reverse (blocked : SingletonBlocked)
    (p : Fin 52 → Bool × Word 6) (ord : Ordered (productAdj (@wordAdj 6)) p)
    {a c : Nat} (data : WindowData p a 26 c 0) : False := by
  have total := data.total
  let s := (p 0).1
  let q : Fin 52 → Bool × Word 6 := fun i => p i.rev
  have hb : 0+0+1+c≤51 := by omega
  have hc : 0+0+1+c+1+26≤51 := by omega
  have hd : 0+0+1+c+1+26+1+(22-c)≤51 := by omega
  apply blocked q (reverse_ordered ord) (!s) c (by omega) hb hc hd
  · intro i
    have eq : (atRun 0 0 (by decide : 0+0≤51) i).rev =
        atRun (0+a+1+26+1+c+1) 0 data.hd i.rev := Fin.ext (by simp [atRun]; omega)
    simpa [q,eq] using data.rd i.rev
  · intro i
    have eq : (atRun (0+0+1) c hb i).rev =
        atRun (0+a+1+26+1) c data.hc i.rev := Fin.ext (by simp [atRun,Fin.val_rev]; omega)
    simpa [q,eq,s] using data.rc i.rev
  · intro i
    have eq : (atRun (0+0+1+c+1) 26 hc i).rev =
        atRun (0+a+1) 26 data.hb i.rev := Fin.ext (by simp [atRun,Fin.val_rev]; omega)
    simpa [q,eq] using data.rb i.rev
  · intro i
    let j : Fin (a+1) := ⟨22-c-i.val, by have := i.isLt; omega⟩
    have eq : (atRun (0+0+1+c+1+26+1) (22-c) hd i).rev =
        atRun 0 a data.ha j := Fin.ext (by simp [atRun,Fin.val_rev,j]; omega)
    simpa [q,eq,s] using data.ra j
def LowerTotalBlocked (edges : Nat) : Prop :=
  ∀ (axis : Fin 7) (w : Fin 52 → Word 7), Ordered (@wordAdj 7) w →
    ∀ a b c d, Shape axis w a b c d →
      a+c ≤ edges → b+d ≤ edges → (a+c=edges ∨ b+d=edges) → False
def BalancedBlocked : Prop :=
  ∀ (axis : Fin 7) (w : Fin 52 → Word 7), Ordered (@wordAdj 7) w →
    ∀ a b c d, Shape axis w a b c d →
      (a=13 ∧ c=13) ∨ (b=13 ∧ d=13) → False
def Partition26 : Prop := ∀ a c, a+c=26 → Separate (@wordAdj 6) a c →
  (a=0 ∧ c=26) ∨ (a=13 ∧ c=13) ∨ (a=26 ∧ c=0)
end SnakeCross3Completion
end
section
open SnakeCut SnakeOneCrossing SnakeTwoForest SnakeCross45 SnakeTwoCrossings SnakeCrossingCaps
open SnakeCross3Completion
namespace C3Banks
abbrev P := Fin 52 → Bool × Word 6
abbrev Good (p : P) := Ordered (productAdj (@wordAdj 6)) p
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem reverse_windows {p : P} {a b c d : Nat} (r : WindowData p a b c d) :
    WindowData (fun i => p i.rev) d c b a := by
  have total := r.total
  have ha : 0+d ≤ 51 := by omega
  have hb : 0+d+1+c ≤ 51 := by omega
  have hc : 0+d+1+c+1+b ≤ 51 := by omega
  have hd : 0+d+1+c+1+b+1+a ≤ 51 := by omega
  have start : (p (0 : Fin 52).rev).1 = !(p 0).1 := by
    have eq : (0 : Fin 52).rev = atRun (0+a+1+b+1+c+1) d r.hd (0 : Fin (d+1)).rev :=
      Fin.ext (by simp [atRun]; omega)
    rw [eq]
    exact r.rd _
  refine ⟨by omega,ha,hb,hc,hd,?_,?_,?_,?_⟩
  · intro i
    have eq : (atRun 0 d ha i).rev = atRun (0+a+1+b+1+c+1) d r.hd i.rev :=
      Fin.ext (by simp [atRun,Fin.val_rev]; omega)
    simpa only [eq,start] using r.rd i.rev
  · intro i
    have eq : (atRun (0+d+1) c hb i).rev = atRun (0+a+1+b+1) c r.hc i.rev :=
      Fin.ext (by simp [atRun,Fin.val_rev]; omega)
    simpa only [eq,start,Bool.not_not] using r.rc i.rev
  · intro i
    have eq : (atRun (0+d+1+c+1) b hc i).rev = atRun (0+a+1) b r.hb i.rev :=
      Fin.ext (by simp [atRun,Fin.val_rev]; omega)
    simpa only [eq,start] using r.rb i.rev
  · intro i
    have eq : (atRun (0+d+1+c+1+b+1) a hd i).rev = atRun 0 a r.ha i.rev :=
      Fin.ext (by simp [atRun,Fin.val_rev]; omega)
    simpa only [eq,start,Bool.not_not] using r.ra i.rev
def Ranked (n short : Nat) : Prop :=
  ∀ {a b c d : Nat} (p : P), Good p → WindowData p a b c d →
    a+c=n → min a c=short → (n=24 → min a c ≤ min b d) → False
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem lower {n : Nat} (hn : n=24 ∨ n=25)
    (all : ∀ i, i ≤ 12 → Ranked n i) : LowerTotalBlocked n := by
  intro axis w good a b c d shape ac bd hit
  let p : P := fun i => splitWord (swapWord axis (w i))
  have g : Good p := SnakeCross3.cut_order axis w good
  have r : WindowData p a b c d := windows p a b c d shape
  have len := r.total
  by_cases dir : a+c=n ∧ (n=24 → min a c ≤ min b d)
  · exact all (min a c) (by omega) p g r dir.1 rfl dir.2
  · exact all (min d b) (by omega) _ (reverse_ordered g) (reverse_windows r)
      (by omega) rfl (by omega)
end C3Banks
namespace SnakeCross3LowerCoverage
def RankedHeavy24Exclusion (short : Nat) : Prop :=
  ∀ {a b c d : Nat} (p : Fin 52 → Bool × Word 6)
    (ordered : Ordered (productAdj (@wordAdj 6)) p) (data : WindowData p a b c d),
    a+c=24 → min a c=short → min a c ≤ min b d → False
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem lower24_of_ranked (bank : ∀ i, i ≤ 12 → RankedHeavy24Exclusion i) :
    LowerTotalBlocked 24 := by
  apply C3Banks.lower (Or.inl rfl)
  intro i hi a b c d p g r e k rank
  exact bank i hi p g r e k (rank rfl)
end SnakeCross3LowerCoverage
namespace C3Banks
def Heavy25Exclusion (i : Nat) : Prop :=
  ∀ {a b c d : Nat} (p : P), Good p → WindowData p a b c d →
    a+c=25 → min a c=i → False
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem lower25_of_ranked (bank : ∀ i, i ≤ 12 → Heavy25Exclusion i) :
    LowerTotalBlocked 25 := by
  apply lower (Or.inr rfl)
  intro i hi a b c d p g r e k _
  exact bank i hi p g r e k
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem rank5_of_no_pair (no : Separate (@wordAdj 6) 20 5 → False) :
    Heavy25Exclusion 5 := by
  intro a b c d p g r e k
  have pair : Separate (@wordAdj 6) a c :=
    ⟨_,_,same_run p g r.ha _ r.ra, same_run p g r.hc _ r.rc,
      apart_runs p g r.ha r.hc (by omega) _ r.ra r.rc⟩
  have cases : (a=20 ∧ c=5) ∨ (a=5 ∧ c=20) := by omega
  rcases cases with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact no pair
  · exact (SnakeForestCert.separated_symmetric pair).elim no
end C3Banks
end
section
namespace SnakeFixedPort
open SnakeCenterExtend SPP SnakePairSecond SnakePairPrunedFirst
  SnakePairUnfoldedRight SnakePairTail SPL
def reaches (c : Config) (target : Nat) : Nat → Nat → Nat → Bool
  | 0,x,_ => x == target
  | k+1,x,p =>
    if p.testBit target && permit c (k+1) x p then
      (nextRight c x p).any (fun t => reaches c target k t.1 t.2)
    else false
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem reaches_sound {x free : Nat} {xs : List Nat} (path : Tail x free xs) :
    reaches cfg (xs.getLastD x) xs.length x free = true := by
  induction path with
  | nil => simp [reaches]
  | @cons x p z l i bound hx step good rest ih =>
    have ok := stays (Tail.cons i bound hx step good rest) good (sel:=0) (used:=0)
    change permit cfg (l.length+1) x p=true at ok
    have hasTarget := (good.2.1 _ (last_mem_head z l)).2
    simp only [List.length_cons,reaches,ok,if_true,List.getLastD_cons,hasTarget,Bool.true_and]
    apply List.any_eq_true.mpr
    refine ⟨(z,trim x p),?_,ih⟩
    apply List.mem_filterMap.mpr
    refine ⟨i,List.mem_range.mpr bound,?_⟩
    simp [step.symm,trim,(good.2.1 z (by simp)).2]
def portReject (len mask x y : Nat) : Bool :=
  !reaches l6 y len x ((l6.all ^^^ mask) ||| oneBit y)
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem port_exclusion {len mask x y : Nat} {xs : List Nat}
    (fixed : portReject len mask x y=true) (size : xs.length=len) (last : xs.getLastD x=y)
    (hx : x<64) (route : InducedSuffix x xs) (nd : xs.Nodup)
    (fit : ∀ v ∈ xs, v<64 ∧ (((cfg.all ^^^ mask) ||| oneBit y).testBit v=true)) : False := by
  have tr := suffix_has_trace hx route nd fit
  have yes := reaches_sound tr
  rw [last,size] at yes
  change reaches (configure 6) y len x (((configure 6).all ^^^ mask) ||| oneBit y) = true at yes
  rw [configure6_exact] at yes
  unfold portReject at fixed
  rw [yes] at fixed
  cases fixed
end SnakeFixedPort
end
section
namespace SnakeFixedPortFast
open SnakeInteriorFast SFS SnakePairParity SPP SnakePairSecond
  SnakePairUnfoldedRight SnakePairTail SPL SnakePairPrunedFirst
def guard (c : Config) (target r x p : Nat) : Bool :=
  p.testBit target && parityBudget c x p r &&
    (if r % 4 = 0 then enoughFast c r (oneBit x ||| p) else true)
def reaches (c : Config) (target : Nat) : Nat → Nat → Nat → Bool
  | 0,x,_ => x == target
  | k+1,x,p =>
    if guard c target (k+1) x p then
      (nextRight c x p).any (fun t => reaches c target k t.1 t.2)
    else false
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem reaches_sound {x free : Nat} {xs : List Nat} (path : Tail x free xs)
    (ind : InducedSuffix x xs) (nd : (x::xs).Nodup) :
    reaches cfg (xs.getLastD x) xs.length x free = true := by
  induction path with
  | nil => simp [reaches]
  | @cons x p z l i bound hx step good rest ih =>
    have ok := budget_sound x p (z::l) good.1 good.2.1 good.2.2
    have hasTarget := (good.2.1 _ (SnakeCenterExtend.last_mem_head z l)).2
    let o : OtherPath (z::l).length := ⟨x,z::l,rfl,ind,nd⟩
    have fit : Fits o (oneBit x ||| p) := by
      intro v hv
      change v ∈ x::z::l at hv
      rcases List.mem_cons.mp hv with e | h
      · subst v
        exact ⟨hx,by simp [Nat.testBit_or,oneBitTest]⟩
      · obtain ⟨hv,hb⟩ := good.2.1 v h
        exact ⟨hv,by simp [Nat.testBit_or,hb]⟩
    have interior := enoughFast_sound o fit
    change parityBudget cfg x p (l.length+1)=true at ok
    have gd : guard cfg (l.getLastD z) (l.length+1) x p = true := by
      simp only [guard,hasTarget,ok,Bool.and_self,Bool.true_and]
      split
      · exact interior
      · rfl
    simp only [List.length_cons,reaches,List.getLastD_cons,gd,if_true]
    apply List.any_eq_true.mpr
    refine ⟨(z,trim x p),?_,ih ind.2.2 (List.nodup_cons.mp nd).2⟩
    apply List.mem_filterMap.mpr
    exact ⟨i,List.mem_range.mpr bound,by simp [step.symm,trim,(good.2.1 z (by simp)).2]⟩
def portReject (len mask x y : Nat) : Bool :=
  !reaches l6 y len x ((l6.all ^^^ mask) ||| oneBit y)
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem port_exclusion {len mask x y : Nat} {xs : List Nat}
    (fixed : portReject len mask x y=true) (size : xs.length=len) (last : xs.getLastD x=y)
    (hx : x<64) (route : InducedSuffix x xs) (nd : (x::xs).Nodup)
    (fit : ∀ v ∈ xs, v<64 ∧ (((cfg.all ^^^ mask) ||| oneBit y).testBit v=true)) : False := by
  have tr := suffix_has_trace hx route (List.nodup_cons.mp nd).2 fit
  have yes := reaches_sound tr route nd
  rw [last,size] at yes
  change reaches (configure 6) y len x (((configure 6).all ^^^ mask) ||| oneBit y) = true at yes
  rw [configure6_exact] at yes
  unfold portReject at fixed
  rw [yes] at fixed
  cases fixed
end SnakeFixedPortFast
end
section
namespace SnakeCross3Ports
open SFS SFE SPP SnakePairParity
  SnakePairSecond SnakePairTail SnakePairPrunedFirst SPL SnakePairUnfoldedRight
  SnakeInteriorFast SnakePairFastSecond LeftToSolvePilot
def unroot (c : Config) (a x : Nat) := a &&& (c.all ^^^ oneBit x)
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem unroot_fit {r a : Nat} (o : OtherPath r) (h : Fits o a) :
    ∀ v ∈ o.suffix, v < 64 ∧ (unroot cfg a o.root).testBit v = true := by
  intro v hv
  obtain ⟨bd,hit⟩ := h v (by simp [hv])
  have miss : (oneBit o.root).testBit v = false := by
    rw [oneBitTest]
    exact decide_eq_false (fun eq => (List.nodup_cons.mp o.nodup).1 (eq ▸ hv))
  have inside : cfg.all.testBit v = true := by
    change (2^64-1).testBit v=true
    rw [Nat.testBit_two_pow_sub_one]
    exact decide_eq_true bd
  exact ⟨bd,by simp [unroot,Nat.testBit_and,Nat.testBit_xor,hit,inside,miss]⟩
def paired (c : Config) (target root r : Nat) : Nat → Nat → Nat → Nat → Bool
  | 0,x,_,av =>
    x == target && av.testBit root && enoughFast c r av && safeSecondOn c r root (unroot c av root)
  | k+1,x,p,av =>
    if SnakeFixedPortFast.guard c target (k+1) x p then
      (nextRight c x p).any (fun t => paired c target root r k t.1 t.2 (xS c t.1 av))
    else false
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem paired_sound {r x p av : Nat} {xs : List Nat} (path : Tail x p xs)
    (ind : InducedSuffix x xs) (nd : (x::xs).Nodup) (o : OtherPath r)
    (fit : Fits o av)
    (apart : ∀ u ∈ xs, ∀ v ∈ o.root::o.suffix, v ≠ u ∧ singleFlip 6 u v = false) :
    paired cfg (xs.getLastD x) o.root r xs.length x p av = true := by
  induction path generalizing av with
  | nil =>
    have hr := fit o.root (by simp)
    have dest := enoughFast_sound o fit
    have yes := safeSecond_accepts_induced hr.1 o.induced (List.nodup_cons.mp o.nodup).2 (unroot_fit o fit)
    simp only [List.getLastD_nil,List.length_nil,paired,BEq.rfl,hr.2,dest,Bool.and_self,Bool.true_and]
    rw [SnakePairFastSecond.on_cfg]
    rw [o.length] at yes
    exact yes
  | @cons x p z l i bound hx step good rest ih =>
    have ok := budget_sound x p (z::l) good.1 good.2.1 good.2.2
    have hasTarget := (good.2.1 _ (SnakeCenterExtend.last_mem_head z l)).2
    let k : OtherPath (z::l).length := ⟨x,z::l,rfl,ind,nd⟩
    have ff : Fits k (oneBit x ||| p) := by
      intro v hv
      change v ∈ x::z::l at hv
      rcases List.mem_cons.mp hv with e | h
      · subst v
        exact ⟨hx,by simp [Nat.testBit_or,oneBitTest]⟩
      · obtain ⟨hv,hb⟩ := good.2.1 v h
        exact ⟨hv,by simp [Nat.testBit_or,hb]⟩
    have interior := enoughFast_sound k ff
    change parityBudget cfg x p (l.length+1)=true at ok
    have gd : SnakeFixedPortFast.guard cfg (l.getLastD z) (l.length+1) x p = true := by
      simp only [SnakeFixedPortFast.guard,hasTarget,ok,Bool.and_self,Bool.true_and]
      split
      · exact interior
      · rfl
    have newFit : Fits o (xS cfg z av) := by
      intro v hv
      obtain ⟨bd,bit⟩ := fit v hv
      obtain ⟨ne,noadj⟩ := apart z (by simp) v hv
      exact ⟨bd,excludeSite_preserves (good.2.1 z (by simp)).1 bd bit ne noadj⟩
    simp only [List.length_cons,paired,List.getLastD_cons,gd,if_true]
    apply List.any_eq_true.mpr
    refine ⟨(z,trim x p),?_,ih ind.2.2 (List.nodup_cons.mp nd).2 newFit
      (fun u hu => apart u (by simp [hu]))⟩
    apply List.mem_filterMap.mpr
    exact ⟨i,List.mem_range.mpr bound,by simp [step.symm,trim,(good.2.1 z (by simp)).2]⟩
def unblocked (c : Config) (occupied ports : Nat) := (c.all ^^^ occupied) ||| ports
def passes (m x y z k : Nat) : Bool :=
  paired l6 y z (22-k) k x
    (unroot l6 (unblocked l6 m (oneBit y)) x)
    (xS l6 x (unblocked l6 m (oneBit z)))
def excludes (m x y z : Nat) : Bool :=
  (List.range 23).all (fun k => !passes m x y z k)
end SnakeCross3Ports
end
section
namespace SnakeCross3Ports
open SFS SPP SnakePairParity SnakePairSecond SnakePairTail
  SPL LeftToSolvePilot
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem allowed {m port v : Nat} (bound : v < 64)
    (h : m.testBit v = false ∨ v = port) :
    (unblocked cfg m (oneBit port)).testBit v = true := by
  have pos : cfg.all.testBit v = true := by
    change (2^64-1).testBit v = true
    rw [Nat.testBit_two_pow_sub_one]
    exact decide_eq_true bound
  simp only [unblocked,Nat.testBit_or,Nat.testBit_xor,pos,oneBitTest]
  rcases h with h | rfl <;> simp [*]
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem passes_sound {m k : Nat} (a : OtherPath k) (b : OtherPath (22-k))
    (allowedA : ∀ v ∈ a.suffix, v < 64 ∧
      (m.testBit v = false ∨ v = a.suffix.getLastD a.root))
    (allowedB : ∀ v ∈ b.root::b.suffix, v < 64 ∧
      (m.testBit v = false ∨ v = b.root))
    (rootBound : a.root < 64)
    (apart : ∀ u ∈ a.root::a.suffix, ∀ v ∈ b.root::b.suffix,
      v ≠ u ∧ singleFlip 6 u v = false) :
    passes m a.root (a.suffix.getLastD a.root) b.root k = true := by
  let av := unblocked cfg m (oneBit (a.suffix.getLastD a.root))
  have fit : ∀ v ∈ a.suffix, v < 64 ∧ (unroot cfg av a.root).testBit v = true := by
    intro v hv
    obtain ⟨bd,good⟩ := allowedA v hv
    have hit := allowed bd good
    have miss : (oneBit a.root).testBit v = false := by
      rw [oneBitTest]
      exact decide_eq_false (fun eq => (List.nodup_cons.mp a.nodup).1 (eq ▸ hv))
    have pos : cfg.all.testBit v = true := by
      change (2^64-1).testBit v = true
      rw [Nat.testBit_two_pow_sub_one]
      exact decide_eq_true bd
    have hit' : av.testBit v = true := hit
    exact ⟨bd,by simp only [unroot,Nat.testBit_and,Nat.testBit_xor,hit',pos,miss]; decide⟩
  have path := suffix_has_trace rootBound a.induced (List.nodup_cons.mp a.nodup).2 fit
  have host : Fits b (xS cfg a.root (unblocked cfg m (oneBit b.root))) := by
    intro v hv
    obtain ⟨bd,good⟩ := allowedB v hv
    obtain ⟨neq,noadj⟩ := apart a.root (by simp) v hv
    exact ⟨bd,excludeSite_preserves rootBound bd (allowed bd good) neq noadj⟩
  have val := paired_sound path a.induced a.nodup b host (fun u hu => apart u (by simp [hu]))
  rw [a.length] at val
  simp only [av] at val
  rw [show cfg = l6 from configure6_exact] at val
  simpa only [passes] using val
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem portColor {x : Nat} {xs : List Nat} (route : InducedSuffix x xs)
    (boundX : x < 64) (boundY : ∀ y ∈ xs, y < 64) :
    color (xs.getLastD x) = if xs.length % 2 = 0 then color x else !(color x) := by
  induction xs generalizing x with
  | nil => simp
  | cons y ys ih =>
    have byy := boundY y (by simp)
    have f : color y = !(color x) := (induced_alternates route boundX boundY).1
    have tail := ih route.2.2 byy (fun v hv => boundY v (by simp [hv]))
    rw [List.getLastD_cons,tail]
    by_cases even : ys.length % 2 = 0
    · have odd : (y::ys).length % 2 ≠ 0 := by simp only [List.length_cons]; omega
      simp [even,f] <;> omega
    · have even' : (y::ys).length % 2 = 0 := by simp only [List.length_cons]; omega
      simp [even,f] <;> omega
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem actualPortOdd {k : Nat} (a : OtherPath k) (start : a.root=25)
    (finish : a.suffix.getLastD a.root=0 ∨ a.suffix.getLastD a.root=10)
    (bound : ∀ v ∈ a.suffix, v<64) : k % 2 = 1 := by
  have p := portColor a.induced (by simp [start]) bound
  rw [a.length] at p
  have root : color a.root = true := start ▸ (by decide +kernel : color 25 = true)
  have last : color (a.suffix.getLastD a.root) = false := by
    rcases finish with h | h
    · rw [h]
      decide +kernel
    · rw [h]
      decide +kernel
  simp only [root,last,Bool.not_true] at p
  by_cases even : k%2=0
  · simp [even] at p
  · omega
end SnakeCross3Ports
end
section
namespace SnakeCross3PortColor
open SnakeCut SnakeOneCrossing SnakePairPacking SnakePairRoute SnakePairTail
  SnakePairParity SnakeForestJointBudget LeftToSolvePilot
def farSites (mask x y z : Nat) (wanted : Bool) : List Nat :=
  (List.range 64).filter fun v =>
    !mask.testBit v && !singleFlip 6 x v && !singleFlip 6 y v && !singleFlip 6 z v &&
      (color v == wanted)
def colorNeed (start edges : Nat) (wanted : Bool) : Nat :=
  if color start = wanted then edges/2+1 else (edges+1)/2
def colorCapacity (mask x y z remainingTail : Nat) (wanted : Bool) : Nat :=
  (farSites mask x y z wanted).length + 2 +
    (if remainingTail > 0 then 1 else (color z == wanted).toNat)
def splitFits (mask x y z interior tail : Nat) : Bool :=
  [false,true].all fun c => decide (colorNeed x interior c + colorNeed z tail c ≤
    colorCapacity mask x y z tail c)
def occupied {k : Nat} (w : Fin (k+1) → Word 6) := pack (w 0) :: (q7Segment w 0 k).map pack
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem occ_mem {k : Nat} (w : Fin (k+1) → Word 6) {v : Nat}
    (h : v ∈ occupied w) : ∃ i, v = pack (w i) := by
  rcases List.mem_cons.mp h with e | t
  · exact ⟨0,e⟩
  · obtain ⟨i,_,e⟩ := numeric_member w t
    exact ⟨i,e⟩
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
private theorem occupied_nodup {k : Nat} (w : Fin (k+1) → Word 6)
    (ord : Ordered (@wordAdj 6) w) : (occupied w).Nodup := by
  apply List.nodup_cons.mpr
  refine ⟨?_,numeric_segment_nodup ord k 0 (by omega)⟩
  intro repeat'
  obtain ⟨i,positive,eq⟩ := numeric_member w repeat'
  have equal := congrArg Fin.val (ord.1 (pack_injective eq))
  change 0=i.val at equal
  omega
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
private theorem occupied_color {k : Nat} (w : Fin (k+1) → Word 6)
    (ord : Ordered (@wordAdj 6) w) (wanted : Bool) :
    countColor wanted ((occupied w).map color) = colorNeed (pack (w 0)) k wanted := by
  have tail : InducedSuffix (pack (w 0)) ((q7Segment w 0 k).map pack) := by
    apply packed_suffix
    simpa [getW] using ordered_segment ord k 0 (by omega)
  have alt := induced_alternates tail (pack_lt _) (fun v mem => by
    obtain ⟨i,_,rfl⟩ := numeric_member w mem
    exact pack_lt (w i))
  obtain ⟨other,own⟩ := colorBudget _ _ alt
  have size : (((q7Segment w 0 k).map pack).map color).length = k := by simp [q7Segment]
  rw [size] at other own
  change (if color (pack (w 0)) = wanted then 1 else 0) +
    countColor wanted (((q7Segment w 0 k).map pack).map color) = _
  by_cases same : color (pack (w 0)) = wanted
  · rw [←same,own]
    simp [colorNeed,Nat.add_comm]
  · have away : wanted = !color (pack (w 0)) := by
      revert same
      cases wanted <;> cases color (pack (w 0)) <;> simp
    rw [away,other]
    simp [colorNeed]
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
private theorem adjacent_color {u v : Word 6} (edge : wordAdj u v) :
    color (pack v) = !color (pack u) := by
  rw [color_lookup ⟨pack v, pack_lt v⟩, color_lookup ⟨pack u, pack_lt u⟩]
  exact singleFlip_changesParity ((packAdj u v).mpr edge)
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
private theorem pair_count {u v : Word 6} (edge : wordAdj u v) (wanted : Bool) :
    (([pack u,pack v]).filter (fun s => color s == wanted)).length = 1 := by
  rw [←count_filtered]
  simp only [List.map_cons,List.map_nil]
  rw [adjacent_color edge]
  cases color (pack u) <;> cases wanted <;> decide
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
private theorem far_mem {mask x y z v : Nat} {wanted : Bool}
    (bound : v<64) (free : mask.testBit v=false)
    (xAway : singleFlip 6 x v=false) (yAway : singleFlip 6 y v=false)
    (zAway : singleFlip 6 z v=false) (colored : color v == wanted) :
    v ∈ farSites mask x y z wanted := by
  simp [farSites,bound,free,xAway,yAway,zAway,colored]
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
private theorem packed_not_adj {u v : Word 6} (separate : ¬ wordAdj u v) :
    singleFlip 6 (pack u) (pack v) = false :=
  Bool.eq_false_iff.mpr (fun h => separate ((packAdj u v).mp h))
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem split_fits_of_words {m k r : Nat} (mk : 2 ≤ k)
    (a : Fin (k+1) → Word 6) (b : Fin (r+1) → Word 6)
    (oa : Ordered (@wordAdj 6) a) (ob : Ordered (@wordAdj 6) b)
    (avoidA : ∀ i, i.val ≠ 0 → i.val ≠ k → m.testBit (pack (a i)) = false)
    (avoidB : ∀ i, i.val ≠ 0 → m.testBit (pack (b i)) = false)
    (apart : ∀ i j, a i ≠ b j ∧ ¬ wordAdj (a i) (b j)) :
    splitFits m (pack (a 0)) (pack (a (Fin.last k))) (pack (b 0)) k r = true := by
  apply List.all_eq_true.mpr
  intro wanted _
  rw [decide_eq_true_eq]
  let x := pack (a 0)
  let y := pack (a (Fin.last k))
  let z := pack (b 0)
  let first : Fin (k+1) := ⟨1,by omega⟩
  let prior : Fin (k+1) := ⟨k-1,by omega⟩
  let leftPorts := [x,pack (a first)]
  let rightPorts := [y,pack (a prior)]
  let tailPort := if hr : 0<r then [z,pack (b ⟨1,by omega⟩)] else [z]
  let slots := farSites m x y z wanted ++
    ((leftPorts ++ rightPorts ++ tailPort).filter fun v => color v == wanted)
  have lu := pair_count ((oa.2 0 first).mpr (Or.inl rfl)) wanted
  have ru := pair_count ((oa.2 (Fin.last k) prior).mpr (Or.inr (by
    change k-1+1=k
    omega))) wanted
  change (leftPorts.filter (fun v => color v == wanted)).length = 1 at lu
  change (rightPorts.filter (fun v => color v == wanted)).length = 1 at ru
  have tu : (tailPort.filter (fun v => color v == wanted)).length =
      if r>0 then 1 else (color z == wanted).toNat := by
    by_cases h : r>0
    · have p := pair_count ((ob.2 0 ⟨1,by omega⟩).mpr (Or.inl rfl)) wanted
      simpa only [tailPort,dif_pos h,if_pos h,z] using p
    · simp only [tailPort,dif_neg h,if_neg h,List.filter_cons,List.filter_nil]; cases e : (color z == wanted) <;> simp
  have nd : (occupied a ++ occupied b).Nodup := by
    refine List.nodup_append.mpr ⟨occupied_nodup a oa, occupied_nodup b ob, ?_⟩
    intro u hu v hv eq
    obtain ⟨i,rfl⟩ := occ_mem a hu
    obtain ⟨j,rfl⟩ := occ_mem b hv
    exact (apart i j).1 (pack_injective eq)
  have bound : ((occupied a ++ occupied b).filter (fun v => color v == wanted)).length ≤ slots.length := by
    apply List.Nodup.length_le_of_subset (nd.filter _)
    intro v hv
    obtain ⟨mem,col⟩ := List.mem_filter.mp hv
    apply List.mem_append.mpr
    by_cases near : v ∈ leftPorts ++ rightPorts ++ tailPort
    · exact .inr (List.mem_filter.mpr ⟨near,col⟩)
    left
    rcases List.mem_append.mp mem with ma|mb
    · obtain ⟨i,rfl⟩ := occ_mem a ma
      have not0 : i.val ≠ 0 := fun h => near (by rw [show i=0 from Fin.ext h]; simp [leftPorts,x])
      have not1 : i.val ≠ 1 := fun h => near (by rw [show i=first from Fin.ext h]; simp [leftPorts])
      have notk : i.val ≠ k := fun h => near (by rw [show i=Fin.last k from Fin.ext h]; simp [rightPorts,y])
      have notp : i.val ≠ k-1 := fun h => near (by rw [show i=prior from Fin.ext h]; simp [rightPorts])
      exact far_mem (pack_lt _) (avoidA i not0 notk)
        (packed_not_adj (fun h => by have := (oa.2 0 i).mp h; simp at this; omega))
        (packed_not_adj (fun h => by have := (oa.2 (Fin.last k) i).mp h; simp at this; omega))
        (packed_not_adj (fun h => (apart i 0).2 (wordAdj_sym 6 h))) col
    · obtain ⟨j,rfl⟩ := occ_mem b mb
      have not0 : j.val ≠ 0 := by
        intro h
        apply near
        rw [show j=0 from Fin.ext h]
        simp [tailPort,z]; split <;> simp
      have not1 : j.val ≠ 1 := by
        intro h
        have hr : r>0 := by omega
        apply near
        rw [show j=⟨1,by omega⟩ from Fin.ext h]
        simp [tailPort,hr]
      exact far_mem (pack_lt _) (avoidB j not0)
        (packed_not_adj (apart 0 j).2) (packed_not_adj (apart (Fin.last k) j).2)
        (packed_not_adj (fun h => by have := (ob.2 0 j).mp h; simp at this; omega)) col
  rw [← count_filtered,count_append_color,occupied_color a oa,occupied_color b ob] at bound
  simp only [slots,List.filter_append,List.length_append,lu,ru,tu] at bound
  simpa [colorCapacity,x,y,z,Nat.add_assoc] using bound
end SnakeCross3PortColor
namespace SnakeCross3PortColor
open SnakeCut SnakeOneCrossing SnakePairPacking SnakePairRoute SnakePairTail SnakePairParity
  LeftToSolvePilot
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem endParity {k : Nat} (hk : 0<k) (a : Fin (k+1) → Word 6)
    (oa : Ordered (@wordAdj 6) a) :
    color (pack (a (Fin.last k))) = if k%2=0 then color (pack (a 0)) else !color (pack (a 0)) := by
  have tail : InducedSuffix (pack (a 0)) ((q7Segment a 0 k).map pack) := by
    apply packed_suffix
    simpa [getW] using ordered_segment oa k 0 (by omega)
  have h := SnakeCross3Ports.portColor tail (pack_lt _) (fun v mem => by
    obtain ⟨i,_,rfl⟩ := numeric_member a mem
    exact pack_lt (a i))
  have length : (q7Segment a 0 k).length = k := by simp [q7Segment]
  have last : (q7Segment a 0 k).getLastD (a 0) = a (Fin.last k) := by
    rw [List.getLastD_eq_getLast?,List.getLast?_eq_getElem?,List.getElem?_eq_getElem (by omega)]
    simp only [Option.getD_some,q7Segment,List.getElem_ofFn,getW]
    rw [dif_pos (by simp; omega)]
    congr 1
    apply Fin.ext
    simp; omega
  rw [List.getLastD_map,last,List.length_map,length] at h
  exact h
def LightExcluded (short total m x y z : Nat) : Prop :=
  ∀ k, k ≤ total → 2 ≤ k → short ≤ min k (total-k) →
  ∀ (a : Fin (k+1) → Word 6) (b : Fin (total-k+1) → Word 6),
    Ordered (@wordAdj 6) a → Ordered (@wordAdj 6) b →
    pack (a 0)=x → pack (a (Fin.last k))=y → pack (b 0)=z →
    (∀ i, i.val ≠ 0 → i.val ≠ k → m.testBit (pack (a i)) = false) →
    (∀ i, i.val ≠ 0 → m.testBit (pack (b i)) = false) →
    (∀ i j, a i ≠ b j ∧ ¬ wordAdj (a i) (b j)) → False
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem row168 : LightExcluded 5 24 9683467679614196289 0 44 54 := by
  intro k hk mk rank a b oa ob hx hy hz ha hb apart
  have parity := endParity (by omega : 0 < k) a oa
  have bound := List.all_eq_true.mp (split_fits_of_words mk a b oa ob ha hb apart) true (by simp)
  rw [hx,hy] at parity
  rw [hx,hy,hz] at bound
  have odd : k%2 ≠ 0 := by
    intro e
    rw [if_pos e] at parity
    exact (by decide : color 44 ≠ color 0) parity
  have hr : 24-k>0 := by omega
  have sites : (farSites 9683467679614196289 0 44 54 true).length = 9 := by decide +kernel
  simp only [decide_eq_true_eq,colorCapacity,if_pos hr,sites,colorNeed,if_neg (by decide : color 0 ≠ true),
    if_neg (by decide : color 54 ≠ true)] at bound
  omega
end SnakeCross3PortColor
end
section
namespace C3Rows
open SnakeCut SnakeOneCrossing SnakeTwoForest SnakeCross45 SnakeTwoCrossings
  SnakeCrossingCaps SnakeCross3Completion SnakeCross3PortColor SnakePairPacking
  SnakeJointNormal SnakePairFirst SnakePairLink SnakePairRoute SnakeForestCert
  SFE SPL SPP C3Banks
def masks (n s : Nat) : List Nat :=
  eM l6 s n (n-s) (starting l6) (startAvailable l6)
def Support {a c : Nat} (H : Separate (@wordAdj 6) a c) (f : Word 6 → Word 6) (m : Nat) :=
  ∀ v, m.testBit (pack v) = true ↔
    (∃ i, v = f (H.left i)) ∨ (∃ j, v = f (H.right j))
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
private theorem occurs {k : Nat} (p : Fin (k+1) → Word 6) (v : Word 6) :
    pack v ∈ occupied p ↔ ∃ i, v = p i := by
  constructor
  · intro h
    obtain ⟨i,e⟩ := occ_mem p h
    exact ⟨i,pack_injective e⟩
  · rintro ⟨i,rfl⟩
    by_cases h : i.val=0
    · rw [show i=0 from Fin.ext h]; exact List.mem_cons_self
    apply List.mem_cons_of_mem
    apply List.mem_map.mpr
    refine ⟨p i, List.mem_ofFn.mpr ⟨⟨i.val-1,by omega⟩,?_⟩,rfl⟩
    simp only [getW]
    rw [dif_pos (by omega)]
    congr 1
    exact Fin.ext (by simp; omega)
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
private theorem normalized {a c n : Nat} (H : Separate (@wordAdj 6) a c) (sum : a+c=n) :
    ∃ f m, Isometry f ∧ Support H f m ∧ m ∈ masks n (min a c) := by
  rcases Nat.le_total c a with h|h
  · obtain ⟨f,ad,inj,mem⟩ := C3Geometry.cover_separate H sum
    refine ⟨f,drawn (occupied (f ∘ H.left) ++ occupied (f ∘ H.right)),⟨inj,ad⟩,?_,?_⟩
    · intro v; rw [drawn_spec,List.mem_append,occurs,occurs]; rfl
    · unfold masks; rw [Nat.min_eq_right h,show n-c=a by omega]; exact mem
  · let R : Separate (@wordAdj 6) c a :=
      ⟨H.right,H.left,H.rightOrdered,H.leftOrdered,fun i j =>
        ⟨(H.apart j i).1.symm,fun e => (H.apart j i).2 (wordAdj_sym 6 e)⟩⟩
    obtain ⟨f,ad,inj,mem⟩ := C3Geometry.cover_separate R (by omega : c+a=n)
    refine ⟨f,drawn (occupied (f ∘ H.right) ++ occupied (f ∘ H.left)),⟨inj,ad⟩,?_,?_⟩
    · intro v; rw [drawn_spec,List.mem_append,occurs,occurs,or_comm]; rfl
    · unfold masks; rw [Nat.min_eq_left h,show n-a=c by omega]; exact mem
def Marked (n s m x y z : Nat) : Prop :=
  ∃ (a c : Nat) (H : Separate (@wordAdj 6) a c) (f : Word 6 → Word 6),
    a+c=n ∧ min a c=s ∧ 2 ≤ c ∧ Isometry f ∧ Support H f m ∧
    pack (f (H.left (Fin.last a)))=x ∧ pack (f (H.right 0))=y ∧
    pack (f (H.right (Fin.last c)))=z
def Rows (n s : Nat) : Prop :=
  ∀ m ∈ masks n s, ∀ x y z, Marked n s m x y z →
    LightExcluded (if n=24 then s else 0) (48-n) m x y z
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
private theorem moved {k : Nat} {p : Fin (k+1) → Word 6} {f : Word 6 → Word 6}
    (iso : Isometry f) (h : Ordered (@wordAdj 6) p) : Ordered (@wordAdj 6) (f ∘ p) :=
  ⟨fun _ _ e => h.1 (iso.1 e),fun i j => (iso.2 _ _).trans (h.2 i j)⟩
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
private theorem useLight {s t m x y z k r : Nat} (cut : LightExcluded s t m x y z)
    (sum : k+r=t) (mk : 2 ≤ k) (rank : s ≤ min k r)
    (a : Fin (k+1) → Word 6) (b : Fin (r+1) → Word 6)
    (oa : Ordered (@wordAdj 6) a) (ob : Ordered (@wordAdj 6) b)
    (hx : pack (a 0)=x) (hy : pack (a (Fin.last k))=y) (hz : pack (b 0)=z)
    (ha : ∀ i, i.val ≠ 0 → i.val ≠ k → m.testBit (pack (a i)) = false)
    (hb : ∀ i, i.val ≠ 0 → m.testBit (pack (b i)) = false)
    (apart : ∀ i j, a i ≠ b j ∧ ¬ wordAdj (a i) (b j)) : False := by
  have e : r=t-k := by omega
  subst r
  exact cut k (by omega) mk rank a b oa ob hx hy hz ha hb apart
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem ranked_of_rows {n s : Nat} (rows : Rows n s) : Ranked n s := by
  intro a b c d p g r budget rank tie
  have total := r.total
  have mb := interior_min p g (p 0).1 r.ha r.hb r.hc r.ra r.rb r.rc
  have mc := interior_min p g (!(p 0).1) r.hb r.hc r.hd r.rb (by simpa using r.rc) r.rd
  let H : Separate (@wordAdj 6) a c :=
    ⟨_,_,same_run p g r.ha _ r.ra,same_run p g r.hc _ r.rc,
     apart_runs p g r.ha r.hc (by omega) _ r.ra r.rc⟩
  obtain ⟨f,m,iso,supp,mem⟩ := normalized H budget
  rw [rank] at mem
  let B := fun i : Fin (b+1) => (p (atRun (0+a+1) b r.hb i)).2
  let D := fun i : Fin (d+1) => (p (atRun (0+a+1+b+1+c+1) d r.hd i)).2
  have ab := neighbor_runs p g r.ha r.hb _ r.ra r.rb
  have bc := neighbor_runs p g r.hb r.hc _ r.rb (by intro j; simpa using r.rc j)
  have cd' := neighbor_runs p g r.hc r.hd _ r.rc r.rd
  have ad : ∀ i j, H.left i ≠ D j := by
    intro i j eq
    have step := (g.2 (atRun 0 a r.ha i) (atRun (0+a+1+b+1+c+1) d r.hd j)).mp
      (Or.inr ⟨by rw [r.ra i,r.rd j]; simp, eq⟩)
    simp only [atRun] at step
    omega
  have mark : Marked n s m (pack (f (B 0))) (pack (f (B (Fin.last b)))) (pack (f (D 0))) := by
    refine ⟨a,c,H,f,budget,rank,mc,iso,supp,?_,?_,?_⟩
    · exact congrArg (fun v => pack (f v)) ((ab (Fin.last a) 0).mpr ⟨rfl,rfl⟩)
    · exact congrArg (fun v => pack (f v)) ((bc (Fin.last b) 0).mpr ⟨rfl,rfl⟩).symm
    · exact congrArg (fun v => pack (f v)) ((cd' (Fin.last c) 0).mpr ⟨rfl,rfl⟩)
  refine useLight (rows m mem _ _ _ mark) (by omega : b+d=48-n) mb (by split <;> omega)
    (f ∘ B) (f ∘ D) (moved iso (same_run p g r.hb _ r.rb))
    (moved iso (same_run p g r.hd _ r.rd)) rfl rfl rfl ?_ ?_ ?_
  · intro i hi hj
    apply Bool.eq_false_iff.mpr
    intro bad
    rcases (supp (f (B i))).mp bad with ⟨j,h⟩|⟨j,h⟩
    · exact hi (((ab j i).mp (iso.1 h).symm).2)
    · exact hj (((bc i j).mp (iso.1 h)).1)
  · intro i hi
    apply Bool.eq_false_iff.mpr
    intro bad
    rcases (supp (f (D i))).mp bad with ⟨j,h⟩|⟨j,h⟩
    · exact ad j i (iso.1 h).symm
    · exact hi (((cd' j i).mp (iso.1 h).symm).2)
  · intro i j
    have ap := apart_runs p g r.hb r.hd (by omega) _ r.rb r.rd i j
    exact ⟨fun eq => ap.1 (iso.1 eq),fun edge => ap.2 ((iso.2 _ _).mp edge)⟩
open SnakePairParity LeftToSolvePilot
def FitsRoot (s t m x y z : Nat) : Prop :=
  ∃ k, k ≤ t ∧ 2 ≤ k ∧ s ≤ min k (t-k) ∧
    (color y = if k%2=0 then color x else !color x) ∧ splitFits m x y z k (t-k) = true
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem light_of_impossible {s t m x y z : Nat} (h : ¬ FitsRoot s t m x y z) :
    LightExcluded s t m x y z := by
  intro k hk mk rank a b oa ob hx hy hz ha hb apart
  have parity := endParity (by omega : 0 < k) a oa
  have fit := split_fits_of_words mk a b oa ob ha hb apart
  rw [hx,hy] at parity
  rw [hx,hy,hz] at fit
  exact h ⟨k,hk,mk,rank,parity,fit⟩
def Remaining (n s : Nat) : Prop :=
  ∀ m ∈ masks n s, ∀ x y z, Marked n s m x y z →
    ¬ (n=24 ∧ s=5 ∧ m=9683467679614196289 ∧ x=0 ∧ y=44 ∧ z=54) →
    FitsRoot (if n=24 then s else 0) (48-n) m x y z →
    LightExcluded (if n=24 then s else 0) (48-n) m x y z
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem rows_of_remaining {n s : Nat} (rest : Remaining n s) : Rows n s := by
  intro m mem x y z marked
  by_cases known : n=24 ∧ s=5 ∧ m=9683467679614196289 ∧ x=0 ∧ y=44 ∧ z=54
  · obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩ := known
    exact row168
  by_cases fit : FitsRoot (if n=24 then s else 0) (48-n) m x y z
  · exact rest m mem x y z marked known fit
  exact light_of_impossible fit
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem lower_of_remaining {n : Nat} (h : n=24 ∨ n=25)
    (all : ∀ s, s≤12 → Remaining n s) : LowerTotalBlocked n :=
  C3Banks.lower h (fun s b => ranked_of_rows (rows_of_remaining (all s b)))
end C3Rows
end
section
namespace C3Sat
open C3Rows SnakeCut SnakeOneCrossing SnakeTwoForest SnakePairPacking
  SnakeCross3PortColor LeftToSolvePilot SnakeForestCert
def nbr (m p : Nat) : List Nat :=
  (List.range 64).filter fun q => m.testBit q && singleFlip 6 p q
def ends (m : Nat) := (List.range 64).filter fun p => m.testBit p && decide ((nbr m p).length ≤ 1)
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
private theorem unpacked {p : Nat} (hp : p<64) : ∃ w : Word 6, pack w=p := by
  let w : Word 6 := fun i => p.testBit i.val
  refine ⟨w,Nat.eq_of_testBit_eq ?_⟩
  intro i
  by_cases hi : i<6
  · exact pack_bit w ⟨i,hi⟩
  have le : 2^6 ≤ 2^i := Nat.pow_le_pow_right (by decide) (by omega)
  rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (pack_lt w) le),
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hp le)]
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
private theorem endpoint {m k : Nat} {a : Fin (k+1) → Word 6} {i : Fin (k+1)}
    (ord : Ordered (@wordAdj 6) a) (e : i.val=0 ∨ i.val=k)
    (occ : m.testBit (pack (a i)) = true)
    (locality : ∀ w, m.testBit (pack w) = true → wordAdj (a i) w → ∃ j, w=a j) :
    pack (a i) ∈ ends m := by
  apply List.mem_filter.mpr
  refine ⟨List.mem_range.mpr (pack_lt _),Bool.and_eq_true_iff.mpr ⟨occ,decide_eq_true ?_⟩⟩
  let j : Fin (k+1) := ⟨if i.val=0 then min k 1 else k-1,by split <;> omega⟩
  have sub : nbr m (pack (a i)) ⊆ [pack (a j)] := by
    intro v mem
    obtain ⟨bound,h⟩ := List.mem_filter.mp mem
    obtain ⟨w,rfl⟩ := unpacked (List.mem_range.mp bound)
    obtain ⟨bit,edge⟩ := Bool.and_eq_true_iff.mp h
    have adj := (packAdj _ _).mp edge
    obtain ⟨l,rfl⟩ := locality w bit adj
    have step := (ord.2 i l).mp adj
    have eq : l=j := Fin.ext (by simp only [j]; split <;> omega)
    simp [eq]
  exact List.Nodup.length_le_of_subset (List.nodup_range.filter _) sub
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem marked_ends {n s m x y z : Nat} (h : Marked n s m x y z) :
    x ∈ ends m ∧ y ∈ ends m ∧ z ∈ ends m ∧ x ≠ y ∧ x ≠ z ∧ y ≠ z := by
  obtain ⟨a,c,H,f,_,_,mc,iso,supp,hx,hy,hz⟩ := h
  subst x y z
  have left : Ordered (@wordAdj 6) (f ∘ H.left) :=
    ⟨fun _ _ e => H.leftOrdered.1 (iso.1 e),fun i j => (iso.2 _ _).trans (H.leftOrdered.2 i j)⟩
  have right : Ordered (@wordAdj 6) (f ∘ H.right) :=
    ⟨fun _ _ e => H.rightOrdered.1 (iso.1 e),fun i j => (iso.2 _ _).trans (H.rightOrdered.2 i j)⟩
  have endR : ∀ j : Fin (c+1), j.val=0 ∨ j.val=c → pack (f (H.right j)) ∈ ends m := by
    intro j hj
    refine @endpoint m c (f ∘ H.right) j right hj ((supp (f (H.right j))).mpr (.inr ⟨j,rfl⟩)) ?_
    intro w bit edge
    rcases (supp w).mp bit with ⟨i,rfl⟩|r
    · exact False.elim ((H.apart i j).2 ((iso.2 _ _).mp (wordAdj_sym 6 edge)))
    · exact r
  refine ⟨@endpoint m a (f ∘ H.left) (Fin.last a) left (.inr rfl) ((supp (f (H.left (Fin.last a)))).mpr (.inl ⟨Fin.last a,rfl⟩)) ?_,
    endR 0 (.inl rfl),endR (Fin.last c) (.inr rfl),?_,?_,?_⟩
  · intro w bit edge
    rcases (supp w).mp bit with l|⟨j,rfl⟩
    · exact l
    · exact False.elim ((H.apart (Fin.last a) j).2 ((iso.2 _ _).mp edge))
  · exact fun e => (H.apart (Fin.last a) 0).1 (iso.1 (pack_injective e))
  · exact fun e => (H.apart (Fin.last a) (Fin.last c)).1 (iso.1 (pack_injective e))
  · intro e
    have eq := congrArg Fin.val (H.rightOrdered.1 (iso.1 (pack_injective e)))
    change 0=c at eq
    omega
end C3Sat
end
section
namespace C3Sat
open C3Rows SnakeCross3PortColor
abbrev Key := Nat × Nat × Nat × Nat
def candidates (m : Nat) : List Key :=
  let es := ends m
  es.flatMap fun x => es.flatMap fun y => es.filterMap fun z =>
    if x ≠ y ∧ x ≠ z ∧ y ≠ z then some (m,x,y,z) else none
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem ports_covered {n s m x y z : Nat} (mark : Marked n s m x y z) :
    (m,x,y,z) ∈ candidates m := by
  obtain ⟨hx,hy,hz,xy,xz,yz⟩ := marked_ends mark
  exact List.mem_flatMap.mpr ⟨x,hx,List.mem_flatMap.mpr ⟨y,hy,
    List.mem_filterMap.mpr ⟨z,hz,if_pos ⟨xy,xz,yz⟩⟩⟩⟩
end C3Sat
end
section
namespace C3Sat
open C3Rows SnakeCut SnakePairPacking SnakeCross3PortColor LeftToSolvePilot
def cutOK (m d : Nat) := (List.range 64).all fun p =>
  !(m.testBit p) || (nbr m p).all fun q => d.testBit p == d.testBit q
set_option maxHeartbeats 600000000 in
theorem connected {n s m x y z d : Nat} (mark : Marked n s m x y z) (ok : cutOK m d = true) :
    d.testBit y = d.testBit z := by
  obtain ⟨a,c,H,f,_,_,_,iso,supp,_,hy,hz⟩ := mark
  let p := fun i => pack (f (H.right i))
  have mem (i) : m.testBit (p i) = true := (supp _).mpr (.inr ⟨i,rfl⟩)
  have chain (i : Fin (c+1)) : d.testBit (p 0) = d.testBit (p i) := by
    induction i using Fin.induction with
    | zero => rfl
    | succ i ih =>
      apply ih.trans
      have good := List.all_eq_true.mp ok (p i.castSucc) (List.mem_range.mpr (pack_lt _))
      rw [mem,Bool.not_true,Bool.false_or] at good
      have edge := (H.rightOrdered.2 i.castSucc i.succ).mpr (Or.inl rfl)
      exact eq_of_beq (List.all_eq_true.mp good (p i.succ)
        (List.mem_filter.mpr ⟨List.mem_range.mpr (pack_lt _),
          Bool.and_eq_true_iff.mpr ⟨mem i.succ,(packAdj _ _).mpr ((iso.2 _ _).mpr edge)⟩⟩))
  rw [←hy,←hz]
  exact chain (Fin.last c)
end C3Sat
end
section
namespace C3Joint
open SnakeCut SnakeOneCrossing SPP SnakePairSecond SnakePairCounts
  SnakePairPacking SnakePairRoute SnakePairTail SPL SnakeCross3PortColor
  LeftToSolvePilot
def clip (c : Config) (x f : Nat) := f &&& (c.all ^^^ c.adj[x]!)
def Fits (f : Nat) (xs : List Nat) := ∀ v ∈ xs, v<64 ∧ f.testBit v = true
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem enough {xs : List Nat} {f : Nat} (nd : xs.Nodup) (fit : Fits f xs) :
    xs.length ≤ popBytes 8 f := by
  rw [popBytes_exact,countBits,List.countP_eq_length_filter]
  exact nd.length_le_of_subset (fun v hv =>
    List.mem_filter.mpr ⟨List.mem_range.mpr (fit v hv).1,(fit v hv).2⟩)
end C3Joint
end
section
namespace C3Extra
open C3Sat C3Rows C3Joint SnakeCross3PortColor SnakePairParity LeftToSolvePilot
def live (m d : Nat) : List Key :=
  (candidates m).filter fun (_,_,y,z) => d.testBit y == d.testBit z
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem live_mem {n s m x y z d : Nat} (mark : Marked n s m x y z) (ok : cutOK m d = true) :
    (m,x,y,z) ∈ live m d :=
  List.mem_filter.mpr ⟨ports_covered mark,beq_iff_eq.mpr (connected mark ok)⟩
end C3Extra
end
namespace C24Far
open SnakeCut SnakeOneCrossing SPP SnakePairSecond SnakePairCounts
  SnakePairPacking SnakePairRoute SnakePairTail SPL SnakeCross3PortColor
  LeftToSolvePilot C3Joint C3Sat C3Extra C3Rows

private theorem rev {x y : Nat} (h : singleFlip 6 x y = false) :
    singleFlip 6 y x = false := by
  apply Bool.eq_false_iff.mpr
  intro e
  obtain ⟨i,hi,mv⟩ := List.any_eq_true.mp e
  have q := beq_iff_eq.mp mv
  change y ^^^ (1 <<< i) = x at q
  have r : x ^^^ (1 <<< i) = y := by rw [←q,Nat.xor_assoc,Nat.xor_self,Nat.xor_zero]
  have t : singleFlip 6 x y = true := List.any_eq_true.mpr ⟨i,hi,beq_iff_eq.mpr r⟩
  exact Bool.false_ne_true (h.symm.trans t)

private theorem head {x : Nat} {xs : List Nat} (p : InducedSuffix x xs) :
    ∃ a, ∀ u ∈ xs, u ≠ a → singleFlip 6 x u = false := by
  cases xs with
  | nil => exact ⟨x,by simp⟩
  | cons y ys =>
    refine ⟨y,fun u hu ne => p.2.1 u ?_⟩
    exact (List.mem_cons.mp hu).resolve_left ne

private theorem last {x : Nat} {xs : List Nat} (p : InducedSuffix x xs) :
    ∃ a, ∀ u ∈ x::xs, u ≠ a → singleFlip 6 (xs.getLastD x) u = false := by
  induction xs generalizing x with
  | nil => exact ⟨x,by simp⟩
  | cons y ys ih =>
    cases ys with
    | nil =>
      refine ⟨x,fun u hu ne => ?_⟩
      have e : u=y := List.mem_singleton.mp ((List.mem_cons.mp hu).resolve_left ne)
      subst u
      rw [List.getLastD_cons,List.getLastD_nil]
      apply Bool.eq_false_iff.mpr
      intro h
      obtain ⟨i,hi,mv⟩ := List.any_eq_true.mp h
      have q := beq_iff_eq.mp mv
      change y ^^^ (1 <<< i) = y at q
      have r := congrArg (fun z => y ^^^ z) q
      simp [←Nat.xor_assoc,Nat.shiftLeft_eq] at r
    | cons z zs =>
      obtain ⟨a,ha⟩ := ih p.2.2
      refine ⟨a,fun u hu ne => ?_⟩
      rw [List.getLastD_cons]
      rcases List.mem_cons.mp hu with rfl | h
      · apply rev
        apply p.2.1
        rw [List.getLastD_eq_getLast?,List.getLast?_eq_some_getLast (by simp),Option.getD_some]
        exact List.getLast_mem _
      · exact ha u h ne

theorem far_bound {x f z : Nat} {xs ys : List Nat}
    (hx : x<64) (hz : z<64) (pa : InducedSuffix x xs) (pb : InducedSuffix z ys)
    (nd : (x::(xs ++ ys)).Nodup) (fit : Fits f (xs ++ ys))
    (sep : ∀ u ∈ x::xs, ∀ v ∈ ys, singleFlip 6 u v=false)
    (away : ∀ u ∈ xs, singleFlip 6 z u=false) :
    xs.length+ys.length ≤ 3 + popBytes 8 (trim z (trim (xs.getLastD x) (trim x f))) := by
  obtain ⟨a,ha⟩ := head pa
  obtain ⟨b,hb⟩ := last pa
  obtain ⟨c,hc⟩ := head pb
  let y := xs.getLastD x
  have hy : y ∈ x::xs := by
    rw [show y=(x::xs).getLastD x from List.getLastD_cons.symm,
      List.getLastD_eq_getLast?,List.getLast?_eq_some_getLast (by simp),Option.getD_some]
    exact List.getLast_mem _
  have bound : y<64 := by
    rcases List.mem_cons.mp hy with e|h
    · exact e.symm ▸ hx
    exact (fit _ (List.mem_append_left _ h)).1
  let far := trim z (trim y (trim x f))
  rw [popBytes_exact,countBits,List.countP_eq_length_filter,←List.length_append]
  change _ ≤ [a,b,c].length + ((List.range 64).filter far.testBit).length
  rw [←List.length_append]
  apply (List.nodup_cons.mp nd).2.length_le_of_subset
  intro u hu
  by_cases h : u ∈ [a,b,c]
  · exact List.mem_append_left _ h
  simp at h
  obtain ⟨lt,bit⟩ := fit u hu
  apply List.mem_append_right
  apply List.mem_filter.mpr
  refine ⟨List.mem_range.mpr lt,?_⟩
  rcases List.mem_append.mp hu with l|r
  · exact remains_free hz lt (remains_free bound lt (remains_free hx lt bit (ha u l h.1))
      (hb u (List.mem_cons_of_mem _ l) h.2.1)) (away u l)
  · exact remains_free hz lt (remains_free bound lt (remains_free hx lt bit (sep x (by simp) u r))
      (sep y hy u r)) (hc u r h.2.2)


open SnakeCut SnakeOneCrossing SPP SnakePairSecond SnakePairCounts
  SnakePairPacking SnakePairRoute SnakePairTail SPL SnakeCross3PortColor
  LeftToSolvePilot
open C3Joint C3Sat C3Extra C3Rows
def finish (c : Config) : Nat → Nat → Nat → Bool
| 0,_,_ => true
| n+1,x,f => decide (n+1 ≤ 1 + popBytes 8 (clip c x f)) && (List.range 6).any fun i =>
  let v := x ^^^ 2^i
  f.testBit v && finish c n v (clip c x f)

def joint (lo : Nat) (c : Config) (y z : Nat) : Nat → Nat → Nat → Bool
| 0,x,_ => x == y
| n+1,x,f =>
  if x == y then finish c (n+1) z (clip c x f)
  else decide (lo ≤ n) && f.testBit y && decide (n+1 ≤ 3 + popBytes 8 (clip c z (clip c y (clip c x f)))) && (List.range 6).any fun i =>
    let v := x ^^^ 2^i
    f.testBit v && !c.adj[z]!.testBit v && joint lo c y z n v (clip c x f)

theorem tail_sound {x f : Nat} {xs : List Nat} (path : Tail x f xs) :
    finish cfg xs.length x f = true := by
  induction path with
  | nil => rfl
  | @cons x f v xs i hi hx step good rest ih =>
    have size : xs.length + 1 ≤ 1 + popBytes 8 (clip cfg x f) := by
      have a := enough (List.nodup_cons.mp good.1).2 (SnakeForestJointBudget.tail_fits rest)
      rw [Nat.add_comm]
      exact Nat.add_le_add_left a 1
    rw [List.length_cons,finish,decide_eq_true size,Bool.true_and]
    apply List.any_eq_true.mpr
    refine ⟨i,List.mem_range.mpr hi,?_⟩
    simp only [←step,(good.2.1 v (by simp)).2,Bool.true_and]
    exact ih

theorem joint_sound {lo x f z : Nat} {xs ys : List Nat}
    (hx : x<64) (hz : z<64) (pa : InducedSuffix x xs) (pb : InducedSuffix z ys)
    (nd : (x::(xs ++ ys)).Nodup) (fit : Fits f (xs ++ ys))
    (sep : ∀ u ∈ x::xs, ∀ v ∈ ys, singleFlip 6 u v=false)
    (away : ∀ u ∈ xs, singleFlip 6 z u=false) (lower : lo ≤ ys.length) :
    joint lo cfg (xs.getLastD x) z (xs.length+ys.length) x f = true := by
  induction xs generalizing x f with
  | nil =>
    simp only [List.nil_append] at nd fit
    have ft : Fits (trim x f) ys := by
      intro v hv
      obtain ⟨b,g⟩ := fit v hv
      exact ⟨b,remains_free hx b g (sep x (by simp) v hv)⟩
    have ok := tail_sound (suffix_has_trace hz pb (List.nodup_cons.mp nd).2 ft)
    simp only [List.length_nil,Nat.zero_add,List.getLastD_nil]
    cases e : ys.length with
    | zero => simp [joint]
    | succ n => rw [e] at ok; rw [joint,if_pos (by simp)]; exact ok
  | cons v vs ih =>
    have head := fit v (by simp)
    have rest : Fits (trim x f) (vs ++ ys) := by
      intro u hu
      obtain ⟨b,g⟩ := fit u (List.mem_cons_of_mem _ hu)
      apply And.intro b
      apply remains_free hx b g
      rcases List.mem_append.mp hu with h|h
      · exact pa.2.1 u h
      · exact sep x (by simp) u h
    have recOK := ih head.1 pa.2.2 (List.nodup_cons.mp nd).2 rest
      (fun u hu => sep u (List.mem_cons_of_mem _ hu)) (fun u hu => away u (List.mem_cons_of_mem _ hu))
    have last : (v::vs).getLastD x ∈ v::vs := by
      rw [List.getLastD_eq_getLast?,List.getLast?_eq_some_getLast (by simp),Option.getD_some]
      exact List.getLast_mem _
    have ne : x ≠ (v::vs).getLastD x := fun e =>
      (List.nodup_cons.mp nd).1 (e.symm ▸ List.mem_append_left ys last)
    have size := far_bound hx hz pa pb nd fit sep away
    rw [List.length_cons,Nat.succ_add] at size
    rw [List.length_cons,Nat.succ_add,joint,if_neg (by simpa using ne),
      decide_eq_true (show lo ≤ vs.length + ys.length by omega),Bool.true_and,(fit _ (List.mem_append_left ys last)).2,decide_eq_true (show vs.length + ys.length + 1 ≤ 3 + popBytes 8 (clip cfg z (clip cfg ((v::vs).getLastD x) (clip cfg x f))) from size),Bool.true_and,Bool.true_and]
    obtain ⟨i,hi,move⟩ := List.any_eq_true.mp pa.1
    have step : x ^^^ 2^i = v := by simpa [Nat.shiftLeft_eq] using (beq_iff_eq.mp move)
    apply List.any_eq_true.mpr
    refine ⟨i,hi,?_⟩
    simp only [step,head.2,neighbors_exact hz,away v (by simp),Bool.not_false,Bool.true_and,
      List.getLastD_cons]
    exact recOK

def possible (lo m x y z : Nat) :=
  joint lo l6 y z 24 x ((l6.all ^^^ m) ||| oneBit y)
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
private theorem path {k : Nat} {a : Fin (k+1) → Word 6} (oa : Ordered (@wordAdj 6) a) :
    InducedSuffix (pack (a 0)) ((q7Segment a 0 k).map pack) := by
  apply packed_suffix
  simpa [getW] using ordered_segment oa k 0 (by omega)
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem exclude {lo m x y z : Nat} (cert : possible lo m x y z = false) :
    LightExcluded lo 24 m x y z := by
  intro k hk mk small a b oa ob hx hy hz ha hb apart
  subst x y z
  let f := (cfg.all ^^^ m) ||| oneBit (pack (a (Fin.last k)))
  let xs := (q7Segment a 0 k).map pack
  let ys := (q7Segment b 0 (24-k)).map pack
  have free (u : Nat) (hu : u < 64) (h : m.testBit u = false) : f.testBit u = true := by
    have all : cfg.all.testBit u = true := by
      change ((2^64)-1).testBit u = true
      rw [Nat.testBit_two_pow_sub_one]; exact decide_eq_true hu
    simp [f,Nat.testBit_or,Nat.testBit_xor,all,h]
  have fit : Fits f (xs ++ ys) := by
    intro v hv
    rcases List.mem_append.mp hv with l|r
    · obtain ⟨i,hi,rfl⟩ := numeric_member a l
      refine ⟨pack_lt _,?_⟩
      by_cases last : i.val=k
      · rw [show i=Fin.last k from Fin.ext last]
        simp [f,Nat.testBit_or,oneBitTest]
      exact free _ (pack_lt _) (ha i (by omega) last)
    · obtain ⟨i,hi,rfl⟩ := numeric_member b r
      exact ⟨pack_lt _,free _ (pack_lt _) (hb i (by omega))⟩
  have getA : ∀ u ∈ pack (a 0)::xs, ∃ i, u=pack (a i) := fun _ h => occ_mem a h
  have nd : (pack (a 0)::(xs ++ ys)).Nodup := by
    change ((pack (a 0)::xs) ++ ys).Nodup
    apply List.nodup_append.mpr
    refine ⟨List.nodup_cons.mpr ⟨?_,numeric_segment_nodup oa k 0 (by omega)⟩,
      numeric_segment_nodup ob _ 0 (by omega),?_⟩
    · intro h
      obtain ⟨i,hi,eq⟩ := numeric_member a h
      have := congrArg Fin.val (oa.1 (pack_injective eq))
      simp at this; omega
    · intro u hu v hv eq
      obtain ⟨i,rfl⟩ := getA _ hu
      obtain ⟨j,_,rfl⟩ := numeric_member b hv
      exact (apart i j).1 (pack_injective eq)
  have sep : ∀ u ∈ pack (a 0)::xs, ∀ v ∈ ys, singleFlip 6 u v=false := by
    intro u hu v hv
    obtain ⟨i,rfl⟩ := getA _ hu
    obtain ⟨j,_,rfl⟩ := numeric_member b hv
    exact Bool.eq_false_iff.mpr (fun e => (apart i j).2 ((packAdj _ _).mp e))
  have away : ∀ u ∈ xs, singleFlip 6 (pack (b 0)) u=false := by
    intro u hu
    obtain ⟨i,_,rfl⟩ := numeric_member a hu
    exact Bool.eq_false_iff.mpr (fun e => (apart i 0).2 (wordAdj_sym 6 ((packAdj _ _).mp e)))
  have last : (q7Segment a 0 k).getLastD (a 0) = a (Fin.last k) := by
    rw [List.getLastD_eq_getLast?,List.getLast?_eq_getElem?,List.getElem?_eq_getElem
      (by simp [q7Segment]; omega)]
    simp only [Option.getD_some,q7Segment,List.getElem_ofFn,getW]
    rw [dif_pos (by simp; omega)]
    congr 1
    apply Fin.ext
    simp; omega
  have ok := joint_sound (pack_lt _) (pack_lt _) (path oa) (path ob) nd fit sep away (show lo ≤ ys.length by simp [ys,q7Segment]; omega)
  rw [List.getLastD_map,last,show (q7Segment a 0 k |>.map pack).length +
      (q7Segment b 0 (24-k) |>.map pack).length = 24 by simp [q7Segment]; omega] at ok
  unfold f cfg at ok
  rw [configure6_exact] at ok
  exact Bool.false_ne_true (cert.symm.trans ok)
open SnakePairParity
def parityRoom (lo m x y z : Nat) : Bool :=
  (if lo = 12 then [12] else if lo = 0 then [2,3,24] else [2,3]).any fun k =>
    (color y == (if k%2=0 then color x else !color x)) && splitFits m x y z k (24-k)

theorem sameRoom {k j m x y z : Nat} (hk : k ≤ 24) (hj : j ≤ 24)
    (p : k%2 = j%2) (e : k = 24 ↔ j = 24) (f : splitFits m x y z k (24-k) = true) :
    splitFits m x y z j (24-j) = true := by
  apply List.all_eq_true.mpr
  intro u hu
  have g := of_decide_eq_true (List.all_eq_true.mp f u hu)
  apply decide_eq_true
  simp only [colorCapacity, colorNeed] at g ⊢
  split_ifs at * <;> omega

theorem roomSound {lo m x y z : Nat} (fit : FitsRoot lo 24 m x y z) :
    parityRoom lo m x y z = true := by
  obtain ⟨k,h,mk,loK,c,f⟩ := fit
  let j := if lo = 12 then 12 else if k=24 then 24 else if k%2=0 then 2 else 3
  have p : k%2 = j%2 := by unfold j; split_ifs <;> omega
  have e : k=24 ↔ j=24 := by unfold j; split_ifs <;> omega
  have hj : j ≤ 24 := by unfold j; split_ifs <;> omega
  refine List.any_eq_true.mpr ⟨j,?_,Bool.and_eq_true_iff.mpr ⟨?_,sameRoom h hj p e f⟩⟩
  · unfold j; split_ifs <;> simp <;> omega
  · rw [← p]; exact beq_iff_eq.mpr c
def accepted (lo m d : Nat) := cutOK m d && (live m d).all
  (fun (_,x,y,z) => !parityRoom lo m x y z || !possible lo m x y z)

theorem applyCheck {lo m d x y z s : Nat} (cert : accepted lo m d = true)
    (bound : lo ≤ s) (mark : Marked 24 s m x y z) : LightExcluded s 24 m x y z := by
  obtain ⟨ok,checks⟩ := Bool.and_eq_true_iff.mp cert
  have h : (!parityRoom lo m x y z || !possible lo m x y z) = true :=
    List.all_eq_true.mp checks (m,x,y,z) (live_mem (d:=d) mark ok)
  have small : LightExcluded lo 24 m x y z := by
    by_cases fit : FitsRoot lo 24 m x y z
    · rw [roomSound fit,Bool.not_true,Bool.false_or] at h
      exact exclude (by simpa using h : possible lo m x y z = false)
    · exact light_of_impossible fit
  intro k hk mk hr
  exact small k hk mk (Nat.le_trans bound hr)
end C24Far
section
namespace C3Affine
open C3Rows SnakeCut SnakeOneCrossing SnakePairPacking SnakePairSymmetry
  SnakeJointNormal SnakeCross3PortColor
abbrev Moves := List (Fin 6 × Fin 6)
def perm : Moves → Word 6 → Word 6
| [], w => w
| (i,j)::ps, w => perm ps (swap i j w)
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem perm_ok (ps : Moves) : Isometry (perm ps) ∧ Function.Surjective (perm ps) := by
  induction ps with
  | nil => exact ⟨⟨fun _ _ e => e, fun _ _ => Iff.rfl⟩,fun w => ⟨w,rfl⟩⟩
  | cons ij ps ih =>
    obtain ⟨i,j⟩ := ij
    refine ⟨⟨?_,?_⟩,?_⟩
    · intro u v e
      have h : swap i j u = swap i j v := ih.1.1 e
      simpa only [swap_invol] using congrArg (swap i j) h
    · intro u v
      exact (ih.1.2 _ _).trans (swap_preserves_adjacency i j u v)
    · intro w
      obtain ⟨v,rfl⟩ := ih.2 w
      exact ⟨swap i j v,by simp only [perm,swap_invol]⟩
def bits (n : Nat) : Word 6 := fun i => n.testBit i.val
def move (b : Nat) (ps : Moves) (u : Word 6) := translate (bits b) (perm ps u)
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem move_ok (b : Nat) (ps : Moves) :
    Isometry (move b ps) ∧ Function.Surjective (move b ps) := by
  obtain ⟨ip,sp⟩ := perm_ok ps
  have it := translate_isometry (bits b)
  refine ⟨⟨fun _ _ e => ip.1 (it.1 e),fun _ _ => (it.2 _ _).trans (ip.2 _ _)⟩,?_⟩
  intro w
  obtain ⟨u,hu⟩ := sp (translate (bits b) w)
  refine ⟨u,?_⟩
  unfold move
  rw [hu]
  funext i
  change ((w i).xor (bits b i)).xor (bits b i) = w i
  cases w i <;> cases bits b i <;> rfl
def Exact (m d : Nat) (g : Word 6 → Word 6) : Prop :=
  ∀ w, d.testBit (pack (g w)) = m.testBit (pack w)
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem transferAny {n r t m d s x y z : Nat} {g : Word 6 → Word 6}
    (iso : Isometry g) (onto : Function.Surjective g) (exactMask : Exact m d g)
    (donor : ∀ x y z, Marked n s d x y z → LightExcluded r t d x y z)
    (mark : Marked n s m x y z) : LightExcluded r t m x y z := by
  obtain ⟨a,c,H,f,sum,rank,mc,fi,supp,hx,hy,hz⟩ := mark
  subst x y z
  have transported : Support H (g ∘ f) d := by
    intro w
    obtain ⟨v,rfl⟩ := onto w
    rw [exactMask,supp]
    simp only [Function.comp_apply,iso.1.eq_iff]
  have both : Isometry (g ∘ f) :=
    ⟨fun _ _ e => fi.1 (iso.1 e),fun _ _ => (iso.2 _ _).trans (fi.2 _ _)⟩
  have ord {k : Nat} {p : Fin (k+1) → Word 6} (op : Ordered (@wordAdj 6) p) :
      Ordered (@wordAdj 6) (g ∘ p) :=
    ⟨fun _ _ e => op.1 (iso.1 e),fun i j => (iso.2 _ _).trans (op.2 i j)⟩
  intro k hk mk rk l r ol or' ex ey ez al ar sep
  apply donor _ _ _ ⟨a,c,H,g ∘ f,sum,rank,mc,both,transported,rfl,rfl,rfl⟩
    k hk mk rk (g ∘ l) (g ∘ r) (ord ol) (ord or')
  · exact congrArg (fun v => pack (g v)) (pack_injective ex)
  · exact congrArg (fun v => pack (g v)) (pack_injective ey)
  · exact congrArg (fun v => pack (g v)) (pack_injective ez)
  · intro i hi hj
    exact (exactMask _).trans (al i hi hj)
  · intro i hi
    exact (exactMask _).trans (ar i hi)
  · exact fun i j => ⟨fun e => (sep i j).1 (iso.1 e),
      fun h => (sep i j).2 ((iso.2 _ _).mp h)⟩
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem transfer {m d s x y z : Nat} {g : Word 6 → Word 6}
    (iso : Isometry g) (onto : Function.Surjective g) (exactMask : Exact m d g)
    (donor : ∀ x y z, Marked 25 s d x y z → LightExcluded 0 23 d x y z)
    (mark : Marked 25 s m x y z) : LightExcluded 0 23 m x y z :=
  transferAny iso onto exactMask donor mark
abbrev Entry := Nat × Nat × Nat × Moves
def valid (donors : List Nat) (e : Entry) :=
  donors.contains e.2.1 && (List.range 64).all fun v =>
    e.2.1.testBit (pack (move e.2.2.1 e.2.2.2 (bits v))) == e.1.testBit v
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem useAny {N r t m d b : Nat} {ps : Moves} {donors : List Nat} (h : valid donors (m,d,b,ps) = true)
    {s x y z : Nat} (donor : ∀ n ∈ donors, ∀ u v w, Marked N s n u v w → LightExcluded r t n u v w)
    (mark : Marked N s m x y z) : LightExcluded r t m x y z := by
  unfold valid at h
  obtain ⟨hd,hh⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨iso,onto⟩ := move_ok b ps
  refine transferAny iso onto ?_ (donor d (List.contains_iff_mem.mp hd)) mark
  intro w
  have eq : bits (pack w) = w := funext (pack_bit w)
  have e : d.testBit (pack (move b ps (bits (pack w)))) = m.testBit (pack w) :=
    eq_of_beq (List.all_eq_true.mp hh (pack w) (List.mem_range.mpr (pack_lt w)))
  rwa [eq] at e
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem useValid {m d b : Nat} {ps : Moves} {donors : List Nat} (h : valid donors (m,d,b,ps) = true)
    {s x y z : Nat} (donor : ∀ n ∈ donors, ∀ u v w, Marked 25 s n u v w → LightExcluded 0 23 n u v w)
    (mark : Marked 25 s m x y z) : LightExcluded 0 23 m x y z :=
  useAny h donor mark
end C3Affine
end
section
namespace C3Rank12
open SFE SPL SPP SFS
  SnakeForestCert C3Rows
abbrev Node := State × Nat
def front : Nat → Node → List Node
| 0,v => [v]
| k+1,v => (next l6 v.1).flatMap fun t => front k (t,xS l6 t.x v.2)
def stems := front 7 (starting l6,startAvailable l6)
end C3Rank12
end
section
namespace FastBand
open SFE SPL SPP SFS SnakeForestCert SnakeForestJointBudget SnakeInteriorFast
  SnakePairPrunedFirst SnakePairUnfoldedRight C3Rank12 C3Rows SnakePairParity
theorem relax {a b v : Nat} (h : a ≤ b)
    (hb : extraBudget l6 b v = true) (hi : enoughFast l6 b v = true) :
    extraBudget l6 a v = true ∧ enoughFast l6 a v = true := by
  constructor
  · simp only [extraBudget,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at hb ⊢
    omega
  · unfold enoughFast at *
    split
    · rfl
    · rw [if_neg (by omega)] at hi
      simp only [Bool.and_eq_true,decide_eq_true_eq] at hi ⊢
      omega
open SnakePairTail SnakePairSecond LeftToSolvePilot
def visit (p : Nat → Bool) : Nat → Nat → Bool
| 0,m => m == 0
| k+1,m => m == 0 || (p m.log2 && visit p k (m ^^^ oneBit m.log2))

def packedAdj (x : Nat) : Nat := (426330773284506488918634734865759041919956843959533319933690768247529558188799395712215446423075008058591366298704228052382156035290705594805355797326008656345430976382884644704793815838747426479646427610678507924554229761217219227470873068998288136471101733055146437055591054200049489396547818542127638584078729984152123059286362563567564461701218389382825275571923027468257894398406386537450007469620559809790444332966965101712836129760203217607202553686523550484118794498888998087405724741434040120926560135219397307574002437217860019320176154290286982859306143571386395302492049075037862488404582194490395200617034630435370849810881764417871098062828471680512013766342500009882083287831864769598280796427782079253352467753414067084099529009749310841716158019483591570426310985975244360481910644650705334099521468011318423160985507943967440420335063304346970852155833601505006094802527630580485975440894441077533686879443347828349415299434860114778542645481417844030011732317840312124857577317624806403294574388054782407793941193395139576232216820471248926353033028753066607315177945805410490322510890417889986155290813751020615454150372673790818813879164226820716569511273513116613734799963972530877463950648401174889762511716630 >>> (64*x)) % 18446744073709551616
set_option maxHeartbeats 800000000 in
theorem exactAdj (x : Nat) (hx : x < 64) : packedAdj x = l6.adj[x]! := by
  exact (show ∀ i : Fin 64, packedAdj i.val = l6.adj[i.val]! from by decide +kernel) ⟨x,hx⟩
def freeAfter (x f : Nat) := f &&& (l6.all ^^^ packedAdj x)
theorem visit_ok {p : Nat → Bool} {k m z : Nat}
    (h : visit p k m = true) (b : m.testBit z = true) : p z = true := by
  induction k generalizing m with
  | zero => simp [visit] at h; simp [h] at b
  | succ k ih =>
    have nz : m ≠ 0 := by intro e; simp [e] at b
    rw [visit,beq_eq_false_iff_ne.mpr nz,Bool.false_or,Bool.and_eq_true] at h
    by_cases e : m.log2 = z
    · exact e ▸ h.1
    · exact ih h.2 (by simp [Nat.testBit_xor,oneBitTest,e,b])


open SnakePairPrunedFirst SnakePairUnfoldedRight
def light (rows : List Nat) : Nat → Nat → Nat → Nat → Bool
| 0,x,_,v => rows.contains (v ||| oneBit x)
| k+1,x,f,v =>
  if permit l6 (k+1) x f then
    visit (fun y => light rows k y (freeAfter x f) (v ||| oneBit x)) 6 (f &&& packedAdj x)
  else true

theorem light_ok {rows : List Nat} {x f k v m : Nat} (hx : x < 64)
    (h : m ∈ SFE.sideMasks l6 k x f) (ck : light rows k x f v = true) :
    v ||| m ∈ rows := by
  induction k generalizing x f v m with
  | zero =>
    simp [SFE.sideMasks] at h
    subst m
    exact List.contains_iff_mem.mp ck
  | succ k ih =>
    rw [SFE.sideMasks] at h
    split at h
    · rename_i g
      rw [light,if_pos g] at ck
      obtain ⟨t,ht,u⟩ := List.mem_flatMap.mp h
      obtain ⟨i,hi,eq⟩ := List.mem_filterMap.mp ht
      dsimp only at eq
      split at eq
      · rename_i free
        simp only [Option.some.injEq] at eq
        subst t
        obtain ⟨b,hb,rfl⟩ := List.mem_map.mp u
        have dim : i < 6 := List.mem_range.mp hi
        let y := x ^^^ 2^i
        have hy : y < 64 := Nat.xor_lt_two_pow (n:=6) hx (Nat.pow_lt_pow_right (by decide) dim)
        have adj : l6.adj[x]!.testBit y = true := by
          rw [← configure6_exact]
          exact (neighbors_exact hx).trans (List.any_eq_true.mpr ⟨i,List.mem_range.mpr dim,by simp [y,Nat.shiftLeft_eq]⟩)
        have fy : (f &&& packedAdj x).testBit y = true := by
          rw [exactAdj _ hx,Nat.testBit_and,adj,Bool.and_true]; exact free
        have child := visit_ok ck fy
        rw [freeAfter,exactAdj _ hx] at child
        rw [← Nat.or_assoc]
        exact ih hy hb child
      · simp at eq
    · simp at h

def lights (rows : List Nat) (r a v : Nat) :=
  visit (fun z => light rows r z (a &&& (l6.all ^^^ oneBit z)) v) 64 a
theorem lights_ok {rows : List Nat} {r a v b : Nat} (h : b ∈ SFE.companions l6 r a)
    (ck : lights rows r a v = true) : v ||| b ∈ rows := by
  obtain ⟨z,hz,g⟩ := List.mem_flatMap.mp h
  split at g
  · rename_i bit
    exact light_ok (List.mem_range.mp hz) g (visit_ok (p:=fun z => light rows r z (a &&& (l6.all ^^^ oneBit z)) v) ck bit)
  · simp at g

def avail (y a : Nat) := a &&& (l6.all ^^^ (packedAdj y ||| oneBit y))
def band (lo hi : Nat) (rows : List Nat) : Nat → Nat → Nat → Nat → Nat → Bool
| 0,_,_,_,_ => true
| k+1,x,f,v,a =>
  if jointBudget l6 24 (v ||| f) && extraBudget l6 lo a && enoughFast l6 lo a then
    (if k+1 ≤ hi ∧ extraBudget l6 (k+1) a && enoughFast l6 (k+1) a then
       lights rows (k+1) a v
     else true) &&
    (if lo ≤ k then visit (fun y => band lo hi rows k y (freeAfter x f)
      (v ||| oneBit y) (avail y a)) 6 (f &&& packedAdj x) else true)
  else true
set_option maxHeartbeats 600000000 in
theorem sound {r n lo hi : Nat} {rows : List Nat} (hr : lo ≤ r ∧ r ≤ hi) (pos : 0 < r) (s : State) (a m : Nat)
    (hx : s.x < 64) (h : m ∈ eM l6 r 24 n s a)
    (ck : band lo hi rows (r+n) s.x s.free s.selected a = true) : m ∈ rows := by
  induction n generalizing s a with
  | zero =>
    cases r with
    | zero => omega
    | succ r =>
      rw [eM] at h
      split at h
      · rename_i g
        simp only [Bool.and_eq_true] at g
        have ok := relax hr.1 g.1.2 g.2
        rw [Nat.add_zero,band,if_pos (by simp [g.1.1,ok]),if_pos (by simp [hr.2,g.1.2,g.2])] at ck
        obtain ⟨b,hb,rfl⟩ := List.mem_map.mp h
        exact lights_ok hb (Bool.and_eq_true_iff.mp ck).1
      · simp at h
  | succ n ih =>
    rw [eM] at h
    split at h
    · rename_i g
      simp only [Bool.and_eq_true] at g
      have ok := relax hr.1 g.1.1.1 g.1.1.2
      rw [Nat.add_succ,band,if_pos (by simp [g.2,ok]),if_pos (show lo ≤ r+n by omega)] at ck
      obtain ⟨t,ht,u⟩ := List.mem_flatMap.mp h
      obtain ⟨i,hi0,eq⟩ := List.mem_filterMap.mp ht
      dsimp only at eq
      split at eq
      · rename_i free
        simp only [Option.some.injEq] at eq
        subst t
        have dim : i < 6 := Nat.lt_of_lt_of_le (List.mem_range.mp hi0) (Nat.min_le_left _ _)
        let y := s.x ^^^ 2^i
        have hy : y < 64 := Nat.xor_lt_two_pow (n:=6) hx (Nat.pow_lt_pow_right (by decide) dim)
        have adj : l6.adj[s.x]!.testBit y = true := by
          rw [← configure6_exact]
          exact (neighbors_exact hx).trans (List.any_eq_true.mpr ⟨i,List.mem_range.mpr dim,by simp [y,Nat.shiftLeft_eq]⟩)
        have fy : (s.free &&& packedAdj s.x).testBit y = true := by
          rw [exactAdj _ hx,Nat.testBit_and,adj,Bool.and_true]; exact free

        have child := visit_ok (Bool.and_eq_true_iff.mp ck).2 fy
        rw [freeAfter,exactAdj _ hx] at child
        rw [avail,exactAdj _ hy] at child
        exact ih _ _ hy u child
      · simp at eq
    · simp at h
end FastBand

end
section
open SPP SPL SnakePairTail SnakePairSecond SnakePairParity SnakePairCounts SnakeCross3PortColor
open C3Extra C3Sat C3Rows C24Far SnakePairPacking
namespace Pool
def n (m x y z : Nat) (b : Bool) :=
  popBytes 8 ((l6.all ^^^ (m ||| l6.adj[x]! ||| l6.adj[y]! ||| l6.adj[z]!)) &&&
    (if b then l6.odd else l6.even))
theorem exactN {m x y z : Nat} (hx : x<64) (hy : y<64) (hz : z<64) (b : Bool) :
    n m x y z b = (farSites m x y z b).length := by
  unfold n
  rw [popBytes_exact,countBits,List.countP_eq_length_filter]
  apply congrArg List.length
  apply List.filter_congr
  intro u hu
  have hu' : u<64 := List.mem_range.mp hu
  have all : l6.all.testBit u = true := by
    change (2^64-1).testBit u = true
    rw [Nat.testBit_two_pow_sub_one]; exact decide_eq_true hu'
  rw [Nat.testBit_and,Nat.testBit_xor,all,← configure6_exact]
  simp only [Nat.testBit_or]
  rw [show configure 6 = cfg from rfl,neighbors_exact hx,neighbors_exact hy,neighbors_exact hz]
  rw [show (if b then cfg.odd else cfg.even).testBit u = (color u == b)
    from palette_lookup ⟨u,hu'⟩ b]
  simp [Bool.not_or]

def fits (m x y z k t : Nat) : Bool :=
  [false,true].all fun c => decide (colorNeed x k c + colorNeed z t c ≤
    n m x y z c + 2 + (if t>0 then 1 else (color z == c).toNat))

def room (lo m x y z : Nat) : Bool :=
  (if lo = 12 then [12] else if lo = 0 then [2,3,24] else [2,3]).any fun k =>
    (color y == (if k%2=0 then color x else !color x)) && fits m x y z k (24-k)

theorem same {m x y z lo s : Nat} (mark : Marked 24 s m x y z) :
    room lo m x y z = parityRoom lo m x y z := by
  obtain ⟨a,c,H,f,_,_,_,_,_,rfl,rfl,rfl⟩ := mark
  simp only [room,parityRoom,fits,splitFits,colorCapacity,exactN (pack_lt (f (H.left (Fin.last a)))) (pack_lt (f (H.right 0))) (pack_lt (f (H.right (Fin.last c))))]
  rfl
def accepted (lo m d : Nat) := cutOK m d && (live m d).all
  (fun (_,x,y,z) => !room lo m x y z || !possible lo m x y z)

theorem applyCheck {lo m d x y z s : Nat} (cert : accepted lo m d = true)
    (bound : lo ≤ s) (mark : Marked 24 s m x y z) : LightExcluded s 24 m x y z := by
  obtain ⟨ok,checks⟩ := Bool.and_eq_true_iff.mp cert
  have h : (!room lo m x y z || !possible lo m x y z) = true :=
    List.all_eq_true.mp checks (m,x,y,z) (live_mem (d:=d) mark ok)
  have small : LightExcluded lo 24 m x y z := by
    by_cases fit : FitsRoot lo 24 m x y z
    · rw [same mark,roomSound fit,Bool.not_true,Bool.false_or] at h
      exact exclude (by simpa using h : possible lo m x y z = false)
    · exact light_of_impossible fit
  intro k hk mk hr
  exact small k hk mk (Nat.le_trans bound hr)
end Pool
section
namespace QuickDonor
open SFE SPL SPP SFS SnakeForestCert SnakePairTail SnakePairSecond LeftToSolvePilot
open C3Joint C3Sat C3Extra C3Rows SnakeCross3PortColor
def packedAdj (x : Nat) : Nat := (426330773284506488918634734865759041919956843959533319933690768247529558188799395712215446423075008058591366298704228052382156035290705594805355797326008656345430976382884644704793815838747426479646427610678507924554229761217219227470873068998288136471101733055146437055591054200049489396547818542127638584078729984152123059286362563567564461701218389382825275571923027468257894398406386537450007469620559809790444332966965101712836129760203217607202553686523550484118794498888998087405724741434040120926560135219397307574002437217860019320176154290286982859306143571386395302492049075037862488404582194490395200617034630435370849810881764417871098062828471680512013766342500009882083287831864769598280796427782079253352467753414067084099529009749310841716158019483591570426310985975244360481910644650705334099521468011318423160985507943967440420335063304346970852155833601505006094802527630580485975440894441077533686879443347828349415299434860114778542645481417844030011732317840312124857577317624806403294574388054782407793941193395139576232216820471248926353033028753066607315177945805410490322510890417889986155290813751020615454150372673790818813879164226820716569511273513116613734799963972530877463950648401174889762511716630 >>> (64*x)) % 18446744073709551616
set_option maxHeartbeats 800000000 in
theorem exactAdj (x : Nat) (hx : x < 64) : packedAdj x = l6.adj[x]! := by
  exact (show ∀ i : Fin 64, packedAdj i.val = l6.adj[i.val]! from by decide +kernel) ⟨x,hx⟩

def atMask (x : Nat) := if x < 64 then packedAdj x else l6.adj[x]!
theorem maskEq (x : Nat) : atMask x = l6.adj[x]! := by
  unfold atMask
  split
  · exact exactAdj x (by assumption)
  · rfl
def cut (x f : Nat) := f &&& (l6.all ^^^ atMask x)
theorem cutEq (x f : Nat) : cut x f = clip l6 x f := by rw [cut,maskEq]; rfl
def endCheck (c : Config) : Nat → Nat → Nat → Bool
| 0,_,_ => true
| n+1,x,f => decide (n+1 ≤ 1 + popBytes 8 (cut x f)) && (List.range 6).any fun i =>
  let v := x ^^^ 2^i
  f.testBit v && endCheck c n v (cut x f)

def pair (lo : Nat) (c : Config) (y z : Nat) : Nat → Nat → Nat → Bool
| 0,x,_ => x == y
| n+1,x,f =>
  if x == y then endCheck c (n+1) z (cut x f)
  else decide (lo ≤ n) && f.testBit y && decide (n+1 ≤ 3 + popBytes 8 (cut z (cut y (cut x f)))) && (List.range 6).any fun i =>
    let v := x ^^^ 2^i
    f.testBit v && !(atMask z).testBit v && pair lo c y z n v (cut x f)

theorem endEq (k x f : Nat) : endCheck l6 k x f = C24Far.finish l6 k x f := by
  induction k generalizing x f with
  | zero => rfl
  | succ n ih => simp only [endCheck,C24Far.finish,cutEq,ih]
theorem pairEq (lo y z k x f : Nat) : pair lo l6 y z k x f = C24Far.joint lo l6 y z k x f := by
  induction k generalizing x f with
  | zero => rfl
  | succ n ih => simp only [pair,C24Far.joint,cutEq,maskEq,endEq,ih]
def quickNbr (m p : Nat) :=
  if p < 64 then (List.range 64).filter fun q => m.testBit q && (packedAdj p).testBit q
  else nbr m p
theorem nbrEq : quickNbr = nbr := by
  funext m p
  unfold quickNbr
  split
  · rename_i hp
    rw [exactAdj p hp,← configure6_exact]
    simp only [nbr,show configure 6 = cfg from rfl,neighbors_exact hp]
  · rfl
def checkedCut (m d : Nat) := (List.range 64).all fun p =>
  !(m.testBit p) || (quickNbr m p).all fun q => d.testBit p == d.testBit q
def proposed (m d : Nat) :=
  let es := (List.range 64).filter fun p => m.testBit p && decide ((quickNbr m p).length ≤ 1)
  let cs := es.flatMap fun x => es.flatMap fun y => es.filterMap fun z =>
    if x ≠ y ∧ x ≠ z ∧ y ≠ z then some (m,x,y,z) else none
  cs.filter fun (_,_,y,z) => d.testBit y == d.testBit z
theorem correct (m d : Nat) : proposed m d = live m d := by
  unfold proposed
  rw [nbrEq]
  rfl
def ok (lo m d : Nat) := checkedCut m d && (proposed m d).all
  (fun (_,x,y,z) => !Pool.room lo m x y z || !pair lo l6 y z 24 x ((l6.all ^^^ m) ||| oneBit y))
theorem convertOK (lo m d : Nat) : ok lo m d = Pool.accepted lo m d := by
  simp only [ok,checkedCut,correct,nbrEq,pairEq,Pool.accepted,cutOK,C24Far.possible]
end QuickDonor
end
end
section
open SFE SPL SPP SFS SnakeForestCert C3Rows C3Rank12
namespace DepthNine
abbrev Entry := C3Rank12.Node × List Nat
def sheet (r : Nat) (e : Entry) := (eM l6 r 24 (15-r) e.1.1 e.1.2).all e.2.contains
def start : C3Rank12.Node := (starting l6,startAvailable l6)
theorem reach (r k : Nat) (v : C3Rank12.Node) (m : Nat)
    (h : m ∈ eM l6 r 24 (15-r+k) v.1 v.2) :
    ∃ w ∈ front k v, m ∈ eM l6 r 24 (15-r) w.1 w.2 := by
  induction k generalizing v with
  | zero => exact ⟨v,List.mem_cons_self,h⟩
  | succ k ih =>
    rw [Nat.add_succ,eM] at h
    split at h
    · obtain ⟨t,ht,hit⟩ := List.mem_flatMap.mp h
      obtain ⟨w,hw,u⟩ := ih (t,xS l6 t.x v.2) hit
      exact ⟨w,List.mem_flatMap.mpr ⟨t,ht,hw⟩,u⟩
    · simp at h

end DepthNine
end
section
namespace Dispatch3
open SnakeCross3PortColor SFE SPL SPP SFS SnakeForestCert C3Rows C3Rank12 C3Affine DepthNine
abbrev Row := DepthNine.Entry
def pass (e : Row) := FastBand.band 1 3 e.2 15 e.1.1.x e.1.1.free e.1.1.selected e.1.2
def e0 : Row := ((⟨31,16140777043239632896,2684383435,5⟩,6917405006250639360),[5867642966734041291,5867779306175885515,6009644893444796619,6026957820715626699,9304026921238294731,224771189284827339,224772271600070859,260098497885270219,277688484905382091,5867781505199141067,9304029120261550283,9445891426191962315,9448143226005385419,9448144308320628939,9483470534605828299,5865391184100225227,5865528605857312971,5865529722565325003,5865530804880568523,9483470517426221259,15070748822311563467,15073000604945379531])
def e1 : Row := ((⟨25,16140777043239632896,570454219,5⟩,15996661855012782080),[9339492766307348683,9339494965330604235,9483610153272242379,9627160192505376971,15070887358780174539,5865528603743383755,5865530802766639307,13935979135991312587,13935981335014568139,15070879662198780107,15106496125177458891])
def e2 : Row := ((⟨21,16140777043239632896,538996939,5⟩,16131769843983843328),[10635967419538239691,14076718617181057227,15140692946832093387,15140690747808837835,15175449608763764939,15175449608881205451,15175449608897720523,15175457305345159371,15175457305462599883,15175457305479114955,15176012558851141835,15176020255432536267])
def e3 : Row := ((⟨61,16140777043239632896,2305843009750593739,6⟩,5611361114447413248),[11609869928304505035,11609872127327760587])
def e4 : Row := ((⟨31,14987890722987048960,2952810699,5⟩,5764518685998055424),[])
def e5 : Row := ((⟨25,14987890722987048960,838881483,5⟩,14843775534776975360),[13850441409406193867,13935979136259739851,13935981335282995403])
def e6 : Row := ((⟨21,14987890722987048960,807424203,5⟩,14978883523732307968),[])
def e7 : Row := ((⟨61,14987890722987048960,2305843010019021003,6⟩,5611361114429587456),[])
def e8 : Row := ((⟨25,17221676140245286912,318787787,5⟩,17077560952035213312),[])
def e9 : Row := ((⟨26,17221676140245286912,352342219,5⟩,16933445763959095296),[])
def e10 : Row := ((⟨56,17221676140245286912,72057594323161291,6⟩,16789048001529380864),[])
def e11 : Row := ((⟨21,17289230134754410496,271601867,5⟩,17280222935499669504),[4858448451482964171,4856196653749915851,4858448453563338955])
def e12 : Row := ((⟨52,17289230134754410496,4503599896875211,6⟩,17261926993294000128),[259710352815837387,277724682605842635,9411016014605603019,11609766576207974603,260273302735704267,9483073608609976523,11645232421159588043])
def e13 : Row := ((⟨61,10299643513077497856,3458764514088997067,6⟩,923113904520036352),[])
def e14 : Row := ((⟨62,10299643513077497856,5764607523302691019,6⟩,770026701561528320),[])
def e15 : Row := ((⟨56,10299643513077497856,1224979098913231051,6⟩,9867015374361591808),[])
def e16 : Row := ((⟨52,10299643513077497856,1157425104502673611,6⟩,10272340371617087488),[10563937519211401419])
def e17 : Row := ((⟨25,17581977303098859520,234898635,5⟩,17437862114486132736),[10567021511891240139,13843672815560049867,13843672815826388171,15142661278552573131,15144631603389547723,10567021649328096459,15142678870470182091,15144649195307156683,15144913061186389195,15144930653103998155])
def e18 : Row := ((⟨31,17581977303098859520,2348827851,5⟩,8358605265707212800),[10460889092549788875,10476651691245585611,10478903473879401675,10549288590472398027,10549288727909254347,10605003181114016971,10605020773031625931,10620765779809813707,10620783371727422667,10623017562443629771,10623035154361238731])
def e19 : Row := ((⟨59,17581977303098859520,576460752504767691,6⟩,8212229482261520384),[5217168587312096459,14440531828073850059])
def e20 : Row := ((⟨25,18086380463243403264,117458123,5⟩,17942265274630676480),[13843672815442609355,15142678870352741579,15144649195189716171,15144930652986557643])
def e21 : Row := ((⟨28,18086380463243403264,352339147,5⟩,16933458958098636800),[])
def e22 : Row := ((⟨56,18086380463243403264,72057594121831627,6⟩,16789061196072361984),[11609869945486197963,13915598607638086859,9304026938419987659])
def e23 : Row := ((⟨50,18157312157676478464,1125899974231243,6⟩,18136764467196731392),[13846206210741912779,13848176535578887371,856978261418468555,856978263565944011,10632042351871419595,10647804950567216331,13846206210708366539,13848176535545341131,13863939134241137867,14440259149056206027,13863939134274684107,14440259149089752267,9486157721948677323,14008053222805365963,14059843381303207115,14059843381569545419,14422526225523434699,14422526225556980939,15134234604358362315,15136204929195336907])
def e24 : Row := ((⟨59,12897107792907739136,864691128522261707,6⟩,3527359972070400000),[])
def e25 : Row := ((⟨56,12897107792907739136,360287970256766155,6⟩,11599788525736697856),[])
def e26 : Row := ((⟨62,12897107792907739136,4899916394646226123,6⟩,2502799852936634368),[])
def e27 : Row := ((⟨50,12897107792907739136,289356276125680843,6⟩,12876560102427992064),[])
def e28 : Row := ((⟨25,2305771764314275840,3791667403,5⟩,2161656576221642752),[])
def e29 : Row := ((⟨21,2305771764314275840,3760210123,5⟩,2296764565058486272),[])
def e30 : Row := ((⟨13,2305771764314275840,3758121163,5⟩,2305736579942187008),[])
def e31 : Row := ((⟨61,2305771764314275840,2305843012971806923,6⟩,999692688004743168),[])
def e32 : Row := ((⟨25,4035154021226651648,3389014219,5⟩,3891038833134018560),[260273303543103691,80692268418482379,116158115484025035])
def e33 : Row := ((⟨59,4035154021226651648,576460755658883275,6⟩,3600547861092376576),[])
def e34 : Row := ((⟨61,1693141477539192832,11529215049289711819,6⟩,387062401229660160),[])
def e35 : Row := ((⟨59,1693141477539192832,9799832792379441355,6⟩,1258535317404917760),[])
def e36 : Row := ((⟨55,1693141477539192832,9259400837094981835,6⟩,1663868079961284608),[])
def e37 : Row := ((⟨47,1693141477539192832,9223512777564373195,6⟩,1693097497074081792),[])
def e38 : Row := ((⟨25,10376222296678596608,1912619211,5⟩,10232107108468523008),[])
def e39 : Row := ((⟨21,10376222296678596608,1881161931,5⟩,10367215097423855616),[])
def e40 : Row := ((⟨13,10376222296678596608,1879072971,5⟩,10376187112306507776),[])
def e41 : Row := ((⟨61,10376222296678596608,2305843011092758731,6⟩,999692688121135104),[])
def e42 : Row := ((⟨25,12610007711856467968,1392525515,5⟩,12465892523646394368),[])
def e43 : Row := ((⟨56,12610007711856467968,72057595396899019,6⟩,12177379573140561920),[])
def e44 : Row := ((⟨21,12677561706298482688,1345339595,5⟩,12668554507043741696),[])
def e45 : Row := ((⟨52,12677561706298482688,4503600970612939,6⟩,12650258564838072320),[])
def e46 : Row := ((⟨61,10299643510862913536,3458764515162734795,6⟩,923113902305452032),[])
def e47 : Row := ((⟨56,10299643510862913536,1224979099986968779,6⟩,9867015372147007488),[])
def e48 : Row := ((⟨52,10299643510862913536,1157425105576411339,6⟩,10272340369402503168),[])
def e49 : Row := ((⟨44,10299643510862913536,1152939098135085259,6⟩,10299607158259720192),[])
def e50 : Row := ((⟨25,12970295682449547264,1308639435,5⟩,12826180493836820480),[9338958421911683275,9423673576091828427,9483636421965144267,10456976960686932171])
def e51 : Row := ((⟨59,12970295682449547264,576460753578508491,6⟩,3600547861612208128),[])
def e52 : Row := ((⟨25,13474698840715042816,1191198923,5⟩,13330583652102316032),[9423673575974387915])
def e53 : Row := ((⟨56,13474698840715042816,72057595195572427,6⟩,12177379573544001536),[11609869946559938763])
def e54 : Row := ((⟨50,13545630534879682560,1125901047972043,6⟩,13525082844399935488),[9483610154345980107,10632042352945160395,10647804951640957131])
def e55 : Row := ((⟨59,12897107790491820032,864691129596002507,6⟩,3527359969654480896),[])
def e56 : Row := ((⟨56,12897107790491820032,360287971330506955,6⟩,11599788523320778752),[])
def e57 : Row := ((⟨50,12897107790491820032,289356277199421643,6⟩,12876560100012072960),[])
def e58 : Row := ((⟨42,12897107790491820032,288234775339090123,6⟩,12897097877707300864),[])
def e59 : Row := ((⟨61,233975198942240768,16140901065569616075,6⟩,80817626702684160),[])
def e60 : Row := ((⟨59,233975198942240768,14411518808659345611,6⟩,87599414825459712),[])
def e61 : Row := ((⟨55,233975198942240768,13871086853374886091,6⟩,222716199873814528),[13951076547821584587,13951094002568675531])
def e62 : Row := ((⟨47,233975198942240768,13835198793844277451,6⟩,233931218477129728),[13915712938560471243,13915712955740078283,13915715137583726795,13915741525862793419])
def e63 : Row := ((⟨61,770026699901640704,8070450533321687243,6⟩,616869127662084096),[])
def e64 : Row := ((⟨56,770026699901640704,5836665118145921227,6⟩,625628937320669184),[])
def e65 : Row := ((⟨52,770026699901640704,5769111123735363787,6⟩,760737956949663744),[])
def e66 : Row := ((⟨44,770026699901640704,5764625116294037707,6⟩,769990347298447360),[])
def e67 : Row := ((⟨59,2502799850671972352,5476377147956281547,6⟩,2356424066555191296),[])
def e68 : Row := ((⟨56,2502799850671972352,4971973989690785995,6⟩,2358402088091000832),[])
def e69 : Row := ((⟨50,2502799850671972352,4901042295559700683,6⟩,2500266558701445120),[])
def e70 : Row := ((⟨42,2502799850671972352,4899920793699369163,6⟩,2502789937887453184),[])
def e71 : Row := ((⟨55,3110790198413500416,4665729215029592267,6⟩,3099531199345074176),[])
def e72 : Row := ((⟨52,3110790198413500416,4634204017637998795,6⟩,3101501455461523456),[])
def e73 : Row := ((⟨50,3110790198413500416,4630826317917470923,6⟩,3108256906442973184),[])
def e74 : Row := ((⟨25,14987750260380794880,838914187,5⟩,14843635072170721280),[14166929509269426315,14166955897548492939,14166963594129887371,93219276907139211,93219225367531659,129237920623415435,129246699536568459,9922594723665858699,13953290139385254027,13957819989852737675,13957793601573671051])
def e75 : Row := ((⟨21,14987750260380794880,807456907,5⟩,14978743061126053888),[14498251945105739915])
def e76 : Row := ((⟨61,14987750260380794880,2305843010019053707,6⟩,5611220651823333376),[2349514873345724555,2349522569927118987,2417066806171979915,2979735009738674315,11640403658654666891,2435089983590420619,11572851725828411531,11572859422409805963])
def e77 : Row := ((⟨25,17221535675491549184,318820491,5⟩,17077420487281475584),[2889946828076535947,12111067065117626507])
def e78 : Row := ((⟨26,17221535675491549184,352374923,5⟩,16933305299205357568),[])
def e79 : Row := ((⟨56,17221535675491549184,72057594323193995,6⟩,16788907536775643136),[])
def e80 : Row := ((⟨21,17289089669996478464,271634571,5⟩,17280082470741737472),[])
def e81 : Row := ((⟨22,17289089669996478464,273731723,5⟩,17271075271486734336),[14017462035497144459,14017469732078538891,14087300815070220427,14089517430511816843,3001969470778691723,9477866596456517771,9917809648559509643,11928674578627612811,14017496120357605515])
def e82 : Row := ((⟨52,17289089669996478464,4503599896907915,6⟩,17261786528536068096),[11572605434717327499,11572613131298721931,11572886840974561419,11572894537555955851,11645232421159620747])
def e83 : Row := ((⟨61,10299503048323760128,3458764514089029771,6⟩,922973439766298624),[])
def e84 : Row := ((⟨62,10299503048323760128,5764607523302723723,6⟩,769886236807790592),[15170946490022809739,15170954186604204171,15170980574883270795])
def e85 : Row := ((⟨56,10299503048323760128,1224979098913263755,6⟩,9866874909607854080),[1282169526452277387,1282169577991884939])
def e86 : Row := ((⟨52,10299503048323760128,1157425104502706315,6⟩,10272199906863349760),[])
def e87 : Row := ((⟨25,17581836840492597248,234931339,5⟩,17437721651879870464),[1282147313156932747,11645195192655463563,15034998337445086347,15035024725724152971,15035032422305547403,15106527066123715723,13951038201867060363,13951038202133398667,13951064590146126987,13951064590412465291,15031928569434522763,15031936266015917195,15034435524930618507,15171539126558180491,15178559302143100043,15178575932522808459,15178593387003561099,15243594521572852875])
def e88 : Row := ((⟨59,17581836840492597248,576460752504800395,6⟩,8212089019655258112),[623497122017232011,623531206877693067,694974311354647691,6416542550964880523,6414579922709300363,9918337552116401291,9846860362778985611,9846894447639446667,9918372667769013387,9918388060931802251,15575456680441332875,15575456680977155211,15637662788005971083,15637943163471053963])
def e89 : Row := ((⟨25,18086239998489657344,117490827,5⟩,17942124809876930560),[2893311333859640459,12107676171459675275,9854750303250859147,14430407524659283083,15031928569317082251,15031936265898476683,15171539126440739979,15178559302025659531,15178593386886120587,15572360524601541771,15719023280586278027])
def e90 : Row := ((⟨28,18086239998489657344,352371851,5⟩,16933318493344890880),[])
def e91 : Row := ((⟨56,18086239998489657344,72057594121864331,6⟩,16788920731318616064),[9909373233431364747,9909390688178455691,13946561127810909323,14090675216375137419,14090692671122228363,14485030454839788683,14485047909586879627,14486993083095368843,14494055108304749707,15099481532906128523,15099490328462279819,15099490328994956427,15637670484469925003,15639913488190588043])
def e92 : Row := ((⟨22,18157171692918538240,71615627,5⟩,18139157294408007680),[12178590411062035595,4110110203384743051,4110390578849825931,1822597135370339467,3001943082902275211,11640410117885969547,11640410118152307851,11640410238145053835,11640410238411392139,14096321140147668107,14439414724162798731,11070738849613530251,12178590410795697291,4145576050450285707,6434282878919820427,9893039971036873867,9893039971271754891,9893039971303212171,9899768982465201291,11045680000901891211,11045680000933348491,11052689387560420491,11052706842041173131,11640401459231900811,11640401459498239115,12180833414516360331,12180833414782698635,14504725714586354827,14504725714821235851,14504725714852693131,14511454726014682251,15170991501450986635,15646396070755615883,15648358699011196043])
def e93 : Row := ((⟨50,18157171692918538240,1125899974263947,6⟩,18136624002438791168),[9846587683790701707,9846621768651162763,9918346330924958859,14440259149089784971,9846869141587543179,9846903226448004235,9918064873128117387,14422526225557013643,15097230832616916107,15099482615250732171,15637662787901375627,15637670484482770059,15637951942279611531,15639914570535191691])
def e94 : Row := ((⟨59,12896967328153993216,864691128522294411,6⟩,3527219507316654080),[])
def e95 : Row := ((⟨56,12896967328153993216,360287970256798859,6⟩,11599648060982951936),[])
def e96 : Row := ((⟨62,12896967328153993216,4899916394646258827,6⟩,2502659388182888448),[])
def e97 : Row := ((⟨50,12896967328153993216,289356276125713547,6⟩,12876419637674246144),[])
def e98 : Row := ((⟨25,10376081834068148224,1912651915,5⟩,10231966645858074624),[])
def e99 : Row := ((⟨21,10376081834068148224,1881194635,5⟩,10367074634813407232),[])
def e100 : Row := ((⟨61,10376081834068148224,2305843011092791435,6⟩,999552225510686720),[])
def e101 : Row := ((⟨25,12609867249246011392,1392558219,5⟩,12465752061035937792),[])
def e102 : Row := ((⟨56,12609867249246011392,72057595396931723,6⟩,12177239110530105344),[])
def e103 : Row := ((⟨21,12677421243688026112,1345372299,5⟩,12668414044433285120),[])
def e104 : Row := ((⟨52,12677421243688026112,4503600970645643,6⟩,12650118102227615744),[])
def e105 : Row := ((⟨61,10299503048252456960,3458764515162767499,6⟩,922973439694995456),[])
def e106 : Row := ((⟨56,10299503048252456960,1224979099987001483,6⟩,9866874909536550912),[])
def e107 : Row := ((⟨52,10299503048252456960,1157425105576444043,6⟩,10272199906792046592),[])
def e108 : Row := ((⟨44,10299503048252456960,1152939098135117963,6⟩,10299466695649263616),[])
def e109 : Row := ((⟨25,12970155219839090688,1308672139,5⟩,12826040031226363904),[10419709151502450827])
def e110 : Row := ((⟨59,12970155219839090688,576460753578541195,6⟩,3600407399001751552),[])
def e111 : Row := ((⟨25,13474558378104586240,1191231627,5⟩,13330443189491859456),[9825208849243619467,9825224242406408331,10419709151385010315])
def e112 : Row := ((⟨56,13474558378104586240,72057595195605131,6⟩,12177239110933544960),[])
def e113 : Row := ((⟨50,13545490072269225984,1125901048004747,6⟩,13524942381789478912),[])
def e114 : Row := ((⟨59,12896967327881363456,864691129596035211,6⟩,3527219507044024320),[])
def e115 : Row := ((⟨56,12896967327881363456,360287971330539659,6⟩,11599648060710322176),[])
def e116 : Row := ((⟨50,12896967327881363456,289356277199454347,6⟩,12876419637401616384),[])
def e117 : Row := ((⟨42,12896967327881363456,288234775339122827,6⟩,12896957415096844288),[])
def e118 : Row := ((⟨21,13812328350338777088,1081131147,5⟩,13803321150547165184),[10487263145732653195,9622554614070034571,9622563289903972491,9622572068817125515,10487228030080041099,9622545835156881547,9918393215146311819])
def e119 : Row := ((⟨52,13812328350338777088,4503600706404491,6⟩,12650118102781001728),[11644670726095552651])
def e120 : Row := ((⟨50,13815706050061402112,1125900985090187,6⟩,13524942381939425280),[10490060234593452171,9918400070315982987,9918679363447210123,11035536886665101451])
def e121 : Row := ((⟨55,13775173378537160704,54043196606431371,6⟩,4540542342613958656),[])
def e122 : Row := ((⟨52,13775173378537160704,22517999214837899,6⟩,12612963130979385344),[])
def e123 : Row := ((⟨50,13775173378537160704,19140299494310027,6⟩,13484409710415183872),[])
def e124 : Row := ((⟨38,13775173378537160704,18014674465374347,6⟩,13775173292637814784),[])
def e125 : Row := ((⟨61,233975473820139520,16140901065569648779,6⟩,80817901580582912),[])
def e126 : Row := ((⟨59,233975473820139520,14411518808659378315,6⟩,87599689703358464),[])
def e127 : Row := ((⟨55,233975473820139520,13871086853374918795,6⟩,222716474751713280),[13951094002568708235,13951076547821617291])
def e128 : Row := ((⟨61,769886237291184128,8070450533321719947,6⟩,616728665051627520),[])
def e129 : Row := ((⟨56,769886237291184128,5836665118145953931,6⟩,625488474710212608),[])
def e130 : Row := ((⟨52,769886237291184128,5769111123735396491,6⟩,760597494339207168),[])
def e131 : Row := ((⟨44,769886237291184128,5764625116294070411,6⟩,769849884687990784),[])
def e132 : Row := ((⟨59,2502659388061515776,5476377147956314251,6⟩,2356283603944734720),[])
def e133 : Row := ((⟨56,2502659388061515776,4971973989690818699,6⟩,2358261625480544256),[])
def e134 : Row := ((⟨50,2502659388061515776,4901042295559733387,6⟩,2500126096090988544),[])
def e135 : Row := ((⟨42,2502659388061515776,4899920793699401867,6⟩,2502649475276996608),[])
def e136 : Row := ((⟨55,3110649460925136896,4665729215029624971,6⟩,3099390461856710656),[])
def e137 : Row := ((⟨52,3110649460925136896,4634204017638031499,6⟩,3101360717973159936),[])
def e138 : Row := ((⟨50,3110649460925136896,4630826317917503627,6⟩,3108116168954609664),[])
def e139 : Row := ((⟨38,3110649460925136896,4629700692888567947,6⟩,3110649375025790976),[5281381389880574091])
def e140 : Row := ((⟨26,12681942435503539200,1409331339,5⟩,12393712059217346560),[])
def e141 : Row := ((⟨22,12681942435503539200,1346416779,5⟩,12663928036993795072),[9810888861126275211,9882381306189623435])
def e142 : Row := ((⟨62,12681942435503539200,4611686019769610379,6⟩,3152255255243392000),[])
def e143 : Row := ((⟨25,17221570859863639040,318812299,5⟩,17077455671653565440),[9846354707134853259,12116168919329583243,14422570480450187403])
def e144 : Row := ((⟨26,17221570859863639040,352366731,5⟩,16933340483577446400),[])
def e145 : Row := ((⟨56,17221570859863639040,72057594323185803,6⟩,16788942721147732992),[])
def e146 : Row := ((⟨21,17289124854368568320,271626379,5⟩,17280117655113827328),[9918416561661850763,12188230773856580747,14494073920508966027,14496035449253180555,13953360301437268107,13953632980320695435,13953641776380163211,13953641776413716619,14097755864944391307,14492948020602385547,14493510781577245835,14493510833116853387,14493792445532517515,14494003568944657547,14496316924229629067,14510892050367689867,14511454811342550155,14511454862882157707,16223174513631998091,16223447192515425419,16223455988574893195,16223455988608446603])
def e147 : Row := ((⟨22,17289124854368568320,273723531,5⟩,17271110455858824192),[5307847784623550603,5270138882297737355,9810888860053581963,14017462035497136267,14017469732078530699,14089517430511808651,14096553205283730571,14096555404273431691,5306167541877747851,5306167593417355403,7575981754072477835,7575981805612085387,14422570480434458763])
def e148 : Row := ((⟨52,17289124854368568320,4503599896899723,6⟩,17261821712908157952),[13951108553161093259,13957863901062541451,16227678113257271435])
def e149 : Row := ((⟨61,10299538232695849984,3458764514089021579,6⟩,923043808510477312),[])
def e150 : Row := ((⟨62,10299538232695849984,5764607523302715531,6⟩,769851052435702784),[15170946490022801547,15170954186604195979])
def e151 : Row := ((⟨56,10299538232695849984,1224979098913255563,6⟩,9866910093979943936),[])
def e152 : Row := ((⟨52,10299538232695849984,1157425104502698123,6⟩,10272235091235439616),[])
def e153 : Row := ((⟨26,10376117018440238080,1946198155,5⟩,10087886642154045440),[])
def e154 : Row := ((⟨22,10376117018440238080,1883283595,5⟩,10358102619930493952),[])
def e155 : Row := ((⟨62,10376117018440238080,4611686020306477195,6⟩,846429838180090880),[])
def e156 : Row := ((⟨26,14915745442833892352,889233547,5⟩,14627515066547699712),[])
def e157 : Row := ((⟨56,14915745442833892352,72057594860052619,6⟩,14483117304117986304),[])
def e158 : Row := ((⟨22,14983299437307364352,810590347,5⟩,14965285038797620224),[5307847785160417419,5270138882834604171,14096555404810298507,5306167542414614667,5306167593954222219])
def e159 : Row := ((⟨52,14983299437307364352,4503600433766539,6⟩,14955996295846953984),[])
def e160 : Row := ((⟨62,10299538232660198400,5764607523839582347,6⟩,769851052400051200),[15170946490559668363,15170954187141062795])
def e161 : Row := ((⟨56,10299538232660198400,1224979099450122379,6⟩,9866910093944292352),[])
def e162 : Row := ((⟨52,10299538232660198400,1157425105039564939,6⟩,10272235091199788032),[])
def e163 : Row := ((⟨44,10299538232660198400,1152939097598238859,6⟩,10299466695684916224),[])
def e164 : Row := ((⟨26,15924551760305456128,654352523,5⟩,15636321383079739392),[13878769432762032267,15575440050514601099,15575448829427754123])
def e165 : Row := ((⟨56,15924551760305456128,72057594625171595,6⟩,14483117305058558976),[5849628841865421963,5885094688930964619,13953574896341918859,13953592213650056331,14494355344200081547,14494355395739689099,15648324752107676811])
def e166 : Row := ((⟨26,15420148602039960576,771793035,5⟩,15131918224814243840),[1282151728380420235,1282151729453899915,13878769432879472779,13950545603480297611])
def e167 : Row := ((⟨59,15420148602039960576,576460753008107659,6⟩,5906285593126765568),[5306730630578479243,6423904812069593227,6459370659135135883,6459863172697596043,6459933471649603723,11070714660726809739,11070714661800289419,11071277474314757259,5235183141216362635,5306660330553778315,6423904863609200779,6459370710674743435,11070714661799502987,14422504511077917835,15646354427388142731])
def e168 : Row := ((⟨56,15347525859092464640,216172782684250251,6⟩,13906091403845567488),[])
def e169 : Row := ((⟨59,15347525859092464640,720575940949745803,6⟩,5833662850179269632),[])
def e170 : Row := ((⟨49,15347525859092464640,144678138599743627,6⟩,15335985385047327744),[])
def e171 : Row := ((⟨41,15347525859092464640,144117387669577867,6⟩,15347515963487814656),[])
def e172 : Row := ((⟨22,16127213743749989376,544252043,5⟩,16109199344166503424),[15170946472980292747,15170954169561687179,9478984526097064075,9479037560353235083,9479054877661372555,10487228029040107659,10487228030113587339,13946326639776669835,9479248666568991883,9479265983877129355,9479266121316082827,10631906013507265675,10631906150946219147,11134890818952799371,13946322516608065675,13946339833916203147,14089527326235992203,14089544780983083147,14090670544457343115,14090934684929270923,14090952002237408395,14090952139676361867,14504709239075808395,15168992520558650507,15242448813646193803,15243574713485927563])
def e173 : Row := ((⟨52,16127213743749989376,4503600167428235,6⟩,14955996296937473024),[])
def e174 : Row := ((⟨52,16090621859342844928,13510799421120651,6⟩,14919404412530328576),[])
def e175 : Row := ((⟨55,16090621859342844928,45035996812714123,6⟩,6846983624164901888),[14097707539116631179])
def e176 : Row := ((⟨49,16090621859342844928,9570149747171467,6⟩,15943973396476593152),[])
def e177 : Row := ((⟨37,16090621859342844928,9007337232703627,6⟩,16090621790623368192),[])
def e178 : Row := ((⟨62,923043809566393344,8070450532784840843,6⟩,616728665087280128),[])
def e179 : Row := ((⟨56,923043809566393344,3530822108395380875,6⟩,634530858909565952),[])
def e180 : Row := ((⟨52,923043809566393344,3463268113984823435,6⟩,904747867359675392),[])
def e181 : Row := ((⟨44,923043809566393344,3458782106543497355,6⟩,922972272591111168),[])
def e182 : Row := ((⟨62,387133046095348736,16140901065032769675,6⟩,80817901616235520),[])
def e183 : Row := ((⟨59,387133046095348736,12105675798908805259,6⟩,96642073902711808),[])
def e184 : Row := ((⟨55,387133046095348736,11565243843624345739,6⟩,366866847772181504),[])
def e185 : Row := ((⟨56,4962225118527095808,2522015791864389771,6⟩,4673712167870268416),[])
def e186 : Row := ((⟨59,4962225118527095808,3026418950129885323,6⟩,4671734146334458880),[])
def e187 : Row := ((⟨49,4962225118527095808,2450521147779883147,6⟩,4959691843736699904),[])
def e188 : Row := ((⟨41,4962225118527095808,2449960396849717387,6⟩,4962215222922445824),[])
def e189 : Row := ((⟨52,5570213129806414848,2319353808632717451,6⟩,5551917187599696896),[])
def e190 : Row := ((⟨55,5570213129806414848,2350879006024310923,6⟩,5549946931483247616),[])
def e191 : Row := ((⟨49,5570213129806414848,2315413158958768267,6⟩,5567679855016018944),[])
def e192 : Row := ((⟨37,5570213129806414848,2314850346444300427,6⟩,5570213061086938112),[])
def e193 : Row := ((⟨25,3386565581001196544,3540025483,5⟩,3242450392925340672),[])
def e194 : Row := ((⟨56,3386565581001196544,72057597544398987,6⟩,2953937442285290496),[])
def e195 : Row := ((⟨21,3454119575443211264,3492839563,5⟩,3445112376188470272),[])
def e196 : Row := ((⟨52,3454119575443211264,4503603118112907,6⟩,3426816433982800896),[])
def e197 : Row := ((⟨44,3458605582886634496,17595675742347,6⟩,3458498861539263488),[])
def e198 : Row := ((⟨61,1076201380007642112,3458764517310234763,6⟩,923043808304956416),[])
def e199 : Row := ((⟨56,1076201380007642112,1224979102134468747,6⟩,643573241291736064),[])
def e200 : Row := ((⟨52,1076201380007642112,1157425107723911307,6⟩,1048898238547231744),[])
def e201 : Row := ((⟨44,1076201380007642112,1152939100282585227,6⟩,1076094658660271104),[])
def e202 : Row := ((⟨25,4251256709457121280,3338698891,5⟩,4107141521381265408),[])
def e203 : Row := ((⟨56,4251256709457121280,72057597343072395,6⟩,2953937442286080000),[])
def e204 : Row := ((⟨50,4322188403621761024,1125903195472011,6⟩,4301640713142013952),[])
def e205 : Row := ((⟨42,4323309905482092544,4401334879371,6⟩,4323229623953395712),[])
def e206 : Row := ((⟨59,3673665659233898496,864691131743502475,6⟩,3527289875251335168),[])
def e207 : Row := ((⟨56,3673665659233898496,360287973478006923,6⟩,2376346392062857216),[])
def e208 : Row := ((⟨50,3673665659233898496,289356279346921611,6⟩,3653117968754151424),[])
def e209 : Row := ((⟨42,3673665659233898496,288234777486590091,6⟩,3673585377705201664),[])
def e210 : Row := ((⟨21,4589026681557095424,3228598411,5⟩,4580019482302354432),[])
def e211 : Row := ((⟨52,4589026681557095424,4503602853871755,6⟩,3426816433999320064),[])
def e212 : Row := ((⟨50,4592404381279720448,1125903132557451,6⟩,4301640713157743616),[])
def e213 : Row := ((⟨55,4551871709755479040,54043198753898635,6⟩,4540612710687052800),[])
def e214 : Row := ((⟨52,4551871709755479040,22518001362305163,6⟩,3389661462197703680),[])
def e215 : Row := ((⟨50,4551871709755479040,19140301641777291,6⟩,4261108041633502208),[])
def e216 : Row := ((⟨38,4551871709755479040,18014676612841611,6⟩,4551801255111955456),[])
def e217 : Row := ((⟨61,769886236620100608,8070450535469187211,6⟩,616728664917414912),[])
def e218 : Row := ((⟨56,769886236620100608,5836665120293421195,6⟩,625488474039129088),[])
def e219 : Row := ((⟨52,769886236620100608,5769111125882863755,6⟩,760597493668123648),[])
def e220 : Row := ((⟨44,769886236620100608,5764625118441537675,6⟩,769849884016903168),[])
def e221 : Row := ((⟨59,2502659387390432256,5476377150103781515,6⟩,2356283603407868928),[])
def e222 : Row := ((⟨56,2502659387390432256,4971973991838285963,6⟩,2358261624809460736),[])
def e223 : Row := ((⟨50,2502659387390432256,4901042297707200651,6⟩,2500126095419905024),[])
def e224 : Row := ((⟨42,2502659387390432256,4899920795846869131,6⟩,2502649474605912064),[])
def e225 : Row := ((⟨55,3110649460254053376,4665729217177092235,6⟩,3099390461185627136),[])
def e226 : Row := ((⟨52,3110649460254053376,4634204019785498763,6⟩,3101360717302076416),[])
def e227 : Row := ((⟨50,3110649460254053376,4630826320064970891,6⟩,3108116168283526144),[])
def e228 : Row := ((⟨38,3110649460254053376,4629700695036035211,6⟩,3110649374354707456),[])
def e229 : Row := ((⟨44,3152285766574674944,4611773982578868363,6⟩,3152249413971477504),[])
def e230 : Row := ((⟨42,3152285766574674944,4611760788439335051,6⟩,3152275853790154752),[])
def e231 : Row := ((⟨38,3152285766574674944,4611756665270730891,6⟩,3152285680675329024),[])
def e232 : Row := ((⟨26,5692408590216987648,3036709003,5⟩,5404178214065012736),[])
def e233 : Row := ((⟨56,5692408590216987648,72057597007528075,6⟩,5259780451501081600),[])
def e234 : Row := ((⟨22,5759962584690459648,2958065803,5⟩,5741948186180715520),[263801790608475275])
def e235 : Row := ((⟨52,5759962584690459648,4503602581241995,6⟩,5732659443230049280),[])
def e236 : Row := ((⟨44,5764448592135980032,17595138871435,6⟩,5764341870788609024),[])
def e237 : Row := ((⟨62,1076201380043293696,5764607525987057803,6⟩,769886236637922304),[])
def e238 : Row := ((⟨56,1076201380043293696,1224979101597597835,6⟩,643573241327387648),[])
def e239 : Row := ((⟨52,1076201380043293696,1157425107187040395,6⟩,1048898238582883328),[])
def e240 : Row := ((⟨44,1076201380043293696,1152939099745714315,6⟩,1076094658695922688),[])
def e241 : Row := ((⟨26,6701214906749031424,2801827979,5⟩,6412984530597056512),[5195863575638605963,584126979676344459])
def e242 : Row := ((⟨56,6701214906749031424,72057596772647051,6⟩,5259780451502134272),[])
def e243 : Row := ((⟨56,6124189005536039936,216172784831725707,6⟩,4682754550289142784),[])
def e244 : Row := ((⟨59,6124189005536039936,720575943097221259,6⟩,5833698033477620736),[])
def e245 : Row := ((⟨49,6124189005536039936,144678140747219083,6⟩,6112648531490903040),[])
def e246 : Row := ((⟨41,6124189005536039936,144117389817053323,6⟩,6124143925559301120),[])
def e247 : Row := ((⟨22,6903876890059346944,2691727499,5⟩,6885862491549602816),[129230208593073291,5263417570017706123,5875629819071594635,5875625695902990475,6416270956426462347,6019103184397829259,651680974055444619,669695372564664459,669686576471643275,669688638055945355,5281427347142116491,5875902497938506891,5947608540313322635,6416334453222966411,6523506342663324811])
def e248 : Row := ((⟨52,6903876890059346944,4503602314903691,6⟩,5732659443246830592),[])
def e249 : Row := ((⟨52,6867285005652202496,13510801568596107,6⟩,5696067558839686144),[])
def e250 : Row := ((⟨55,6867285005652202496,45035998960189579,6⟩,6847018807329035264),[])
def e251 : Row := ((⟨49,6867285005652202496,9570151894646923,6⟩,6720636542785950720),[])
def e252 : Row := ((⟨37,6867285005652202496,9007339380179083,6⟩,6867249752560636928),[])
def e253 : Row := ((⟨62,923043808358437888,8070450534932316299,6⟩,616728664953066496),[])
def e254 : Row := ((⟨56,923043808358437888,3530822110542856331,6⟩,634530857701610496),[])
def e255 : Row := ((⟨52,923043808358437888,3463268116132298891,6⟩,904747866151719936),[])
def e256 : Row := ((⟨44,923043808358437888,3458782108690972811,6⟩,922972271383151616),[])
def e257 : Row := ((⟨56,4962225117319140352,2522015794011865227,6⟩,4673712166662312960),[])
def e258 : Row := ((⟨59,4962225117319140352,3026418952277360779,6⟩,4671734145260721152),[])
def e259 : Row := ((⟨49,4962225117319140352,2450521149927358603,6⟩,4959691842528744448),[])
def e260 : Row := ((⟨41,4962225117319140352,2449960398997192843,6⟩,4962215221714490368),[])
def e261 : Row := ((⟨52,5570213128598459392,2319353810780192907,6⟩,5551917186391741440),[])
def e262 : Row := ((⟨55,5570213128598459392,2350879008171786379,6⟩,5549946930275292160),[])
def e263 : Row := ((⟨49,5570213128598459392,2315413161106243723,6⟩,5567679853808063488),[])
def e264 : Row := ((⟨37,5570213128598459392,2314850348591775883,6⟩,5570213059878982656),[])
def e265 : Row := ((⟨44,5611288683988915200,2305895788456214667,6⟩,5611217147013628928),[])
def e266 : Row := ((⟨41,5611288683988915200,2305880395293425803,6⟩,5611278788384265216),[])
def e267 : Row := ((⟨37,5611288683988915200,2305878333709123723,6⟩,5611288615269438464),[])
def e268 : Row := ((⟨28,8286481975585280000,2634055819,5⟩,7133560470977380352),[])
def e269 : Row := ((⟨56,8286481975585280000,72057596403548299,6⟩,6989162708414238720),[])
def e270 : Row := ((⟨22,8357413669980606464,2353299595,5⟩,8339399271470075904),[263775401926758539])
def e271 : Row := ((⟨50,8357413669980606464,1125902255947915,6⟩,8336865979500859392),[])
def e272 : Row := ((⟨42,8358535171845132288,4400395355275,6⟩,8358454890316435456),[129248075501835403,255973387674883211,264883829906379915,255973387672786059,264901284387132555,264945402557535371,2435081189110879371,2561814197863224459,2561814197865321611])
def e273 : Row := ((⟨56,3673665659472973824,360287972538482827,6⟩,2376346392301932544),[])
def e274 : Row := ((⟨62,3673665659472973824,4899916396927942795,6⟩,2502659387612467200),[])
def e275 : Row := ((⟨50,3673665659472973824,289356278407397515,6⟩,3653117968993226752),[])
def e276 : Row := ((⟨42,3673665659472973824,288234776547065995,6⟩,3673585377944276992),[])
def e277 : Row := ((⟨28,8430597163661399040,2600501387,5⟩,7277675659053499392),[])
def e278 : Row := ((⟨56,8430597163661399040,72057596369993867,6⟩,6989162708414501888),[])
def e279 : Row := ((⟨56,6124189005739463680,216172784429072523,6⟩,4682754550492566528),[])
def e280 : Row := ((⟨61,6124189005739463680,2449958199604838539,6⟩,4962225117505786880),[])
def e281 : Row := ((⟨49,6124189005739463680,144678140344565899,6⟩,6112648531694326784),[])
def e282 : Row := ((⟨41,6124189005739463680,144117389414400139,6⟩,6124143925762724864),[])
def e283 : Row := ((⟨56,3527289875507450880,936748724774797451,6⟩,2374085796395488256),[])
def e284 : Row := ((⟨62,3527289875507450880,5476377149164257419,6⟩,2356283603646944256),[])
def e285 : Row := ((⟨50,3527289875507450880,865817030643712139,6⟩,3508993984841126912),[])
def e286 : Row := ((⟨42,3527289875507450880,864695528783380619,6⟩,3527218390071775232),[])
def e287 : Row := ((⟨56,5833698033697821696,792633536698941579,6⟩,4680493954585859072),[])
def e288 : Row := ((⟨61,5833698033697821696,3026418951874707595,6⟩,4671734145464144896),[])
def e289 : Row := ((⟨49,5833698033697821696,721138892614434955,6⟩,5824409359466370048),[])
def e290 : Row := ((⟨41,5833698033697821696,720578141684269195,6⟩,5833661749814105088),[])
def e291 : Row := ((⟨50,8174446139046892544,579838454305685643,6⟩,8156150248380568576),[])
def e292 : Row := ((⟨49,8174446139046892544,579275504352264331,6⟩,8165157464815440896),[])
def e293 : Row := ((⟨55,8174446139046892544,614741351417806987,6⟩,8147424541282669568),[])
def e294 : Row := ((⟨42,8212157188856353792,576473948724691083,6⟩,8212085703420678144),[])
def e295 : Row := ((⟨41,8212157188856353792,576471749701435531,6⟩,8212120904972637184),[])
def e296 : Row := ((⟨56,157396687369016320,15060037156074455179,6⟩,12998924788044800),[])
def e297 : Row := ((⟨52,157396687369016320,14992483161663897739,6⟩,148107944417039360),[])
def e298 : Row := ((⟨44,157396687369016320,14987997154222571659,6⟩,157360334765818880),[])
def e299 : Row := ((⟨28,157396687369016320,14987979562304962699,6⟩,157396687351186432),[])
def e300 : Row := ((⟨56,160787581430404096,14195346027619319947,6⟩,16389818849432576),[])
def e301 : Row := ((⟨50,160787581430404096,14124414333488234635,6⟩,158254289459876864),[])
def e302 : Row := ((⟨42,160787581430404096,14123292831627903115,6⟩,160777668645883904),[])
def e303 : Row := ((⟨26,160787581430404096,14123288433648500875,6⟩,160787581413363712),[])
def e304 : Row := ((⟨52,228345699072480256,13857576055566532747,6⟩,219056956120503296),[])
def e305 : Row := ((⟨50,228345699072480256,13854198355846004875,6⟩,225812407101953024),[])
def e306 : Row := ((⟨38,228345699072480256,13853072730817069195,6⟩,228345613173134336),[13935050136279617675])
def e307 : Row := ((⟨22,228345699072480256,13853072455943356555,6⟩,228345699071169536),[])
def e308 : Row := ((⟨44,233953208378332160,13835146018359902347,6⟩,233916855775134720),[])
def e309 : Row := ((⟨42,233953208378332160,13835132824220369035,6⟩,233943295593811968),[])
def e310 : Row := ((⟨38,233953208378332160,13835128701051764875,6⟩,233953122478986240),[])
def e311 : Row := ((⟨56,310554259071702016,12754194146860761227,6⟩,22041308414874624),[])
def e312 : Row := ((⟨52,310554259071702016,12686640152450203787,6⟩,292258316864984064),[])
def e313 : Row := ((⟨44,310554259071702016,12682154145008877707,6⟩,310482722096415744),[])
def e314 : Row := ((⟨28,310554259071702016,12682136553091268747,6⟩,310554259053872128),[])
def e315 : Row := ((⟨56,314510302143321088,11745387830329770123,6⟩,25997351486493696),[])
def e316 : Row := ((⟨49,314510302143321088,11673893186245263499,6⟩,311977027352925184),[])
def e317 : Row := ((⟨41,314510302143321088,11673332435315097739,6⟩,314500406538671104),[])
def e318 : Row := ((⟨25,314510302143321088,11673330236325396619,6⟩,314510302126543872),[])
def e319 : Row := ((⟨52,382066358169637888,11542725847098097803,6⟩,363770415962919936),[])
def e320 : Row := ((⟨49,382066358169637888,11538785197424148619,6⟩,379533083379241984),[])
def e321 : Row := ((⟨37,382066358169637888,11538222384909680779,6⟩,382066289450161152),[])
def e322 : Row := ((⟨21,382066358169637888,11538222247472824459,6⟩,382066358168589312),[])
def e323 : Row := ((⟨44,387113116543226880,11529267824774119563,6⟩,387041579567940608),[])
def e324 : Row := ((⟨41,387113116543226880,11529252431611330699,6⟩,387103220938576896),[])
def e325 : Row := ((⟨37,387113116543226880,11529250370027028619,6⟩,387113047823750144),[])
def e326 : Row := ((⟨56,1185418069308347392,10160120761495355531,6⟩,32213990196384768),[])
def e327 : Row := ((⟨50,1185418069308347392,10089189067364270219,6⟩,1167122178642023424),[])
def e328 : Row := ((⟨42,1185418069308347392,10088067565503938699,6⟩,1185346583872671744),[])
def e329 : Row := ((⟨26,1185418069308347392,10088063167524536459,6⟩,1185418069291307008),[])
def e330 : Row := ((⟨56,1185983218318578688,10016005573419499659,6⟩,32779139206616064),[])
def e331 : Row := ((⟨49,1185983218318578688,9944510929334993035,6⟩,1176694544087127040),[])
def e332 : Row := ((⟨41,1185983218318578688,9943950178404827275,6⟩,1185946934434862080),[])
def e333 : Row := ((⟨25,1185983218318578688,9943947979415126155,6⟩,1185983218301801472),[])
def e334 : Row := ((⟨50,1256917111506473984,9803210491026243723,6⟩,1238621220840150016),[])
def e335 : Row := ((⟨49,1256917111506473984,9802647541072822411,6⟩,1247628437275022336),[11036743120461268107,9829728804647507083,9893060674373850251,9893058612789548171,9901786398651880587,10982650309254349963])
def e336 : Row := ((⟨42,1258599364296971264,9799845985445249163,6⟩,1258527878861295616),[])
def e337 : Row := ((⟨41,1258599364296971264,9799843786421993611,6⟩,1258563080413254656),[9810840363113415819,9810874447973876875,9810910663138116747,9810944747998577803,11034780492205687947])
def e338 : Row := ((⟨52,1658308949506790400,9281918834158108811,6⟩,505105901202707456),[])
def e339 : Row := ((⟨50,1658308949506790400,9278541134437580939,6⟩,1369797081198236672),[])
def e340 : Row := ((⟨38,1658308949506790400,9277415509408645259,6⟩,1658238494863266816),[])
def e341 : Row := ((⟨22,1658308949506790400,9277415234534932619,6⟩,1658308949505479680),[])
def e342 : Row := ((⟨52,1658872036901262336,9272911634903367819,6⟩,505668988597179392),[])
def e343 : Row := ((⟨49,1658872036901262336,9268970985229418635,6⟩,1514475373848695808),[])
def e344 : Row := ((⟨37,1658872036901262336,9268408172714950795,6⟩,1658836783809696768),[9484919896842474635])
def e345 : Row := ((⟨21,1658872036901262336,9268408035278094475,6⟩,1658872036900213760),[])
def e346 : Row := ((⟨50,1662249874062840832,9262778535741784203,6⟩,1373738005754287104),[9407006355412522123,9479063949416895627,9479345424393344139,9479345424395441291,10559927860019365003])
def e347 : Row := ((⟨49,1662249874062840832,9262215585788362891,6⟩,1517853211010274304),[10563822278415777931])
def bundle : List Row := (((((([e0,e1,e2,e3,e4] ++ [e5,e6,e7,e8,e9]) ++ ([e10,e11,e12,e13,e14] ++ [e15,e16,e17,e18,e19,e20])) ++ (([e21,e22,e23,e24,e25] ++ [e26,e27,e28,e29,e30,e31]) ++ ([e32,e33,e34,e35,e36] ++ [e37,e38,e39,e40,e41,e42]))) ++ ((([e43,e44,e45,e46,e47] ++ [e48,e49,e50,e51,e52,e53]) ++ ([e54,e55,e56,e57,e58] ++ [e59,e60,e61,e62,e63,e64])) ++ (([e65,e66,e67,e68,e69] ++ [e70,e71,e72,e73,e74,e75]) ++ ([e76,e77,e78,e79,e80] ++ [e81,e82,e83,e84,e85,e86])))) ++ (((([e87,e88,e89,e90,e91] ++ [e92,e93,e94,e95,e96]) ++ ([e97,e98,e99,e100,e101] ++ [e102,e103,e104,e105,e106,e107])) ++ (([e108,e109,e110,e111,e112] ++ [e113,e114,e115,e116,e117,e118]) ++ ([e119,e120,e121,e122,e123] ++ [e124,e125,e126,e127,e128,e129]))) ++ ((([e130,e131,e132,e133,e134] ++ [e135,e136,e137,e138,e139,e140]) ++ ([e141,e142,e143,e144,e145] ++ [e146,e147,e148,e149,e150,e151])) ++ (([e152,e153,e154,e155,e156] ++ [e157,e158,e159,e160,e161,e162]) ++ ([e163,e164,e165,e166,e167] ++ [e168,e169,e170,e171,e172,e173]))))) ++ ((((([e174,e175,e176,e177,e178] ++ [e179,e180,e181,e182,e183]) ++ ([e184,e185,e186,e187,e188] ++ [e189,e190,e191,e192,e193,e194])) ++ (([e195,e196,e197,e198,e199] ++ [e200,e201,e202,e203,e204,e205]) ++ ([e206,e207,e208,e209,e210] ++ [e211,e212,e213,e214,e215,e216]))) ++ ((([e217,e218,e219,e220,e221] ++ [e222,e223,e224,e225,e226,e227]) ++ ([e228,e229,e230,e231,e232] ++ [e233,e234,e235,e236,e237,e238])) ++ (([e239,e240,e241,e242,e243] ++ [e244,e245,e246,e247,e248,e249]) ++ ([e250,e251,e252,e253,e254] ++ [e255,e256,e257,e258,e259,e260])))) ++ (((([e261,e262,e263,e264,e265] ++ [e266,e267,e268,e269,e270]) ++ ([e271,e272,e273,e274,e275] ++ [e276,e277,e278,e279,e280,e281])) ++ (([e282,e283,e284,e285,e286] ++ [e287,e288,e289,e290,e291,e292]) ++ ([e293,e294,e295,e296,e297] ++ [e298,e299,e300,e301,e302,e303]))) ++ ((([e304,e305,e306,e307,e308] ++ [e309,e310,e311,e312,e313,e314]) ++ ([e315,e316,e317,e318,e319] ++ [e320,e321,e322,e323,e324,e325])) ++ (([e326,e327,e328,e329,e330] ++ [e331,e332,e333,e334,e335,e336]) ++ ([e337,e338,e339,e340,e341] ++ [e342,e343,e344,e345,e346,e347]))))))
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem selected : front 9 start = bundle.map Prod.fst := by decide +kernel
theorem coverAtPair {a b : List (Row)} (ha : a.all pass = true)
    (hb : b.all pass = true) : (a ++ b).all pass = true := by
  rw [List.all_append,ha,hb]; rfl
theorem coverAtStep {e : Row} {ys : List (Row)}
    (h : pass e = true) (t : ys.all pass = true) :
    (e::ys).all pass = true := Bool.and_eq_true_iff.mpr ⟨h,t⟩
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
mutual
  theorem coverAt347 : pass (e347) = true := by decide +kernel
  theorem coverAt346 : pass (e346) = true := by decide +kernel
  theorem coverAt345 : pass (e345) = true := by decide +kernel
end
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
mutual
  theorem coverAt344 : pass (e344) = true := by decide +kernel
  theorem coverAt343 : pass (e343) = true := by decide +kernel
  theorem coverAt342 : pass (e342) = true := by decide +kernel
end
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
mutual
  theorem coverAt341 : pass (e341) = true := by decide +kernel
  theorem coverAt340 : pass (e340) = true := by decide +kernel
  theorem coverAt339 : pass (e339) = true := by decide +kernel
end
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
mutual
  theorem coverAt338 : pass (e338) = true := by decide +kernel
  theorem coverAt337 : pass (e337) = true := by decide +kernel
  theorem coverAt336 : pass (e336) = true := by decide +kernel
end
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
mutual
  theorem coverAt335 : pass (e335) = true := by decide +kernel
  theorem coverAt334 : pass (e334) = true := by decide +kernel
  theorem coverAt333 : pass (e333) = true := by decide +kernel
end
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
mutual
  theorem coverAt332 : pass (e332) = true := by decide +kernel
  theorem coverAt331 : pass (e331) = true := by decide +kernel
  theorem coverAt330 : pass (e330) = true := by decide +kernel
end
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
mutual
  theorem coverAt329 : pass (e329) = true := by decide +kernel
  theorem coverAt328 : pass (e328) = true := by decide +kernel
  theorem coverAt327 : pass (e327) = true := by decide +kernel
end
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
mutual
  theorem coverAt326 : pass (e326) = true := by decide +kernel
  theorem coverAt325 : pass (e325) = true := by decide +kernel
  theorem coverAt324 : pass (e324) = true := by decide +kernel
end
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
mutual
  theorem coverAt323 : pass (e323) = true := by decide +kernel
  theorem coverAt322 : pass (e322) = true := by decide +kernel
  theorem coverAt321 : pass (e321) = true := by decide +kernel
end
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
mutual
  theorem coverAt320 : pass (e320) = true := by decide +kernel
  theorem coverAt319 : pass (e319) = true := by decide +kernel
  theorem coverAt318 : pass (e318) = true := by decide +kernel
end
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
mutual
  theorem coverAt317 : pass (e317) = true := by decide +kernel
  theorem coverAt316 : pass (e316) = true := by decide +kernel
  theorem coverAt315 : pass (e315) = true := by decide +kernel
end
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
mutual
  theorem coverAt314 : pass (e314) = true := by decide +kernel
  theorem coverAt313 : pass (e313) = true := by decide +kernel
  theorem coverAt312 : pass (e312) = true := by decide +kernel
end
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
mutual
  theorem coverAt311 : pass (e311) = true := by decide +kernel
  theorem coverAt310 : pass (e310) = true := by decide +kernel
  theorem coverAt309 : pass (e309) = true := by decide +kernel
end
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
mutual
  theorem coverAt308 : pass (e308) = true := by decide +kernel
  theorem coverAt307 : pass (e307) = true := by decide +kernel
  theorem coverAt306 : pass (e306) = true := by decide +kernel
end
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
mutual
  theorem coverAt305 : pass (e305) = true := by decide +kernel
  theorem coverAt304 : pass (e304) = true := by decide +kernel
  theorem coverAt303 : pass (e303) = true := by decide +kernel
end
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
mutual
  theorem coverAt302 : pass (e302) = true := by decide +kernel
  theorem coverAt301 : pass (e301) = true := by decide +kernel
  theorem coverAt300 : pass (e300) = true := by decide +kernel
end
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
mutual
  theorem coverAt299 : pass (e299) = true := by decide +kernel
  theorem coverAt298 : pass (e298) = true := by decide +kernel
  theorem coverAt297 : pass (e297) = true := by decide +kernel
end
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
mutual
  theorem coverAt296 : pass (e296) = true := by decide +kernel
  theorem coverAt295 : pass (e295) = true := by decide +kernel
  theorem coverAt294 : pass (e294) = true := by decide +kernel
end
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
mutual
  theorem coverAt293 : pass (e293) = true := by decide +kernel
  theorem coverAt292 : pass (e292) = true := by decide +kernel
  theorem coverAt291 : pass (e291) = true := by decide +kernel
end
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
mutual
  theorem coverAt290 : pass (e290) = true := by decide +kernel
  theorem coverAt289 : pass (e289) = true := by decide +kernel
  theorem coverAt288 : pass (e288) = true := by decide +kernel
end
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
mutual
  theorem coverAt287 : pass (e287) = true := by decide +kernel
  theorem coverAt286 : pass (e286) = true := by decide +kernel
  theorem coverAt285 : pass (e285) = true := by decide +kernel
end
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
mutual
  theorem coverAt284 : pass (e284) = true := by decide +kernel
  theorem coverAt283 : pass (e283) = true := by decide +kernel
  theorem coverAt282 : pass (e282) = true := by decide +kernel
end
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
mutual
  theorem coverAt281 : pass (e281) = true := by decide +kernel
  theorem coverAt280 : pass (e280) = true := by decide +kernel
  theorem coverAt279 : pass (e279) = true := by decide +kernel
end
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
mutual
  theorem coverAt278 : pass (e278) = true := by decide +kernel
  theorem coverAt277 : pass (e277) = true := by decide +kernel
  theorem coverAt276 : pass (e276) = true := by decide +kernel
end
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
mutual
  theorem coverAt275 : pass (e275) = true := by decide +kernel
  theorem coverAt274 : pass (e274) = true := by decide +kernel
  theorem coverAt273 : pass (e273) = true := by decide +kernel
end
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
mutual
  theorem coverAt272 : pass (e272) = true := by decide +kernel
  theorem coverAt271 : pass (e271) = true := by decide +kernel
  theorem coverAt270 : pass (e270) = true := by decide +kernel
end
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
mutual
  theorem coverAt269 : pass (e269) = true := by decide +kernel
  theorem coverAt268 : pass (e268) = true := by decide +kernel
  theorem coverAt267 : pass (e267) = true := by decide +kernel
end
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
mutual
  theorem coverAt266 : pass (e266) = true := by decide +kernel
  theorem coverAt265 : pass (e265) = true := by decide +kernel
  theorem coverAt264 : pass (e264) = true := by decide +kernel
end
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
mutual
  theorem coverAt263 : pass (e263) = true := by decide +kernel
  theorem coverAt262 : pass (e262) = true := by decide +kernel
  theorem coverAt261 : pass (e261) = true := by decide +kernel
end
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
mutual
  theorem coverAt260 : pass (e260) = true := by decide +kernel
  theorem coverAt259 : pass (e259) = true := by decide +kernel
  theorem coverAt258 : pass (e258) = true := by decide +kernel
end
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
mutual
  theorem coverAt257 : pass (e257) = true := by decide +kernel
  theorem coverAt256 : pass (e256) = true := by decide +kernel
  theorem coverAt255 : pass (e255) = true := by decide +kernel
end
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
mutual
  theorem coverAt254 : pass (e254) = true := by decide +kernel
  theorem coverAt253 : pass (e253) = true := by decide +kernel
  theorem coverAt252 : pass (e252) = true := by decide +kernel
end
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
mutual
  theorem coverAt251 : pass (e251) = true := by decide +kernel
  theorem coverAt250 : pass (e250) = true := by decide +kernel
  theorem coverAt249 : pass (e249) = true := by decide +kernel
end
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
mutual
  theorem coverAt248 : pass (e248) = true := by decide +kernel
  theorem coverAt247 : pass (e247) = true := by decide +kernel
  theorem coverAt246 : pass (e246) = true := by decide +kernel
end
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
mutual
  theorem coverAt245 : pass (e245) = true := by decide +kernel
  theorem coverAt244 : pass (e244) = true := by decide +kernel
  theorem coverAt243 : pass (e243) = true := by decide +kernel
end
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
mutual
  theorem coverAt242 : pass (e242) = true := by decide +kernel
  theorem coverAt241 : pass (e241) = true := by decide +kernel
  theorem coverAt240 : pass (e240) = true := by decide +kernel
end
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
mutual
  theorem coverAt239 : pass (e239) = true := by decide +kernel
  theorem coverAt238 : pass (e238) = true := by decide +kernel
  theorem coverAt237 : pass (e237) = true := by decide +kernel
end
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
mutual
  theorem coverAt236 : pass (e236) = true := by decide +kernel
  theorem coverAt235 : pass (e235) = true := by decide +kernel
  theorem coverAt234 : pass (e234) = true := by decide +kernel
end
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
mutual
  theorem coverAt233 : pass (e233) = true := by decide +kernel
  theorem coverAt232 : pass (e232) = true := by decide +kernel
  theorem coverAt231 : pass (e231) = true := by decide +kernel
end
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
mutual
  theorem coverAt230 : pass (e230) = true := by decide +kernel
  theorem coverAt229 : pass (e229) = true := by decide +kernel
  theorem coverAt228 : pass (e228) = true := by decide +kernel
end
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
mutual
  theorem coverAt227 : pass (e227) = true := by decide +kernel
  theorem coverAt226 : pass (e226) = true := by decide +kernel
  theorem coverAt225 : pass (e225) = true := by decide +kernel
end
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
mutual
  theorem coverAt224 : pass (e224) = true := by decide +kernel
  theorem coverAt223 : pass (e223) = true := by decide +kernel
  theorem coverAt222 : pass (e222) = true := by decide +kernel
end
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
mutual
  theorem coverAt221 : pass (e221) = true := by decide +kernel
  theorem coverAt220 : pass (e220) = true := by decide +kernel
  theorem coverAt219 : pass (e219) = true := by decide +kernel
end
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
mutual
  theorem coverAt218 : pass (e218) = true := by decide +kernel
  theorem coverAt217 : pass (e217) = true := by decide +kernel
  theorem coverAt216 : pass (e216) = true := by decide +kernel
end
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
mutual
  theorem coverAt215 : pass (e215) = true := by decide +kernel
  theorem coverAt214 : pass (e214) = true := by decide +kernel
  theorem coverAt213 : pass (e213) = true := by decide +kernel
end
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
mutual
  theorem coverAt212 : pass (e212) = true := by decide +kernel
  theorem coverAt211 : pass (e211) = true := by decide +kernel
  theorem coverAt210 : pass (e210) = true := by decide +kernel
end
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
mutual
  theorem coverAt209 : pass (e209) = true := by decide +kernel
  theorem coverAt208 : pass (e208) = true := by decide +kernel
  theorem coverAt207 : pass (e207) = true := by decide +kernel
end
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
mutual
  theorem coverAt206 : pass (e206) = true := by decide +kernel
  theorem coverAt205 : pass (e205) = true := by decide +kernel
  theorem coverAt204 : pass (e204) = true := by decide +kernel
end
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
mutual
  theorem coverAt203 : pass (e203) = true := by decide +kernel
  theorem coverAt202 : pass (e202) = true := by decide +kernel
  theorem coverAt201 : pass (e201) = true := by decide +kernel
end
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
mutual
  theorem coverAt200 : pass (e200) = true := by decide +kernel
  theorem coverAt199 : pass (e199) = true := by decide +kernel
  theorem coverAt198 : pass (e198) = true := by decide +kernel
end
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
mutual
  theorem coverAt197 : pass (e197) = true := by decide +kernel
  theorem coverAt196 : pass (e196) = true := by decide +kernel
  theorem coverAt195 : pass (e195) = true := by decide +kernel
end
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
mutual
  theorem coverAt194 : pass (e194) = true := by decide +kernel
  theorem coverAt193 : pass (e193) = true := by decide +kernel
  theorem coverAt192 : pass (e192) = true := by decide +kernel
end
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
mutual
  theorem coverAt191 : pass (e191) = true := by decide +kernel
  theorem coverAt190 : pass (e190) = true := by decide +kernel
  theorem coverAt189 : pass (e189) = true := by decide +kernel
end
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
mutual
  theorem coverAt188 : pass (e188) = true := by decide +kernel
  theorem coverAt187 : pass (e187) = true := by decide +kernel
  theorem coverAt186 : pass (e186) = true := by decide +kernel
end
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
mutual
  theorem coverAt185 : pass (e185) = true := by decide +kernel
  theorem coverAt184 : pass (e184) = true := by decide +kernel
  theorem coverAt183 : pass (e183) = true := by decide +kernel
end
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
mutual
  theorem coverAt182 : pass (e182) = true := by decide +kernel
  theorem coverAt181 : pass (e181) = true := by decide +kernel
  theorem coverAt180 : pass (e180) = true := by decide +kernel
end
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
mutual
  theorem coverAt179 : pass (e179) = true := by decide +kernel
  theorem coverAt178 : pass (e178) = true := by decide +kernel
  theorem coverAt177 : pass (e177) = true := by decide +kernel
end
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
mutual
  theorem coverAt176 : pass (e176) = true := by decide +kernel
  theorem coverAt175 : pass (e175) = true := by decide +kernel
  theorem coverAt174 : pass (e174) = true := by decide +kernel
end
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
mutual
  theorem coverAt173 : pass (e173) = true := by decide +kernel
  theorem coverAt172 : pass (e172) = true := by decide +kernel
  theorem coverAt171 : pass (e171) = true := by decide +kernel
end
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
mutual
  theorem coverAt170 : pass (e170) = true := by decide +kernel
  theorem coverAt169 : pass (e169) = true := by decide +kernel
  theorem coverAt168 : pass (e168) = true := by decide +kernel
end
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
mutual
  theorem coverAt167 : pass (e167) = true := by decide +kernel
  theorem coverAt166 : pass (e166) = true := by decide +kernel
  theorem coverAt165 : pass (e165) = true := by decide +kernel
end
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
mutual
  theorem coverAt164 : pass (e164) = true := by decide +kernel
  theorem coverAt163 : pass (e163) = true := by decide +kernel
  theorem coverAt162 : pass (e162) = true := by decide +kernel
end
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
mutual
  theorem coverAt161 : pass (e161) = true := by decide +kernel
  theorem coverAt160 : pass (e160) = true := by decide +kernel
  theorem coverAt159 : pass (e159) = true := by decide +kernel
end
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
mutual
  theorem coverAt158 : pass (e158) = true := by decide +kernel
  theorem coverAt157 : pass (e157) = true := by decide +kernel
  theorem coverAt156 : pass (e156) = true := by decide +kernel
end
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
mutual
  theorem coverAt155 : pass (e155) = true := by decide +kernel
  theorem coverAt154 : pass (e154) = true := by decide +kernel
  theorem coverAt153 : pass (e153) = true := by decide +kernel
end
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
mutual
  theorem coverAt152 : pass (e152) = true := by decide +kernel
  theorem coverAt151 : pass (e151) = true := by decide +kernel
  theorem coverAt150 : pass (e150) = true := by decide +kernel
end
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
mutual
  theorem coverAt149 : pass (e149) = true := by decide +kernel
  theorem coverAt148 : pass (e148) = true := by decide +kernel
  theorem coverAt147 : pass (e147) = true := by decide +kernel
end
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
mutual
  theorem coverAt146 : pass (e146) = true := by decide +kernel
  theorem coverAt145 : pass (e145) = true := by decide +kernel
  theorem coverAt144 : pass (e144) = true := by decide +kernel
end
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
mutual
  theorem coverAt143 : pass (e143) = true := by decide +kernel
  theorem coverAt142 : pass (e142) = true := by decide +kernel
  theorem coverAt141 : pass (e141) = true := by decide +kernel
end
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
mutual
  theorem coverAt140 : pass (e140) = true := by decide +kernel
  theorem coverAt139 : pass (e139) = true := by decide +kernel
  theorem coverAt138 : pass (e138) = true := by decide +kernel
end
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
mutual
  theorem coverAt137 : pass (e137) = true := by decide +kernel
  theorem coverAt136 : pass (e136) = true := by decide +kernel
  theorem coverAt135 : pass (e135) = true := by decide +kernel
end
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
mutual
  theorem coverAt134 : pass (e134) = true := by decide +kernel
  theorem coverAt133 : pass (e133) = true := by decide +kernel
  theorem coverAt132 : pass (e132) = true := by decide +kernel
end
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
mutual
  theorem coverAt131 : pass (e131) = true := by decide +kernel
  theorem coverAt130 : pass (e130) = true := by decide +kernel
  theorem coverAt129 : pass (e129) = true := by decide +kernel
end
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
mutual
  theorem coverAt128 : pass (e128) = true := by decide +kernel
  theorem coverAt127 : pass (e127) = true := by decide +kernel
  theorem coverAt126 : pass (e126) = true := by decide +kernel
end
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
mutual
  theorem coverAt125 : pass (e125) = true := by decide +kernel
  theorem coverAt124 : pass (e124) = true := by decide +kernel
  theorem coverAt123 : pass (e123) = true := by decide +kernel
end
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
mutual
  theorem coverAt122 : pass (e122) = true := by decide +kernel
  theorem coverAt121 : pass (e121) = true := by decide +kernel
  theorem coverAt120 : pass (e120) = true := by decide +kernel
end
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
mutual
  theorem coverAt119 : pass (e119) = true := by decide +kernel
  theorem coverAt118 : pass (e118) = true := by decide +kernel
  theorem coverAt117 : pass (e117) = true := by decide +kernel
end
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
mutual
  theorem coverAt116 : pass (e116) = true := by decide +kernel
  theorem coverAt115 : pass (e115) = true := by decide +kernel
  theorem coverAt114 : pass (e114) = true := by decide +kernel
end
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
mutual
  theorem coverAt113 : pass (e113) = true := by decide +kernel
  theorem coverAt112 : pass (e112) = true := by decide +kernel
  theorem coverAt111 : pass (e111) = true := by decide +kernel
end
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
mutual
  theorem coverAt110 : pass (e110) = true := by decide +kernel
  theorem coverAt109 : pass (e109) = true := by decide +kernel
  theorem coverAt108 : pass (e108) = true := by decide +kernel
end
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
mutual
  theorem coverAt107 : pass (e107) = true := by decide +kernel
  theorem coverAt106 : pass (e106) = true := by decide +kernel
  theorem coverAt105 : pass (e105) = true := by decide +kernel
end
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
mutual
  theorem coverAt104 : pass (e104) = true := by decide +kernel
  theorem coverAt103 : pass (e103) = true := by decide +kernel
  theorem coverAt102 : pass (e102) = true := by decide +kernel
end
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
mutual
  theorem coverAt101 : pass (e101) = true := by decide +kernel
  theorem coverAt100 : pass (e100) = true := by decide +kernel
  theorem coverAt99 : pass (e99) = true := by decide +kernel
end
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
mutual
  theorem coverAt98 : pass (e98) = true := by decide +kernel
  theorem coverAt97 : pass (e97) = true := by decide +kernel
  theorem coverAt96 : pass (e96) = true := by decide +kernel
end
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
mutual
  theorem coverAt95 : pass (e95) = true := by decide +kernel
  theorem coverAt94 : pass (e94) = true := by decide +kernel
  theorem coverAt93 : pass (e93) = true := by decide +kernel
end
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
mutual
  theorem coverAt92 : pass (e92) = true := by decide +kernel
  theorem coverAt91 : pass (e91) = true := by decide +kernel
  theorem coverAt90 : pass (e90) = true := by decide +kernel
end
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
mutual
  theorem coverAt89 : pass (e89) = true := by decide +kernel
  theorem coverAt88 : pass (e88) = true := by decide +kernel
  theorem coverAt87 : pass (e87) = true := by decide +kernel
end
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
mutual
  theorem coverAt86 : pass (e86) = true := by decide +kernel
  theorem coverAt85 : pass (e85) = true := by decide +kernel
  theorem coverAt84 : pass (e84) = true := by decide +kernel
end
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
mutual
  theorem coverAt83 : pass (e83) = true := by decide +kernel
  theorem coverAt82 : pass (e82) = true := by decide +kernel
  theorem coverAt81 : pass (e81) = true := by decide +kernel
end
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
mutual
  theorem coverAt80 : pass (e80) = true := by decide +kernel
  theorem coverAt79 : pass (e79) = true := by decide +kernel
  theorem coverAt78 : pass (e78) = true := by decide +kernel
end
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
mutual
  theorem coverAt77 : pass (e77) = true := by decide +kernel
  theorem coverAt76 : pass (e76) = true := by decide +kernel
  theorem coverAt75 : pass (e75) = true := by decide +kernel
end
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
mutual
  theorem coverAt74 : pass (e74) = true := by decide +kernel
  theorem coverAt73 : pass (e73) = true := by decide +kernel
  theorem coverAt72 : pass (e72) = true := by decide +kernel
end
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
mutual
  theorem coverAt71 : pass (e71) = true := by decide +kernel
  theorem coverAt70 : pass (e70) = true := by decide +kernel
  theorem coverAt69 : pass (e69) = true := by decide +kernel
end
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
mutual
  theorem coverAt68 : pass (e68) = true := by decide +kernel
  theorem coverAt67 : pass (e67) = true := by decide +kernel
  theorem coverAt66 : pass (e66) = true := by decide +kernel
end
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
mutual
  theorem coverAt65 : pass (e65) = true := by decide +kernel
  theorem coverAt64 : pass (e64) = true := by decide +kernel
  theorem coverAt63 : pass (e63) = true := by decide +kernel
end
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
mutual
  theorem coverAt62 : pass (e62) = true := by decide +kernel
  theorem coverAt61 : pass (e61) = true := by decide +kernel
  theorem coverAt60 : pass (e60) = true := by decide +kernel
end
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
mutual
  theorem coverAt59 : pass (e59) = true := by decide +kernel
  theorem coverAt58 : pass (e58) = true := by decide +kernel
  theorem coverAt57 : pass (e57) = true := by decide +kernel
end
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
mutual
  theorem coverAt56 : pass (e56) = true := by decide +kernel
  theorem coverAt55 : pass (e55) = true := by decide +kernel
  theorem coverAt54 : pass (e54) = true := by decide +kernel
end
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
mutual
  theorem coverAt53 : pass (e53) = true := by decide +kernel
  theorem coverAt52 : pass (e52) = true := by decide +kernel
  theorem coverAt51 : pass (e51) = true := by decide +kernel
end
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
mutual
  theorem coverAt50 : pass (e50) = true := by decide +kernel
  theorem coverAt49 : pass (e49) = true := by decide +kernel
  theorem coverAt48 : pass (e48) = true := by decide +kernel
end
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
mutual
  theorem coverAt47 : pass (e47) = true := by decide +kernel
  theorem coverAt46 : pass (e46) = true := by decide +kernel
  theorem coverAt45 : pass (e45) = true := by decide +kernel
end
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
mutual
  theorem coverAt44 : pass (e44) = true := by decide +kernel
  theorem coverAt43 : pass (e43) = true := by decide +kernel
  theorem coverAt42 : pass (e42) = true := by decide +kernel
end
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
mutual
  theorem coverAt41 : pass (e41) = true := by decide +kernel
  theorem coverAt40 : pass (e40) = true := by decide +kernel
  theorem coverAt39 : pass (e39) = true := by decide +kernel
end
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
mutual
  theorem coverAt38 : pass (e38) = true := by decide +kernel
  theorem coverAt37 : pass (e37) = true := by decide +kernel
  theorem coverAt36 : pass (e36) = true := by decide +kernel
end
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
mutual
  theorem coverAt35 : pass (e35) = true := by decide +kernel
  theorem coverAt34 : pass (e34) = true := by decide +kernel
  theorem coverAt33 : pass (e33) = true := by decide +kernel
end
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
mutual
  theorem coverAt32 : pass (e32) = true := by decide +kernel
  theorem coverAt31 : pass (e31) = true := by decide +kernel
  theorem coverAt30 : pass (e30) = true := by decide +kernel
end
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
mutual
  theorem coverAt29 : pass (e29) = true := by decide +kernel
  theorem coverAt28 : pass (e28) = true := by decide +kernel
  theorem coverAt27 : pass (e27) = true := by decide +kernel
end
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
mutual
  theorem coverAt26 : pass (e26) = true := by decide +kernel
  theorem coverAt25 : pass (e25) = true := by decide +kernel
  theorem coverAt24 : pass (e24) = true := by decide +kernel
end
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
mutual
  theorem coverAt23 : pass (e23) = true := by decide +kernel
  theorem coverAt22 : pass (e22) = true := by decide +kernel
  theorem coverAt21 : pass (e21) = true := by decide +kernel
end
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
mutual
  theorem coverAt20 : pass (e20) = true := by decide +kernel
  theorem coverAt19 : pass (e19) = true := by decide +kernel
  theorem coverAt18 : pass (e18) = true := by decide +kernel
end
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
mutual
  theorem coverAt17 : pass (e17) = true := by decide +kernel
  theorem coverAt16 : pass (e16) = true := by decide +kernel
  theorem coverAt15 : pass (e15) = true := by decide +kernel
end
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
mutual
  theorem coverAt14 : pass (e14) = true := by decide +kernel
  theorem coverAt13 : pass (e13) = true := by decide +kernel
  theorem coverAt12 : pass (e12) = true := by decide +kernel
end
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
mutual
  theorem coverAt11 : pass (e11) = true := by decide +kernel
  theorem coverAt10 : pass (e10) = true := by decide +kernel
  theorem coverAt9 : pass (e9) = true := by decide +kernel
end
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
mutual
  theorem coverAt8 : pass (e8) = true := by decide +kernel
  theorem coverAt7 : pass (e7) = true := by decide +kernel
  theorem coverAt6 : pass (e6) = true := by decide +kernel
end
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
mutual
  theorem coverAt5 : pass (e5) = true := by decide +kernel
  theorem coverAt4 : pass (e4) = true := by decide +kernel
  theorem coverAt3 : pass (e3) = true := by decide +kernel
end
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
mutual
  theorem coverAt2 : pass (e2) = true := by decide +kernel
  theorem coverAt1 : pass (e1) = true := by decide +kernel
  theorem coverAt0 : pass (e0) = true := by decide +kernel
end
def originals : List (Nat × Nat) := (((((([(80692268418482379,76751618744271051),(93219225367531659,18065406585786507),(93219276907139211,18065458125394059)] ++ [(116158115484025035,76751618744271051),(129230208593073291,129212410248594571),(129237920623415435,129202530092896395),(129246699536568459,129211309006049419)]) ++ ([(129248075501835403,129248075230250123),(224771189284827339,220267383497978059),(224772271600070859,220268465813221579)] ++ [(255973387672786059,255973387401200779),(255973387674883211,255973387401200779),(259710352815837387,259710350466765003),(260098497885270219,255594692098420939)])) ++ (([(260273302735704267,220866805995950283),(260273303543103691,220866806803349707),(263775401926758539,216487605839368331)] ++ [(263801790608475275,216513994521085067),(264883829906379915,264883829632697483),(264901284387132555,264883348603700363),(264945402557535371,264945402283852939)]) ++ ([(277688484905382091,277534536097624267),(277724682605842635,277724680256770251),(584126979676344459,584074065679253643)] ++ [(623497122017232011,623497121206682763),(623531206877693067,623531206067143819),(651680974055444619,651628060058353803),(669686576471643275,669633662474552459)]))) ++ ((([(669688638055945355,669633662474552459),(669695372564664459,669642458567573643),(694974311354647691,694974310544098443)] ++ [(856978261418468555,856978260612105419),(856978263565944011,856978260612105419),(1282147313156932747,1282136318040654987),(1282151728380420235,1282136318037762187)]) ++ ([(1282151729453899915,1282136319111241867),(1282169526452277387,1282169526217134219),(1822597135370339467,1822597134797816971)] ++ [(2349514873345724555,2349514873139941515),(2349522569927118987,2349522569721335947),(2417066806171979915,2417066805966196875),(2435081189110879371,2435081188839294091)])) ++ (([(2561814197863224459,2561814197591639179),(2561814197865321611,2561814197591639179),(2889946828076535947,2889946828072079499)] ++ [(2893311333859640459,2893311333854397579),(2979735009738674315,2907671900962738315),(3001943082902275211,3001942722125022347),(3001969470778691723,3001969110001438859)]) ++ ([(4110110203384743051,4110109705168536715),(4110390578849825931,4110390080633619595),(4858448451482964171,225370334825566411),(5195863575638605963,584106896409264267)] ++ [(5217168587312096459,5217168586505733323),(5263417570017706123,651660890788364427),(5270138882297737355,658382203068395659),(5270138882834604171,658382203605262475)])))) ++ (((([(5281381389880574091,5281328475883487371),(5306730630578479243,5261694496865820811),(5307847784623550603,5235505417074028683)] ++ [(5307847785160417419,5235505417610895499),(5849628841865421963,5849613448702632075),(5867642966734041291,5867627573571252427),(5867779306175885515,5867627573571252427)]) ++ ([(5867781505199141067,5867627573571252427),(5875625695902990475,5836782149116919947),(5875629819071594635,5836786272285524107)] ++ [(5885094688930964619,5885079295768174731),(6009644893444796619,6009490961816907979),(6019103184397829259,5980822587565180043),(6026957820715626699,5981921618283491531)])) ++ (([(6414579922709300363,6414579922165089419),(6416270956426462347,6416235291018036363),(6416542550964880523,6416542550420669579)] ++ [(6423904812069593227,6414334525422477451),(6459370659135135883,6414334525422477451),(6459863172697596043,6414264226470469771),(6459933471649603723,6414334525422477451)]) ++ ([(9304026921238294731,9299523115451445451),(9304026938419987659,9300086271566169291),(9304029120261550283,9299525314474701003),(9338958421911683275,9266895313135747275)] ++ [(9339492766307348683,9334988960520499403),(9339494965330604235,9334991159543754955),(9407006355412522123,9407006355140936843),(9411016014605603019,9411010499867594955)]))) ++ ((([(9423673575974387915,9423673575971242187),(9423673576091828427,9423673576088682699),(9445891426191962315,9441387620405113035)] ++ [(9448143226005385419,9443639420218536139),(9448144308320628939,9443640502533779659),(9477866596456517771,216213962769092747),(9478984526097064075,9478966727752589451)]) ++ ([(9479037560353235083,216259026758967435),(9479054877661372555,216276344067104907),(9479063949416895627,9479063949145310347)] ++ [(9479248666568991883,9479248185532654731),(9479265983877129355,9479248185532654731),(9479266121316082827,9479248185532654731),(9479345424393344139,9479345424121758859)])) ++ (([(9483470534605828299,9478966728818979019),(9483610153272242379,9479106347485393099),(9483610154345980107,9479106348559130827)] ++ [(9483636421965144267,9479132753615151307),(9484919896842474635,9268465639718425739),(9622545835156881547,360330251516035211),(9622554614070034571,360339030429188235)]) ++ ([(9622563289903972491,360347706263126155),(9622572068817125515,360356485176279179),(9627160192505376971,9622656386718527691),(9810840363113415819,9810840362995974283)] ++ [(9810874447973876875,9810874447856435339),(9810888860053581963,11056070727610507),(9810888861126275211,11056071800303755),(9810910663138116747,9810910663020675211)]))))) ++ ((((([(9810944747998577803,9810944747881136267),(9825208849243619467,22561310318313611),(9825224242406408331,22576703481102475)] ++ [(9829728804647507083,9829673829066114187),(9846587683790701707,9846587682950792331),(9846621768651162763,9846621767811253387),(9893060674373850251,9893005698792457355)]) ++ ([(9917809648559509643,9917809287782256779),(9918337552116401291,9918337551305852043),(9918346330924958859,9918346330085049483)] ++ [(9918416561661850763,9918345849320289419),(9922594723665858699,9850498646720958603),(10419709151385010315,1157493567744163979),(10419709151502450827,1157493567861604491)])) ++ (([(10460889092549788875,10457511375649391819),(10476651691245585611,10457511375649391819),(10478903473879401675,10457511375649391819)] ++ [(10487228029040107659,1225012445399261323),(10487228030080041099,1225012446439194763),(10487228030113587339,1225012446472741003),(10487263145732653195,1225047562091806859)]) ++ ([(10490060234593452171,1230659400719712395),(10549288590472398027,10530148274876204235),(10549288727909254347,10530148412313060555)] ++ [(10563822278415777931,10563808792218468491),(10563937519211401419,10563932004473393355),(10567021511891240139,10565614119827817675),(10605003181114016971,10601625464213619915)]))) ++ ((([(10605020773031625931,10601643056131228875),(10620765779809813707,10601625464213619915),(10620783371727422667,10601643056131228875)] ++ [(10623017562443629771,10601625464213619915),(10632042351871419595,10632042351331394763),(10632042352945160395,10632042352405135563),(10635967419538239691,10635967419336650955)]) ++ ([(10647804950567216331,10647804950027191499),(10647804951640957131,10647804951100932299),(11034780492205687947,11034709831403734155)] ++ [(11036743120461268107,11036672459659314315),(11070714660726809739,11070714660721304715),(11070714661800289419,11070714660721304715),(11070738849613530251,11070738488836277387)])) ++ (([(11071277474314757259,11071277473235772555),(11572605434717327499,11572605434482184331),(11572613131298721931,11572613131063578763)] ++ [(11609766576207974603,11537694688518885579),(11609869928304505035,11605366122517655755),(11609869945486197963,11605929278632379595),(11609872127327760587,11605368321540911307)]) ++ ([(11640403658654666891,11640403658448883851),(11640410117885969547,11640409757108716683),(11640410118152307851,11640409757375054987),(11640410238145053835,11640409757108716683)] ++ [(11640410238411392139,11640409757375054987),(11645195192655463563,11573125503989630091),(11928674578627612811,11928674217850359947),(12107676171459675275,12107676171454432395)])))) ++ (((([(12111067065117626507,12111067065113170059),(12178590410795697291,12178589912579490955),(12178590411062035595,12178589912845829259)] ++ [(12188230773856580747,12188160061515019403),(13843672815442609355,13839732148588790987),(13843672815560049867,13839732148706231499),(13843672815826388171,13839732148972569803)]) ++ ([(13846206210708366539,13846206209902003403),(13846206210741912779,13846206209902003403),(13848176535545341131,13848176534738977995)] ++ [(13848176535578887371,13848176534738977995),(13850441409406193867,13836367591851184331),(13863939134241137867,13863939133434774731),(13863939134274684107,13863939133434774731)])) ++ (([(13878769432762032267,13878757338134126731),(13878769432879472779,13878757338251567243),(13915598607638086859,13911657940784268491)] ++ [(13935050136279617675,13935050136212246667),(13946326639776669835,13946326433618239627),(13951076547821584587,13879018953599107275),(13951076547821617291,13879018953599139979)]) ++ ([(13951094002568708235,13879036408346230923),(13951108553161093259,13879038864495259787),(13953290139385254027,13881220450719420555),(13957793601573671051,13885723912907837579)] ++ [(13957819989852737675,13885723912907837579),(14017462035497136267,144123383382323339),(14017462035497144459,144123383382331531),(14017469732078530699,144131079963717771)]))) ++ ((([(14017469732078538891,144131079963725963),(14076718617181057227,14076718616979468491),(14087300815070220427,216213962769092747)] ++ [(14089517430511808651,216178778396995723),(14089517430511816843,216178778397003915),(14096321140147668107,14096320848089891979),(14096553205283730571,13880098948159681675)]) ++ ([(14096555404273431691,13880098948159681675),(14096555404810298507,13880098948696548491),(14097707539116631179,14097689603333203083)] ++ [(14166929509269426315,14166917414641520779),(14166955897548492939,14166917414641520779),(14166963594129887371,14166917414641520779),(14439414724162798731,14439414723323937931)])) ++ (([(14440259149056206027,14440259148249842891),(14440259149089752267,14440259148249842891),(14440259149089784971,14440259148249875595)] ++ [(14494073920508966027,14494073920441856139),(14496035449253180555,14423974556680369291),(15034998337445086347,15034986242817180811),(15035024725724152971,15034986242817180811)]) ++ ([(15035032422305547403,15034986242817180811),(15070887358780174539,15061317003413582027),(15106527066123715723,15106480886635349131),(15140692946832093387,15140692946613989579)] ++ [(15142661278552573131,15141253886489150667),(15144631603389547723,15141253886489150667),(15170946472980292747,15170945991943955595),(15170954169561687179,15170953688525350027)]))))))
def goodPair (p : Nat × Nat) := QuickDonor.ok 1 p.1 p.2
theorem donorAtPair {a b : List (Nat × Nat)} (ha : a.all goodPair = true)
    (hb : b.all goodPair = true) : (a ++ b).all goodPair = true := by
  rw [List.all_append,ha,hb]; rfl
theorem donorAtStep {e : Nat × Nat} {ys : List (Nat × Nat)}
    (h : goodPair e = true) (t : ys.all goodPair = true) :
    (e::ys).all goodPair = true := Bool.and_eq_true_iff.mpr ⟨h,t⟩
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
mutual
  theorem donorAt229 : goodPair ((15170954169561687179, 15170953688525350027)) = true := by decide +kernel
  theorem donorAt228 : goodPair ((15170946472980292747, 15170945991943955595)) = true := by decide +kernel
  theorem donorAt227 : goodPair ((15144631603389547723, 15141253886489150667)) = true := by decide +kernel
end
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
mutual
  theorem donorAt226 : goodPair ((15142661278552573131, 15141253886489150667)) = true := by decide +kernel
  theorem donorAt225 : goodPair ((15140692946832093387, 15140692946613989579)) = true := by decide +kernel
  theorem donorAt224 : goodPair ((15106527066123715723, 15106480886635349131)) = true := by decide +kernel
end
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
mutual
  theorem donorAt223 : goodPair ((15070887358780174539, 15061317003413582027)) = true := by decide +kernel
  theorem donorAt222 : goodPair ((15035032422305547403, 15034986242817180811)) = true := by decide +kernel
  theorem donorAt221 : goodPair ((15035024725724152971, 15034986242817180811)) = true := by decide +kernel
end
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
mutual
  theorem donorAt220 : goodPair ((15034998337445086347, 15034986242817180811)) = true := by decide +kernel
  theorem donorAt219 : goodPair ((14496035449253180555, 14423974556680369291)) = true := by decide +kernel
  theorem donorAt218 : goodPair ((14494073920508966027, 14494073920441856139)) = true := by decide +kernel
end
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
mutual
  theorem donorAt217 : goodPair ((14440259149089784971, 14440259148249875595)) = true := by decide +kernel
  theorem donorAt216 : goodPair ((14440259149089752267, 14440259148249842891)) = true := by decide +kernel
  theorem donorAt215 : goodPair ((14440259149056206027, 14440259148249842891)) = true := by decide +kernel
end
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
mutual
  theorem donorAt214 : goodPair ((14439414724162798731, 14439414723323937931)) = true := by decide +kernel
  theorem donorAt213 : goodPair ((14166963594129887371, 14166917414641520779)) = true := by decide +kernel
  theorem donorAt212 : goodPair ((14166955897548492939, 14166917414641520779)) = true := by decide +kernel
end
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
mutual
  theorem donorAt211 : goodPair ((14166929509269426315, 14166917414641520779)) = true := by decide +kernel
  theorem donorAt210 : goodPair ((14097707539116631179, 14097689603333203083)) = true := by decide +kernel
  theorem donorAt209 : goodPair ((14096555404810298507, 13880098948696548491)) = true := by decide +kernel
end
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
mutual
  theorem donorAt208 : goodPair ((14096555404273431691, 13880098948159681675)) = true := by decide +kernel
  theorem donorAt207 : goodPair ((14096553205283730571, 13880098948159681675)) = true := by decide +kernel
  theorem donorAt206 : goodPair ((14096321140147668107, 14096320848089891979)) = true := by decide +kernel
end
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
mutual
  theorem donorAt205 : goodPair ((14089517430511816843, 216178778397003915)) = true := by decide +kernel
  theorem donorAt204 : goodPair ((14089517430511808651, 216178778396995723)) = true := by decide +kernel
  theorem donorAt203 : goodPair ((14087300815070220427, 216213962769092747)) = true := by decide +kernel
end
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
mutual
  theorem donorAt202 : goodPair ((14076718617181057227, 14076718616979468491)) = true := by decide +kernel
  theorem donorAt201 : goodPair ((14017469732078538891, 144131079963725963)) = true := by decide +kernel
  theorem donorAt200 : goodPair ((14017469732078530699, 144131079963717771)) = true := by decide +kernel
end
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
mutual
  theorem donorAt199 : goodPair ((14017462035497144459, 144123383382331531)) = true := by decide +kernel
  theorem donorAt198 : goodPair ((14017462035497136267, 144123383382323339)) = true := by decide +kernel
  theorem donorAt197 : goodPair ((13957819989852737675, 13885723912907837579)) = true := by decide +kernel
end
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
mutual
  theorem donorAt196 : goodPair ((13957793601573671051, 13885723912907837579)) = true := by decide +kernel
  theorem donorAt195 : goodPair ((13953290139385254027, 13881220450719420555)) = true := by decide +kernel
  theorem donorAt194 : goodPair ((13951108553161093259, 13879038864495259787)) = true := by decide +kernel
end
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
mutual
  theorem donorAt193 : goodPair ((13951094002568708235, 13879036408346230923)) = true := by decide +kernel
  theorem donorAt192 : goodPair ((13951076547821617291, 13879018953599139979)) = true := by decide +kernel
  theorem donorAt191 : goodPair ((13951076547821584587, 13879018953599107275)) = true := by decide +kernel
end
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
mutual
  theorem donorAt190 : goodPair ((13946326639776669835, 13946326433618239627)) = true := by decide +kernel
  theorem donorAt189 : goodPair ((13935050136279617675, 13935050136212246667)) = true := by decide +kernel
  theorem donorAt188 : goodPair ((13915598607638086859, 13911657940784268491)) = true := by decide +kernel
end
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
mutual
  theorem donorAt187 : goodPair ((13878769432879472779, 13878757338251567243)) = true := by decide +kernel
  theorem donorAt186 : goodPair ((13878769432762032267, 13878757338134126731)) = true := by decide +kernel
  theorem donorAt185 : goodPair ((13863939134274684107, 13863939133434774731)) = true := by decide +kernel
end
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
mutual
  theorem donorAt184 : goodPair ((13863939134241137867, 13863939133434774731)) = true := by decide +kernel
  theorem donorAt183 : goodPair ((13850441409406193867, 13836367591851184331)) = true := by decide +kernel
  theorem donorAt182 : goodPair ((13848176535578887371, 13848176534738977995)) = true := by decide +kernel
end
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
mutual
  theorem donorAt181 : goodPair ((13848176535545341131, 13848176534738977995)) = true := by decide +kernel
  theorem donorAt180 : goodPair ((13846206210741912779, 13846206209902003403)) = true := by decide +kernel
  theorem donorAt179 : goodPair ((13846206210708366539, 13846206209902003403)) = true := by decide +kernel
end
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
mutual
  theorem donorAt178 : goodPair ((13843672815826388171, 13839732148972569803)) = true := by decide +kernel
  theorem donorAt177 : goodPair ((13843672815560049867, 13839732148706231499)) = true := by decide +kernel
  theorem donorAt176 : goodPair ((13843672815442609355, 13839732148588790987)) = true := by decide +kernel
end
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
mutual
  theorem donorAt175 : goodPair ((12188230773856580747, 12188160061515019403)) = true := by decide +kernel
  theorem donorAt174 : goodPair ((12178590411062035595, 12178589912845829259)) = true := by decide +kernel
  theorem donorAt173 : goodPair ((12178590410795697291, 12178589912579490955)) = true := by decide +kernel
end
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
mutual
  theorem donorAt172 : goodPair ((12111067065117626507, 12111067065113170059)) = true := by decide +kernel
  theorem donorAt171 : goodPair ((12107676171459675275, 12107676171454432395)) = true := by decide +kernel
  theorem donorAt170 : goodPair ((11928674578627612811, 11928674217850359947)) = true := by decide +kernel
end
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
mutual
  theorem donorAt169 : goodPair ((11645195192655463563, 11573125503989630091)) = true := by decide +kernel
  theorem donorAt168 : goodPair ((11640410238411392139, 11640409757375054987)) = true := by decide +kernel
  theorem donorAt167 : goodPair ((11640410238145053835, 11640409757108716683)) = true := by decide +kernel
end
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
mutual
  theorem donorAt166 : goodPair ((11640410118152307851, 11640409757375054987)) = true := by decide +kernel
  theorem donorAt165 : goodPair ((11640410117885969547, 11640409757108716683)) = true := by decide +kernel
  theorem donorAt164 : goodPair ((11640403658654666891, 11640403658448883851)) = true := by decide +kernel
end
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
mutual
  theorem donorAt163 : goodPair ((11609872127327760587, 11605368321540911307)) = true := by decide +kernel
  theorem donorAt162 : goodPair ((11609869945486197963, 11605929278632379595)) = true := by decide +kernel
  theorem donorAt161 : goodPair ((11609869928304505035, 11605366122517655755)) = true := by decide +kernel
end
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
mutual
  theorem donorAt160 : goodPair ((11609766576207974603, 11537694688518885579)) = true := by decide +kernel
  theorem donorAt159 : goodPair ((11572613131298721931, 11572613131063578763)) = true := by decide +kernel
  theorem donorAt158 : goodPair ((11572605434717327499, 11572605434482184331)) = true := by decide +kernel
end
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
mutual
  theorem donorAt157 : goodPair ((11071277474314757259, 11071277473235772555)) = true := by decide +kernel
  theorem donorAt156 : goodPair ((11070738849613530251, 11070738488836277387)) = true := by decide +kernel
  theorem donorAt155 : goodPair ((11070714661800289419, 11070714660721304715)) = true := by decide +kernel
end
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
mutual
  theorem donorAt154 : goodPair ((11070714660726809739, 11070714660721304715)) = true := by decide +kernel
  theorem donorAt153 : goodPair ((11036743120461268107, 11036672459659314315)) = true := by decide +kernel
  theorem donorAt152 : goodPair ((11034780492205687947, 11034709831403734155)) = true := by decide +kernel
end
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
mutual
  theorem donorAt151 : goodPair ((10647804951640957131, 10647804951100932299)) = true := by decide +kernel
  theorem donorAt150 : goodPair ((10647804950567216331, 10647804950027191499)) = true := by decide +kernel
  theorem donorAt149 : goodPair ((10635967419538239691, 10635967419336650955)) = true := by decide +kernel
end
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
mutual
  theorem donorAt148 : goodPair ((10632042352945160395, 10632042352405135563)) = true := by decide +kernel
  theorem donorAt147 : goodPair ((10632042351871419595, 10632042351331394763)) = true := by decide +kernel
  theorem donorAt146 : goodPair ((10623017562443629771, 10601625464213619915)) = true := by decide +kernel
end
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
mutual
  theorem donorAt145 : goodPair ((10620783371727422667, 10601643056131228875)) = true := by decide +kernel
  theorem donorAt144 : goodPair ((10620765779809813707, 10601625464213619915)) = true := by decide +kernel
  theorem donorAt143 : goodPair ((10605020773031625931, 10601643056131228875)) = true := by decide +kernel
end
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
mutual
  theorem donorAt142 : goodPair ((10605003181114016971, 10601625464213619915)) = true := by decide +kernel
  theorem donorAt141 : goodPair ((10567021511891240139, 10565614119827817675)) = true := by decide +kernel
  theorem donorAt140 : goodPair ((10563937519211401419, 10563932004473393355)) = true := by decide +kernel
end
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
mutual
  theorem donorAt139 : goodPair ((10563822278415777931, 10563808792218468491)) = true := by decide +kernel
  theorem donorAt138 : goodPair ((10549288727909254347, 10530148412313060555)) = true := by decide +kernel
  theorem donorAt137 : goodPair ((10549288590472398027, 10530148274876204235)) = true := by decide +kernel
end
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
mutual
  theorem donorAt136 : goodPair ((10490060234593452171, 1230659400719712395)) = true := by decide +kernel
  theorem donorAt135 : goodPair ((10487263145732653195, 1225047562091806859)) = true := by decide +kernel
  theorem donorAt134 : goodPair ((10487228030113587339, 1225012446472741003)) = true := by decide +kernel
end
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
mutual
  theorem donorAt133 : goodPair ((10487228030080041099, 1225012446439194763)) = true := by decide +kernel
  theorem donorAt132 : goodPair ((10487228029040107659, 1225012445399261323)) = true := by decide +kernel
  theorem donorAt131 : goodPair ((10478903473879401675, 10457511375649391819)) = true := by decide +kernel
end
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
mutual
  theorem donorAt130 : goodPair ((10476651691245585611, 10457511375649391819)) = true := by decide +kernel
  theorem donorAt129 : goodPair ((10460889092549788875, 10457511375649391819)) = true := by decide +kernel
  theorem donorAt128 : goodPair ((10419709151502450827, 1157493567861604491)) = true := by decide +kernel
end
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
mutual
  theorem donorAt127 : goodPair ((10419709151385010315, 1157493567744163979)) = true := by decide +kernel
  theorem donorAt126 : goodPair ((9922594723665858699, 9850498646720958603)) = true := by decide +kernel
  theorem donorAt125 : goodPair ((9918416561661850763, 9918345849320289419)) = true := by decide +kernel
end
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
mutual
  theorem donorAt124 : goodPair ((9918346330924958859, 9918346330085049483)) = true := by decide +kernel
  theorem donorAt123 : goodPair ((9918337552116401291, 9918337551305852043)) = true := by decide +kernel
  theorem donorAt122 : goodPair ((9917809648559509643, 9917809287782256779)) = true := by decide +kernel
end
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
mutual
  theorem donorAt121 : goodPair ((9893060674373850251, 9893005698792457355)) = true := by decide +kernel
  theorem donorAt120 : goodPair ((9846621768651162763, 9846621767811253387)) = true := by decide +kernel
  theorem donorAt119 : goodPair ((9846587683790701707, 9846587682950792331)) = true := by decide +kernel
end
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
mutual
  theorem donorAt118 : goodPair ((9829728804647507083, 9829673829066114187)) = true := by decide +kernel
  theorem donorAt117 : goodPair ((9825224242406408331, 22576703481102475)) = true := by decide +kernel
  theorem donorAt116 : goodPair ((9825208849243619467, 22561310318313611)) = true := by decide +kernel
end
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
mutual
  theorem donorAt115 : goodPair ((9810944747998577803, 9810944747881136267)) = true := by decide +kernel
  theorem donorAt114 : goodPair ((9810910663138116747, 9810910663020675211)) = true := by decide +kernel
  theorem donorAt113 : goodPair ((9810888861126275211, 11056071800303755)) = true := by decide +kernel
end
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
mutual
  theorem donorAt112 : goodPair ((9810888860053581963, 11056070727610507)) = true := by decide +kernel
  theorem donorAt111 : goodPair ((9810874447973876875, 9810874447856435339)) = true := by decide +kernel
  theorem donorAt110 : goodPair ((9810840363113415819, 9810840362995974283)) = true := by decide +kernel
end
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
mutual
  theorem donorAt109 : goodPair ((9627160192505376971, 9622656386718527691)) = true := by decide +kernel
  theorem donorAt108 : goodPair ((9622572068817125515, 360356485176279179)) = true := by decide +kernel
  theorem donorAt107 : goodPair ((9622563289903972491, 360347706263126155)) = true := by decide +kernel
end
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
mutual
  theorem donorAt106 : goodPair ((9622554614070034571, 360339030429188235)) = true := by decide +kernel
  theorem donorAt105 : goodPair ((9622545835156881547, 360330251516035211)) = true := by decide +kernel
  theorem donorAt104 : goodPair ((9484919896842474635, 9268465639718425739)) = true := by decide +kernel
end
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
mutual
  theorem donorAt103 : goodPair ((9483636421965144267, 9479132753615151307)) = true := by decide +kernel
  theorem donorAt102 : goodPair ((9483610154345980107, 9479106348559130827)) = true := by decide +kernel
  theorem donorAt101 : goodPair ((9483610153272242379, 9479106347485393099)) = true := by decide +kernel
end
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
mutual
  theorem donorAt100 : goodPair ((9483470534605828299, 9478966728818979019)) = true := by decide +kernel
  theorem donorAt99 : goodPair ((9479345424393344139, 9479345424121758859)) = true := by decide +kernel
  theorem donorAt98 : goodPair ((9479266121316082827, 9479248185532654731)) = true := by decide +kernel
end
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
mutual
  theorem donorAt97 : goodPair ((9479265983877129355, 9479248185532654731)) = true := by decide +kernel
  theorem donorAt96 : goodPair ((9479248666568991883, 9479248185532654731)) = true := by decide +kernel
  theorem donorAt95 : goodPair ((9479063949416895627, 9479063949145310347)) = true := by decide +kernel
end
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
mutual
  theorem donorAt94 : goodPair ((9479054877661372555, 216276344067104907)) = true := by decide +kernel
  theorem donorAt93 : goodPair ((9479037560353235083, 216259026758967435)) = true := by decide +kernel
  theorem donorAt92 : goodPair ((9478984526097064075, 9478966727752589451)) = true := by decide +kernel
end
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
mutual
  theorem donorAt91 : goodPair ((9477866596456517771, 216213962769092747)) = true := by decide +kernel
  theorem donorAt90 : goodPair ((9448144308320628939, 9443640502533779659)) = true := by decide +kernel
  theorem donorAt89 : goodPair ((9448143226005385419, 9443639420218536139)) = true := by decide +kernel
end
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
mutual
  theorem donorAt88 : goodPair ((9445891426191962315, 9441387620405113035)) = true := by decide +kernel
  theorem donorAt87 : goodPair ((9423673576091828427, 9423673576088682699)) = true := by decide +kernel
  theorem donorAt86 : goodPair ((9423673575974387915, 9423673575971242187)) = true := by decide +kernel
end
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
mutual
  theorem donorAt85 : goodPair ((9411016014605603019, 9411010499867594955)) = true := by decide +kernel
  theorem donorAt84 : goodPair ((9407006355412522123, 9407006355140936843)) = true := by decide +kernel
  theorem donorAt83 : goodPair ((9339494965330604235, 9334991159543754955)) = true := by decide +kernel
end
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
mutual
  theorem donorAt82 : goodPair ((9339492766307348683, 9334988960520499403)) = true := by decide +kernel
  theorem donorAt81 : goodPair ((9338958421911683275, 9266895313135747275)) = true := by decide +kernel
  theorem donorAt80 : goodPair ((9304029120261550283, 9299525314474701003)) = true := by decide +kernel
end
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
mutual
  theorem donorAt79 : goodPair ((9304026938419987659, 9300086271566169291)) = true := by decide +kernel
  theorem donorAt78 : goodPair ((9304026921238294731, 9299523115451445451)) = true := by decide +kernel
  theorem donorAt77 : goodPair ((6459933471649603723, 6414334525422477451)) = true := by decide +kernel
end
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
mutual
  theorem donorAt76 : goodPair ((6459863172697596043, 6414264226470469771)) = true := by decide +kernel
  theorem donorAt75 : goodPair ((6459370659135135883, 6414334525422477451)) = true := by decide +kernel
  theorem donorAt74 : goodPair ((6423904812069593227, 6414334525422477451)) = true := by decide +kernel
end
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
mutual
  theorem donorAt73 : goodPair ((6416542550964880523, 6416542550420669579)) = true := by decide +kernel
  theorem donorAt72 : goodPair ((6416270956426462347, 6416235291018036363)) = true := by decide +kernel
  theorem donorAt71 : goodPair ((6414579922709300363, 6414579922165089419)) = true := by decide +kernel
end
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
mutual
  theorem donorAt70 : goodPair ((6026957820715626699, 5981921618283491531)) = true := by decide +kernel
  theorem donorAt69 : goodPair ((6019103184397829259, 5980822587565180043)) = true := by decide +kernel
  theorem donorAt68 : goodPair ((6009644893444796619, 6009490961816907979)) = true := by decide +kernel
end
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
mutual
  theorem donorAt67 : goodPair ((5885094688930964619, 5885079295768174731)) = true := by decide +kernel
  theorem donorAt66 : goodPair ((5875629819071594635, 5836786272285524107)) = true := by decide +kernel
  theorem donorAt65 : goodPair ((5875625695902990475, 5836782149116919947)) = true := by decide +kernel
end
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
mutual
  theorem donorAt64 : goodPair ((5867781505199141067, 5867627573571252427)) = true := by decide +kernel
  theorem donorAt63 : goodPair ((5867779306175885515, 5867627573571252427)) = true := by decide +kernel
  theorem donorAt62 : goodPair ((5867642966734041291, 5867627573571252427)) = true := by decide +kernel
end
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
mutual
  theorem donorAt61 : goodPair ((5849628841865421963, 5849613448702632075)) = true := by decide +kernel
  theorem donorAt60 : goodPair ((5307847785160417419, 5235505417610895499)) = true := by decide +kernel
  theorem donorAt59 : goodPair ((5307847784623550603, 5235505417074028683)) = true := by decide +kernel
end
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
mutual
  theorem donorAt58 : goodPair ((5306730630578479243, 5261694496865820811)) = true := by decide +kernel
  theorem donorAt57 : goodPair ((5281381389880574091, 5281328475883487371)) = true := by decide +kernel
  theorem donorAt56 : goodPair ((5270138882834604171, 658382203605262475)) = true := by decide +kernel
end
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
mutual
  theorem donorAt55 : goodPair ((5270138882297737355, 658382203068395659)) = true := by decide +kernel
  theorem donorAt54 : goodPair ((5263417570017706123, 651660890788364427)) = true := by decide +kernel
  theorem donorAt53 : goodPair ((5217168587312096459, 5217168586505733323)) = true := by decide +kernel
end
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
mutual
  theorem donorAt52 : goodPair ((5195863575638605963, 584106896409264267)) = true := by decide +kernel
  theorem donorAt51 : goodPair ((4858448451482964171, 225370334825566411)) = true := by decide +kernel
  theorem donorAt50 : goodPair ((4110390578849825931, 4110390080633619595)) = true := by decide +kernel
end
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
mutual
  theorem donorAt49 : goodPair ((4110110203384743051, 4110109705168536715)) = true := by decide +kernel
  theorem donorAt48 : goodPair ((3001969470778691723, 3001969110001438859)) = true := by decide +kernel
  theorem donorAt47 : goodPair ((3001943082902275211, 3001942722125022347)) = true := by decide +kernel
end
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
mutual
  theorem donorAt46 : goodPair ((2979735009738674315, 2907671900962738315)) = true := by decide +kernel
  theorem donorAt45 : goodPair ((2893311333859640459, 2893311333854397579)) = true := by decide +kernel
  theorem donorAt44 : goodPair ((2889946828076535947, 2889946828072079499)) = true := by decide +kernel
end
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
mutual
  theorem donorAt43 : goodPair ((2561814197865321611, 2561814197591639179)) = true := by decide +kernel
  theorem donorAt42 : goodPair ((2561814197863224459, 2561814197591639179)) = true := by decide +kernel
  theorem donorAt41 : goodPair ((2435081189110879371, 2435081188839294091)) = true := by decide +kernel
end
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
mutual
  theorem donorAt40 : goodPair ((2417066806171979915, 2417066805966196875)) = true := by decide +kernel
  theorem donorAt39 : goodPair ((2349522569927118987, 2349522569721335947)) = true := by decide +kernel
  theorem donorAt38 : goodPair ((2349514873345724555, 2349514873139941515)) = true := by decide +kernel
end
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
mutual
  theorem donorAt37 : goodPair ((1822597135370339467, 1822597134797816971)) = true := by decide +kernel
  theorem donorAt36 : goodPair ((1282169526452277387, 1282169526217134219)) = true := by decide +kernel
  theorem donorAt35 : goodPair ((1282151729453899915, 1282136319111241867)) = true := by decide +kernel
end
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
mutual
  theorem donorAt34 : goodPair ((1282151728380420235, 1282136318037762187)) = true := by decide +kernel
  theorem donorAt33 : goodPair ((1282147313156932747, 1282136318040654987)) = true := by decide +kernel
  theorem donorAt32 : goodPair ((856978263565944011, 856978260612105419)) = true := by decide +kernel
end
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
mutual
  theorem donorAt31 : goodPair ((856978261418468555, 856978260612105419)) = true := by decide +kernel
  theorem donorAt30 : goodPair ((694974311354647691, 694974310544098443)) = true := by decide +kernel
  theorem donorAt29 : goodPair ((669695372564664459, 669642458567573643)) = true := by decide +kernel
end
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
mutual
  theorem donorAt28 : goodPair ((669688638055945355, 669633662474552459)) = true := by decide +kernel
  theorem donorAt27 : goodPair ((669686576471643275, 669633662474552459)) = true := by decide +kernel
  theorem donorAt26 : goodPair ((651680974055444619, 651628060058353803)) = true := by decide +kernel
end
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
mutual
  theorem donorAt25 : goodPair ((623531206877693067, 623531206067143819)) = true := by decide +kernel
  theorem donorAt24 : goodPair ((623497122017232011, 623497121206682763)) = true := by decide +kernel
  theorem donorAt23 : goodPair ((584126979676344459, 584074065679253643)) = true := by decide +kernel
end
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
mutual
  theorem donorAt22 : goodPair ((277724682605842635, 277724680256770251)) = true := by decide +kernel
  theorem donorAt21 : goodPair ((277688484905382091, 277534536097624267)) = true := by decide +kernel
  theorem donorAt20 : goodPair ((264945402557535371, 264945402283852939)) = true := by decide +kernel
end
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
mutual
  theorem donorAt19 : goodPair ((264901284387132555, 264883348603700363)) = true := by decide +kernel
  theorem donorAt18 : goodPair ((264883829906379915, 264883829632697483)) = true := by decide +kernel
  theorem donorAt17 : goodPair ((263801790608475275, 216513994521085067)) = true := by decide +kernel
end
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
mutual
  theorem donorAt16 : goodPair ((263775401926758539, 216487605839368331)) = true := by decide +kernel
  theorem donorAt15 : goodPair ((260273303543103691, 220866806803349707)) = true := by decide +kernel
  theorem donorAt14 : goodPair ((260273302735704267, 220866805995950283)) = true := by decide +kernel
end
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
mutual
  theorem donorAt13 : goodPair ((260098497885270219, 255594692098420939)) = true := by decide +kernel
  theorem donorAt12 : goodPair ((259710352815837387, 259710350466765003)) = true := by decide +kernel
  theorem donorAt11 : goodPair ((255973387674883211, 255973387401200779)) = true := by decide +kernel
end
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
mutual
  theorem donorAt10 : goodPair ((255973387672786059, 255973387401200779)) = true := by decide +kernel
  theorem donorAt9 : goodPair ((224772271600070859, 220268465813221579)) = true := by decide +kernel
  theorem donorAt8 : goodPair ((224771189284827339, 220267383497978059)) = true := by decide +kernel
end
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
mutual
  theorem donorAt7 : goodPair ((129248075501835403, 129248075230250123)) = true := by decide +kernel
  theorem donorAt6 : goodPair ((129246699536568459, 129211309006049419)) = true := by decide +kernel
  theorem donorAt5 : goodPair ((129237920623415435, 129202530092896395)) = true := by decide +kernel
end
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
mutual
  theorem donorAt4 : goodPair ((129230208593073291, 129212410248594571)) = true := by decide +kernel
  theorem donorAt3 : goodPair ((116158115484025035, 76751618744271051)) = true := by decide +kernel
  theorem donorAt2 : goodPair ((93219276907139211, 18065458125394059)) = true := by decide +kernel
end
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
mutual
  theorem donorAt1 : goodPair ((93219225367531659, 18065406585786507)) = true := by decide +kernel
  theorem donorAt0 : goodPair ((80692268418482379, 76751618744271051)) = true := by decide +kernel
end
def donors := originals.map Prod.fst
def images0 : List C3Affine.Entry := [(1282169577991884939,93219276907139211,42,[]),(2435089983590420619,129246699536568459,43,[(2,4)]),(4145576050450285707,2435081189110879371,61,[(0,2),(1,3),(2,4)]),(4856196653749915851,669688638055945355,59,[(0,2),(2,5),(3,5)]),(4858448453563338955,669686576471643275,59,[(0,2),(2,5),(3,5)]),(5235183141216362635,224772271600070859,47,[(0,1),(1,2),(3,4)]),(5281427347142116491,260273302735704267,31,[(0,3),(2,3),(3,5)]),(5306167541877747851,2561814197865321611,55,[(0,1),(1,2)])]
def images1 : List C3Affine.Entry := [(5306167542414614667,255973387674883211,55,[(0,1),(1,2)]),(5306167593417355403,2561814197863224459,55,[(0,1),(1,2)]),(5306167593954222219,255973387672786059,55,[(0,1),(1,2)]),(5306660330553778315,224771189284827339,47,[(0,1),(1,4),(2,4),(3,4)]),(5865391184100225227,264883829906379915,38,[(0,1),(2,3),(3,4)]),(5865528603743383755,2349522569927118987,55,[(0,2),(3,4)]),(5865528605857312971,2349514873345724555,55,[(0,2),(3,4)]),(5865529722565325003,694974311354647691,55,[(0,2),(1,2),(2,3),(3,4)])]
def images2 : List C3Affine.Entry := [(5865530802766639307,623531206877693067,55,[(0,2),(1,2),(3,4)]),(5865530804880568523,623497122017232011,55,[(0,2),(1,2),(3,4)]),(5875902497938506891,2417066806171979915,55,[(0,2)]),(5947608540313322635,2893311333859640459,59,[(0,2),(2,3),(3,4)]),(6416334453222966411,259710352815837387,55,[(0,3),(2,3)]),(6423904863609200779,651680974055444619,38,[(0,2),(1,4),(3,4)]),(6434282878919820427,5875629819071594635,36,[(1,3)]),(6459370710674743435,260098497885270219,55,[(0,1),(1,4),(2,4)])]
def images3 : List C3Affine.Entry := [(6523506342663324811,2889946828076535947,61,[(0,2),(1,3),(2,3),(3,4)]),(7575981754072477835,856978263565944011,47,[(0,3),(1,2),(2,3),(3,4)]),(7575981805612085387,856978261418468555,47,[(0,3),(1,2),(2,3),(3,4)]),(9479345424395441291,9407006355412522123,25,[(0,4),(1,5),(4,5)]),(9483073608609976523,129237920623415435,34,[(0,3),(2,4)]),(9483470517426221259,4858448451482964171,26,[(2,4),(3,5),(4,5)]),(9486157721948677323,4110110203384743051,49,[(0,3),(1,3),(2,4)]),(9846354707134853259,9810888861126275211,41,[])]
def images4 : List C3Affine.Entry := [(9846860362778985611,9479054877661372555,37,[(1,2),(2,3)]),(9846869141587543179,9825224242406408331,37,[(0,1),(1,3)]),(9846894447639446667,9622572068817125515,38,[(0,2),(1,2),(2,3)]),(9846903226448004235,9622563289903972491,41,[(0,1),(1,3),(2,3)]),(9854750303250859147,9423673575974387915,37,[(1,3)]),(9882381306189623435,9484919896842474635,38,[(0,5),(1,4),(2,5),(3,4)]),(9893039971036873867,9479248666568991883,63,[(0,2),(1,3),(2,3)]),(9893039971271754891,9479266121316082827,63,[(0,2),(1,3),(2,3)])]
def images5 : List C3Affine.Entry := [(9893039971303212171,9479265983877129355,63,[(0,2),(1,3),(2,3)]),(9893058612789548171,9829728804647507083,25,[(2,5),(3,4),(4,5)]),(9899768982465201291,9478984526097064075,63,[(0,2),(1,4),(2,4),(3,4)]),(9901786398651880587,9483636421965144267,13,[(0,5),(2,4)]),(9909373233431364747,5307847784623550603,62,[(0,3),(1,2),(2,4),(3,4)]),(9909390688178455691,5307847785160417419,62,[(0,3),(1,2),(2,4),(3,4)]),(9918064873128117387,9338958421911683275,49,[(0,4),(1,4),(2,4),(3,4)]),(9918372667769013387,5270138882834604171,37,[(0,2),(1,4),(2,4)])]
def images6 : List C3Affine.Entry := [(9918388060931802251,5270138882297737355,37,[(0,2),(1,4),(2,4)]),(9918393215146311819,9483610154345980107,13,[(0,3),(1,4),(2,4),(3,5),(4,5)]),(9918400070315982987,9479063949416895627,56,[(1,4)]),(9918679363447210123,9339494965330604235,56,[(0,2),(2,3),(3,4)]),(10456976960686932171,9918346330924958859,38,[(0,1),(2,4)]),(10559927860019365003,9479345424393344139,26,[(0,5),(1,4),(4,5)]),(10567021649328096459,10549288590472398027,36,[(0,3),(1,5),(2,4),(4,5)]),(10623035154361238731,10605020773031625931,20,[(1,5),(2,4)])]
def images7 : List C3Affine.Entry := [(10631906013507265675,9918337552116401291,41,[(1,3),(2,4),(3,4)]),(10631906150946219147,264945402557535371,41,[(0,1),(1,3),(2,4),(3,4)]),(10982650309254349963,9893060674373850251,21,[(2,4),(3,5),(4,5)]),(11035536886665101451,9483610153272242379,26,[(0,2),(1,5),(2,3)]),(11045680000901891211,669695372564664459,26,[(0,3),(1,3),(2,5),(3,5)]),(11045680000933348491,9483470534605828299,26,[(0,2),(1,2),(2,5),(3,4)]),(11052689387560420491,9448143226005385419,26,[(0,2),(1,2),(2,5)]),(11052706842041173131,9448144308320628939,26,[(0,2),(1,3),(2,5),(3,5)])]
def images8 : List C3Affine.Entry := [(11070714661799502987,11070714660726809739,10,[(0,5),(1,3)]),(11134890818952799371,5217168587312096459,62,[(0,3),(1,2)]),(11572851725828411531,9479037560353235083,37,[(2,3)]),(11572859422409805963,9622554614070034571,38,[(0,1),(2,3)]),(11572886840974561419,9825208849243619467,37,[(0,2),(1,3),(2,3)]),(11572894537555955851,9622545835156881547,41,[(0,2),(1,3)]),(11609869946559938763,9304026938419987659,37,[(1,4),(2,5)]),(11640401459231900811,10647804951640957131,37,[(1,4),(2,3),(3,4)])]
def images9 : List C3Affine.Entry := [(11640401459498239115,10632042352945160395,37,[(1,4),(2,3),(3,4)]),(11644670726095552651,9339492766307348683,56,[(0,1),(1,2),(2,3),(3,4)]),(11645232421159588043,5885094688930964619,38,[(0,1),(2,3),(3,5),(4,5)]),(11645232421159620747,5849628841865421963,38,[(0,1),(2,3),(3,5),(4,5)]),(12116168919329583243,9810888860053581963,41,[]),(12180833414516360331,10647804950567216331,37,[(1,4),(2,3),(3,4)]),(12180833414782698635,10632042351871419595,37,[(1,4),(2,3),(3,4)]),(13915712938560471243,116158115484025035,21,[(1,4),(2,5),(4,5)])]
def images10 : List C3Affine.Entry := [(13915712955740078283,80692268418482379,21,[(1,4),(2,5),(4,5)]),(13915715137583726795,260273303543103691,21,[(1,4),(2,5),(4,5)]),(13915741525862793419,10563822278415777931,37,[(0,1),(1,4),(2,5),(3,4),(4,5)]),(13935979135991312587,11572613131298721931,49,[(0,4),(1,4),(2,4),(3,4)]),(13935979136259739851,11572605434717327499,49,[(0,4),(1,4),(2,4),(3,4)]),(13935981335014568139,9846621768651162763,49,[(0,4),(2,4),(3,4)]),(13935981335282995403,9846587683790701707,49,[(0,4),(2,4),(3,4)]),(13946322516608065675,12107676171459675275,49,[(2,3),(3,4)])]
def images11 : List C3Affine.Entry := [(13946339833916203147,12111067065117626507,49,[(1,3),(2,3),(3,4)]),(13946561127810909323,13843672815826388171,62,[(1,3),(3,4)]),(13950545603480297611,129248075501835403,56,[(0,1),(1,2),(2,3)]),(13951038201867060363,13848176535545341131,62,[(1,3),(3,4)]),(13951038202133398667,13846206210708366539,62,[(1,3),(3,4)]),(13951064590146126987,13848176535578887371,62,[(1,3),(3,4)]),(13951064590412465291,13846206210741912779,62,[(1,3),(3,4)]),(13951094002568675531,13951076547821617291,21,[(1,5),(2,4)])]
def images12 : List C3Affine.Entry := [(13953360301437268107,9810874447973876875,22,[(0,1),(2,3),(3,5)]),(13953574896341918859,11609766576207974603,49,[(0,1),(2,4),(4,5)]),(13953592213650056331,2979735009738674315,49,[(0,3),(1,3),(2,4),(4,5)]),(13953632980320695435,1282151729453899915,37,[(1,4),(2,3),(3,4)]),(13953641776380163211,11640410118152307851,43,[(0,1),(2,4)]),(13953641776413716619,11640410238411392139,43,[(0,1),(2,4)]),(13957863901062541451,9810944747998577803,22,[(0,1),(2,3),(3,5)]),(14008053222805365963,4110390578849825931,41,[(0,3),(1,3),(2,4),(3,4)])]
def images13 : List C3Affine.Entry := [(14017496120357605515,1282169526452277387,37,[(0,3),(1,2)]),(14059843381303207115,9922594723665858699,22,[(0,4),(1,3),(2,4),(3,5)]),(14059843381569545419,11645195192655463563,22,[(0,4),(1,4),(2,3),(3,5),(4,5)]),(14089527326235992203,11640403658654666891,37,[]),(14089544780983083147,277724682605842635,37,[(0,3)]),(14090670544457343115,5306730630578479243,20,[(0,5),(1,5),(2,4),(3,5),(4,5)]),(14090675216375137419,13843672815560049867,62,[(1,3),(3,4)]),(14090692671122228363,13843672815442609355,62,[(1,3),(3,4)])]
def images14 : List C3Affine.Entry := [(14090934684929270923,6459933471649603723,20,[(0,5),(1,5),(2,5),(3,4)]),(14090952002237408395,6459370659135135883,20,[(0,5),(1,5),(2,5),(3,4)]),(14090952139676361867,6423904812069593227,20,[(0,5),(1,5),(2,5),(3,4)]),(14097755864944391307,9917809648559509643,45,[(0,1),(1,4),(2,4)]),(14422504511077917835,13951108553161093259,25,[(0,1),(2,4),(3,4),(4,5)]),(14422526225523434699,13957819989852737675,62,[(1,2),(2,4),(3,4)]),(14422526225556980939,13957793601573671051,62,[(1,2),(2,4),(3,4)]),(14422526225557013643,13953290139385254027,62,[(1,2),(2,4),(3,4)])]
def images15 : List C3Affine.Entry := [(14422570480434458763,13935050136279617675,56,[(0,1),(1,5),(3,5)]),(14422570480450187403,10490060234593452171,21,[(0,2),(1,5),(2,5),(3,5)]),(14430407524659283083,9423673576091828427,37,[(1,3)]),(14440531828073850059,277688484905382091,37,[(1,2),(2,3),(3,4)]),(14485030454839788683,14096555404810298507,62,[(1,2),(2,4),(3,4)]),(14485047909586879627,14096555404273431691,62,[(1,2),(2,4),(3,4)]),(14486993083095368843,13850441409406193867,62,[(1,2),(2,3),(3,4)]),(14492948020602385547,13878769432879472779,34,[(0,3),(1,4),(2,3),(3,4)])]
def images16 : List C3Affine.Entry := [(14493510781577245835,3001943082902275211,48,[(0,2),(1,3),(2,4),(3,4)]),(14493510833116853387,263775401926758539,48,[(0,1),(1,3),(2,4)]),(14493792445532517515,9627160192505376971,49,[(0,4),(1,4),(2,4),(3,4)]),(14494003568944657547,14096321140147668107,62,[(1,2),(2,4),(3,4)]),(14494055108304749707,14096553205283730571,62,[(1,2),(2,4),(3,4)]),(14494355344200081547,14097707539116631179,10,[(0,1),(1,2),(2,5),(3,4)]),(14494355395739689099,584126979676344459,38,[(0,2),(1,4),(3,4)]),(14496316924229629067,1282147313156932747,37,[(1,4),(2,3),(3,4)])]
def images17 : List C3Affine.Entry := [(14498251945105739915,13915598607638086859,62,[(1,2),(2,5)]),(14504709239075808395,14496035449253180555,10,[(0,3),(1,5),(2,4),(3,5),(4,5)]),(14504725714586354827,5867779306175885515,36,[(1,3),(3,4)]),(14504725714821235851,5867642966734041291,36,[(1,3),(3,4)]),(14504725714852693131,5867781505199141067,36,[(1,3),(3,4)]),(14510892050367689867,13878769432762032267,34,[(0,3),(1,4),(2,3),(3,4)]),(14511454726014682251,6009644893444796619,36,[(1,4)]),(14511454811342550155,3001969470778691723,48,[(0,2),(1,4),(2,3)])]
def images18 : List C3Affine.Entry := [(14511454862882157707,263801790608475275,48,[(0,1),(1,4),(2,3),(3,4)]),(15031928569317082251,14440259149089752267,49,[(0,2),(1,4)]),(15031928569434522763,13863939134274684107,49,[(0,2),(1,4)]),(15031936265898476683,14440259149056206027,49,[(0,2),(1,4)]),(15031936266015917195,13863939134241137867,49,[(0,2),(1,4)]),(15034435524930618507,10635967419538239691,34,[(0,1),(1,4),(3,4)]),(15070748822311563467,264901284387132555,22,[(0,1),(2,3),(3,4),(4,5)]),(15070879662198780107,6414579922709300363,62,[(0,4),(1,4),(2,4),(3,4)])]
def images19 : List C3Affine.Entry := [(15073000604945379531,5281381389880574091,20,[(1,4),(3,4),(4,5)]),(15097230832616916107,6416270956426462347,62,[(0,3),(1,3),(2,3)]),(15099481532906128523,10419709151502450827,38,[(0,2),(1,3)]),(15099482615250732171,10487228029040107659,41,[(0,1),(2,3)]),(15099490328462279819,14087300815070220427,45,[(0,1),(1,2),(2,3)]),(15099490328994956427,9477866596456517771,45,[(0,1),(1,2),(2,3)]),(15106496125177458891,14439414724162798731,48,[(1,4),(2,4)]),(15134234604358362315,12178590410795697291,49,[(1,3),(2,4)])]
def images20 : List C3Affine.Entry := [(15136204929195336907,12178590411062035595,49,[(1,3),(2,4)]),(15140690747808837835,15106527066123715723,36,[(0,4),(1,4),(2,4)]),(15142678870352741579,10476651691245585611,36,[(1,5),(2,4),(4,5)]),(15142678870470182091,10620765779809813707,36,[(1,5),(2,4),(4,5)]),(15144649195189716171,10478903473879401675,36,[(1,5),(2,4),(4,5)]),(15144649195307156683,10623017562443629771,36,[(1,5),(2,4),(4,5)]),(15144913061186389195,15144631603389547723,36,[(1,4),(2,5)]),(15144930652986557643,10460889092549788875,36,[(1,5),(2,4),(4,5)])]
def images21 : List C3Affine.Entry := [(15144930653103998155,10605003181114016971,36,[(1,5),(2,4),(4,5)]),(15168992520558650507,6416542550964880523,62,[(0,3),(1,3),(2,3),(3,4)]),(15170946490022801547,14017462035497136267,37,[]),(15170946490022809739,14017469732078530699,37,[]),(15170946490559668363,14089517430511808651,37,[]),(15170954186604195979,14017462035497144459,37,[]),(15170954186604204171,14017469732078538891,37,[]),(15170954187141062795,14089517430511816843,37,[])]
def images22 : List C3Affine.Entry := [(15170980574883270795,93219225367531659,37,[(0,3),(1,2)]),(15170991501450986635,14494073920508966027,50,[(0,3),(1,3),(2,4)]),(15171539126440739979,15170946472980292747,60,[(0,1),(2,3)]),(15171539126558180491,15170954169561687179,60,[(0,1),(2,3)]),(15175449608763764939,14166929509269426315,34,[(0,3),(2,3),(3,4)]),(15175449608881205451,14166955897548492939,34,[(0,3),(2,3),(3,4)]),(15175449608897720523,14166963594129887371,34,[(0,3),(2,3),(3,4)]),(15175457305345159371,15035024725724152971,36,[(0,3),(1,3),(2,3),(3,4)])]
def images23 : List C3Affine.Entry := [(15175457305462599883,15034998337445086347,36,[(0,3),(1,3),(2,3),(3,4)]),(15175457305479114955,15035032422305547403,36,[(0,3),(1,3),(2,3),(3,4)]),(15176012558851141835,11928674578627612811,43,[(0,4),(1,4),(2,4)]),(15176020255432536267,11070738849613530251,45,[(0,4),(2,4)]),(15178559302025659531,11609869928304505035,49,[(0,1),(2,5)]),(15178559302143100043,11609872127327760587,49,[(0,1),(2,5)]),(15178575932522808459,9445891426191962315,49,[(0,1),(1,3),(2,5)]),(15178593386886120587,9304026921238294731,49,[(0,1),(2,5)])]
def images24 : List C3Affine.Entry := [(15178593387003561099,9304029120261550283,49,[(0,1),(2,5)]),(15242448813646193803,1822597135370339467,60,[(0,2),(1,3)]),(15243574713485927563,6459863172697596043,36,[(0,5),(1,5),(2,5),(3,4),(4,5)]),(15243594521572852875,5875625695902990475,43,[(0,3),(1,3),(2,3)]),(15572360524601541771,14440259149089784971,49,[(0,2),(1,4)]),(15575440050514601099,6019103184397829259,62,[(0,2),(1,2),(3,4)]),(15575448829427754123,13946326639776669835,41,[(0,1),(3,4)]),(15575456680441332875,9411016014605603019,18,[(0,1),(1,2),(2,4),(3,4),(4,5)])]
def images25 : List C3Affine.Entry := [(15575456680977155211,10563937519211401419,18,[(0,1),(1,2),(2,4),(3,4),(4,5)]),(15637662787901375627,6026957820715626699,62,[(0,2),(1,2),(3,4)]),(15637662788005971083,5263417570017706123,37,[(0,4),(1,2),(3,4)]),(15637670484469925003,5195863575638605963,37,[(0,4),(1,2),(3,4)]),(15637670484482770059,15070887358780174539,56,[(0,2),(3,4)]),(15637943163471053963,10487263145732653195,38,[(0,2),(1,3)]),(15637951942279611531,10487228030080041099,41,[(0,1),(2,3)]),(15639913488190588043,10419709151385010315,38,[(0,2),(1,3)])]
def images26 : List C3Affine.Entry := [(15639914570535191691,10487228030113587339,41,[(0,1),(2,3)]),(15646354427388142731,11034780492205687947,10,[(0,5),(1,3),(4,5)]),(15646396070755615883,15140692946832093387,57,[(0,2),(2,4),(3,4)]),(15648324752107676811,11036743120461268107,10,[(0,5),(1,3),(4,5)]),(15648358699011196043,14076718617181057227,51,[(0,2),(1,2),(2,4),(3,4)]),(15719023280586278027,129230208593073291,41,[(0,1),(2,5),(3,4)]),(16223174513631998091,9810840363113415819,22,[(0,1),(2,3),(3,5)]),(16223447192515425419,1282151728380420235,37,[(1,4),(2,3),(3,4)])]
def images27 : List C3Affine.Entry := [(16223455988574893195,11640410117885969547,43,[(0,1),(2,4)]),(16223455988608446603,11640410238145053835,43,[(0,1),(2,4)]),(16227678113257271435,9810910663138116747,22,[(0,1),(2,3),(3,5)])]
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
mutual
  theorem transferred0 : images0.all (C3Affine.valid donors) = true := by decide +kernel
  theorem transferred1 : images1.all (C3Affine.valid donors) = true := by decide +kernel
  theorem transferred2 : images2.all (C3Affine.valid donors) = true := by decide +kernel
end
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
mutual
  theorem transferred3 : images3.all (C3Affine.valid donors) = true := by decide +kernel
  theorem transferred4 : images4.all (C3Affine.valid donors) = true := by decide +kernel
  theorem transferred5 : images5.all (C3Affine.valid donors) = true := by decide +kernel
end
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
mutual
  theorem transferred6 : images6.all (C3Affine.valid donors) = true := by decide +kernel
  theorem transferred7 : images7.all (C3Affine.valid donors) = true := by decide +kernel
  theorem transferred8 : images8.all (C3Affine.valid donors) = true := by decide +kernel
end
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
mutual
  theorem transferred9 : images9.all (C3Affine.valid donors) = true := by decide +kernel
  theorem transferred10 : images10.all (C3Affine.valid donors) = true := by decide +kernel
  theorem transferred11 : images11.all (C3Affine.valid donors) = true := by decide +kernel
end
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
mutual
  theorem transferred12 : images12.all (C3Affine.valid donors) = true := by decide +kernel
  theorem transferred13 : images13.all (C3Affine.valid donors) = true := by decide +kernel
  theorem transferred14 : images14.all (C3Affine.valid donors) = true := by decide +kernel
end
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
mutual
  theorem transferred15 : images15.all (C3Affine.valid donors) = true := by decide +kernel
  theorem transferred16 : images16.all (C3Affine.valid donors) = true := by decide +kernel
  theorem transferred17 : images17.all (C3Affine.valid donors) = true := by decide +kernel
end
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
mutual
  theorem transferred18 : images18.all (C3Affine.valid donors) = true := by decide +kernel
  theorem transferred19 : images19.all (C3Affine.valid donors) = true := by decide +kernel
  theorem transferred20 : images20.all (C3Affine.valid donors) = true := by decide +kernel
end
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
mutual
  theorem transferred21 : images21.all (C3Affine.valid donors) = true := by decide +kernel
  theorem transferred22 : images22.all (C3Affine.valid donors) = true := by decide +kernel
  theorem transferred23 : images23.all (C3Affine.valid donors) = true := by decide +kernel
end
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
mutual
  theorem transferred24 : images24.all (C3Affine.valid donors) = true := by decide +kernel
  theorem transferred25 : images25.all (C3Affine.valid donors) = true := by decide +kernel
  theorem transferred26 : images26.all (C3Affine.valid donors) = true := by decide +kernel
end
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem transferred27 : images27.all (C3Affine.valid donors) = true := by decide +kernel
theorem appendImages {a b : List C3Affine.Entry}
    (ha : a.all (C3Affine.valid donors) = true) (hb : b.all (C3Affine.valid donors) = true) :
    (a ++ b).all (C3Affine.valid donors) = true := by
  rw [List.all_append,ha,hb]; rfl
def imgs := (images0 ++ (images1 ++ (images2 ++ (images3 ++ (images4 ++ (images5 ++ (images6 ++ (images7 ++ (images8 ++ (images9 ++ (images10 ++ (images11 ++ (images12 ++ (images13 ++ (images14 ++ (images15 ++ (images16 ++ (images17 ++ (images18 ++ (images19 ++ (images20 ++ (images21 ++ (images22 ++ (images23 ++ (images24 ++ (images25 ++ (images26 ++ images27)))))))))))))))))))))))))))
def available := donors ++ imgs.map Prod.fst
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem imgsOK : imgs.all (C3Affine.valid donors) = true :=
  (appendImages transferred0 (appendImages transferred1 (appendImages transferred2 (appendImages transferred3 (appendImages transferred4 (appendImages transferred5 (appendImages transferred6 (appendImages transferred7 (appendImages transferred8 (appendImages transferred9 (appendImages transferred10 (appendImages transferred11 (appendImages transferred12 (appendImages transferred13 (appendImages transferred14 (appendImages transferred15 (appendImages transferred16 (appendImages transferred17 (appendImages transferred18 (appendImages transferred19 (appendImages transferred20 (appendImages transferred21 (appendImages transferred22 (appendImages transferred23 (appendImages transferred24 (appendImages transferred25 (appendImages transferred26 transferred27)))))))))))))))))))))))))))
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem linked : (bundle.flatMap Prod.snd).all available.contains = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem xsSmall : bundle.all (fun e => decide (e.1.1.x < 64)) = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem checkedBlock  {s : Nat} (hs : 1 ≤ s ∧ s ≤ 3) : C3Banks.Ranked 24 s := by
  have cert : bundle.all pass = true :=
    (coverAtPair (coverAtPair (coverAtPair (coverAtPair (coverAtPair (coverAtPair (coverAtStep coverAt0 (coverAtStep coverAt1 (coverAtStep coverAt2 (coverAtStep coverAt3 (coverAtStep coverAt4 (show ([] : List (Row)).all pass = true from rfl)))))) (coverAtStep coverAt5 (coverAtStep coverAt6 (coverAtStep coverAt7 (coverAtStep coverAt8 (coverAtStep coverAt9 (show ([] : List (Row)).all pass = true from rfl))))))) (coverAtPair (coverAtStep coverAt10 (coverAtStep coverAt11 (coverAtStep coverAt12 (coverAtStep coverAt13 (coverAtStep coverAt14 (show ([] : List (Row)).all pass = true from rfl)))))) (coverAtStep coverAt15 (coverAtStep coverAt16 (coverAtStep coverAt17 (coverAtStep coverAt18 (coverAtStep coverAt19 (coverAtStep coverAt20 (show ([] : List (Row)).all pass = true from rfl))))))))) (coverAtPair (coverAtPair (coverAtStep coverAt21 (coverAtStep coverAt22 (coverAtStep coverAt23 (coverAtStep coverAt24 (coverAtStep coverAt25 (show ([] : List (Row)).all pass = true from rfl)))))) (coverAtStep coverAt26 (coverAtStep coverAt27 (coverAtStep coverAt28 (coverAtStep coverAt29 (coverAtStep coverAt30 (coverAtStep coverAt31 (show ([] : List (Row)).all pass = true from rfl)))))))) (coverAtPair (coverAtStep coverAt32 (coverAtStep coverAt33 (coverAtStep coverAt34 (coverAtStep coverAt35 (coverAtStep coverAt36 (show ([] : List (Row)).all pass = true from rfl)))))) (coverAtStep coverAt37 (coverAtStep coverAt38 (coverAtStep coverAt39 (coverAtStep coverAt40 (coverAtStep coverAt41 (coverAtStep coverAt42 (show ([] : List (Row)).all pass = true from rfl)))))))))) (coverAtPair (coverAtPair (coverAtPair (coverAtStep coverAt43 (coverAtStep coverAt44 (coverAtStep coverAt45 (coverAtStep coverAt46 (coverAtStep coverAt47 (show ([] : List (Row)).all pass = true from rfl)))))) (coverAtStep coverAt48 (coverAtStep coverAt49 (coverAtStep coverAt50 (coverAtStep coverAt51 (coverAtStep coverAt52 (coverAtStep coverAt53 (show ([] : List (Row)).all pass = true from rfl)))))))) (coverAtPair (coverAtStep coverAt54 (coverAtStep coverAt55 (coverAtStep coverAt56 (coverAtStep coverAt57 (coverAtStep coverAt58 (show ([] : List (Row)).all pass = true from rfl)))))) (coverAtStep coverAt59 (coverAtStep coverAt60 (coverAtStep coverAt61 (coverAtStep coverAt62 (coverAtStep coverAt63 (coverAtStep coverAt64 (show ([] : List (Row)).all pass = true from rfl))))))))) (coverAtPair (coverAtPair (coverAtStep coverAt65 (coverAtStep coverAt66 (coverAtStep coverAt67 (coverAtStep coverAt68 (coverAtStep coverAt69 (show ([] : List (Row)).all pass = true from rfl)))))) (coverAtStep coverAt70 (coverAtStep coverAt71 (coverAtStep coverAt72 (coverAtStep coverAt73 (coverAtStep coverAt74 (coverAtStep coverAt75 (show ([] : List (Row)).all pass = true from rfl)))))))) (coverAtPair (coverAtStep coverAt76 (coverAtStep coverAt77 (coverAtStep coverAt78 (coverAtStep coverAt79 (coverAtStep coverAt80 (show ([] : List (Row)).all pass = true from rfl)))))) (coverAtStep coverAt81 (coverAtStep coverAt82 (coverAtStep coverAt83 (coverAtStep coverAt84 (coverAtStep coverAt85 (coverAtStep coverAt86 (show ([] : List (Row)).all pass = true from rfl))))))))))) (coverAtPair (coverAtPair (coverAtPair (coverAtPair (coverAtStep coverAt87 (coverAtStep coverAt88 (coverAtStep coverAt89 (coverAtStep coverAt90 (coverAtStep coverAt91 (show ([] : List (Row)).all pass = true from rfl)))))) (coverAtStep coverAt92 (coverAtStep coverAt93 (coverAtStep coverAt94 (coverAtStep coverAt95 (coverAtStep coverAt96 (show ([] : List (Row)).all pass = true from rfl))))))) (coverAtPair (coverAtStep coverAt97 (coverAtStep coverAt98 (coverAtStep coverAt99 (coverAtStep coverAt100 (coverAtStep coverAt101 (show ([] : List (Row)).all pass = true from rfl)))))) (coverAtStep coverAt102 (coverAtStep coverAt103 (coverAtStep coverAt104 (coverAtStep coverAt105 (coverAtStep coverAt106 (coverAtStep coverAt107 (show ([] : List (Row)).all pass = true from rfl))))))))) (coverAtPair (coverAtPair (coverAtStep coverAt108 (coverAtStep coverAt109 (coverAtStep coverAt110 (coverAtStep coverAt111 (coverAtStep coverAt112 (show ([] : List (Row)).all pass = true from rfl)))))) (coverAtStep coverAt113 (coverAtStep coverAt114 (coverAtStep coverAt115 (coverAtStep coverAt116 (coverAtStep coverAt117 (coverAtStep coverAt118 (show ([] : List (Row)).all pass = true from rfl)))))))) (coverAtPair (coverAtStep coverAt119 (coverAtStep coverAt120 (coverAtStep coverAt121 (coverAtStep coverAt122 (coverAtStep coverAt123 (show ([] : List (Row)).all pass = true from rfl)))))) (coverAtStep coverAt124 (coverAtStep coverAt125 (coverAtStep coverAt126 (coverAtStep coverAt127 (coverAtStep coverAt128 (coverAtStep coverAt129 (show ([] : List (Row)).all pass = true from rfl)))))))))) (coverAtPair (coverAtPair (coverAtPair (coverAtStep coverAt130 (coverAtStep coverAt131 (coverAtStep coverAt132 (coverAtStep coverAt133 (coverAtStep coverAt134 (show ([] : List (Row)).all pass = true from rfl)))))) (coverAtStep coverAt135 (coverAtStep coverAt136 (coverAtStep coverAt137 (coverAtStep coverAt138 (coverAtStep coverAt139 (coverAtStep coverAt140 (show ([] : List (Row)).all pass = true from rfl)))))))) (coverAtPair (coverAtStep coverAt141 (coverAtStep coverAt142 (coverAtStep coverAt143 (coverAtStep coverAt144 (coverAtStep coverAt145 (show ([] : List (Row)).all pass = true from rfl)))))) (coverAtStep coverAt146 (coverAtStep coverAt147 (coverAtStep coverAt148 (coverAtStep coverAt149 (coverAtStep coverAt150 (coverAtStep coverAt151 (show ([] : List (Row)).all pass = true from rfl))))))))) (coverAtPair (coverAtPair (coverAtStep coverAt152 (coverAtStep coverAt153 (coverAtStep coverAt154 (coverAtStep coverAt155 (coverAtStep coverAt156 (show ([] : List (Row)).all pass = true from rfl)))))) (coverAtStep coverAt157 (coverAtStep coverAt158 (coverAtStep coverAt159 (coverAtStep coverAt160 (coverAtStep coverAt161 (coverAtStep coverAt162 (show ([] : List (Row)).all pass = true from rfl)))))))) (coverAtPair (coverAtStep coverAt163 (coverAtStep coverAt164 (coverAtStep coverAt165 (coverAtStep coverAt166 (coverAtStep coverAt167 (show ([] : List (Row)).all pass = true from rfl)))))) (coverAtStep coverAt168 (coverAtStep coverAt169 (coverAtStep coverAt170 (coverAtStep coverAt171 (coverAtStep coverAt172 (coverAtStep coverAt173 (show ([] : List (Row)).all pass = true from rfl)))))))))))) (coverAtPair (coverAtPair (coverAtPair (coverAtPair (coverAtPair (coverAtStep coverAt174 (coverAtStep coverAt175 (coverAtStep coverAt176 (coverAtStep coverAt177 (coverAtStep coverAt178 (show ([] : List (Row)).all pass = true from rfl)))))) (coverAtStep coverAt179 (coverAtStep coverAt180 (coverAtStep coverAt181 (coverAtStep coverAt182 (coverAtStep coverAt183 (show ([] : List (Row)).all pass = true from rfl))))))) (coverAtPair (coverAtStep coverAt184 (coverAtStep coverAt185 (coverAtStep coverAt186 (coverAtStep coverAt187 (coverAtStep coverAt188 (show ([] : List (Row)).all pass = true from rfl)))))) (coverAtStep coverAt189 (coverAtStep coverAt190 (coverAtStep coverAt191 (coverAtStep coverAt192 (coverAtStep coverAt193 (coverAtStep coverAt194 (show ([] : List (Row)).all pass = true from rfl))))))))) (coverAtPair (coverAtPair (coverAtStep coverAt195 (coverAtStep coverAt196 (coverAtStep coverAt197 (coverAtStep coverAt198 (coverAtStep coverAt199 (show ([] : List (Row)).all pass = true from rfl)))))) (coverAtStep coverAt200 (coverAtStep coverAt201 (coverAtStep coverAt202 (coverAtStep coverAt203 (coverAtStep coverAt204 (coverAtStep coverAt205 (show ([] : List (Row)).all pass = true from rfl)))))))) (coverAtPair (coverAtStep coverAt206 (coverAtStep coverAt207 (coverAtStep coverAt208 (coverAtStep coverAt209 (coverAtStep coverAt210 (show ([] : List (Row)).all pass = true from rfl)))))) (coverAtStep coverAt211 (coverAtStep coverAt212 (coverAtStep coverAt213 (coverAtStep coverAt214 (coverAtStep coverAt215 (coverAtStep coverAt216 (show ([] : List (Row)).all pass = true from rfl)))))))))) (coverAtPair (coverAtPair (coverAtPair (coverAtStep coverAt217 (coverAtStep coverAt218 (coverAtStep coverAt219 (coverAtStep coverAt220 (coverAtStep coverAt221 (show ([] : List (Row)).all pass = true from rfl)))))) (coverAtStep coverAt222 (coverAtStep coverAt223 (coverAtStep coverAt224 (coverAtStep coverAt225 (coverAtStep coverAt226 (coverAtStep coverAt227 (show ([] : List (Row)).all pass = true from rfl)))))))) (coverAtPair (coverAtStep coverAt228 (coverAtStep coverAt229 (coverAtStep coverAt230 (coverAtStep coverAt231 (coverAtStep coverAt232 (show ([] : List (Row)).all pass = true from rfl)))))) (coverAtStep coverAt233 (coverAtStep coverAt234 (coverAtStep coverAt235 (coverAtStep coverAt236 (coverAtStep coverAt237 (coverAtStep coverAt238 (show ([] : List (Row)).all pass = true from rfl))))))))) (coverAtPair (coverAtPair (coverAtStep coverAt239 (coverAtStep coverAt240 (coverAtStep coverAt241 (coverAtStep coverAt242 (coverAtStep coverAt243 (show ([] : List (Row)).all pass = true from rfl)))))) (coverAtStep coverAt244 (coverAtStep coverAt245 (coverAtStep coverAt246 (coverAtStep coverAt247 (coverAtStep coverAt248 (coverAtStep coverAt249 (show ([] : List (Row)).all pass = true from rfl)))))))) (coverAtPair (coverAtStep coverAt250 (coverAtStep coverAt251 (coverAtStep coverAt252 (coverAtStep coverAt253 (coverAtStep coverAt254 (show ([] : List (Row)).all pass = true from rfl)))))) (coverAtStep coverAt255 (coverAtStep coverAt256 (coverAtStep coverAt257 (coverAtStep coverAt258 (coverAtStep coverAt259 (coverAtStep coverAt260 (show ([] : List (Row)).all pass = true from rfl))))))))))) (coverAtPair (coverAtPair (coverAtPair (coverAtPair (coverAtStep coverAt261 (coverAtStep coverAt262 (coverAtStep coverAt263 (coverAtStep coverAt264 (coverAtStep coverAt265 (show ([] : List (Row)).all pass = true from rfl)))))) (coverAtStep coverAt266 (coverAtStep coverAt267 (coverAtStep coverAt268 (coverAtStep coverAt269 (coverAtStep coverAt270 (show ([] : List (Row)).all pass = true from rfl))))))) (coverAtPair (coverAtStep coverAt271 (coverAtStep coverAt272 (coverAtStep coverAt273 (coverAtStep coverAt274 (coverAtStep coverAt275 (show ([] : List (Row)).all pass = true from rfl)))))) (coverAtStep coverAt276 (coverAtStep coverAt277 (coverAtStep coverAt278 (coverAtStep coverAt279 (coverAtStep coverAt280 (coverAtStep coverAt281 (show ([] : List (Row)).all pass = true from rfl))))))))) (coverAtPair (coverAtPair (coverAtStep coverAt282 (coverAtStep coverAt283 (coverAtStep coverAt284 (coverAtStep coverAt285 (coverAtStep coverAt286 (show ([] : List (Row)).all pass = true from rfl)))))) (coverAtStep coverAt287 (coverAtStep coverAt288 (coverAtStep coverAt289 (coverAtStep coverAt290 (coverAtStep coverAt291 (coverAtStep coverAt292 (show ([] : List (Row)).all pass = true from rfl)))))))) (coverAtPair (coverAtStep coverAt293 (coverAtStep coverAt294 (coverAtStep coverAt295 (coverAtStep coverAt296 (coverAtStep coverAt297 (show ([] : List (Row)).all pass = true from rfl)))))) (coverAtStep coverAt298 (coverAtStep coverAt299 (coverAtStep coverAt300 (coverAtStep coverAt301 (coverAtStep coverAt302 (coverAtStep coverAt303 (show ([] : List (Row)).all pass = true from rfl)))))))))) (coverAtPair (coverAtPair (coverAtPair (coverAtStep coverAt304 (coverAtStep coverAt305 (coverAtStep coverAt306 (coverAtStep coverAt307 (coverAtStep coverAt308 (show ([] : List (Row)).all pass = true from rfl)))))) (coverAtStep coverAt309 (coverAtStep coverAt310 (coverAtStep coverAt311 (coverAtStep coverAt312 (coverAtStep coverAt313 (coverAtStep coverAt314 (show ([] : List (Row)).all pass = true from rfl)))))))) (coverAtPair (coverAtStep coverAt315 (coverAtStep coverAt316 (coverAtStep coverAt317 (coverAtStep coverAt318 (coverAtStep coverAt319 (show ([] : List (Row)).all pass = true from rfl)))))) (coverAtStep coverAt320 (coverAtStep coverAt321 (coverAtStep coverAt322 (coverAtStep coverAt323 (coverAtStep coverAt324 (coverAtStep coverAt325 (show ([] : List (Row)).all pass = true from rfl))))))))) (coverAtPair (coverAtPair (coverAtStep coverAt326 (coverAtStep coverAt327 (coverAtStep coverAt328 (coverAtStep coverAt329 (coverAtStep coverAt330 (show ([] : List (Row)).all pass = true from rfl)))))) (coverAtStep coverAt331 (coverAtStep coverAt332 (coverAtStep coverAt333 (coverAtStep coverAt334 (coverAtStep coverAt335 (coverAtStep coverAt336 (show ([] : List (Row)).all pass = true from rfl)))))))) (coverAtPair (coverAtStep coverAt337 (coverAtStep coverAt338 (coverAtStep coverAt339 (coverAtStep coverAt340 (coverAtStep coverAt341 (show ([] : List (Row)).all pass = true from rfl)))))) (coverAtStep coverAt342 (coverAtStep coverAt343 (coverAtStep coverAt344 (coverAtStep coverAt345 (coverAtStep coverAt346 (coverAtStep coverAt347 (show ([] : List (Row)).all pass = true from rfl)))))))))))))
  have bank24OK : originals.all goodPair = true :=
    (donorAtPair (donorAtPair (donorAtPair (donorAtPair (donorAtPair (donorAtPair (donorAtStep donorAt0 (donorAtStep donorAt1 (donorAtStep donorAt2 (show ([] : List (Nat × Nat)).all goodPair = true from rfl)))) (donorAtStep donorAt3 (donorAtStep donorAt4 (donorAtStep donorAt5 (donorAtStep donorAt6 (show ([] : List (Nat × Nat)).all goodPair = true from rfl)))))) (donorAtPair (donorAtStep donorAt7 (donorAtStep donorAt8 (donorAtStep donorAt9 (show ([] : List (Nat × Nat)).all goodPair = true from rfl)))) (donorAtStep donorAt10 (donorAtStep donorAt11 (donorAtStep donorAt12 (donorAtStep donorAt13 (show ([] : List (Nat × Nat)).all goodPair = true from rfl))))))) (donorAtPair (donorAtPair (donorAtStep donorAt14 (donorAtStep donorAt15 (donorAtStep donorAt16 (show ([] : List (Nat × Nat)).all goodPair = true from rfl)))) (donorAtStep donorAt17 (donorAtStep donorAt18 (donorAtStep donorAt19 (donorAtStep donorAt20 (show ([] : List (Nat × Nat)).all goodPair = true from rfl)))))) (donorAtPair (donorAtStep donorAt21 (donorAtStep donorAt22 (donorAtStep donorAt23 (show ([] : List (Nat × Nat)).all goodPair = true from rfl)))) (donorAtStep donorAt24 (donorAtStep donorAt25 (donorAtStep donorAt26 (donorAtStep donorAt27 (show ([] : List (Nat × Nat)).all goodPair = true from rfl)))))))) (donorAtPair (donorAtPair (donorAtPair (donorAtStep donorAt28 (donorAtStep donorAt29 (donorAtStep donorAt30 (show ([] : List (Nat × Nat)).all goodPair = true from rfl)))) (donorAtStep donorAt31 (donorAtStep donorAt32 (donorAtStep donorAt33 (donorAtStep donorAt34 (show ([] : List (Nat × Nat)).all goodPair = true from rfl)))))) (donorAtPair (donorAtStep donorAt35 (donorAtStep donorAt36 (donorAtStep donorAt37 (show ([] : List (Nat × Nat)).all goodPair = true from rfl)))) (donorAtStep donorAt38 (donorAtStep donorAt39 (donorAtStep donorAt40 (donorAtStep donorAt41 (show ([] : List (Nat × Nat)).all goodPair = true from rfl))))))) (donorAtPair (donorAtPair (donorAtStep donorAt42 (donorAtStep donorAt43 (donorAtStep donorAt44 (show ([] : List (Nat × Nat)).all goodPair = true from rfl)))) (donorAtStep donorAt45 (donorAtStep donorAt46 (donorAtStep donorAt47 (donorAtStep donorAt48 (show ([] : List (Nat × Nat)).all goodPair = true from rfl)))))) (donorAtPair (donorAtStep donorAt49 (donorAtStep donorAt50 (donorAtStep donorAt51 (donorAtStep donorAt52 (show ([] : List (Nat × Nat)).all goodPair = true from rfl))))) (donorAtStep donorAt53 (donorAtStep donorAt54 (donorAtStep donorAt55 (donorAtStep donorAt56 (show ([] : List (Nat × Nat)).all goodPair = true from rfl))))))))) (donorAtPair (donorAtPair (donorAtPair (donorAtPair (donorAtStep donorAt57 (donorAtStep donorAt58 (donorAtStep donorAt59 (show ([] : List (Nat × Nat)).all goodPair = true from rfl)))) (donorAtStep donorAt60 (donorAtStep donorAt61 (donorAtStep donorAt62 (donorAtStep donorAt63 (show ([] : List (Nat × Nat)).all goodPair = true from rfl)))))) (donorAtPair (donorAtStep donorAt64 (donorAtStep donorAt65 (donorAtStep donorAt66 (show ([] : List (Nat × Nat)).all goodPair = true from rfl)))) (donorAtStep donorAt67 (donorAtStep donorAt68 (donorAtStep donorAt69 (donorAtStep donorAt70 (show ([] : List (Nat × Nat)).all goodPair = true from rfl))))))) (donorAtPair (donorAtPair (donorAtStep donorAt71 (donorAtStep donorAt72 (donorAtStep donorAt73 (show ([] : List (Nat × Nat)).all goodPair = true from rfl)))) (donorAtStep donorAt74 (donorAtStep donorAt75 (donorAtStep donorAt76 (donorAtStep donorAt77 (show ([] : List (Nat × Nat)).all goodPair = true from rfl)))))) (donorAtPair (donorAtStep donorAt78 (donorAtStep donorAt79 (donorAtStep donorAt80 (donorAtStep donorAt81 (show ([] : List (Nat × Nat)).all goodPair = true from rfl))))) (donorAtStep donorAt82 (donorAtStep donorAt83 (donorAtStep donorAt84 (donorAtStep donorAt85 (show ([] : List (Nat × Nat)).all goodPair = true from rfl)))))))) (donorAtPair (donorAtPair (donorAtPair (donorAtStep donorAt86 (donorAtStep donorAt87 (donorAtStep donorAt88 (show ([] : List (Nat × Nat)).all goodPair = true from rfl)))) (donorAtStep donorAt89 (donorAtStep donorAt90 (donorAtStep donorAt91 (donorAtStep donorAt92 (show ([] : List (Nat × Nat)).all goodPair = true from rfl)))))) (donorAtPair (donorAtStep donorAt93 (donorAtStep donorAt94 (donorAtStep donorAt95 (show ([] : List (Nat × Nat)).all goodPair = true from rfl)))) (donorAtStep donorAt96 (donorAtStep donorAt97 (donorAtStep donorAt98 (donorAtStep donorAt99 (show ([] : List (Nat × Nat)).all goodPair = true from rfl))))))) (donorAtPair (donorAtPair (donorAtStep donorAt100 (donorAtStep donorAt101 (donorAtStep donorAt102 (show ([] : List (Nat × Nat)).all goodPair = true from rfl)))) (donorAtStep donorAt103 (donorAtStep donorAt104 (donorAtStep donorAt105 (donorAtStep donorAt106 (show ([] : List (Nat × Nat)).all goodPair = true from rfl)))))) (donorAtPair (donorAtStep donorAt107 (donorAtStep donorAt108 (donorAtStep donorAt109 (donorAtStep donorAt110 (show ([] : List (Nat × Nat)).all goodPair = true from rfl))))) (donorAtStep donorAt111 (donorAtStep donorAt112 (donorAtStep donorAt113 (donorAtStep donorAt114 (show ([] : List (Nat × Nat)).all goodPair = true from rfl)))))))))) (donorAtPair (donorAtPair (donorAtPair (donorAtPair (donorAtPair (donorAtStep donorAt115 (donorAtStep donorAt116 (donorAtStep donorAt117 (show ([] : List (Nat × Nat)).all goodPair = true from rfl)))) (donorAtStep donorAt118 (donorAtStep donorAt119 (donorAtStep donorAt120 (donorAtStep donorAt121 (show ([] : List (Nat × Nat)).all goodPair = true from rfl)))))) (donorAtPair (donorAtStep donorAt122 (donorAtStep donorAt123 (donorAtStep donorAt124 (show ([] : List (Nat × Nat)).all goodPair = true from rfl)))) (donorAtStep donorAt125 (donorAtStep donorAt126 (donorAtStep donorAt127 (donorAtStep donorAt128 (show ([] : List (Nat × Nat)).all goodPair = true from rfl))))))) (donorAtPair (donorAtPair (donorAtStep donorAt129 (donorAtStep donorAt130 (donorAtStep donorAt131 (show ([] : List (Nat × Nat)).all goodPair = true from rfl)))) (donorAtStep donorAt132 (donorAtStep donorAt133 (donorAtStep donorAt134 (donorAtStep donorAt135 (show ([] : List (Nat × Nat)).all goodPair = true from rfl)))))) (donorAtPair (donorAtStep donorAt136 (donorAtStep donorAt137 (donorAtStep donorAt138 (show ([] : List (Nat × Nat)).all goodPair = true from rfl)))) (donorAtStep donorAt139 (donorAtStep donorAt140 (donorAtStep donorAt141 (donorAtStep donorAt142 (show ([] : List (Nat × Nat)).all goodPair = true from rfl)))))))) (donorAtPair (donorAtPair (donorAtPair (donorAtStep donorAt143 (donorAtStep donorAt144 (donorAtStep donorAt145 (show ([] : List (Nat × Nat)).all goodPair = true from rfl)))) (donorAtStep donorAt146 (donorAtStep donorAt147 (donorAtStep donorAt148 (donorAtStep donorAt149 (show ([] : List (Nat × Nat)).all goodPair = true from rfl)))))) (donorAtPair (donorAtStep donorAt150 (donorAtStep donorAt151 (donorAtStep donorAt152 (show ([] : List (Nat × Nat)).all goodPair = true from rfl)))) (donorAtStep donorAt153 (donorAtStep donorAt154 (donorAtStep donorAt155 (donorAtStep donorAt156 (show ([] : List (Nat × Nat)).all goodPair = true from rfl))))))) (donorAtPair (donorAtPair (donorAtStep donorAt157 (donorAtStep donorAt158 (donorAtStep donorAt159 (show ([] : List (Nat × Nat)).all goodPair = true from rfl)))) (donorAtStep donorAt160 (donorAtStep donorAt161 (donorAtStep donorAt162 (donorAtStep donorAt163 (show ([] : List (Nat × Nat)).all goodPair = true from rfl)))))) (donorAtPair (donorAtStep donorAt164 (donorAtStep donorAt165 (donorAtStep donorAt166 (donorAtStep donorAt167 (show ([] : List (Nat × Nat)).all goodPair = true from rfl))))) (donorAtStep donorAt168 (donorAtStep donorAt169 (donorAtStep donorAt170 (donorAtStep donorAt171 (show ([] : List (Nat × Nat)).all goodPair = true from rfl))))))))) (donorAtPair (donorAtPair (donorAtPair (donorAtPair (donorAtStep donorAt172 (donorAtStep donorAt173 (donorAtStep donorAt174 (show ([] : List (Nat × Nat)).all goodPair = true from rfl)))) (donorAtStep donorAt175 (donorAtStep donorAt176 (donorAtStep donorAt177 (donorAtStep donorAt178 (show ([] : List (Nat × Nat)).all goodPair = true from rfl)))))) (donorAtPair (donorAtStep donorAt179 (donorAtStep donorAt180 (donorAtStep donorAt181 (show ([] : List (Nat × Nat)).all goodPair = true from rfl)))) (donorAtStep donorAt182 (donorAtStep donorAt183 (donorAtStep donorAt184 (donorAtStep donorAt185 (show ([] : List (Nat × Nat)).all goodPair = true from rfl))))))) (donorAtPair (donorAtPair (donorAtStep donorAt186 (donorAtStep donorAt187 (donorAtStep donorAt188 (show ([] : List (Nat × Nat)).all goodPair = true from rfl)))) (donorAtStep donorAt189 (donorAtStep donorAt190 (donorAtStep donorAt191 (donorAtStep donorAt192 (show ([] : List (Nat × Nat)).all goodPair = true from rfl)))))) (donorAtPair (donorAtStep donorAt193 (donorAtStep donorAt194 (donorAtStep donorAt195 (donorAtStep donorAt196 (show ([] : List (Nat × Nat)).all goodPair = true from rfl))))) (donorAtStep donorAt197 (donorAtStep donorAt198 (donorAtStep donorAt199 (donorAtStep donorAt200 (show ([] : List (Nat × Nat)).all goodPair = true from rfl)))))))) (donorAtPair (donorAtPair (donorAtPair (donorAtStep donorAt201 (donorAtStep donorAt202 (donorAtStep donorAt203 (show ([] : List (Nat × Nat)).all goodPair = true from rfl)))) (donorAtStep donorAt204 (donorAtStep donorAt205 (donorAtStep donorAt206 (donorAtStep donorAt207 (show ([] : List (Nat × Nat)).all goodPair = true from rfl)))))) (donorAtPair (donorAtStep donorAt208 (donorAtStep donorAt209 (donorAtStep donorAt210 (show ([] : List (Nat × Nat)).all goodPair = true from rfl)))) (donorAtStep donorAt211 (donorAtStep donorAt212 (donorAtStep donorAt213 (donorAtStep donorAt214 (show ([] : List (Nat × Nat)).all goodPair = true from rfl))))))) (donorAtPair (donorAtPair (donorAtStep donorAt215 (donorAtStep donorAt216 (donorAtStep donorAt217 (show ([] : List (Nat × Nat)).all goodPair = true from rfl)))) (donorAtStep donorAt218 (donorAtStep donorAt219 (donorAtStep donorAt220 (donorAtStep donorAt221 (show ([] : List (Nat × Nat)).all goodPair = true from rfl)))))) (donorAtPair (donorAtStep donorAt222 (donorAtStep donorAt223 (donorAtStep donorAt224 (donorAtStep donorAt225 (show ([] : List (Nat × Nat)).all goodPair = true from rfl))))) (donorAtStep donorAt226 (donorAtStep donorAt227 (donorAtStep donorAt228 (donorAtStep donorAt229 (show ([] : List (Nat × Nat)).all goodPair = true from rfl)))))))))))
  apply ranked_of_rows
  intro m hm x y z mark
  unfold masks at hm
  rw [show 24-s=15-s+9 by omega] at hm
  obtain ⟨w,hw,u⟩ := DepthNine.reach s 9 start m hm
  rw [selected] at hw
  obtain ⟨e,he,rfl⟩ := List.mem_map.mp hw
  have hx : e.1.1.x < 64 := of_decide_eq_true (List.all_eq_true.mp xsSmall e he)
  have found : m ∈ e.2 := FastBand.sound hs (by omega) _ _ _ hx u (by
    rw [show s+(15-s)=15 by omega]
    exact List.all_eq_true.mp cert e he)
  have hm' : m ∈ available := List.contains_iff_mem.mp (List.all_eq_true.mp linked m (List.mem_flatMap.mpr ⟨e,he,found⟩))
  have donor : ∀ v ∈ donors, ∀ X Y Z, Marked 24 s v X Y Z → LightExcluded s 24 v X Y Z := by
    intro v hv X Y Z h
    obtain ⟨⟨j,d⟩,hj,rfl⟩ := List.mem_map.mp hv
    exact Pool.applyCheck (lo:=1) (d:=d) ((QuickDonor.convertOK _ j d).symm.trans (List.all_eq_true.mp bank24OK (j,d) hj)) hs.1 h
  rcases List.mem_append.mp hm' with h | h
  · exact donor _ h _ _ _ mark
  obtain ⟨⟨a,d,b,ps⟩,ha,rfl⟩ := List.mem_map.mp h
  exact useAny (List.all_eq_true.mp imgsOK (a,d,b,ps) ha) donor mark
end Dispatch3
end
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H2_R1_H1_R1_H3_R1.H1 := by
  intro s q inj rel _ a b c d total hb hc seq ac le rank
  let p : Fin 52 → Bool × SnakeCut.Word 6 := fun i => (s i, q i)
  have good : C3Banks.Good p := by
    refine ⟨?_,rel⟩
    intro i j h
    exact inj i j (congrArg Prod.fst h) (congrArg Prod.snd h)
  have side : s 0 = false ∧ SnakeOneCrossing.sideSequence p =
      List.replicate a false ++ List.replicate (b+1) true ++
      List.replicate (c+1) false ++ List.replicate (d+1) true := by
    rw [List.ofFn_succ, List.replicate_succ, List.cons_append,
      List.cons_append, List.cons_append, List.cons.injEq] at seq
    exact seq
  have win := SnakeCross3Completion.windows p a b c d (by
    change SnakeOneCrossing.sideSequence p = List.replicate a (s 0) ++
      List.replicate (b+1) (!(s 0)) ++ List.replicate (c+1) (s 0) ++
      List.replicate (d+1) (!(s 0))
    rw [side.1]
    exact side.2)
  exact Dispatch3.checkedBlock (s:=min a c) rank p good win ac rfl (fun _ => le)
