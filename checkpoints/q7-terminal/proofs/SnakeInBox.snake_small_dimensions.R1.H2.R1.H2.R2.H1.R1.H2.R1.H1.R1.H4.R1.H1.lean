import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H2_R1_H1_R1_H4_R1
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
namespace SFE
open SnakeInteriorFast SnakeForestJointBudget SFS SPP SnakePairParity
  SnakePairSecond SnakePairTail SnakePairFirst SnakePairPrunedFirst SnakePairUnfoldedRight
  SPL LeftToSolvePilot
open C3Rank12
set_option maxHeartbeats 600000000 in
theorem prefix_route {edges x free selected used av : Nat}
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
    (alt : Alternates start ((pre++xs).map color))  (n : Nat) (h : n ≤ xs.length) :
    ∃ v ∈ front n (⟨x,free,selected,used⟩,av),
      v.1.selected = selected ||| drawn (xs.take n) ∧
      (selected ||| drawn xs) ||| (oneBit o.root ||| drawn o.suffix) ∈
        eM cfg r edges (xs.length-n) v.1 v.2 := by
  induction n generalizing x free selected used xs av pre with
  | zero =>
    refine ⟨_,List.mem_singleton_self _,by simp [drawn],?_⟩
    exact extremal_masks_sound normal trace o fit sub separate nonadjacent prefixBits len nd alt
  | succ n ih =>
    cases normal with
    | nil => simp at h
    | @cons used x y ys i dim canonical flip norm =>
      cases trace with
      | @cons _ _ _ _ j jdim hx step good rest =>
        let t : State := ⟨y,trim x free,selected ||| oneBit y,max (i+1) used⟩
        let av' := xS cfg y av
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
        obtain ⟨v,hv,sel,mem⟩ := ih norm rest fit' sub'
          (fun u hu v hv => separate u (by simp [hu]) v hv)
          (fun v hv h => excludeSite_nonadjacent hy hv h)
          p' (by rw [same]; exact len) (by rw [same]; exact nd) (by rw [same]; exact alt)
          (by simpa using h)
        refine ⟨v,List.mem_flatMap.mpr ⟨t,?_,?_⟩,?_,?_⟩
        · rw [←configure6_exact]
          apply List.mem_filterMap.mpr
          refine ⟨i,List.mem_range.mpr (by change i < min 6 (used+1); omega),?_⟩
          simp [flip.symm,trim,t,(good.2.1 y (by simp)).2,cfg]
        · change v ∈ front n (t,xS l6 y av)
          rw [← show cfg=l6 from configure6_exact]
          exact hv
        · simpa only [List.take_succ_cons,drawn,Nat.or_assoc] using sel
        · simpa only [List.length_cons,Nat.succ_sub_succ_eq_sub,drawn,Nat.or_assoc] using mem
end SFE
namespace C3Geometry
open SnakeCross3PortColor
open SFE SnakeForestJointBudget SnakeForestCert
open SnakePairRoute SnakePairPacking SnakeJointNormal SnakePairSecond SnakePairTail
  SPP SnakePairFirst SnakePairParity SPL SnakePairPrunedFirst
  SFS SnakeTwoForest SnakeCut SnakeOneCrossing LeftToSolvePilot
set_option maxHeartbeats 600000000 in
theorem oriented {a b : Nat} (w : Separate (@wordAdj 6) a b)
    (total : a+b=24) (long : 9 ≤ a) {f : Word 6 → Word 6} (iso : Isometry f)
    (origin : f (w.left 0) = (fun _ => false))
    (norm : NormalSeq 0 (f (w.left 0)) ((q7Segment w.left 0 a).map f)) :
    ∃ v ∈ C3Rank12.front 9 (starting l6,startAvailable l6),
      v.1.selected = 1 ||| drawn ((((q7Segment w.left 0 a).map f).map pack).take 9) ∧
      drawn (occupied (f ∘ w.left) ++ occupied (f ∘ w.right)) ∈ eM l6 b 24 (a-9) v.1 v.2 := by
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
  have len : ([0]++ll).length + (other.root::other.suffix).length=24+2 := by
    simp [lenL,other,lenR]
    omega
  have tailAlt := induced_alternates lSuffix (by decide)
    (fun v h => (tail_fits lTrace v h).1)
  have fullAlt : Alternates (!color 0) (([0]++ll).map color) := by
    change (color 0 = !(!color 0)) ∧ _
    exact ⟨by simp,tailAlt⟩
  obtain ⟨v,hv,key,h⟩ := prefix_route (edges:=24) (selected:=1) lNorm lTrace other fit startSubset
    (fun u hu v hv => by
      obtain ⟨i,_,rfl⟩ := numeric_member l hu
      exact apart i v hv)
    (fun v hv h => excludeSite_nonadjacent (by decide : 0<64) hv h)
    (pre:=[0]) (by
      intro v hv
      have e : v=0 := List.mem_singleton.mp hv
      subst v
      decide)
    len joined fullAlt 9 (by omega)
  change v ∈ C3Rank12.front 9 (starting cfg,startAvailable cfg) at hv
  rw [show cfg=l6 from configure6_exact] at hv
  refine ⟨v,hv,?_,?_⟩
  · rw [key]
    unfold ll
    rw [show q7Segment l 0 a = (q7Segment w.left 0 a).map f from segment_maps w.left f]
  change drawn ((pack (l 0)::ll)++(other.root::other.suffix)) ∈ _
  have append_draw (p q : List Nat) : drawn (p++q)=drawn p ||| drawn q := by
    induction p with
    | nil => simp [drawn]
    | cons u us ih => simp [drawn,ih,Nat.or_assoc]
  rw [append_draw,lzero]
  simp only [drawn]
  change (1 ||| drawn ll) ||| (oneBit other.root ||| drawn other.suffix) ∈ _
  rwa [lenL,show cfg=l6 from configure6_exact] at h
end C3Geometry
end
section
namespace RankBand24
open SFE SPL SPP SFS SnakeForestCert C3Rows C3Rank12
abbrev Row := C3Rank12.Node × List Nat
def sub (e : Row) (i : Nat) :=
  match (next l6 e.1.1)[i]? with
  | none => true
  | some t => (eM l6 12 24 2 t (xS l6 t.x e.1.2)).all e.2.contains
theorem join (e : Row) (h : (next l6 e.1.1).length ≤ 6)
    (p0 : sub e 0 = true) (p1 : sub e 1 = true) (p2 : sub e 2 = true)
    (p3 : sub e 3 = true) (p4 : sub e 4 = true) (p5 : sub e 5 = true) :
    (eM l6 12 24 3 e.1.1 e.1.2).all e.2.contains = true := by
  apply List.all_eq_true.mpr
  intro m hm
  rw [eM] at hm
  split at hm
  · obtain ⟨t,ht,u⟩ := List.mem_flatMap.mp hm
    obtain ⟨i,hi⟩ := List.mem_iff_getElem?.mp ht
    have bound : i < (next l6 e.1.1).length := by
      by_contra no
      rw [List.getElem?_eq_none (by omega)] at hi
      contradiction
    have ok : sub e i = true := by
      have : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 := by omega
      rcases this with rfl|rfl|rfl|rfl|rfl|rfl <;> assumption
    simp only [sub,hi] at ok
    exact List.all_eq_true.mp ok m u
  · simp at hm
end RankBand24
namespace Dispatch3
open SnakeCut SnakeOneCrossing SnakeTwoForest SnakeCross45 SnakeTwoCrossings
  SnakeCrossingCaps SnakeCross3Completion SnakeCross3PortColor SnakePairPacking
  SnakeJointNormal SnakePairFirst SnakePairLink SnakePairRoute SnakeForestCert
  SFE SPL SPP C3Banks
open C3Rank12 C3Rows SnakePairTail SnakePairSecond LeftToSolvePilot
theorem sequence_iff (xs : List (Word 6)) (u : Nat) (a : Word 6) :
    xs.foldr (fun y recu k x => ∃ i : Fin 6, i.val ≤ k ∧
      (x i ≠ y i ∧ ∀ j, j ≠ i → x j = y j) ∧ recu (max (i.val+1) k) y)
      (fun (_ : Nat) (_ : Word 6) => True) u a ↔ NormalSeq u a xs := by
  induction xs generalizing u a with
  | nil => simp [NormalSeq]
  | cons y ys ih => simp only [List.foldr_cons,NormalSeq,FlipAt,ih]
theorem bits_eq (xs : List Nat) :
    xs.foldr (fun x n => (1 <<< x) ||| n) (0 : Nat) = drawn xs := by
  induction xs <;> simp_all [drawn,oneBit]
theorem containsSite {k : Nat} (p : Fin (k+1) → Word 6) (v : Word 6) :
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
theorem moved3 {k : Nat} {p : Fin (k+1) → Word 6} {f : Word 6 → Word 6}
    (iso : Isometry f) (h : Ordered (@wordAdj 6) p) : Ordered (@wordAdj 6) (f ∘ p) :=
  ⟨fun _ _ e => h.1 (iso.1 e),fun i j => (iso.2 _ _).trans (h.2 i j)⟩
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem applyLight {s t m x y z k r : Nat} (cut : LightExcluded s t m x y z)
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
theorem orient {j} (p : Fin (j+1) → Word 6) (ho : Ordered (@wordAdj 6) p) :
    ∃ f, Isometry f ∧ f (p 0) = (fun _ => false) ∧ NormalSeq 0 (f (p 0)) ((q7Segment p 0 j).map f) := by
  apply root_and_normalize
  simpa [getW] using suffix_adj (ordered_segment ho j 0 (by omega))
def whichBlock (z : Nat) := ((54717134404777623429969293217347663885627958710654775851441390905446947898525994223515947520540557688507896041747045178863676328070340620536694864383721589413171337305568385955218305689901841606742482574038958615456282540473973659526694247670361959330772676851055118784376041440990109116296101395825769327874429431298666852052529319330411704723546472821838439280183659943856167728845702508196238590827448564399208019483240254696153659409095404412473223938378144912061613275036698840412094933489524098922241255786793288069089273116674867590908886722504277563221341603414020324771857234554553344 : Nat) >>> (2*(z%989))) % 4
def Needs (j : Nat) : Prop :=
  ∀ v ∈ front 9 (starting l6,startAvailable l6), whichBlock v.1.selected = j →
  ∀ m ∈ eM l6 12 24 3 v.1 v.2, ∀ x y z, Marked 24 12 m x y z → LightExcluded 12 24 m x y z
end Dispatch3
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
end
section
namespace Dispatch3
open SnakeCross3PortColor SFE SPL SPP SFS SnakeForestCert C3Rows C3Rank12 C3Affine
abbrev Row := C3Rank12.Node × List Nat
def sheet (e : Row) := (eM l6 12 24 3 e.1.1 e.1.2).all e.2.contains
def e0 : Row := ((⟨31,16140777043239632896,2684383435,5⟩,6917405006250639360),[277689567220625611,5937441081556758731,5937448778138153163,6043846319318266059,15142798719768096971,15142806416349491403])
def e1 : Row := ((⟨25,16140777043239632896,570454219,5⟩,15996661855012782080),[10491851320959725771,10491853519982981323,13935134711061180619,13935136910084436171,15070042933850042571])
def e2 : Row := ((⟨21,16140777043239632896,538996939,5⟩,16131769843983843328),[6513338881761374411,9339492646033322187,9448143086555263179,9448144168870506699,9481920083626586315,9483045983533428939,9483045983667384523,9483470395155706059,9483606734597550283,9483610015936049355,13915712800081342667,13915714999104598219,13935416203202818251,13937667985836634315,13937670184859889867,14057577305035010251,14059829104848433355,14059830187163676875,14079393952325202123,14079530291767046347,14079533573105545419,14081782074400862411,14095156396269269195,14095156413448876235,15072576208625496267,15214301058406052043,15214439596871151819,15718696519972712651])
def e4 : Row := ((⟨31,14987890722987048960,2952810699,5⟩,5764518685998055424),[129387439134625995,133609563785285835,205666075491455179,205667157823213771,241695954842177739,259710353351659723,273221152233771211,275472952047456459,277161801907720395,277575235459633355,277584014372786379,277689567489052875,277715955768119499,277720353814630603,277723652349513931,277724614422188235,277724683141664971,4741073388842537163,4851130173455880395,4884907101941682379])
def e5 : Row := ((⟨25,14987890722987048960,838881483,5⟩,14843775534776975360),[129387437020696779,133609561671356619,4741073386728607947,9267043763577180363,9267051460158574795,9267184363626582219,9334736296452837579,9338676946126786763,13860855914825011403,13869581639103041739,13878729764824699083,13878737461406093515,13935134711329607883,13935136910352863435,13935163247092322507])
def e6 : Row := ((⟨21,14987890722987048960,807424203,5⟩,14978883523732307968),[14079533573373972683])
def e11 : Row := ((⟨21,17289230134754410496,271601867,5⟩,17280222935499669504),[4856161536016928971,9452084955748520139,9452084957862449355,9467847554444316875,9467847556558246091,13917683262239822027,13917685461263077579,13935416185772593355,13935418384795848907,14007469381764010187,14007469398943617227,14007475978833776843,14061379555679293643,14061518092030464203,14061519174362222795,14061661013476135115,14061799567006912715,14078407672964862155,14079392835383349451,14079392837463724235,14079393954188513483,14079427951035961547,14079427953116336331,14079524776778682571,14079524793958289611,14079529174825193675,14079532473360077003,14079533572737487051,14079533572804595915,14079533572838150347,14079533572871442635,14079675411985354955,14079813948336525515,14081644637277147339,14081679752929759435,14081785372618019019])
def e12 : Row := ((⟨52,17289230134754410496,4503599896875211,6⟩,17261926993294000128),[9448038755070136523,9481806973362262219,9482932873269104843,9482941652182257867,9483504600021749963,9483504602102124747,14057464194770686155,14059715977404502219,14095181822356115659,14095181839535722699])
def e17 : Row := ((⟨25,17581977303098859520,234898635,5⟩,17437862114486132736),[4640848572530574539,4642818897367549131,9234520209628349643,9236490534465324235,9252534590957962443,9254504915794937035,9270548869208360139,9279556188455847115,9279556188722185419,9342026058545775819,9342041451708564683,10487645688986354891,10488208638939776203,10503971237635572939,13846206210875868363,13848176535712842955,13855213409864271051,13855213410130609355,13857183734701245643,13857183734967583947,13863094709478507723,13863376201635087563,13863657659431929035,13863939134408639691,13864079871896995019,13864203017199305931,13864211813292328139,13864218410362094795,13864219509873722571,13864220471946396875,13864220540665873611,13865065034315482315,13865627984268903627,13866050196733969611,13866173342036280523,13866182138129302731,13866188735199069387,13866189834710697163,13866190796783371467,13866190865502848203,13935134711330391243,13935713054446601419,13938230867354731723,13938237533143975115,15099482357686617291])
def e18 : Row := ((⟨31,17581977303098859520,2348827851,5⟩,8358605265707212800),[265037487189017803,280800085884814539,281115456743425227,4640848574644503755,4642818899481478347,5928876968294499531,5930847293131474123,5965750190243595467])
def e20 : Row := ((⟨25,18086380463243403264,117458123,5⟩,17942265274630676480),[9279556188338406603,9855876203153474763,13855213409746830539,13857183734583805131,14431533424561898699])
def e24 : Row := ((⟨59,12897107792907739136,864691128522261707,6⟩,3527359972070400000),[])
def e46 : Row := ((⟨61,10299643510862913536,3458764515162734795,6⟩,923113902305452032),[])
def e50 : Row := ((⟨25,12970295682449547264,1308639435,5⟩,12826180493836820480),[129387437828882635,1282186707666485451,1282325246131585227,9279556189529587915,9279558388552843467,9334736297261023435,10485959056402956491,10487544346011779275,10487645690060095691,10487647768824266955,10487647889083351243,10487939276844581067,10488208640013517003,10488210839036772555,10503701875540377803,10503971238709313739,10503973437732569291])
def e52 : Row := ((⟨25,13474698840715042816,1191198923,5⟩,13330583652102316032),[9279556189412147403,9279558388435402955,9855876204227215563,9855878403250471115,9855913518903083211])
def e54 : Row := ((⟨50,13545630534879682560,1125901047972043,6⟩,13525082844399935488),[9409890115908813003,9483504601229713611,9483504601231802571])
def e61 : Row := ((⟨55,233975198942240768,13871086853374886091,6⟩,222716199873814528),[13951075431530913995,13951075431533002955,13951076531044630731,13951093985791721675,13953627277359071435,14095190619589992651,14095190619592081611])
def e71 : Row := ((⟨55,3110790198413500416,4665729215029592267,6⟩,3099531199345074176),[])
def e74 : Row := ((⟨25,14987750260380794880,838914187,5⟩,14843635072170721280),[129246974410281099,129248022382301323,129248073921908875,4711660643231781003,9267043763577213067,9267043901016166539,9267051460158607499,9267051597597560971,9334593634819166347,9334595833842421899,9827742123280355467,9899797518295027851,13862967389467234443,13862975086048628875,13864937714304209035,13864945410885603467,13878694735071465611,13878702431652860043,13878729764824731787,13878737461406126219,13928265237557203083,13934994248719192203,13934996447742447755,13935022784481906827,13946246667897720971,13946279636066685067])
def e75 : Row := ((⟨21,14987750260380794880,807456907,5⟩,14978743061126053888),[678114331336167563,9827741985877053579,9899234568377258123,14439428004300247179,14510920586800451723])
def e76 : Row := ((⟨61,14987750260380794880,2305843010019053707,6⟩,5611220651823333376),[2435080929803554955,2435089708716707979,2975512885088014475,3009298661206446219,7584955882614870155,7587198886335533195])
def e77 : Row := ((⟨25,17221535675491549184,318820491,5⟩,17077420487281475584),[9827742122760261771])
def e80 : Row := ((⟨21,17289089669996478464,271634571,5⟩,17280082470741737472),[14078293547093905547,14079392835383382155,14079427951035994251,14439428003764424843,14510920586264629387])
def e81 : Row := ((⟨22,17289089669996478464,273731723,5⟩,17271075271486734336),[263757945032200331,2417066805636157579,9334593634253983883,9334595833277239435,9478429546376384651,9484878182073290891,11568381248453005451,11568383310037307531,11568388945034399883,11568391006618701963,11604410045471969419,11638187042677248139,11639875892537512075,11640157367514222731,11640403658118844555,11640434444444422283,11640437742979305611,11640438567613026443,11640438705051979915,11640438773771456651,11640438825311064203,11640447346526179467,11640448531937153163,13946246667332538507,13946279635501502603,14018024985417011339,14018032681998405771,14018059070277472395,14090080380431683723,14096282725523968139,16213844264085672075])
def e82 : Row := ((⟨52,17289089669996478464,4503599896907915,6⟩,17261786528536068096),[9483504600021782667,11932889006860193931,14095181822356148363,14095181839535755403])
def e87 : Row := ((⟨25,17581836840492597248,234931339,5⟩,17437721651879870464),[1282165180216689803,1282182583424173195,5840644748644238475,5857822401625113739,5876110595709781131,5957165355426169995,9270408406597944459,9270442491458405515,9334593634553611403,9334593634819949707,9341885595935360139,10487796614137169035,10566881049280824459,13864079871897027723,13866050196734002315,13882085628932310155,13882119713792771211,13928265237291648139,13928265237557986443,13934994248719975563,13946279635801130123,13946279636067468427,13946561127957709963,13946561128224048267,13946842585754551435,13946842586020889739,13953562818269725835,13953597933922337931,13953613327085126795,15027425038526629003,15027432735108023435,15061491207290012811,15063453835545592971,15097230832750871691,15097511208215954571,15098356732657714315,15098919665431266443,15099447448192468107,15099456106846536843,15099480433541301387,15099481533052929163,15099482357686649995,15099482495125603467,15099482563845080203,15099482615384687755,15142513119360763019,15142520815942157451,15144483444197737611,15144491140779132043,15171505041961960587,15171505041964057739,15171512738543355019,15171512738545452171,15178260441405113483,15178268137986507915,15178285592467260555,15178541916377629835,15178549612959024267,15178567067439776907])
def e89 : Row := ((⟨25,18086239998489657344,117490827,5⟩,17942124809876930560),[5957165355308729483,6362208878120191115,6362225559773168779,6362242962980652171,9837861959262848139,9837878589376218251,9837896044123309195,9855876203153507467,14413519180671272075,14413535810784642187,14413553265531733131,14431533424561931403,14432668395439703179,15027425038409188491,15027432734990582923,15178285592349820043,15178567067322336395,15565894365438067851,15566439585766491275,15567856993693648011])
def e92 : Row := ((⟨22,18157171692918538240,71615627,5⟩,18139157294408007680),[696100211127534731,1759248721662755979,1804582754008220811,1822597084065612939,1822597084097070219,1829352483538125963,1829369938018878603,1831041333366932619,1831288723514639499,1831315111793706123,1831340262855853195,6416268755255739531,9334593634390295691,9334593634656633995,9845743258831209611,9845777343691670667,9875025589674755211,9875025589941093515,9881754601103082635,9917220448168625291,9917798653845881995,9917834920549729419,10980650296210146443,10980684381070607499,11052161570408023179,11052724520359347339,11052741974840099979,11054687011178071179,11054687062717678731,11054687148614927499,13946279635637814411,13946279635904152715,14486711590922273931,14486711591188612235,14493440602350601355,15098356732494398603,15098919665267950731,15170967243442144395,15170976176974120075,15242470821058626699,15636826059523277963,15637388992296830091,15638788687778858123,15639351620552410251])
def e93 : Row := ((⟨50,18157171692918538240,1125899974263947,6⟩,18136624002438791168),[11071549190248383627])
def e109 : Row := ((⟨25,12970155219839090688,1308672139,5⟩,12826040031226363904),[129246975218466955,129248023190487179,129248074730094731,129265477937578123,129265529477185675,1210129388506497163,1246158185525461131,1264137468382331019,1264172584034943115,1279935182730739851,1281624032591003787,1281905507567714443,1282151798172336267,1282165181290430603,1282169390358380683,1282176124867100811,1282178186451402891,1282182584497913995,1282184783521169547,1282186707666518155,1282186965364555915,9334593635627352203,9334595834650607755,10487507306213851275,10487544346011811979,10487796615210909835,10502744269632094347])
def e111 : Row := ((⟨25,13474558378104586240,1191231627,5⟩,13330443189491859456),[1210129388389056651,9837861960336588939,9837878590449959051,9837896045197049995,9855876204227248267,9855878403250503819,9855913518903115915])
def e113 : Row := ((⟨50,13545490072269225984,1125901048004747,6⟩,13524942381789478912),[9483504601231835275])
def e118 : Row := ((⟨21,13812328350338777088,1081131147,5⟩,13803321150547165184),[399455273396256907,399464052309409931,399472728143347851,399481507056500875,1264137468319416459,1264172583972028555,9334593635564437643,9334595834587693195,9341937135767306379,9341941258935910539,9622825111227777163,9622835814286278795,9622842565974868107,9622853269033369739,9629886036942307467,9837861960273674379,9837878590387044491,9837896045134135435,10487507306150936715,10487544345948897419,10487796615147995275])
def e120 : Row := ((⟨50,13815706050061402112,1125900985090187,6⟩,13524942381939425280),[10492312017227268235,11071020325916688523])
def e127 : Row := ((⟨55,233975473820139520,13871086853374918795,6⟩,222716474751713280),[13951075431533035659,13951076531044663435,13951093985791754379,13953623154190499979,13953627277359104139,14095190619592114315])
def e141 : Row := ((⟨22,12681942435503539200,1346416779,5⟩,12663928036993795072),[9414009143964250251,9414016840545644683,9846354708191817867,12116168920386547851])
def e143 : Row := ((⟨25,17221570859863639040,318812299,5⟩,17077455671653565440),[9810888860069310603])
def e146 : Row := ((⟨21,17289124854368568320,271626379,5⟩,17280117655113827328),[5288716007419982987,9414009005517615243,9414016702099009675,9486074296103383179,13989666089487085707,13989673786068480139,13991636414324060299,13991644110905454731,14061731380072853643,14063691809338732683,14063972184803554443,14079392835383373963,14079673210848195723,14079675409837896843,14494073645631321227])
def e147 : Row := ((⟨22,17289124854368568320,273723531,5⟩,17271110455858824192),[263757945032192139,263828296596500619,696100210590659723,696170562154968203,5270138933703128203,5272109258540102795,5288153057468658827,5307575105605645451,9414009142891557003,9414016839472951435,9484878182073282699,9484948533637591179,9846354707119124619,9881754600566207627,9881824952130516107,9917220447631750283,9917290799196058763,11640403658118836363,11640474009683144843,12116168919313854603,12187034659826480267,12187105011390788747,13917050218254480523,13917050218388697227,13946246667332530315,13946314819739366539,13946314819873583243,13946323426853827723,13946323426988044427,13946323478393435275,13946323478527651979,13953078826294883467,13953078826429100171,13953078877834491019,13953078877968707723,14018024985417003147,14018032681998397579,14025694886441037963,14025702583022432395,14090080380431675531,14096282725523959947,14096634277187072139,14421453376519976075,14484503771303163019,14486746775023826059,14492948020604482699,14493229495581193355,14493440601813726347,14493502174464881803,14493508771534648459,14493509871046276235,14493510695679997067,14493510781579342987,14493510833118950539,14493510901838427275,16222893038489613451,16222893038623830155,16222893090029221003,16222893090163437707])
def e152 : Row := ((⟨52,10299538232695849984,1157425104502698123,6⟩,10272235091235439616),[])
def e158 : Row := ((⟨22,14983299437307364352,810590347,5⟩,14965285038797620224),[263757945569058955,263828297133367435,263845614441504907,696100211127526539,696170562691835019,5270138934239995019,5272109259076969611,5288153058005525643,5307575106142512267,9484878182610149515,9484948534174457995,9484965851482595467,9845743258831201419,9845813558855902347,9881754601103074443,9881824952667382923,9917220448168617099,9917290799732925579,9917798653845873803,9917868953870574731,13917050218791347339,13917050218925564043,13946246667869397131,13946314820276233355,13946314820410450059,13946323427390694539,13946323427524911243,13946323478930302091,13946323479064518795,13953078826831750283,13953078826965966987,13953078878371357835,13953078878505574539,14018024985953869963,14018032682535264395,14018050137282355339,14024805536723411083,14090080380968542347,14096282726060826763,14096634277723938955,14421453377056842891,14484503771840029835,14486746775560692875,14492948021141349515,14493229496118060171,14493440602350593163,14493502175001748619,14493508772071515275,14493509871583143051,14493510696216863883,14493510782116209803,14493510833655817355,14493510902375294091,14493527188891280523])
def e164 : Row := ((⟨26,15924551760305456128,654352523,5⟩,15636321383079739392),[587538763183333515,623497122738643083,623567422763344011,6352973169427783819,6388439016493326475,9270408407289995403,9270478707314696331,9810840225135501451,9810840362574454923,9810910662599155851,9837861960338677899,9837932260363378827,9845743258613096587,9845743259686576267,9845813558637797515,9845813559711277195,9846095172126941323,9846288754892906635,9846306209639997579,9846376509664698507,9846587684616708235,9846657984641409163,9846851567407374475,9846860363500396683,9846866960570163339,9846868060081791115,9846868884715511947,9846869090873942155,9846869142413549707,9846871341436805259,9846921867432075403,9846930663525097611,9846937260594864267,9846938360106492043,9846939184740212875,9846939442438250635,10963762829253976203,10998665862731571339,10998665863805051019,10999228676319518859,10999787365665382539,10999790320602882187,10999857665690083467,14421453376838738059,14423348952064893067,15026856453461024907,15027135729414480011,15033611852902080651,15033891128855535755,15574305629392904331,15574322946701041803,15576268257648484491,15576285781115052171])
def e165 : Row := ((⟨56,15924551760305456128,72057594625171595,6⟩,14483117305058558976),[13920146443249950859])
def e166 : Row := ((⟨26,15420148602039960576,771793035,5⟩,15131918224814243840),[120835711268069515,120839009802952843,120856327111090315,1237960158111375499,1264137467310940299,1264137468384419979,1270892866751996043,1270892867825475723,1271455680339943563,1273426005176918155,1273758315386544267,1273777762998460555,5846532633413329035,5848570011279728779,5884035858345271435,9270408407407435915,9270478707432136843,9341885596744851595,10487507305142460555,10487507306215940235,10494262704583516299,10494262705656995979,10494825518171463819,13917050218690683019,13946246667634516107,13946314820175569035,13946323427290030219,13946323478829637771,13953078826731085963,13953078878270693515,15026856453578465419,15027135729531920523,15033611853019521163,15033891128972976267,15069902471244849291,15071865099500429451,15098886697264652427,15105085743822053515,15105089042356936843,15105368318310391947])
def e167 : Row := ((⟨59,15420148602039960576,576460753008107659,6⟩,5906285593126765568),[6352128744547983499,6388105728154182795])
def e171 : Row := ((⟨41,15347525859092464640,144117387669577867,6⟩,15347515963487814656),[5957451075237749899])
def e172 : Row := ((⟨22,16127213743749989376,544252043,5⟩,16109199344166503424),[255946998592610443,255964315900747915,1264137467279483019,1264137468352962699,1408533993966575755,5947599604650647691,5947599604768088203,6416023564162737291,6416303939627820171,6451489411228279947,9479318898008432779,9479336215316570251,9837861960290444427,9837861960307220619,9837932260315145355,9837932260331921547,9909339149627860107,9981970413874356363,9982039683106906251,10487507305111003275,10487507306184482955,10559285623078035595,10559285623195476107,10559285624151515275,10559285624268955787,10631341018210148491,10631341019283628171,10631901770079577227,10631901770213793931,10631905893382398091,10631972070104278155,10631972070238494859,13946246667603058827,13946314820009895051,13946314820144111755,13946323427124356235,13946323427258572939,13946323478663963787,13946323478798180491,14018024985570091147,14018024985687531659,14018032682151485579,14018032682268926091,14018050136898576523,14018050137016017035,14090080380702204043,14484503771573691531,14486746775294354571,15026856453429567627,15026856453547008139,15027135729383022731,15027135729500463243,15098886697233195147,15132972519649484939,15132972519766925451,15134942844486459531,15134942844603900043,15168719841691738251,15168719841809178763,15170408691552002187,15170408691669442699,15170946352737984651,15170946352855425163,15170954049319379083,15170954049436819595,15170962845412401291,15170962845529841803,15170967243442136203,15170967243458912395,15170967243576352907,15170969442482167947,15170969442599608459,15170971366627516555,15170971366744957067,15170971486886600843,15170971487004041355,15170971572785946763,15170971572903387275,15170971624325554315,15170971624442994827,15240197031146594443,15242448693521326219])
def e191 : Row := ((⟨49,5570213129806414848,2315413158958768267,6⟩,5567679855016018944),[])
def e200 : Row := ((⟨52,1076201380007642112,1157425107723911307,6⟩,1048898238547231744),[])
def e205 : Row := ((⟨42,4323309905482092544,4401334879371,6⟩,4323229623953395712),[])
def e210 : Row := ((⟨21,4589026681557095424,3228598411,5⟩,4580019482302354432),[])
def e215 : Row := ((⟨50,4551871709755479040,19140301641777291,6⟩,4261108041633502208),[])
def e220 : Row := ((⟨44,769886236620100608,5764625118441537675,6⟩,769849884016903168),[])
def e225 : Row := ((⟨55,3110649460254053376,4665729217177092235,6⟩,3099390461185627136),[])
def e229 : Row := ((⟨44,3152285766574674944,4611773982578868363,6⟩,3152249413971477504),[])
def e233 : Row := ((⟨56,5692408590216987648,72057597007528075,6⟩,5259780451501081600),[])
def e234 : Row := ((⟨22,5759962584690459648,2958065803,5⟩,5741948186180715520),[696100213275001995,696170564839310475,840326383305786507,4722977969941021835,5263409925225481355,5263417621806875787,5270138936387470475,5272109261224445067,5307575108289987723])
def e241 : Row := ((⟨26,6701214906749031424,2801827979,5⟩,6412984530597056512),[6344281532157689995,6352956627361235083,6352973171575259275,6388422474426777739,6388439018640801931])
def e242 : Row := ((⟨56,6701214906749031424,72057596772647051,6⟩,5259780451502134272),[])
def e247 : Row := ((⟨22,6903876890059346944,2691727499,5⟩,6885862491549602816),[669693036102456459,1804582756155688075,1804653107719996555,4722977969674683531,5263409924959143051,5263417621540537483,5281431745188627595,5839878373843960971,5875898374769902731,5947599606798123147,6344281532109456523,6344281532126232715,6414087326333699211,6415776176193963147,6416023566310212747,6416057651170673803,6416268757403206795,6416303941775295627,6416330330054362251,6416336927124128907,6416338851269477515,6416338937168823435,6416338988708430987,6416339057427907723,6451489413375755403,6451523498236216459])
def e248 : Row := ((⟨52,6903876890059346944,4503602314903691,6⟩,5732659443246830592),[])
def e252 : Row := ((⟨37,6867285005652202496,9007339380179083,6⟩,6867249752560636928),[678139621865197707])
def e253 : Row := ((⟨62,923043808358437888,8070450534932316299,6⟩,616728664953066496),[])
def e258 : Row := ((⟨59,4962225117319140352,3026418952277360779,6⟩,4671734145260721152),[])
def e262 : Row := ((⟨55,5570213128598459392,2350879008171786379,6⟩,5549946930275292160),[])
def e267 : Row := ((⟨37,5611288683988915200,2305878333709123723,6⟩,5611288615269438464),[])
def e270 : Row := ((⟨22,8357413669980606464,2353299595,5⟩,8339399271470075904),[263757947179667595,263828298743976075,2417066807783624843,2417137159347933323,4722977969538371723])
def e273 : Row := ((⟨56,3673665659472973824,360287972538482827,6⟩,2376346392301932544),[])
def e277 : Row := ((⟨28,8430597163661399040,2600501387,5⟩,7277675659053499392),[])
def e282 : Row := ((⟨41,6124189005739463680,144117389414400139,6⟩,6124143925762724864),[5957144587311285387,5957152283892679819])
def e283 : Row := ((⟨56,3527289875507450880,936748724774797451,6⟩,2374085796395488256),[])
def e288 : Row := ((⟨61,5833698033697821696,3026418951874707595,6⟩,4671734145464144896),[])
def e294 : Row := ((⟨42,8212157188856353792,576473948724691083,6⟩,8212085703420678144),[])
def e300 : Row := ((⟨56,160787581430404096,14195346027619319947,6⟩,16389818849432576),[])
def e302 : Row := ((⟨42,160787581430404096,14123292831627903115,6⟩,160777668645883904),[])
def e307 : Row := ((⟨22,228345699072480256,13853072455943356555,6⟩,228345699071169536),[])
def e311 : Row := ((⟨56,310554259071702016,12754194146860761227,6⟩,22041308414874624),[])
def e317 : Row := ((⟨41,314510302143321088,11673332435315097739,6⟩,314500406538671104),[])
def e323 : Row := ((⟨44,387113116543226880,11529267824774119563,6⟩,387041579567940608),[])
def e326 : Row := ((⟨56,1185418069308347392,10160120761495355531,6⟩,32213990196384768),[])
def e329 : Row := ((⟨26,1185418069308347392,10088063167524536459,6⟩,1185418069291307008),[])
def e336 : Row := ((⟨42,1258599364296971264,9799845985445249163,6⟩,1258527878861295616),[])
def e342 : Row := ((⟨52,1658872036901262336,9272911634903367819,6⟩,505668988597179392),[])
def e345 : Row := ((⟨21,1658872036901262336,9268408035278094475,6⟩,1658872036900213760),[9486100686395708555])
def bundle : List Row := [e0,e1,e2,e4,e5,e6,e11,e12,e17,e18,e20,e24,e46,e50,e52,e54,e61,e71,e74,e75,e76,e77,e80,e81,e82,e87,e89,e92,e93,e109,e111,e113,e118,e120,e127,e141,e143,e146,e147,e152,e158,e164,e165,e166,e167,e171,e172,e191,e200,e205,e210,e215,e220,e225,e229,e233,e234,e241,e242,e247,e248,e252,e253,e258,e262,e267,e270,e273,e277,e282,e283,e288,e294,e300,e302,e307,e311,e317,e323,e326,e329,e336,e342,e345]
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem selected : (front 9 (starting l6,startAvailable l6)).filter
    (fun v => whichBlock v.1.selected == 0) = bundle.map Prod.fst := by decide +kernel
def pass := sheet
theorem coverAtStep {e : Row} {ys : List (Row)}
    (h : pass e = true) (t : ys.all pass = true) :
    (e::ys).all pass = true := Bool.and_eq_true_iff.mpr ⟨h,t⟩
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem b345_0 : RankBand24.sub e345 0 = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem b345_1 : RankBand24.sub e345 1 = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem b345_2 : RankBand24.sub e345 2 = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem b345_3 : RankBand24.sub e345 3 = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem b345_4 : RankBand24.sub e345 4 = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem b345_5 : RankBand24.sub e345 5 = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem coverAt83 : pass (e345) = true := RankBand24.join e345 (by decide +kernel) b345_0 b345_1 b345_2 b345_3 b345_4 b345_5
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem b342_0 : RankBand24.sub e342 0 = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem b342_1 : RankBand24.sub e342 1 = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem b342_2 : RankBand24.sub e342 2 = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem b342_3 : RankBand24.sub e342 3 = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem b342_4 : RankBand24.sub e342 4 = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem b342_5 : RankBand24.sub e342 5 = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem coverAt82 : pass (e342) = true := RankBand24.join e342 (by decide +kernel) b342_0 b342_1 b342_2 b342_3 b342_4 b342_5
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem b336_0 : RankBand24.sub e336 0 = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem b336_1 : RankBand24.sub e336 1 = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem b336_2 : RankBand24.sub e336 2 = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem b336_3 : RankBand24.sub e336 3 = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem b336_4 : RankBand24.sub e336 4 = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem b336_5 : RankBand24.sub e336 5 = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem coverAt81 : pass (e336) = true := RankBand24.join e336 (by decide +kernel) b336_0 b336_1 b336_2 b336_3 b336_4 b336_5
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem b329_0 : RankBand24.sub e329 0 = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem b329_1 : RankBand24.sub e329 1 = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem b329_2 : RankBand24.sub e329 2 = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem b329_3 : RankBand24.sub e329 3 = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem b329_4 : RankBand24.sub e329 4 = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem b329_5 : RankBand24.sub e329 5 = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem coverAt80 : pass (e329) = true := RankBand24.join e329 (by decide +kernel) b329_0 b329_1 b329_2 b329_3 b329_4 b329_5
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem b326_0 : RankBand24.sub e326 0 = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem b326_1 : RankBand24.sub e326 1 = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem b326_2 : RankBand24.sub e326 2 = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem b326_3 : RankBand24.sub e326 3 = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem b326_4 : RankBand24.sub e326 4 = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem b326_5 : RankBand24.sub e326 5 = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem coverAt79 : pass (e326) = true := RankBand24.join e326 (by decide +kernel) b326_0 b326_1 b326_2 b326_3 b326_4 b326_5
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem b323_0 : RankBand24.sub e323 0 = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem b323_1 : RankBand24.sub e323 1 = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem b323_2 : RankBand24.sub e323 2 = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem b323_3 : RankBand24.sub e323 3 = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem b323_4 : RankBand24.sub e323 4 = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem b323_5 : RankBand24.sub e323 5 = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem coverAt78 : pass (e323) = true := RankBand24.join e323 (by decide +kernel) b323_0 b323_1 b323_2 b323_3 b323_4 b323_5
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem b317_0 : RankBand24.sub e317 0 = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem b317_1 : RankBand24.sub e317 1 = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem b317_2 : RankBand24.sub e317 2 = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem b317_3 : RankBand24.sub e317 3 = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem b317_4 : RankBand24.sub e317 4 = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem b317_5 : RankBand24.sub e317 5 = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem coverAt77 : pass (e317) = true := RankBand24.join e317 (by decide +kernel) b317_0 b317_1 b317_2 b317_3 b317_4 b317_5
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem b311_0 : RankBand24.sub e311 0 = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem b311_1 : RankBand24.sub e311 1 = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem b311_2 : RankBand24.sub e311 2 = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem b311_3 : RankBand24.sub e311 3 = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem b311_4 : RankBand24.sub e311 4 = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem b311_5 : RankBand24.sub e311 5 = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem coverAt76 : pass (e311) = true := RankBand24.join e311 (by decide +kernel) b311_0 b311_1 b311_2 b311_3 b311_4 b311_5
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem b307_0 : RankBand24.sub e307 0 = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem b307_1 : RankBand24.sub e307 1 = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem b307_2 : RankBand24.sub e307 2 = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem b307_3 : RankBand24.sub e307 3 = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem b307_4 : RankBand24.sub e307 4 = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem b307_5 : RankBand24.sub e307 5 = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem coverAt75 : pass (e307) = true := RankBand24.join e307 (by decide +kernel) b307_0 b307_1 b307_2 b307_3 b307_4 b307_5
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem b302_0 : RankBand24.sub e302 0 = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem b302_1 : RankBand24.sub e302 1 = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem b302_2 : RankBand24.sub e302 2 = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem b302_3 : RankBand24.sub e302 3 = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem b302_4 : RankBand24.sub e302 4 = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem b302_5 : RankBand24.sub e302 5 = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem coverAt74 : pass (e302) = true := RankBand24.join e302 (by decide +kernel) b302_0 b302_1 b302_2 b302_3 b302_4 b302_5
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem b300_0 : RankBand24.sub e300 0 = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem b300_1 : RankBand24.sub e300 1 = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem b300_2 : RankBand24.sub e300 2 = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem b300_3 : RankBand24.sub e300 3 = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem b300_4 : RankBand24.sub e300 4 = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem b300_5 : RankBand24.sub e300 5 = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem coverAt73 : pass (e300) = true := RankBand24.join e300 (by decide +kernel) b300_0 b300_1 b300_2 b300_3 b300_4 b300_5
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem b294_0 : RankBand24.sub e294 0 = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem b294_1 : RankBand24.sub e294 1 = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem b294_2 : RankBand24.sub e294 2 = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem b294_3 : RankBand24.sub e294 3 = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem b294_4 : RankBand24.sub e294 4 = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem b294_5 : RankBand24.sub e294 5 = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem coverAt72 : pass (e294) = true := RankBand24.join e294 (by decide +kernel) b294_0 b294_1 b294_2 b294_3 b294_4 b294_5
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem b288_0 : RankBand24.sub e288 0 = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem b288_1 : RankBand24.sub e288 1 = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem b288_2 : RankBand24.sub e288 2 = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem b288_3 : RankBand24.sub e288 3 = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem b288_4 : RankBand24.sub e288 4 = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem b288_5 : RankBand24.sub e288 5 = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem coverAt71 : pass (e288) = true := RankBand24.join e288 (by decide +kernel) b288_0 b288_1 b288_2 b288_3 b288_4 b288_5
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem b283_0 : RankBand24.sub e283 0 = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem b283_1 : RankBand24.sub e283 1 = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem b283_2 : RankBand24.sub e283 2 = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem b283_3 : RankBand24.sub e283 3 = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem b283_4 : RankBand24.sub e283 4 = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem b283_5 : RankBand24.sub e283 5 = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem coverAt70 : pass (e283) = true := RankBand24.join e283 (by decide +kernel) b283_0 b283_1 b283_2 b283_3 b283_4 b283_5
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem b282_0 : RankBand24.sub e282 0 = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem b282_1 : RankBand24.sub e282 1 = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem b282_2 : RankBand24.sub e282 2 = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem b282_3 : RankBand24.sub e282 3 = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem b282_4 : RankBand24.sub e282 4 = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem b282_5 : RankBand24.sub e282 5 = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem coverAt69 : pass (e282) = true := RankBand24.join e282 (by decide +kernel) b282_0 b282_1 b282_2 b282_3 b282_4 b282_5
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem b277_0 : RankBand24.sub e277 0 = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem b277_1 : RankBand24.sub e277 1 = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem b277_2 : RankBand24.sub e277 2 = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem b277_3 : RankBand24.sub e277 3 = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem b277_4 : RankBand24.sub e277 4 = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem b277_5 : RankBand24.sub e277 5 = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem coverAt68 : pass (e277) = true := RankBand24.join e277 (by decide +kernel) b277_0 b277_1 b277_2 b277_3 b277_4 b277_5
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem b273_0 : RankBand24.sub e273 0 = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem b273_1 : RankBand24.sub e273 1 = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem b273_2 : RankBand24.sub e273 2 = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem b273_3 : RankBand24.sub e273 3 = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem b273_4 : RankBand24.sub e273 4 = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem b273_5 : RankBand24.sub e273 5 = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem coverAt67 : pass (e273) = true := RankBand24.join e273 (by decide +kernel) b273_0 b273_1 b273_2 b273_3 b273_4 b273_5
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem b270_0 : RankBand24.sub e270 0 = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem b270_1 : RankBand24.sub e270 1 = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem b270_2 : RankBand24.sub e270 2 = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem b270_3 : RankBand24.sub e270 3 = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem b270_4 : RankBand24.sub e270 4 = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem b270_5 : RankBand24.sub e270 5 = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem coverAt66 : pass (e270) = true := RankBand24.join e270 (by decide +kernel) b270_0 b270_1 b270_2 b270_3 b270_4 b270_5
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem b267_0 : RankBand24.sub e267 0 = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem b267_1 : RankBand24.sub e267 1 = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem b267_2 : RankBand24.sub e267 2 = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem b267_3 : RankBand24.sub e267 3 = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem b267_4 : RankBand24.sub e267 4 = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem b267_5 : RankBand24.sub e267 5 = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem coverAt65 : pass (e267) = true := RankBand24.join e267 (by decide +kernel) b267_0 b267_1 b267_2 b267_3 b267_4 b267_5
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem b262_0 : RankBand24.sub e262 0 = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem b262_1 : RankBand24.sub e262 1 = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem b262_2 : RankBand24.sub e262 2 = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem b262_3 : RankBand24.sub e262 3 = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem b262_4 : RankBand24.sub e262 4 = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem b262_5 : RankBand24.sub e262 5 = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem coverAt64 : pass (e262) = true := RankBand24.join e262 (by decide +kernel) b262_0 b262_1 b262_2 b262_3 b262_4 b262_5
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem b258_0 : RankBand24.sub e258 0 = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem b258_1 : RankBand24.sub e258 1 = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem b258_2 : RankBand24.sub e258 2 = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem b258_3 : RankBand24.sub e258 3 = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem b258_4 : RankBand24.sub e258 4 = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem b258_5 : RankBand24.sub e258 5 = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem coverAt63 : pass (e258) = true := RankBand24.join e258 (by decide +kernel) b258_0 b258_1 b258_2 b258_3 b258_4 b258_5
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem b253_0 : RankBand24.sub e253 0 = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem b253_1 : RankBand24.sub e253 1 = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem b253_2 : RankBand24.sub e253 2 = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem b253_3 : RankBand24.sub e253 3 = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem b253_4 : RankBand24.sub e253 4 = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem b253_5 : RankBand24.sub e253 5 = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem coverAt62 : pass (e253) = true := RankBand24.join e253 (by decide +kernel) b253_0 b253_1 b253_2 b253_3 b253_4 b253_5
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem b252_0 : RankBand24.sub e252 0 = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem b252_1 : RankBand24.sub e252 1 = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem b252_2 : RankBand24.sub e252 2 = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem b252_3 : RankBand24.sub e252 3 = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem b252_4 : RankBand24.sub e252 4 = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem b252_5 : RankBand24.sub e252 5 = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem coverAt61 : pass (e252) = true := RankBand24.join e252 (by decide +kernel) b252_0 b252_1 b252_2 b252_3 b252_4 b252_5
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem b248_0 : RankBand24.sub e248 0 = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem b248_1 : RankBand24.sub e248 1 = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem b248_2 : RankBand24.sub e248 2 = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem b248_3 : RankBand24.sub e248 3 = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem b248_4 : RankBand24.sub e248 4 = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem b248_5 : RankBand24.sub e248 5 = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem coverAt60 : pass (e248) = true := RankBand24.join e248 (by decide +kernel) b248_0 b248_1 b248_2 b248_3 b248_4 b248_5
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem b247_0 : RankBand24.sub e247 0 = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem b247_1 : RankBand24.sub e247 1 = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem b247_2 : RankBand24.sub e247 2 = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem b247_3 : RankBand24.sub e247 3 = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem b247_4 : RankBand24.sub e247 4 = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem b247_5 : RankBand24.sub e247 5 = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem coverAt59 : pass (e247) = true := RankBand24.join e247 (by decide +kernel) b247_0 b247_1 b247_2 b247_3 b247_4 b247_5
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem b242_0 : RankBand24.sub e242 0 = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem b242_1 : RankBand24.sub e242 1 = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem b242_2 : RankBand24.sub e242 2 = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem b242_3 : RankBand24.sub e242 3 = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem b242_4 : RankBand24.sub e242 4 = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem b242_5 : RankBand24.sub e242 5 = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem coverAt58 : pass (e242) = true := RankBand24.join e242 (by decide +kernel) b242_0 b242_1 b242_2 b242_3 b242_4 b242_5
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem b241_0 : RankBand24.sub e241 0 = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem b241_1 : RankBand24.sub e241 1 = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem b241_2 : RankBand24.sub e241 2 = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem b241_3 : RankBand24.sub e241 3 = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem b241_4 : RankBand24.sub e241 4 = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem b241_5 : RankBand24.sub e241 5 = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem coverAt57 : pass (e241) = true := RankBand24.join e241 (by decide +kernel) b241_0 b241_1 b241_2 b241_3 b241_4 b241_5
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem b234_0 : RankBand24.sub e234 0 = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem b234_1 : RankBand24.sub e234 1 = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem b234_2 : RankBand24.sub e234 2 = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem b234_3 : RankBand24.sub e234 3 = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem b234_4 : RankBand24.sub e234 4 = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem b234_5 : RankBand24.sub e234 5 = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem coverAt56 : pass (e234) = true := RankBand24.join e234 (by decide +kernel) b234_0 b234_1 b234_2 b234_3 b234_4 b234_5
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem b233_0 : RankBand24.sub e233 0 = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem b233_1 : RankBand24.sub e233 1 = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem b233_2 : RankBand24.sub e233 2 = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem b233_3 : RankBand24.sub e233 3 = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem b233_4 : RankBand24.sub e233 4 = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem b233_5 : RankBand24.sub e233 5 = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem coverAt55 : pass (e233) = true := RankBand24.join e233 (by decide +kernel) b233_0 b233_1 b233_2 b233_3 b233_4 b233_5
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem b229_0 : RankBand24.sub e229 0 = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem b229_1 : RankBand24.sub e229 1 = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem b229_2 : RankBand24.sub e229 2 = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem b229_3 : RankBand24.sub e229 3 = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem b229_4 : RankBand24.sub e229 4 = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem b229_5 : RankBand24.sub e229 5 = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem coverAt54 : pass (e229) = true := RankBand24.join e229 (by decide +kernel) b229_0 b229_1 b229_2 b229_3 b229_4 b229_5
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem b225_0 : RankBand24.sub e225 0 = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem b225_1 : RankBand24.sub e225 1 = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem b225_2 : RankBand24.sub e225 2 = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem b225_3 : RankBand24.sub e225 3 = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem b225_4 : RankBand24.sub e225 4 = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem b225_5 : RankBand24.sub e225 5 = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem coverAt53 : pass (e225) = true := RankBand24.join e225 (by decide +kernel) b225_0 b225_1 b225_2 b225_3 b225_4 b225_5
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem b220_0 : RankBand24.sub e220 0 = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem b220_1 : RankBand24.sub e220 1 = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem b220_2 : RankBand24.sub e220 2 = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem b220_3 : RankBand24.sub e220 3 = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem b220_4 : RankBand24.sub e220 4 = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem b220_5 : RankBand24.sub e220 5 = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem coverAt52 : pass (e220) = true := RankBand24.join e220 (by decide +kernel) b220_0 b220_1 b220_2 b220_3 b220_4 b220_5
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem b215_0 : RankBand24.sub e215 0 = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem b215_1 : RankBand24.sub e215 1 = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem b215_2 : RankBand24.sub e215 2 = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem b215_3 : RankBand24.sub e215 3 = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem b215_4 : RankBand24.sub e215 4 = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem b215_5 : RankBand24.sub e215 5 = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem coverAt51 : pass (e215) = true := RankBand24.join e215 (by decide +kernel) b215_0 b215_1 b215_2 b215_3 b215_4 b215_5
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem b210_0 : RankBand24.sub e210 0 = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem b210_1 : RankBand24.sub e210 1 = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem b210_2 : RankBand24.sub e210 2 = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem b210_3 : RankBand24.sub e210 3 = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem b210_4 : RankBand24.sub e210 4 = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem b210_5 : RankBand24.sub e210 5 = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem coverAt50 : pass (e210) = true := RankBand24.join e210 (by decide +kernel) b210_0 b210_1 b210_2 b210_3 b210_4 b210_5
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem b205_0 : RankBand24.sub e205 0 = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem b205_1 : RankBand24.sub e205 1 = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem b205_2 : RankBand24.sub e205 2 = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem b205_3 : RankBand24.sub e205 3 = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem b205_4 : RankBand24.sub e205 4 = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem b205_5 : RankBand24.sub e205 5 = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem coverAt49 : pass (e205) = true := RankBand24.join e205 (by decide +kernel) b205_0 b205_1 b205_2 b205_3 b205_4 b205_5
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem b200_0 : RankBand24.sub e200 0 = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem b200_1 : RankBand24.sub e200 1 = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem b200_2 : RankBand24.sub e200 2 = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem b200_3 : RankBand24.sub e200 3 = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem b200_4 : RankBand24.sub e200 4 = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem b200_5 : RankBand24.sub e200 5 = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem coverAt48 : pass (e200) = true := RankBand24.join e200 (by decide +kernel) b200_0 b200_1 b200_2 b200_3 b200_4 b200_5
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem b191_0 : RankBand24.sub e191 0 = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem b191_1 : RankBand24.sub e191 1 = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem b191_2 : RankBand24.sub e191 2 = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem b191_3 : RankBand24.sub e191 3 = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem b191_4 : RankBand24.sub e191 4 = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem b191_5 : RankBand24.sub e191 5 = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem coverAt47 : pass (e191) = true := RankBand24.join e191 (by decide +kernel) b191_0 b191_1 b191_2 b191_3 b191_4 b191_5
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem b172_0 : RankBand24.sub e172 0 = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem b172_1 : RankBand24.sub e172 1 = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem b172_2 : RankBand24.sub e172 2 = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem b172_3 : RankBand24.sub e172 3 = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem b172_4 : RankBand24.sub e172 4 = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem b172_5 : RankBand24.sub e172 5 = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem coverAt46 : pass (e172) = true := RankBand24.join e172 (by decide +kernel) b172_0 b172_1 b172_2 b172_3 b172_4 b172_5
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem b171_0 : RankBand24.sub e171 0 = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem b171_1 : RankBand24.sub e171 1 = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem b171_2 : RankBand24.sub e171 2 = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem b171_3 : RankBand24.sub e171 3 = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem b171_4 : RankBand24.sub e171 4 = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem b171_5 : RankBand24.sub e171 5 = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem coverAt45 : pass (e171) = true := RankBand24.join e171 (by decide +kernel) b171_0 b171_1 b171_2 b171_3 b171_4 b171_5
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem b167_0 : RankBand24.sub e167 0 = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem b167_1 : RankBand24.sub e167 1 = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem b167_2 : RankBand24.sub e167 2 = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem b167_3 : RankBand24.sub e167 3 = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem b167_4 : RankBand24.sub e167 4 = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem b167_5 : RankBand24.sub e167 5 = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem coverAt44 : pass (e167) = true := RankBand24.join e167 (by decide +kernel) b167_0 b167_1 b167_2 b167_3 b167_4 b167_5
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem b166_0 : RankBand24.sub e166 0 = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem b166_1 : RankBand24.sub e166 1 = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem b166_2 : RankBand24.sub e166 2 = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem b166_3 : RankBand24.sub e166 3 = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem b166_4 : RankBand24.sub e166 4 = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem b166_5 : RankBand24.sub e166 5 = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem coverAt43 : pass (e166) = true := RankBand24.join e166 (by decide +kernel) b166_0 b166_1 b166_2 b166_3 b166_4 b166_5
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem b165_0 : RankBand24.sub e165 0 = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem b165_1 : RankBand24.sub e165 1 = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem b165_2 : RankBand24.sub e165 2 = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem b165_3 : RankBand24.sub e165 3 = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem b165_4 : RankBand24.sub e165 4 = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem b165_5 : RankBand24.sub e165 5 = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem coverAt42 : pass (e165) = true := RankBand24.join e165 (by decide +kernel) b165_0 b165_1 b165_2 b165_3 b165_4 b165_5
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem b164_0 : RankBand24.sub e164 0 = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem b164_1 : RankBand24.sub e164 1 = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem b164_2 : RankBand24.sub e164 2 = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem b164_3 : RankBand24.sub e164 3 = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem b164_4 : RankBand24.sub e164 4 = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem b164_5 : RankBand24.sub e164 5 = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem coverAt41 : pass (e164) = true := RankBand24.join e164 (by decide +kernel) b164_0 b164_1 b164_2 b164_3 b164_4 b164_5
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem b158_0 : RankBand24.sub e158 0 = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem b158_1 : RankBand24.sub e158 1 = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem b158_2 : RankBand24.sub e158 2 = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem b158_3 : RankBand24.sub e158 3 = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem b158_4 : RankBand24.sub e158 4 = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem b158_5 : RankBand24.sub e158 5 = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem coverAt40 : pass (e158) = true := RankBand24.join e158 (by decide +kernel) b158_0 b158_1 b158_2 b158_3 b158_4 b158_5
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem b152_0 : RankBand24.sub e152 0 = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem b152_1 : RankBand24.sub e152 1 = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem b152_2 : RankBand24.sub e152 2 = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem b152_3 : RankBand24.sub e152 3 = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem b152_4 : RankBand24.sub e152 4 = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem b152_5 : RankBand24.sub e152 5 = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem coverAt39 : pass (e152) = true := RankBand24.join e152 (by decide +kernel) b152_0 b152_1 b152_2 b152_3 b152_4 b152_5
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem b147_0 : RankBand24.sub e147 0 = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem b147_1 : RankBand24.sub e147 1 = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem b147_2 : RankBand24.sub e147 2 = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem b147_3 : RankBand24.sub e147 3 = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem b147_4 : RankBand24.sub e147 4 = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem b147_5 : RankBand24.sub e147 5 = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem coverAt38 : pass (e147) = true := RankBand24.join e147 (by decide +kernel) b147_0 b147_1 b147_2 b147_3 b147_4 b147_5
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem b146_0 : RankBand24.sub e146 0 = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem b146_1 : RankBand24.sub e146 1 = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem b146_2 : RankBand24.sub e146 2 = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem b146_3 : RankBand24.sub e146 3 = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem b146_4 : RankBand24.sub e146 4 = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem b146_5 : RankBand24.sub e146 5 = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem coverAt37 : pass (e146) = true := RankBand24.join e146 (by decide +kernel) b146_0 b146_1 b146_2 b146_3 b146_4 b146_5
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem b143_0 : RankBand24.sub e143 0 = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem b143_1 : RankBand24.sub e143 1 = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem b143_2 : RankBand24.sub e143 2 = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem b143_3 : RankBand24.sub e143 3 = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem b143_4 : RankBand24.sub e143 4 = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem b143_5 : RankBand24.sub e143 5 = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem coverAt36 : pass (e143) = true := RankBand24.join e143 (by decide +kernel) b143_0 b143_1 b143_2 b143_3 b143_4 b143_5
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem b141_0 : RankBand24.sub e141 0 = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem b141_1 : RankBand24.sub e141 1 = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem b141_2 : RankBand24.sub e141 2 = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem b141_3 : RankBand24.sub e141 3 = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem b141_4 : RankBand24.sub e141 4 = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem b141_5 : RankBand24.sub e141 5 = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem coverAt35 : pass (e141) = true := RankBand24.join e141 (by decide +kernel) b141_0 b141_1 b141_2 b141_3 b141_4 b141_5
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem b127_0 : RankBand24.sub e127 0 = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem b127_1 : RankBand24.sub e127 1 = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem b127_2 : RankBand24.sub e127 2 = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem b127_3 : RankBand24.sub e127 3 = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem b127_4 : RankBand24.sub e127 4 = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem b127_5 : RankBand24.sub e127 5 = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem coverAt34 : pass (e127) = true := RankBand24.join e127 (by decide +kernel) b127_0 b127_1 b127_2 b127_3 b127_4 b127_5
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem b120_0 : RankBand24.sub e120 0 = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem b120_1 : RankBand24.sub e120 1 = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem b120_2 : RankBand24.sub e120 2 = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem b120_3 : RankBand24.sub e120 3 = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem b120_4 : RankBand24.sub e120 4 = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem b120_5 : RankBand24.sub e120 5 = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem coverAt33 : pass (e120) = true := RankBand24.join e120 (by decide +kernel) b120_0 b120_1 b120_2 b120_3 b120_4 b120_5
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem b118_0 : RankBand24.sub e118 0 = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem b118_1 : RankBand24.sub e118 1 = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem b118_2 : RankBand24.sub e118 2 = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem b118_3 : RankBand24.sub e118 3 = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem b118_4 : RankBand24.sub e118 4 = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem b118_5 : RankBand24.sub e118 5 = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem coverAt32 : pass (e118) = true := RankBand24.join e118 (by decide +kernel) b118_0 b118_1 b118_2 b118_3 b118_4 b118_5
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem b113_0 : RankBand24.sub e113 0 = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem b113_1 : RankBand24.sub e113 1 = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem b113_2 : RankBand24.sub e113 2 = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem b113_3 : RankBand24.sub e113 3 = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem b113_4 : RankBand24.sub e113 4 = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem b113_5 : RankBand24.sub e113 5 = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem coverAt31 : pass (e113) = true := RankBand24.join e113 (by decide +kernel) b113_0 b113_1 b113_2 b113_3 b113_4 b113_5
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem b111_0 : RankBand24.sub e111 0 = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem b111_1 : RankBand24.sub e111 1 = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem b111_2 : RankBand24.sub e111 2 = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem b111_3 : RankBand24.sub e111 3 = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem b111_4 : RankBand24.sub e111 4 = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem b111_5 : RankBand24.sub e111 5 = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem coverAt30 : pass (e111) = true := RankBand24.join e111 (by decide +kernel) b111_0 b111_1 b111_2 b111_3 b111_4 b111_5
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem b109_0 : RankBand24.sub e109 0 = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem b109_1 : RankBand24.sub e109 1 = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem b109_2 : RankBand24.sub e109 2 = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem b109_3 : RankBand24.sub e109 3 = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem b109_4 : RankBand24.sub e109 4 = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem b109_5 : RankBand24.sub e109 5 = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem coverAt29 : pass (e109) = true := RankBand24.join e109 (by decide +kernel) b109_0 b109_1 b109_2 b109_3 b109_4 b109_5
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem b93_0 : RankBand24.sub e93 0 = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem b93_1 : RankBand24.sub e93 1 = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem b93_2 : RankBand24.sub e93 2 = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem b93_3 : RankBand24.sub e93 3 = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem b93_4 : RankBand24.sub e93 4 = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem b93_5 : RankBand24.sub e93 5 = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem coverAt28 : pass (e93) = true := RankBand24.join e93 (by decide +kernel) b93_0 b93_1 b93_2 b93_3 b93_4 b93_5
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem b92_0 : RankBand24.sub e92 0 = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem b92_1 : RankBand24.sub e92 1 = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem b92_2 : RankBand24.sub e92 2 = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem b92_3 : RankBand24.sub e92 3 = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem b92_4 : RankBand24.sub e92 4 = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem b92_5 : RankBand24.sub e92 5 = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem coverAt27 : pass (e92) = true := RankBand24.join e92 (by decide +kernel) b92_0 b92_1 b92_2 b92_3 b92_4 b92_5
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem b89_0 : RankBand24.sub e89 0 = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem b89_1 : RankBand24.sub e89 1 = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem b89_2 : RankBand24.sub e89 2 = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem b89_3 : RankBand24.sub e89 3 = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem b89_4 : RankBand24.sub e89 4 = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem b89_5 : RankBand24.sub e89 5 = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem coverAt26 : pass (e89) = true := RankBand24.join e89 (by decide +kernel) b89_0 b89_1 b89_2 b89_3 b89_4 b89_5
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem b87_0 : RankBand24.sub e87 0 = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem b87_1 : RankBand24.sub e87 1 = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem b87_2 : RankBand24.sub e87 2 = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem b87_3 : RankBand24.sub e87 3 = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem b87_4 : RankBand24.sub e87 4 = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem b87_5 : RankBand24.sub e87 5 = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem coverAt25 : pass (e87) = true := RankBand24.join e87 (by decide +kernel) b87_0 b87_1 b87_2 b87_3 b87_4 b87_5
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem b82_0 : RankBand24.sub e82 0 = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem b82_1 : RankBand24.sub e82 1 = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem b82_2 : RankBand24.sub e82 2 = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem b82_3 : RankBand24.sub e82 3 = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem b82_4 : RankBand24.sub e82 4 = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem b82_5 : RankBand24.sub e82 5 = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem coverAt24 : pass (e82) = true := RankBand24.join e82 (by decide +kernel) b82_0 b82_1 b82_2 b82_3 b82_4 b82_5
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem b81_0 : RankBand24.sub e81 0 = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem b81_1 : RankBand24.sub e81 1 = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem b81_2 : RankBand24.sub e81 2 = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem b81_3 : RankBand24.sub e81 3 = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem b81_4 : RankBand24.sub e81 4 = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem b81_5 : RankBand24.sub e81 5 = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem coverAt23 : pass (e81) = true := RankBand24.join e81 (by decide +kernel) b81_0 b81_1 b81_2 b81_3 b81_4 b81_5
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem b80_0 : RankBand24.sub e80 0 = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem b80_1 : RankBand24.sub e80 1 = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem b80_2 : RankBand24.sub e80 2 = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem b80_3 : RankBand24.sub e80 3 = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem b80_4 : RankBand24.sub e80 4 = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem b80_5 : RankBand24.sub e80 5 = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem coverAt22 : pass (e80) = true := RankBand24.join e80 (by decide +kernel) b80_0 b80_1 b80_2 b80_3 b80_4 b80_5
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem b77_0 : RankBand24.sub e77 0 = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem b77_1 : RankBand24.sub e77 1 = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem b77_2 : RankBand24.sub e77 2 = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem b77_3 : RankBand24.sub e77 3 = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem b77_4 : RankBand24.sub e77 4 = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem b77_5 : RankBand24.sub e77 5 = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem coverAt21 : pass (e77) = true := RankBand24.join e77 (by decide +kernel) b77_0 b77_1 b77_2 b77_3 b77_4 b77_5
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem b76_0 : RankBand24.sub e76 0 = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem b76_1 : RankBand24.sub e76 1 = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem b76_2 : RankBand24.sub e76 2 = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem b76_3 : RankBand24.sub e76 3 = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem b76_4 : RankBand24.sub e76 4 = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem b76_5 : RankBand24.sub e76 5 = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem coverAt20 : pass (e76) = true := RankBand24.join e76 (by decide +kernel) b76_0 b76_1 b76_2 b76_3 b76_4 b76_5
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem b75_0 : RankBand24.sub e75 0 = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem b75_1 : RankBand24.sub e75 1 = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem b75_2 : RankBand24.sub e75 2 = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem b75_3 : RankBand24.sub e75 3 = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem b75_4 : RankBand24.sub e75 4 = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem b75_5 : RankBand24.sub e75 5 = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem coverAt19 : pass (e75) = true := RankBand24.join e75 (by decide +kernel) b75_0 b75_1 b75_2 b75_3 b75_4 b75_5
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem b74_0 : RankBand24.sub e74 0 = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem b74_1 : RankBand24.sub e74 1 = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem b74_2 : RankBand24.sub e74 2 = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem b74_3 : RankBand24.sub e74 3 = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem b74_4 : RankBand24.sub e74 4 = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem b74_5 : RankBand24.sub e74 5 = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem coverAt18 : pass (e74) = true := RankBand24.join e74 (by decide +kernel) b74_0 b74_1 b74_2 b74_3 b74_4 b74_5
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem b71_0 : RankBand24.sub e71 0 = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem b71_1 : RankBand24.sub e71 1 = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem b71_2 : RankBand24.sub e71 2 = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem b71_3 : RankBand24.sub e71 3 = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem b71_4 : RankBand24.sub e71 4 = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem b71_5 : RankBand24.sub e71 5 = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem coverAt17 : pass (e71) = true := RankBand24.join e71 (by decide +kernel) b71_0 b71_1 b71_2 b71_3 b71_4 b71_5
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem b61_0 : RankBand24.sub e61 0 = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem b61_1 : RankBand24.sub e61 1 = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem b61_2 : RankBand24.sub e61 2 = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem b61_3 : RankBand24.sub e61 3 = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem b61_4 : RankBand24.sub e61 4 = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem b61_5 : RankBand24.sub e61 5 = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem coverAt16 : pass (e61) = true := RankBand24.join e61 (by decide +kernel) b61_0 b61_1 b61_2 b61_3 b61_4 b61_5
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem b54_0 : RankBand24.sub e54 0 = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem b54_1 : RankBand24.sub e54 1 = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem b54_2 : RankBand24.sub e54 2 = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem b54_3 : RankBand24.sub e54 3 = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem b54_4 : RankBand24.sub e54 4 = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem b54_5 : RankBand24.sub e54 5 = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem coverAt15 : pass (e54) = true := RankBand24.join e54 (by decide +kernel) b54_0 b54_1 b54_2 b54_3 b54_4 b54_5
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem b52_0 : RankBand24.sub e52 0 = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem b52_1 : RankBand24.sub e52 1 = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem b52_2 : RankBand24.sub e52 2 = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem b52_3 : RankBand24.sub e52 3 = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem b52_4 : RankBand24.sub e52 4 = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem b52_5 : RankBand24.sub e52 5 = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem coverAt14 : pass (e52) = true := RankBand24.join e52 (by decide +kernel) b52_0 b52_1 b52_2 b52_3 b52_4 b52_5
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem b50_0 : RankBand24.sub e50 0 = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem b50_1 : RankBand24.sub e50 1 = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem b50_2 : RankBand24.sub e50 2 = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem b50_3 : RankBand24.sub e50 3 = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem b50_4 : RankBand24.sub e50 4 = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem b50_5 : RankBand24.sub e50 5 = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem coverAt13 : pass (e50) = true := RankBand24.join e50 (by decide +kernel) b50_0 b50_1 b50_2 b50_3 b50_4 b50_5
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem b46_0 : RankBand24.sub e46 0 = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem b46_1 : RankBand24.sub e46 1 = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem b46_2 : RankBand24.sub e46 2 = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem b46_3 : RankBand24.sub e46 3 = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem b46_4 : RankBand24.sub e46 4 = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem b46_5 : RankBand24.sub e46 5 = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem coverAt12 : pass (e46) = true := RankBand24.join e46 (by decide +kernel) b46_0 b46_1 b46_2 b46_3 b46_4 b46_5
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem b24_0 : RankBand24.sub e24 0 = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem b24_1 : RankBand24.sub e24 1 = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem b24_2 : RankBand24.sub e24 2 = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem b24_3 : RankBand24.sub e24 3 = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem b24_4 : RankBand24.sub e24 4 = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem b24_5 : RankBand24.sub e24 5 = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem coverAt11 : pass (e24) = true := RankBand24.join e24 (by decide +kernel) b24_0 b24_1 b24_2 b24_3 b24_4 b24_5
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem b20_0 : RankBand24.sub e20 0 = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem b20_1 : RankBand24.sub e20 1 = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem b20_2 : RankBand24.sub e20 2 = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem b20_3 : RankBand24.sub e20 3 = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem b20_4 : RankBand24.sub e20 4 = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem b20_5 : RankBand24.sub e20 5 = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem coverAt10 : pass (e20) = true := RankBand24.join e20 (by decide +kernel) b20_0 b20_1 b20_2 b20_3 b20_4 b20_5
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem b18_0 : RankBand24.sub e18 0 = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem b18_1 : RankBand24.sub e18 1 = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem b18_2 : RankBand24.sub e18 2 = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem b18_3 : RankBand24.sub e18 3 = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem b18_4 : RankBand24.sub e18 4 = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem b18_5 : RankBand24.sub e18 5 = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem coverAt9 : pass (e18) = true := RankBand24.join e18 (by decide +kernel) b18_0 b18_1 b18_2 b18_3 b18_4 b18_5
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem b17_0 : RankBand24.sub e17 0 = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem b17_1 : RankBand24.sub e17 1 = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem b17_2 : RankBand24.sub e17 2 = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem b17_3 : RankBand24.sub e17 3 = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem b17_4 : RankBand24.sub e17 4 = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem b17_5 : RankBand24.sub e17 5 = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem coverAt8 : pass (e17) = true := RankBand24.join e17 (by decide +kernel) b17_0 b17_1 b17_2 b17_3 b17_4 b17_5
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem b12_0 : RankBand24.sub e12 0 = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem b12_1 : RankBand24.sub e12 1 = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem b12_2 : RankBand24.sub e12 2 = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem b12_3 : RankBand24.sub e12 3 = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem b12_4 : RankBand24.sub e12 4 = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem b12_5 : RankBand24.sub e12 5 = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem coverAt7 : pass (e12) = true := RankBand24.join e12 (by decide +kernel) b12_0 b12_1 b12_2 b12_3 b12_4 b12_5
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem b11_0 : RankBand24.sub e11 0 = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem b11_1 : RankBand24.sub e11 1 = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem b11_2 : RankBand24.sub e11 2 = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem b11_3 : RankBand24.sub e11 3 = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem b11_4 : RankBand24.sub e11 4 = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem b11_5 : RankBand24.sub e11 5 = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem coverAt6 : pass (e11) = true := RankBand24.join e11 (by decide +kernel) b11_0 b11_1 b11_2 b11_3 b11_4 b11_5
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem b6_0 : RankBand24.sub e6 0 = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem b6_1 : RankBand24.sub e6 1 = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem b6_2 : RankBand24.sub e6 2 = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem b6_3 : RankBand24.sub e6 3 = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem b6_4 : RankBand24.sub e6 4 = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem b6_5 : RankBand24.sub e6 5 = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem coverAt5 : pass (e6) = true := RankBand24.join e6 (by decide +kernel) b6_0 b6_1 b6_2 b6_3 b6_4 b6_5
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem b5_0 : RankBand24.sub e5 0 = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem b5_1 : RankBand24.sub e5 1 = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem b5_2 : RankBand24.sub e5 2 = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem b5_3 : RankBand24.sub e5 3 = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem b5_4 : RankBand24.sub e5 4 = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem b5_5 : RankBand24.sub e5 5 = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem coverAt4 : pass (e5) = true := RankBand24.join e5 (by decide +kernel) b5_0 b5_1 b5_2 b5_3 b5_4 b5_5
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem b4_0 : RankBand24.sub e4 0 = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem b4_1 : RankBand24.sub e4 1 = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem b4_2 : RankBand24.sub e4 2 = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem b4_3 : RankBand24.sub e4 3 = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem b4_4 : RankBand24.sub e4 4 = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem b4_5 : RankBand24.sub e4 5 = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem coverAt3 : pass (e4) = true := RankBand24.join e4 (by decide +kernel) b4_0 b4_1 b4_2 b4_3 b4_4 b4_5
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem b2_0 : RankBand24.sub e2 0 = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem b2_1 : RankBand24.sub e2 1 = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem b2_2 : RankBand24.sub e2 2 = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem b2_3 : RankBand24.sub e2 3 = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem b2_4 : RankBand24.sub e2 4 = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem b2_5 : RankBand24.sub e2 5 = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem coverAt2 : pass (e2) = true := RankBand24.join e2 (by decide +kernel) b2_0 b2_1 b2_2 b2_3 b2_4 b2_5
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem b1_0 : RankBand24.sub e1 0 = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem b1_1 : RankBand24.sub e1 1 = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem b1_2 : RankBand24.sub e1 2 = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem b1_3 : RankBand24.sub e1 3 = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem b1_4 : RankBand24.sub e1 4 = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem b1_5 : RankBand24.sub e1 5 = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem coverAt1 : pass (e1) = true := RankBand24.join e1 (by decide +kernel) b1_0 b1_1 b1_2 b1_3 b1_4 b1_5
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem b0_0 : RankBand24.sub e0 0 = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem b0_1 : RankBand24.sub e0 1 = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem b0_2 : RankBand24.sub e0 2 = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem b0_3 : RankBand24.sub e0 3 = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem b0_4 : RankBand24.sub e0 4 = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem b0_5 : RankBand24.sub e0 5 = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem coverAt0 : pass (e0) = true := RankBand24.join e0 (by decide +kernel) b0_0 b0_1 b0_2 b0_3 b0_4 b0_5
def originals : List (Nat × Nat) := [(120835711268069515,1850777739),(120839009802952843,1850777739),(120856327111090315,1850777739),(129246974410281099,1040502923),(129246975218466955,1848688779),(129248022382301323,1040502923),(129248023190487179,1848688779),(129248073921908875,1040502923),(129248074730094731,1848688779),(129265477937578123,1848688779),(129265529477185675,1848688779),(129387437020696779,1040470219),(129387437828882635,1848656075),(129387439134625995,3154399435),(133609561671356619,1040470219),(133609563785285835,3154399435),(205666075491455179,3154399435),(205667157823213771,3154399435),(241695954842177739,3154399435),(255946998592610443,1819320459),(255964315900747915,1819320459),(259710353351659723,3154399435),(263757945032192139,475312267),(263757945032200331,475320459),(263757945569058955,1012179083),(263757947179667595,2622787723),(263828296596500619,475312267),(263828297133367435,1012179083),(263828298743976075,2622787723),(263845614441504907,1012179083),(265037487189017803,3155182795),(273221152233771211,3154399435),(275472952047456459,3154399435),(277161801907720395,3154399435),(277575235459633355,3154399435),(277584014372786379,3154399435),(277689567220625611,2885972171),(277689567489052875,3154399435),(277715955768119499,3154399435),(277720353814630603,3154399435),(277724614422188235,3154399435),(277724683141664971,3154399435),(280800085884814539,3155182795),(281115456743425227,3155182795),(399455273396256907,1785774219),(399464052309409931,1785774219),(399472728143347851,1785774219),(399481507056500875,1785774219),(587538763183333515,1733337227),(669693036102456459,18014693258985611),(678114331336167563,9042521873240203),(678139621865197707,9060115938316427),(696100210590659723,341095563),(696100211127526539,877962379),(696100211127534731,877970571),(696100213275001995,3025437835),(840326383305786507,3025437835),(1210129388389056651,1731248267),(1210129388506497163,1848688779),(1237960158111375499,1850777739),(1246158185525461131,1848688779),(1264137468319416459,1785774219),(1264137468382331019,1848688779),(1264172584034943115,1848688779),(1271455680339943563,1850777739),(1273426005176918155,1850777739),(1273758315386544267,1850777739),(1273777762998460555,1850777739),(1279935182730739851,1848688779),(1281905507567714443,1848688779),(1282151798172336267,1848688779),(1282165180216689803,774947979),(1282165181290430603,1848688779),(1282169390358380683,1848688779),(1282176124867100811,1848688779),(1282182583424173195,774947979),(1282182584497913995,1848688779),(1282184783521169547,1848688779),(1282186965364555915,1848688779),(1759248721662755979,18014690638873739),(1804582754008220811,611632267),(1804582756155688075,2759099531),(1822597084065612939,18014690638873739),(1822597084097070219,18014690638873739),(1829352483538125963,18014690638873739),(1829369938018878603,18014690638873739),(1831041333366932619,18014690638873739),(1831288723514639499,18014690638873739),(1831340262855853195,18014690638873739),(2417066805636157579,475320459),(2417066807783624843,2622787723),(2417137159347933323,2622787723),(2435080929803554955,2305878400549572747),(2435089708716707979,2305878400549572747),(3009298661206446219,2305878400549572747),(4640848572530574539,1041253579),(4640848574644503755,3155182795),(4642818897367549131,1041253579),(4711660643231781003,1040502923),(4722977969538371723,2622787723),(4741073386728607947,1040470219),(4741073388842537163,3154399435),(4851130173455880395,3154399435),(4856161536016928971,9007405684773067),(4884907101941682379,3154399435),(5263417621540537483,2759099531),(5263417621806875787,3025437835),(5270138933703128203,341095563),(5270138934239995019,877962379),(5270138936387470475,3025437835),(5272109258540102795,341095563),(5272109259076969611,877962379),(5272109261224445067,3025437835),(5281431745188627595,4629770788372775051),(5288153057468658827,4629770785954771083),(5288153058005525643,4629770786491637899),(5288716007419982987,9007405684797579),(5307575105605645451,341095563),(5307575106142512267,877962379),(5307575108289987723,3025437835),(5846532633413329035,777298059),(5857822401625113739,774947979),(5937441081556758731,2902487243),(5937448778138153163,2902487243),(5957144587311285387,144122886972540043),(5957152283892679819,144130583553934475),(5957165355308729483,144126183309624459),(5957165355426169995,144126183427064971),(5957451075237749899,144130581809112203),(6043846319318266059,2885972171),(6344281532109456523,2759099531),(6344281532157689995,2807333003),(6352128744547983499,576472847636013195),(6352956627361235083,2807333003),(6352973169427783819,659857547),(6352973171575259275,2807333003),(6362208878120191115,657507467),(6362225559773168779,657507467),(6362242962980652171,657507467),(6388422474426777739,2807333003),(6388439018640801931,2807333003),(6414087326333699211,2759099531),(6416338851269477515,2759099531),(6513338881761374411,9007405952168139),(7584955882614870155,2305878400549572747),(9234520209628349643,1041253579),(9236490534465324235,1041253579),(9267043763577180363,1040470219),(9267043763577213067,1040502923),(9267043901016166539,1040502923),(9267051460158574795,1040470219),(9267051460158607499,1040502923),(9267051597597560971,1040502923),(9267184363626582219,1040470219),(9270408406597944459,1041286283),(9270408407289995403,1733337227),(9270408407407435915,1850777739),(9270478707314696331,1733337227),(9270548869208360139,1041253579),(9279556188338406603,657474763),(9279556188455847115,774915275),(9279556188722185419,1041253579),(9279556189412147403,1731215563),(9279556189529587915,1848656075),(9279558388552843467,1848656075),(9334593634390295691,611632267),(9334593634656633995,877970571),(9334593634819166347,1040502923),(9334593635564437643,1785774219),(9334595833277239435,475320459),(9334595833842421899,1040502923),(9334736296452837579,1040470219),(9338676946126786763,1040470219),(9339492646033322187,4503668886892747),(9341885595935360139,1041286283),(9341885596744851595,1850777739),(9341937135767306379,9268408034209611915),(9341941258935910539,9268408034209611915),(9342041451708564683,1041253579),(9414009005517615243,9268408033400107147),(9414009142891557003,1407375157538955),(9414009143964250251,1407376230232203),(9414016839472951435,1407375157538955),(9448038755070136523,4538990427394251),(9448143086555263179,4503668886892747),(9448144168870506699,4503668886892747),(9452084955748520139,9007405684773067),(9452084957862449355,9007405684773067),(9478429546376384651,475320459),(9479336215316570251,1819320459),(9482941652182257867,4538990427394251),(9483470395155706059,4503668886892747),(9483504600021749963,4538990427394251),(9483504601229713611,9262778534735397067),(9483504601231802571,9262778534735397067),(9483504601231835275,9262778534735429771),(9483504602102124747,4538990427394251),(9484878182073282699,475312267),(9484878182073290891,475320459),(9484878182610149515,1012179083),(9484948533637591179,475312267),(9810840225135501451,1733337227),(9810888860069310603,9799832789611229323),(9827741985877053579,9851624992329867),(9845743258613096587,659857547),(9845743259686576267,1733337227),(9845813559711277195,1733337227),(9846095172126941323,1733337227),(9846354707119124619,1407375157538955),(9846354708191817867,1407376230232203),(9846869142413549707,1733337227),(9846939442438250635,1733337227),(9855878403250503819,1731248267),(9881754601103074443,877962379),(9881754601103082635,877970571),(9899234568377258123,9042521873240203),(9917220448168617099,877962379),(10487647768824266955,1848656075),(10487647889083351243,1848656075),(10488210839036772555,1848656075),(10502744269632094347,1848688779),(10503973437732569291,1848656075),(10999790320602882187,1733337227),(11568388945034399883,475320459),(11640447346526179467,475320459),(12116168919313854603,1407375157538955),(13862967389467234443,1040502923),(13862975086048628875,1040502923),(13864937714304209035,1040502923),(13864945410885603467,1040502923),(13917050218690683019,777298059),(13920146443249950859,72069689253077131),(13928265237557203083,1040502923),(13935416203202818251,9007405952168139),(13937667985836634315,9007405952168139),(13937670184859889867,9007405952168139),(13946246667332530315,475312267),(13946246667332538507,475320459),(13946246667603058827,745840779),(13946246667869397131,1012179083),(13946279636066685067,1040502923),(13989673786068480139,9007405684797579),(13991644110905454731,9007405684797579),(14018024985417003147,475312267),(14018024985953869963,1012179083),(14057464194770686155,4538990427394251),(14061379555679293643,9007405684773067),(14061518092030464203,9007405684773067),(14061731380072853643,9007405684797579),(14061799567006912715,9007405684773067),(14063972184803554443,9007405684797579),(14079532473360077003,9007405684773067),(14079673210848195723,9007405684797579),(14079675409837896843,9007405684797579),(14493509871046276235,341095563),(14493509871583143051,877962379),(15170971487004041355,745840779)]
def goodPair (p : Nat × Nat) := Pool.accepted 12 p.1 p.2
theorem donorAtStep {e : Nat × Nat} {ys : List (Nat × Nat)}
    (h : goodPair e = true) (t : ys.all goodPair = true) :
    (e::ys).all goodPair = true := Bool.and_eq_true_iff.mpr ⟨h,t⟩
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem donorAt256 : goodPair ((15170971487004041355, 745840779)) = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem donorAt255 : goodPair ((14493509871583143051, 877962379)) = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem donorAt254 : goodPair ((14493509871046276235, 341095563)) = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem donorAt253 : goodPair ((14079675409837896843, 9007405684797579)) = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem donorAt252 : goodPair ((14079673210848195723, 9007405684797579)) = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem donorAt251 : goodPair ((14079532473360077003, 9007405684773067)) = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem donorAt250 : goodPair ((14063972184803554443, 9007405684797579)) = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem donorAt249 : goodPair ((14061799567006912715, 9007405684773067)) = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem donorAt248 : goodPair ((14061731380072853643, 9007405684797579)) = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem donorAt247 : goodPair ((14061518092030464203, 9007405684773067)) = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem donorAt246 : goodPair ((14061379555679293643, 9007405684773067)) = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem donorAt245 : goodPair ((14057464194770686155, 4538990427394251)) = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem donorAt244 : goodPair ((14018024985953869963, 1012179083)) = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem donorAt243 : goodPair ((14018024985417003147, 475312267)) = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem donorAt242 : goodPair ((13991644110905454731, 9007405684797579)) = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem donorAt241 : goodPair ((13989673786068480139, 9007405684797579)) = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem donorAt240 : goodPair ((13946279636066685067, 1040502923)) = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem donorAt239 : goodPair ((13946246667869397131, 1012179083)) = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem donorAt238 : goodPair ((13946246667603058827, 745840779)) = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem donorAt237 : goodPair ((13946246667332538507, 475320459)) = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem donorAt236 : goodPair ((13946246667332530315, 475312267)) = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem donorAt235 : goodPair ((13937670184859889867, 9007405952168139)) = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem donorAt234 : goodPair ((13937667985836634315, 9007405952168139)) = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem donorAt233 : goodPair ((13935416203202818251, 9007405952168139)) = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem donorAt232 : goodPair ((13928265237557203083, 1040502923)) = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem donorAt231 : goodPair ((13920146443249950859, 72069689253077131)) = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem donorAt230 : goodPair ((13917050218690683019, 777298059)) = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem donorAt229 : goodPair ((13864945410885603467, 1040502923)) = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem donorAt228 : goodPair ((13864937714304209035, 1040502923)) = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem donorAt227 : goodPair ((13862975086048628875, 1040502923)) = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem donorAt226 : goodPair ((13862967389467234443, 1040502923)) = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem donorAt225 : goodPair ((12116168919313854603, 1407375157538955)) = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem donorAt224 : goodPair ((11640447346526179467, 475320459)) = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem donorAt223 : goodPair ((11568388945034399883, 475320459)) = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem donorAt222 : goodPair ((10999790320602882187, 1733337227)) = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem donorAt221 : goodPair ((10503973437732569291, 1848656075)) = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem donorAt220 : goodPair ((10502744269632094347, 1848688779)) = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem donorAt219 : goodPair ((10488210839036772555, 1848656075)) = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem donorAt218 : goodPair ((10487647889083351243, 1848656075)) = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem donorAt217 : goodPair ((10487647768824266955, 1848656075)) = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem donorAt216 : goodPair ((9917220448168617099, 877962379)) = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem donorAt215 : goodPair ((9899234568377258123, 9042521873240203)) = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem donorAt214 : goodPair ((9881754601103082635, 877970571)) = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem donorAt213 : goodPair ((9881754601103074443, 877962379)) = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem donorAt212 : goodPair ((9855878403250503819, 1731248267)) = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem donorAt211 : goodPair ((9846939442438250635, 1733337227)) = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem donorAt210 : goodPair ((9846869142413549707, 1733337227)) = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem donorAt209 : goodPair ((9846354708191817867, 1407376230232203)) = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem donorAt208 : goodPair ((9846354707119124619, 1407375157538955)) = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem donorAt207 : goodPair ((9846095172126941323, 1733337227)) = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem donorAt206 : goodPair ((9845813559711277195, 1733337227)) = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem donorAt205 : goodPair ((9845743259686576267, 1733337227)) = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem donorAt204 : goodPair ((9845743258613096587, 659857547)) = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem donorAt203 : goodPair ((9827741985877053579, 9851624992329867)) = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem donorAt202 : goodPair ((9810888860069310603, 9799832789611229323)) = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem donorAt201 : goodPair ((9810840225135501451, 1733337227)) = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem donorAt200 : goodPair ((9484948533637591179, 475312267)) = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem donorAt199 : goodPair ((9484878182610149515, 1012179083)) = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem donorAt198 : goodPair ((9484878182073290891, 475320459)) = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem donorAt197 : goodPair ((9484878182073282699, 475312267)) = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem donorAt196 : goodPair ((9483504602102124747, 4538990427394251)) = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem donorAt195 : goodPair ((9483504601231835275, 9262778534735429771)) = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem donorAt194 : goodPair ((9483504601231802571, 9262778534735397067)) = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem donorAt193 : goodPair ((9483504601229713611, 9262778534735397067)) = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem donorAt192 : goodPair ((9483504600021749963, 4538990427394251)) = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem donorAt191 : goodPair ((9483470395155706059, 4503668886892747)) = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem donorAt190 : goodPair ((9482941652182257867, 4538990427394251)) = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem donorAt189 : goodPair ((9479336215316570251, 1819320459)) = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem donorAt188 : goodPair ((9478429546376384651, 475320459)) = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem donorAt187 : goodPair ((9452084957862449355, 9007405684773067)) = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem donorAt186 : goodPair ((9452084955748520139, 9007405684773067)) = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem donorAt185 : goodPair ((9448144168870506699, 4503668886892747)) = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem donorAt184 : goodPair ((9448143086555263179, 4503668886892747)) = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem donorAt183 : goodPair ((9448038755070136523, 4538990427394251)) = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem donorAt182 : goodPair ((9414016839472951435, 1407375157538955)) = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem donorAt181 : goodPair ((9414009143964250251, 1407376230232203)) = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem donorAt180 : goodPair ((9414009142891557003, 1407375157538955)) = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem donorAt179 : goodPair ((9414009005517615243, 9268408033400107147)) = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem donorAt178 : goodPair ((9342041451708564683, 1041253579)) = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem donorAt177 : goodPair ((9341941258935910539, 9268408034209611915)) = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem donorAt176 : goodPair ((9341937135767306379, 9268408034209611915)) = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem donorAt175 : goodPair ((9341885596744851595, 1850777739)) = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem donorAt174 : goodPair ((9341885595935360139, 1041286283)) = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem donorAt173 : goodPair ((9339492646033322187, 4503668886892747)) = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem donorAt172 : goodPair ((9338676946126786763, 1040470219)) = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem donorAt171 : goodPair ((9334736296452837579, 1040470219)) = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem donorAt170 : goodPair ((9334595833842421899, 1040502923)) = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem donorAt169 : goodPair ((9334595833277239435, 475320459)) = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem donorAt168 : goodPair ((9334593635564437643, 1785774219)) = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem donorAt167 : goodPair ((9334593634819166347, 1040502923)) = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem donorAt166 : goodPair ((9334593634656633995, 877970571)) = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem donorAt165 : goodPair ((9334593634390295691, 611632267)) = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem donorAt164 : goodPair ((9279558388552843467, 1848656075)) = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem donorAt163 : goodPair ((9279556189529587915, 1848656075)) = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem donorAt162 : goodPair ((9279556189412147403, 1731215563)) = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem donorAt161 : goodPair ((9279556188722185419, 1041253579)) = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem donorAt160 : goodPair ((9279556188455847115, 774915275)) = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem donorAt159 : goodPair ((9279556188338406603, 657474763)) = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem donorAt158 : goodPair ((9270548869208360139, 1041253579)) = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem donorAt157 : goodPair ((9270478707314696331, 1733337227)) = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem donorAt156 : goodPair ((9270408407407435915, 1850777739)) = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem donorAt155 : goodPair ((9270408407289995403, 1733337227)) = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem donorAt154 : goodPair ((9270408406597944459, 1041286283)) = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem donorAt153 : goodPair ((9267184363626582219, 1040470219)) = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem donorAt152 : goodPair ((9267051597597560971, 1040502923)) = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem donorAt151 : goodPair ((9267051460158607499, 1040502923)) = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem donorAt150 : goodPair ((9267051460158574795, 1040470219)) = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem donorAt149 : goodPair ((9267043901016166539, 1040502923)) = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem donorAt148 : goodPair ((9267043763577213067, 1040502923)) = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem donorAt147 : goodPair ((9267043763577180363, 1040470219)) = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem donorAt146 : goodPair ((9236490534465324235, 1041253579)) = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem donorAt145 : goodPair ((9234520209628349643, 1041253579)) = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem donorAt144 : goodPair ((7584955882614870155, 2305878400549572747)) = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem donorAt143 : goodPair ((6513338881761374411, 9007405952168139)) = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem donorAt142 : goodPair ((6416338851269477515, 2759099531)) = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem donorAt141 : goodPair ((6414087326333699211, 2759099531)) = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem donorAt140 : goodPair ((6388439018640801931, 2807333003)) = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem donorAt139 : goodPair ((6388422474426777739, 2807333003)) = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem donorAt138 : goodPair ((6362242962980652171, 657507467)) = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem donorAt137 : goodPair ((6362225559773168779, 657507467)) = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem donorAt136 : goodPair ((6362208878120191115, 657507467)) = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem donorAt135 : goodPair ((6352973171575259275, 2807333003)) = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem donorAt134 : goodPair ((6352973169427783819, 659857547)) = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem donorAt133 : goodPair ((6352956627361235083, 2807333003)) = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem donorAt132 : goodPair ((6352128744547983499, 576472847636013195)) = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem donorAt131 : goodPair ((6344281532157689995, 2807333003)) = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem donorAt130 : goodPair ((6344281532109456523, 2759099531)) = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem donorAt129 : goodPair ((6043846319318266059, 2885972171)) = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem donorAt128 : goodPair ((5957451075237749899, 144130581809112203)) = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem donorAt127 : goodPair ((5957165355426169995, 144126183427064971)) = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem donorAt126 : goodPair ((5957165355308729483, 144126183309624459)) = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem donorAt125 : goodPair ((5957152283892679819, 144130583553934475)) = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem donorAt124 : goodPair ((5957144587311285387, 144122886972540043)) = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem donorAt123 : goodPair ((5937448778138153163, 2902487243)) = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem donorAt122 : goodPair ((5937441081556758731, 2902487243)) = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem donorAt121 : goodPair ((5857822401625113739, 774947979)) = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem donorAt120 : goodPair ((5846532633413329035, 777298059)) = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem donorAt119 : goodPair ((5307575108289987723, 3025437835)) = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem donorAt118 : goodPair ((5307575106142512267, 877962379)) = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem donorAt117 : goodPair ((5307575105605645451, 341095563)) = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem donorAt116 : goodPair ((5288716007419982987, 9007405684797579)) = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem donorAt115 : goodPair ((5288153058005525643, 4629770786491637899)) = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem donorAt114 : goodPair ((5288153057468658827, 4629770785954771083)) = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem donorAt113 : goodPair ((5281431745188627595, 4629770788372775051)) = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem donorAt112 : goodPair ((5272109261224445067, 3025437835)) = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem donorAt111 : goodPair ((5272109259076969611, 877962379)) = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem donorAt110 : goodPair ((5272109258540102795, 341095563)) = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem donorAt109 : goodPair ((5270138936387470475, 3025437835)) = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem donorAt108 : goodPair ((5270138934239995019, 877962379)) = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem donorAt107 : goodPair ((5270138933703128203, 341095563)) = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem donorAt106 : goodPair ((5263417621806875787, 3025437835)) = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem donorAt105 : goodPair ((5263417621540537483, 2759099531)) = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem donorAt104 : goodPair ((4884907101941682379, 3154399435)) = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem donorAt103 : goodPair ((4856161536016928971, 9007405684773067)) = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem donorAt102 : goodPair ((4851130173455880395, 3154399435)) = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem donorAt101 : goodPair ((4741073388842537163, 3154399435)) = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem donorAt100 : goodPair ((4741073386728607947, 1040470219)) = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem donorAt99 : goodPair ((4722977969538371723, 2622787723)) = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem donorAt98 : goodPair ((4711660643231781003, 1040502923)) = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem donorAt97 : goodPair ((4642818897367549131, 1041253579)) = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem donorAt96 : goodPair ((4640848574644503755, 3155182795)) = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem donorAt95 : goodPair ((4640848572530574539, 1041253579)) = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem donorAt94 : goodPair ((3009298661206446219, 2305878400549572747)) = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem donorAt93 : goodPair ((2435089708716707979, 2305878400549572747)) = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem donorAt92 : goodPair ((2435080929803554955, 2305878400549572747)) = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem donorAt91 : goodPair ((2417137159347933323, 2622787723)) = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem donorAt90 : goodPair ((2417066807783624843, 2622787723)) = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem donorAt89 : goodPair ((2417066805636157579, 475320459)) = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem donorAt88 : goodPair ((1831340262855853195, 18014690638873739)) = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem donorAt87 : goodPair ((1831288723514639499, 18014690638873739)) = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem donorAt86 : goodPair ((1831041333366932619, 18014690638873739)) = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem donorAt85 : goodPair ((1829369938018878603, 18014690638873739)) = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem donorAt84 : goodPair ((1829352483538125963, 18014690638873739)) = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem donorAt83 : goodPair ((1822597084097070219, 18014690638873739)) = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem donorAt82 : goodPair ((1822597084065612939, 18014690638873739)) = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem donorAt81 : goodPair ((1804582756155688075, 2759099531)) = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem donorAt80 : goodPair ((1804582754008220811, 611632267)) = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem donorAt79 : goodPair ((1759248721662755979, 18014690638873739)) = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem donorAt78 : goodPair ((1282186965364555915, 1848688779)) = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem donorAt77 : goodPair ((1282184783521169547, 1848688779)) = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem donorAt76 : goodPair ((1282182584497913995, 1848688779)) = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem donorAt75 : goodPair ((1282182583424173195, 774947979)) = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem donorAt74 : goodPair ((1282176124867100811, 1848688779)) = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem donorAt73 : goodPair ((1282169390358380683, 1848688779)) = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem donorAt72 : goodPair ((1282165181290430603, 1848688779)) = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem donorAt71 : goodPair ((1282165180216689803, 774947979)) = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem donorAt70 : goodPair ((1282151798172336267, 1848688779)) = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem donorAt69 : goodPair ((1281905507567714443, 1848688779)) = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem donorAt68 : goodPair ((1279935182730739851, 1848688779)) = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem donorAt67 : goodPair ((1273777762998460555, 1850777739)) = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem donorAt66 : goodPair ((1273758315386544267, 1850777739)) = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem donorAt65 : goodPair ((1273426005176918155, 1850777739)) = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem donorAt64 : goodPair ((1271455680339943563, 1850777739)) = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem donorAt63 : goodPair ((1264172584034943115, 1848688779)) = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem donorAt62 : goodPair ((1264137468382331019, 1848688779)) = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem donorAt61 : goodPair ((1264137468319416459, 1785774219)) = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem donorAt60 : goodPair ((1246158185525461131, 1848688779)) = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem donorAt59 : goodPair ((1237960158111375499, 1850777739)) = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem donorAt58 : goodPair ((1210129388506497163, 1848688779)) = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem donorAt57 : goodPair ((1210129388389056651, 1731248267)) = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem donorAt56 : goodPair ((840326383305786507, 3025437835)) = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem donorAt55 : goodPair ((696100213275001995, 3025437835)) = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem donorAt54 : goodPair ((696100211127534731, 877970571)) = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem donorAt53 : goodPair ((696100211127526539, 877962379)) = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem donorAt52 : goodPair ((696100210590659723, 341095563)) = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem donorAt51 : goodPair ((678139621865197707, 9060115938316427)) = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem donorAt50 : goodPair ((678114331336167563, 9042521873240203)) = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem donorAt49 : goodPair ((669693036102456459, 18014693258985611)) = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem donorAt48 : goodPair ((587538763183333515, 1733337227)) = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem donorAt47 : goodPair ((399481507056500875, 1785774219)) = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem donorAt46 : goodPair ((399472728143347851, 1785774219)) = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem donorAt45 : goodPair ((399464052309409931, 1785774219)) = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem donorAt44 : goodPair ((399455273396256907, 1785774219)) = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem donorAt43 : goodPair ((281115456743425227, 3155182795)) = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem donorAt42 : goodPair ((280800085884814539, 3155182795)) = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem donorAt41 : goodPair ((277724683141664971, 3154399435)) = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem donorAt40 : goodPair ((277724614422188235, 3154399435)) = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem donorAt39 : goodPair ((277720353814630603, 3154399435)) = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem donorAt38 : goodPair ((277715955768119499, 3154399435)) = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem donorAt37 : goodPair ((277689567489052875, 3154399435)) = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem donorAt36 : goodPair ((277689567220625611, 2885972171)) = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem donorAt35 : goodPair ((277584014372786379, 3154399435)) = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem donorAt34 : goodPair ((277575235459633355, 3154399435)) = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem donorAt33 : goodPair ((277161801907720395, 3154399435)) = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem donorAt32 : goodPair ((275472952047456459, 3154399435)) = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem donorAt31 : goodPair ((273221152233771211, 3154399435)) = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem donorAt30 : goodPair ((265037487189017803, 3155182795)) = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem donorAt29 : goodPair ((263845614441504907, 1012179083)) = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem donorAt28 : goodPair ((263828298743976075, 2622787723)) = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem donorAt27 : goodPair ((263828297133367435, 1012179083)) = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem donorAt26 : goodPair ((263828296596500619, 475312267)) = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem donorAt25 : goodPair ((263757947179667595, 2622787723)) = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem donorAt24 : goodPair ((263757945569058955, 1012179083)) = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem donorAt23 : goodPair ((263757945032200331, 475320459)) = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem donorAt22 : goodPair ((263757945032192139, 475312267)) = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem donorAt21 : goodPair ((259710353351659723, 3154399435)) = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem donorAt20 : goodPair ((255964315900747915, 1819320459)) = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem donorAt19 : goodPair ((255946998592610443, 1819320459)) = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem donorAt18 : goodPair ((241695954842177739, 3154399435)) = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem donorAt17 : goodPair ((205667157823213771, 3154399435)) = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem donorAt16 : goodPair ((205666075491455179, 3154399435)) = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem donorAt15 : goodPair ((133609563785285835, 3154399435)) = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem donorAt14 : goodPair ((133609561671356619, 1040470219)) = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem donorAt13 : goodPair ((129387439134625995, 3154399435)) = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem donorAt12 : goodPair ((129387437828882635, 1848656075)) = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem donorAt11 : goodPair ((129387437020696779, 1040470219)) = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem donorAt10 : goodPair ((129265529477185675, 1848688779)) = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem donorAt9 : goodPair ((129265477937578123, 1848688779)) = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem donorAt8 : goodPair ((129248074730094731, 1848688779)) = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem donorAt7 : goodPair ((129248073921908875, 1040502923)) = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem donorAt6 : goodPair ((129248023190487179, 1848688779)) = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem donorAt5 : goodPair ((129248022382301323, 1040502923)) = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem donorAt4 : goodPair ((129246975218466955, 1848688779)) = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem donorAt3 : goodPair ((129246974410281099, 1040502923)) = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem donorAt2 : goodPair ((120856327111090315, 1850777739)) = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem donorAt1 : goodPair ((120839009802952843, 1850777739)) = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem donorAt0 : goodPair ((120835711268069515, 1850777739)) = true := by decide +kernel
def donors := originals.map Prod.fst
def images0 : List C3Affine.Entry := [(277723652349513931,129265477937578123,44,[(1,2)]),(623497122738643083,277689567220625611,47,[(0,1),(1,2),(3,4)]),(623567422763344011,277689567489052875,47,[(0,1),(1,2),(3,4)]),(696170562154968203,263757945569058955,51,[(0,3),(2,3),(3,4)]),(696170562691835019,263828297133367435,51,[(0,3),(2,3),(3,4)]),(696170564839310475,263845614441504907,51,[(0,3),(2,3),(3,4)]),(1264137467279483019,399455273396256907,55,[(0,2)]),(1264137467310940299,399464052309409931,55,[(0,2)])]
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem transferred0 : images0.all (C3Affine.valid donors) = true := by decide +kernel
def images1 : List C3Affine.Entry := [(1264137468352962699,399472728143347851,55,[(0,2)]),(1264137468384419979,399481507056500875,55,[(0,2)]),(1264172583972028555,1264137468382331019,55,[(0,2)]),(1270892866751996043,255946998592610443,55,[(0,1),(1,2)]),(1270892867825475723,255964315900747915,55,[(0,1),(1,2)]),(1281624032591003787,241695954842177739,54,[(0,2),(1,2),(2,4)]),(1282178186451402891,277715955768119499,42,[(0,2),(1,2),(2,4)]),(1282186707666485451,129387439134625995,54,[(1,2)])]
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem transferred1 : images1.all (C3Affine.valid donors) = true := by decide +kernel
def images2 : List C3Affine.Entry := [(1282186707666518155,273221152233771211,54,[(1,2)]),(1282325246131585227,129387437020696779,54,[(1,2)]),(1408533993966575755,1271455680339943563,55,[(0,2),(1,2),(2,4)]),(1804653107719996555,277720353814630603,43,[(0,3),(2,3)]),(1831315111793706123,1829369938018878603,59,[(0,3),(3,4)]),(2975512885088014475,1831041333366932619,51,[(0,5),(1,2),(2,3),(3,5),(4,5)]),(4642818899481478347,4640848572530574539,47,[(0,2)]),(4722977969674683531,2417066807783624843,55,[(0,2)])]
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem transferred2 : images2.all (C3Affine.valid donors) = true := by decide +kernel
def images3 : List C3Affine.Entry := [(4722977969941021835,2417137159347933323,55,[(0,2)]),(5263409924959143051,265037487189017803,47,[(0,3),(2,3),(3,4)]),(5263409925225481355,280800085884814539,47,[(0,3),(2,3),(3,4)]),(5839878373843960971,1246158185525461131,51,[(0,1),(2,3)]),(5840644748644238475,1282176124867100811,20,[(1,3)]),(5848570011279728779,129246975218466955,45,[(0,1),(1,2),(2,4),(3,4)]),(5875898374769902731,2417066805636157579,55,[(0,2)]),(5876110595709781131,277715955768119499,47,[(0,2),(1,2),(2,4),(3,4)])]
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem transferred3 : images3.all (C3Affine.valid donors) = true := by decide +kernel
def images4 : List C3Affine.Entry := [(5884035858345271435,120835711268069515,46,[(0,2),(2,4),(3,4)]),(5928876968294499531,5270138936387470475,59,[(0,2),(2,4)]),(5930847293131474123,5270138934239995019,59,[(0,2),(2,4)]),(5947599604650647691,277689567489052875,18,[(0,1),(1,3)]),(5947599604768088203,587538763183333515,59,[(0,2),(2,3),(3,4)]),(5947599606798123147,277689567220625611,18,[(0,1),(1,3)]),(5965750190243595467,5270138933703128203,59,[(0,2),(2,4)]),(6344281532126232715,6043846319318266059,18,[(0,1),(1,3)])]
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem transferred4 : images4.all (C3Affine.valid donors) = true := by decide +kernel
def images5 : List C3Affine.Entry := [(6388105728154182795,4856161536016928971,47,[(0,1),(1,2),(3,5),(4,5)]),(6388439016493326475,6352973171575259275,40,[(2,4)]),(6415776176193963147,1246158185525461131,54,[(0,3),(1,4),(2,4),(3,4)]),(6416023564162737291,280800085884814539,44,[(0,1),(1,3),(2,4)]),(6416023566310212747,265037487189017803,44,[(0,1),(1,3),(2,4)]),(6416057651170673803,259710353351659723,52,[(0,1),(1,3),(2,4),(3,4)]),(6416268755255739531,1264137468382331019,41,[(0,1),(2,3)]),(6416268757403206795,1282151798172336267,41,[(0,1),(2,3)])]
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem transferred5 : images5.all (C3Affine.valid donors) = true := by decide +kernel
def images6 : List C3Affine.Entry := [(6416303939627820171,5263417621806875787,10,[(0,4),(1,3)]),(6416303941775295627,5263417621540537483,10,[(0,4),(1,3)]),(6416330330054362251,259710353351659723,55,[(0,3),(2,3)]),(6416336927124128907,6344281532109456523,10,[(0,4),(1,3)]),(6416338937168823435,1804582756155688075,10,[(0,4),(1,3)]),(6416338988708430987,277720353814630603,40,[(0,1),(1,3),(2,4),(3,4)]),(6416339057427907723,1282151798172336267,44,[(0,3),(1,4),(2,4),(3,4)]),(6451489411228279947,2417137159347933323,61,[(0,2),(1,3),(2,4)])]
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem transferred6 : images6.all (C3Affine.valid donors) = true := by decide +kernel
def images7 : List C3Affine.Entry := [(6451489413375755403,2417066807783624843,61,[(0,2),(1,3),(2,4)]),(6451523498236216459,2417066805636157579,61,[(0,2),(1,3),(2,4)]),(7587198886335533195,1822597084065612939,21,[(0,1),(1,4),(2,3),(3,4),(4,5)]),(9252534590957962443,281115456743425227,43,[(0,2),(3,4)]),(9254504915794937035,277724614422188235,45,[(0,2),(1,2),(3,4)]),(9270442491458405515,9267043901016166539,45,[(0,1),(1,2)]),(9270478707432136843,9270408407289995403,63,[(0,3)]),(9279558388435402955,9279556189529587915,49,[])]
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem transferred7 : images7.all (C3Affine.valid donors) = true := by decide +kernel
def images8 : List C3Affine.Entry := [(9334593634253983883,1804582754008220811,34,[(0,2)]),(9334593634553611403,1282165181290430603,20,[(1,3)]),(9334593634819949707,1273758315386544267,20,[(0,3),(1,3)]),(9334593635627352203,1282165180216689803,20,[(1,3)]),(9334595834587693195,1282165180216689803,43,[(0,3),(1,3),(2,3)]),(9334595834650607755,5857822401625113739,20,[(1,3)]),(9334736297261023435,6362225559773168779,20,[(1,3)]),(9342026058545775819,9338676946126786763,34,[(0,4),(2,3),(3,4)])]
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem transferred8 : images8.all (C3Affine.valid donors) = true := by decide +kernel
def images9 : List C3Affine.Entry := [(9409890115908813003,4856161536016928971,62,[(0,3),(1,4),(2,4),(4,5)]),(9414016702099009675,9341937135767306379,63,[(0,3),(2,5)]),(9414016840545644683,9414009142891557003,63,[(0,3),(2,4)]),(9467847554444316875,678139621865197707,51,[(0,2),(1,5),(2,3),(4,5)]),(9467847556558246091,678114331336167563,51,[(0,2),(1,5),(2,3)]),(9479318898008432779,9334593634656633995,29,[(1,2),(2,3)]),(9481806973362262219,7584955882614870155,62,[(0,3),(1,5)]),(9481920083626586315,1822597084065612939,34,[(0,4),(1,5),(2,4),(4,5)])]
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem transferred9 : images9.all (C3Affine.valid donors) = true := by decide +kernel
def images10 : List C3Affine.Entry := [(9482932873269104843,2435080929803554955,34,[(0,3),(2,4)]),(9483045983533428939,1831041333366932619,34,[(0,4),(1,5),(2,4),(4,5)]),(9483045983667384523,9448038755070136523,43,[(2,5),(4,5)]),(9483504600021782667,9339492646033322187,27,[(2,4),(3,5),(4,5)]),(9483606734597550283,9483504600021749963,43,[(2,5),(3,4),(4,5)]),(9483610015936049355,9452084955748520139,51,[(1,3),(2,5),(3,5)]),(9484948534174457995,9484878182073282699,63,[(0,3),(2,4)]),(9484965851482595467,9484878182073290891,63,[(0,3),(2,4)])]
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem transferred10 : images10.all (C3Affine.valid donors) = true := by decide +kernel
def images11 : List C3Affine.Entry := [(9486074296103383179,9341941258935910539,36,[(0,1),(1,3)]),(9486100686395708555,669693036102456459,12,[(0,1),(1,3),(3,5)]),(9622825111227777163,1282165181290430603,43,[(0,3),(1,3),(2,3)]),(9622835814286278795,9334593634390295691,29,[(0,1),(1,2),(2,3)]),(9622842565974868107,1273758315386544267,43,[(1,3),(2,3)]),(9622853269033369739,9334593634656633995,63,[(0,3),(1,2)]),(9629886036942307467,9414009005517615243,63,[(0,3),(2,5)]),(9810840362574454923,1282182583424173195,43,[(0,2),(1,2),(3,4)])]
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem transferred11 : images11.all (C3Affine.valid donors) = true := by decide +kernel
def images12 : List C3Affine.Entry := [(9810910662599155851,1282182584497913995,43,[(0,2),(1,2),(3,4)]),(9827742122760261771,9483504601231835275,63,[(0,2),(1,5),(2,5),(3,5)]),(9827742123280355467,9483504601231802571,63,[(0,2),(1,5),(2,5),(3,5)]),(9837861959262848139,5307575108289987723,62,[(0,3),(1,2),(2,4),(3,4)]),(9837861960273674379,5270138936387470475,62,[(0,3),(1,2),(2,4),(3,4)]),(9837861960290444427,2417137159347933323,12,[(0,4),(1,2),(2,3)]),(9837861960307220619,280800085884814539,20,[(0,1),(1,2),(2,3)]),(9837861960336588939,5272109261224445067,62,[(0,3),(1,2),(2,4),(3,4)])]
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem transferred12 : images12.all (C3Affine.valid donors) = true := by decide +kernel
def images13 : List C3Affine.Entry := [(9837861960338677899,5263417621806875787,62,[(0,3),(1,2),(2,4),(3,4)]),(9837878589376218251,5307575105605645451,62,[(0,3),(1,2),(2,4),(3,4)]),(9837878590387044491,5270138933703128203,62,[(0,3),(1,2),(2,4),(3,4)]),(9837878590449959051,5272109258540102795,62,[(0,3),(1,2),(2,4),(3,4)]),(9837896044123309195,5307575106142512267,62,[(0,3),(1,2),(2,4),(3,4)]),(9837896045134135435,5270138934239995019,62,[(0,3),(1,2),(2,4),(3,4)]),(9837896045197049995,5272109259076969611,62,[(0,3),(1,2),(2,4),(3,4)]),(9837932260315145355,2417066807783624843,12,[(0,4),(1,2),(2,3)])]
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem transferred13 : images13.all (C3Affine.valid donors) = true := by decide +kernel
def images14 : List C3Affine.Entry := [(9837932260331921547,265037487189017803,20,[(0,1),(1,2),(2,3)]),(9837932260363378827,5263417621540537483,62,[(0,3),(1,2),(2,4),(3,4)]),(9845743258831201419,9267184363626582219,34,[(0,2),(2,3)]),(9845743258831209611,9267043763577180363,34,[(0,2),(2,3)]),(9845777343691670667,9267043763577213067,34,[(0,2),(2,3)]),(9845813558637797515,9845743259686576267,48,[(1,2)]),(9845813558855902347,9270548869208360139,36,[(0,2),(1,3),(2,3)]),(9846288754892906635,6344281532157689995,48,[(2,4),(3,4)])]
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem transferred14 : images14.all (C3Affine.valid donors) = true := by decide +kernel
def images15 : List C3Affine.Entry := [(9846306209639997579,1210129388389056651,60,[(0,1),(1,3),(3,4)]),(9846376509664698507,1210129388506497163,60,[(0,1),(1,3),(3,4)]),(9846587684616708235,133609561671356619,56,[(0,2),(2,3),(3,4)]),(9846657984641409163,133609563785285835,56,[(0,2),(2,3),(3,4)]),(9846851567407374475,6043846319318266059,34,[(0,1),(1,2),(2,4),(3,4)]),(9846860363500396683,4640848572530574539,20,[(0,1),(1,3)]),(9846866960570163339,281115456743425227,34,[(0,2),(1,3),(2,3),(3,4)]),(9846868060081791115,1273777762998460555,37,[(0,3),(3,4)])]
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem transferred15 : images15.all (C3Affine.valid donors) = true := by decide +kernel
def images16 : List C3Affine.Entry := [(9846868884715511947,840326383305786507,34,[(0,3),(1,2),(2,3)]),(9846869090873942155,1281905507567714443,49,[(0,2),(1,2),(3,4)]),(9846871341436805259,9279556188722185419,20,[(0,1),(1,3)]),(9846921867432075403,6344281532109456523,48,[(2,4),(3,4)]),(9846930663525097611,4642818897367549131,20,[(0,1),(1,3)]),(9846937260594864267,277724614422188235,36,[(0,2),(2,3),(3,4)]),(9846938360106492043,1282186965364555915,38,[(0,1),(1,3),(3,4)]),(9846939184740212875,277161801907720395,51,[(0,1),(1,2),(3,4)])]
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem transferred16 : images16.all (C3Affine.valid donors) = true := by decide +kernel
def images17 : List C3Affine.Entry := [(9855876203153474763,9279556189412147403,20,[(1,3)]),(9855876203153507467,9279556189529587915,20,[(1,3)]),(9855876204227215563,9279556188338406603,20,[(1,3)]),(9855876204227248267,9279556188455847115,20,[(1,3)]),(9855878403250471115,9279556188455847115,49,[]),(9855913518903083211,9279556188722185419,49,[]),(9855913518903115915,9846869142413549707,38,[(0,3),(1,3)]),(9875025589674755211,9334593634656633995,34,[(0,2)])]
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem transferred17 : images17.all (C3Affine.valid donors) = true := by decide +kernel
def images18 : List C3Affine.Entry := [(9875025589941093515,9479336215316570251,27,[(1,3),(2,3)]),(9881754600566207627,696100211127534731,34,[(0,2),(3,4)]),(9881824952130516107,263757947179667595,51,[(0,3),(2,3),(3,4)]),(9881824952667382923,263828298743976075,51,[(0,3),(2,3),(3,4)]),(9899797518295027851,9483504601229713611,20,[(0,2),(1,5),(2,4),(4,5)]),(9909339149627860107,4722977969538371723,12,[(0,4),(1,2),(2,3)]),(9917220447631750283,696100211127526539,34,[(0,2),(3,4)]),(9917220448168625291,9881754601103074443,34,[(0,2),(3,4)])]
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem transferred18 : images18.all (C3Affine.valid donors) = true := by decide +kernel
def images19 : List C3Affine.Entry := [(9917290799196058763,263757945032192139,51,[(0,3),(2,3),(3,4)]),(9917290799732925579,263828296596500619,51,[(0,3),(2,3),(3,4)]),(9917798653845873803,9270548869208360139,34,[(0,2),(2,3),(3,4)]),(9917798653845881995,9234520209628349643,34,[(0,2),(2,3),(3,4)]),(9917834920549729419,399472728143347851,41,[(0,1),(1,3),(2,3)]),(9917868953870574731,9267184363626582219,36,[(0,2),(1,3),(2,3),(3,4)]),(9981970413874356363,4640848574644503755,20,[(0,1),(1,2),(2,3)]),(9982039683106906251,4640848572530574539,62,[(0,3),(1,2)])]
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem transferred19 : images19.all (C3Affine.valid donors) = true := by decide +kernel
def images20 : List C3Affine.Entry := [(10485959056402956491,4711660643231781003,62,[(0,3),(1,4)]),(10487507305111003275,9267051460158607499,63,[(0,3),(1,2)]),(10487507305142460555,9267051597597560971,18,[(0,1),(1,2),(2,3)]),(10487507306150936715,9334593634819166347,63,[(0,3),(1,2)]),(10487507306184482955,9267043763577213067,63,[(0,3),(1,2)]),(10487507306213851275,9334595833842421899,63,[(0,3),(1,2)]),(10487507306215940235,9267043901016166539,63,[(0,3),(1,2)]),(10487544345948897419,1804582754008220811,29,[(0,1),(1,2),(2,3)])]
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem transferred20 : images20.all (C3Affine.valid donors) = true := by decide +kernel
def images21 : List C3Affine.Entry := [(10487544346011779275,9478429546376384651,63,[(0,3),(1,2)]),(10487544346011811979,9334595833277239435,63,[(0,3),(1,2)]),(10487645688986354891,5272109258540102795,56,[(0,1),(1,2),(2,4)]),(10487645690060095691,5307575105605645451,56,[(0,1),(1,2),(2,4)]),(10487796614137169035,1282182584497913995,20,[(1,3)]),(10487796615147995275,9810840225135501451,63,[(0,3),(1,2),(2,3),(3,4)]),(10487796615210909835,1282182583424173195,20,[(1,3)]),(10487939276844581067,6362242962980652171,20,[(1,3)])]
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem transferred21 : images21.all (C3Affine.valid donors) = true := by decide +kernel
def images22 : List C3Affine.Entry := [(10488208638939776203,5272109259076969611,56,[(0,1),(1,2),(2,4)]),(10488208640013517003,5307575106142512267,56,[(0,1),(1,2),(2,4)]),(10491851320959725771,6388422474426777739,20,[(0,3),(1,3),(2,3)]),(10491853519982981323,6352956627361235083,20,[(0,3),(1,3),(2,3)]),(10492312017227268235,9810888860069310603,22,[(0,3),(1,2),(2,3),(3,5)]),(10494262704583516299,9267043901016166539,18,[(0,1),(1,2),(2,3)]),(10494262705656995979,9270408406597944459,20,[(0,1),(1,3)]),(10494825518171463819,9341885595935360139,20,[(0,1),(1,3)])]
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem transferred22 : images22.all (C3Affine.valid donors) = true := by decide +kernel
def images23 : List C3Affine.Entry := [(10503701875540377803,6362208878120191115,20,[(1,3)]),(10503971237635572939,5272109261224445067,56,[(0,1),(1,2),(2,4)]),(10503971238709313739,5307575108289987723,56,[(0,1),(1,2),(2,4)]),(10559285623078035595,277724614422188235,18,[(0,1),(1,3)]),(10559285623195476107,9236490534465324235,63,[(0,3),(1,2),(3,4)]),(10559285624151515275,281115456743425227,20,[(0,1),(1,2),(2,3)]),(10559285624268955787,9234520209628349643,63,[(0,3),(1,2),(3,4)]),(10566881049280824459,9483504602102124747,18,[(0,1),(1,4),(4,5)])]
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem transferred23 : images23.all (C3Affine.valid donors) = true := by decide +kernel
def images24 : List C3Affine.Entry := [(10631341018210148491,9267051460158574795,63,[(0,3),(1,2)]),(10631341019283628171,9267043763577180363,63,[(0,3),(1,2)]),(10631901770079577227,263828298743976075,12,[(0,4),(1,2),(2,3)]),(10631901770213793931,9881754601103074443,63,[(0,3),(1,2),(2,3),(3,4)]),(10631905893382398091,9881754601103082635,29,[(1,2),(2,3)]),(10631972070104278155,263757947179667595,12,[(0,4),(1,2),(2,3)]),(10631972070238494859,696100211127534731,29,[(1,2),(2,3)]),(10963762829253976203,9342041451708564683,20,[(0,1),(1,3)])]
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem transferred24 : images24.all (C3Affine.valid donors) = true := by decide +kernel
def images25 : List C3Affine.Entry := [(10980650296210146443,9339492646033322187,36,[(0,2),(1,4),(2,5),(4,5)]),(10980684381070607499,9483504600021749963,63,[(0,2),(1,4),(2,4),(3,4),(4,5)]),(10998665862731571339,9267184363626582219,18,[(0,1),(1,2),(2,3)]),(10998665863805051019,9270548869208360139,20,[(0,1),(1,3)]),(10999228676319518859,9338676946126786763,51,[(0,4),(1,3),(2,4)]),(10999787365665382539,9234520209628349643,20,[(0,1),(1,3)]),(10999857665690083467,9236490534465324235,20,[(0,1),(1,3)]),(11052161570408023179,9448038755070136523,63,[(0,2),(1,4),(2,4),(4,5)])]
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem transferred25 : images25.all (C3Affine.valid donors) = true := by decide +kernel
def images26 : List C3Affine.Entry := [(11052724520359347339,9448143086555263179,36,[(0,2),(1,4),(2,5),(4,5)]),(11052741974840099979,9483470395155706059,36,[(0,2),(1,4),(2,5),(4,5)]),(11054687011178071179,9452084955748520139,63,[(0,2),(1,3),(2,3),(3,5),(4,5)]),(11054687062717678731,678139621865197707,12,[(0,1),(1,4),(2,5),(3,5),(4,5)]),(11054687148614927499,9448144168870506699,36,[(0,2),(1,4),(2,5),(4,5)]),(11071020325916688523,5957451075237749899,10,[(0,1),(1,2),(2,4),(3,5),(4,5)]),(11071549190248383627,5957152283892679819,10,[(0,1),(1,2),(2,4),(3,5),(4,5)]),(11568381248453005451,205666075491455179,34,[(0,1),(1,3)])]
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem transferred26 : images26.all (C3Affine.valid donors) = true := by decide +kernel
def images27 : List C3Affine.Entry := [(11568383310037307531,9267051460158574795,34,[(0,1),(1,2),(2,3)]),(11568391006618701963,9267051460158607499,34,[(0,1),(1,2),(2,3)]),(11604410045471969419,10502744269632094347,63,[(0,1),(1,4),(2,3),(3,4)]),(11638187042677248139,4851130173455880395,62,[(0,3),(2,4)]),(11639875892537512075,10999790320602882187,60,[(0,2),(1,3),(2,3),(3,4)]),(11640157367514222731,9846095172126941323,37,[(0,4),(2,3)]),(11640403658118836363,4741073388842537163,62,[(0,1),(1,3)]),(11640403658118844555,4884907101941682379,62,[(0,1),(1,3)])]
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem transferred27 : images27.all (C3Affine.valid donors) = true := by decide +kernel
def images28 : List C3Affine.Entry := [(11640434444444422283,1804582756155688075,34,[(0,2)]),(11640437742979305611,129248023190487179,37,[(0,3),(1,2)]),(11640438567613026443,277575235459633355,34,[(0,3),(2,4)]),(11640438705051979915,9236490534465324235,34,[(0,1),(1,2),(2,3),(3,4)]),(11640438773771456651,587538763183333515,37,[(0,2),(1,3),(2,3),(3,4)]),(11640438825311064203,1282176124867100811,37,[(0,1),(1,4),(2,3),(3,4)]),(11640448531937153163,399455273396256907,41,[(0,2),(1,3)]),(11640474009683144843,4741073386728607947,62,[(0,1),(1,3)])]
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem transferred28 : images28.all (C3Affine.valid donors) = true := by decide +kernel
def images29 : List C3Affine.Entry := [(11932889006860193931,5957144587311285387,10,[(0,2),(2,4),(3,5),(4,5)]),(12116168920386547851,9846354707119124619,41,[]),(12187034659826480267,696100213275001995,34,[(0,2),(3,4)]),(12187105011390788747,263757945032200331,51,[(0,3),(2,3),(3,4)]),(13846206210875868363,1273777762998460555,41,[(0,1),(3,4)]),(13848176535712842955,1282186965364555915,42,[(3,4)]),(13855213409746830539,9279556188455847115,37,[(1,3)]),(13855213409864271051,9855878403250503819,20,[(1,3)])]
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem transferred29 : images29.all (C3Affine.valid donors) = true := by decide +kernel
def images30 : List C3Affine.Entry := [(13855213410130609355,9846869142413549707,20,[(0,3),(1,3)]),(13857183734583805131,9279556188722185419,37,[(1,3)]),(13857183734701245643,9846869142413549707,50,[(0,1)]),(13857183734967583947,9846939442438250635,20,[(0,3),(1,3)]),(13860855914825011403,9845743258613096587,20,[(0,3),(1,3),(2,3)]),(13863094709478507723,6043846319318266059,36,[(1,2),(2,4)]),(13863376201635087563,10999790320602882187,20,[(0,3),(1,3)]),(13863657659431929035,840326383305786507,48,[(0,1),(1,2),(2,3)])]
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem transferred30 : images30.all (C3Affine.valid donors) = true := by decide +kernel
def images31 : List C3Affine.Entry := [(13863939134408639691,1281905507567714443,56,[(0,2),(1,3),(3,4)]),(13864079871896995019,9270408407289995403,20,[(0,3),(1,3)]),(13864079871897027723,9270408407407435915,20,[(0,3),(1,3)]),(13864203017199305931,1210129388389056651,48,[(3,4)]),(13864211813292328139,277689567220625611,37,[(1,2),(2,3),(3,4)]),(13864218410362094795,1282182583424173195,34,[(0,2),(1,3),(3,4)]),(13864219509873722571,5263417621806875787,56,[(0,1),(1,2),(2,4),(3,4)]),(13864220471946396875,9845743259686576267,20,[(0,3),(1,3)])]
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem transferred31 : images31.all (C3Affine.valid donors) = true := by decide +kernel
def images32 : List C3Affine.Entry := [(13864220540665873611,133609561671356619,49,[(0,2),(1,2),(3,4)]),(13865065034315482315,6344281532109456523,60,[(0,3),(1,3),(2,4),(3,4)]),(13865627984268903627,277161801907720395,57,[(1,2),(2,3),(3,4)]),(13866050196733969611,9270478707314696331,20,[(0,3),(1,3)]),(13866050196734002315,9270408407289995403,43,[(0,1)]),(13866173342036280523,1210129388506497163,48,[(3,4)]),(13866182138129302731,277689567489052875,37,[(1,2),(2,3),(3,4)]),(13866188735199069387,1282182584497913995,34,[(0,2),(1,3),(3,4)])]
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem transferred32 : images32.all (C3Affine.valid donors) = true := by decide +kernel
def images33 : List C3Affine.Entry := [(13866189834710697163,5263417621540537483,56,[(0,1),(1,2),(2,4),(3,4)]),(13866190796783371467,9845813559711277195,20,[(0,3),(1,3)]),(13866190865502848203,133609563785285835,49,[(0,2),(1,2),(3,4)]),(13869581639103041739,9845743259686576267,34,[(0,3),(2,3)]),(13878694735071465611,255946998592610443,37,[(2,3)]),(13878702431652860043,399464052309409931,38,[(0,1),(2,3)]),(13878729764824699083,120856327111090315,41,[(0,1)]),(13878729764824731787,120839009802952843,41,[(0,1)])]
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem transferred33 : images33.all (C3Affine.valid donors) = true := by decide +kernel
def images34 : List C3Affine.Entry := [(13878737461406093515,129265529477185675,42,[]),(13878737461406126219,129248074730094731,42,[]),(13882085628932310155,255964315900747915,37,[(1,2),(2,3)]),(13882119713792771211,399481507056500875,38,[(0,2),(1,2),(2,3)]),(13915712800081342667,1759248721662755979,34,[(0,4),(1,5),(2,4),(4,5)]),(13915714999104598219,1831288723514639499,34,[(0,4),(1,5),(2,4),(4,5)]),(13917050218254480523,13864945410885603467,63,[(1,4),(2,3),(3,4)]),(13917050218388697227,13862975086048628875,63,[(1,4),(2,3),(3,4)])]
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem transferred34 : images34.all (C3Affine.valid donors) = true := by decide +kernel
def images35 : List C3Affine.Entry := [(13917050218791347339,13864937714304209035,63,[(1,4),(2,3),(3,4)]),(13917050218925564043,13862967389467234443,63,[(1,4),(2,3),(3,4)]),(13917683262239822027,5957165355308729483,22,[(0,1),(2,3),(3,5)]),(13917685461263077579,5957165355426169995,22,[(0,1),(2,3),(3,5)]),(13928265237291648139,129246975218466955,20,[(1,3)]),(13928265237557986443,120835711268069515,20,[(0,3),(1,3)]),(13934994248719192203,120835711268069515,43,[(0,1),(2,4)]),(13934994248719975563,9341885596744851595,20,[(0,3),(1,3)])]
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem transferred35 : images35.all (C3Affine.valid donors) = true := by decide +kernel
def images36 : List C3Affine.Entry := [(13934996447742447755,129246975218466955,43,[(2,4)]),(13935022784481906827,13917050218690683019,20,[(0,3),(1,3),(2,3)]),(13935134711061180619,6388439018640801931,20,[(0,3),(1,3),(2,3)]),(13935134711329607883,6352973171575259275,60,[(0,3),(1,3),(2,4),(3,4)]),(13935134711330391243,6344281532157689995,60,[(0,3),(1,3),(2,4),(3,4)]),(13935136910084436171,6352973171575259275,20,[(0,3),(1,3),(2,3)]),(13935136910352863435,6352973169427783819,20,[(0,3),(1,3),(2,3)]),(13935163247092322507,6362225559773168779,60,[(0,3),(1,3),(2,4)])]
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem transferred36 : images36.all (C3Affine.valid donors) = true := by decide +kernel
def images37 : List C3Affine.Entry := [(13935416185772593355,5957144587311285387,38,[(0,1),(2,3),(3,5),(4,5)]),(13935418384795848907,5957152283892679819,38,[(0,1),(2,3),(3,5),(4,5)]),(13935713054446601419,9810840225135501451,20,[(0,3),(1,3)]),(13938230867354731723,9846095172126941323,20,[(0,3),(1,3)]),(13938237533143975115,587538763183333515,20,[(0,3),(1,3)]),(13946246667634516107,129248022382301323,18,[(0,1),(1,2),(2,3)]),(13946246667897720971,5846532633413329035,20,[(0,3),(1,3),(2,3)]),(13946279635501502603,5846532633413329035,41,[(0,1),(2,3)])]
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem transferred37 : images37.all (C3Affine.valid donors) = true := by decide +kernel
def images38 : List C3Affine.Entry := [(13946279635637814411,399464052309409931,27,[(0,3),(1,3),(2,3)]),(13946279635801130123,129248074730094731,20,[(1,3)]),(13946279635904152715,255946998592610443,27,[(1,3),(2,3)]),(13946279636067468427,120839009802952843,20,[(0,3),(1,3)]),(13946314819739366539,5307575105605645451,10,[(0,4),(1,3)]),(13946314819873583243,10487647889083351243,37,[(1,4),(2,3),(3,4)]),(13946314820009895051,5307575108289987723,10,[(0,4),(1,3)]),(13946314820144111755,10503973437732569291,37,[(1,4),(2,3),(3,4)])]
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem transferred38 : images38.all (C3Affine.valid donors) = true := by decide +kernel
def images39 : List C3Affine.Entry := [(13946314820175569035,4711660643231781003,18,[(0,1),(1,2),(2,3)]),(13946314820276233355,5307575106142512267,10,[(0,4),(1,3)]),(13946314820410450059,10488210839036772555,37,[(1,4),(2,3),(3,4)]),(13946323426853827723,696100210590659723,10,[(0,4),(1,3)]),(13946323426988044427,263757945569058955,27,[(1,3)]),(13946323427124356235,696100213275001995,10,[(0,4),(1,3)]),(13946323427258572939,263757945032200331,27,[(1,3)]),(13946323427290030219,13864945410885603467,18,[(0,1),(1,2),(2,3)])]
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem transferred39 : images39.all (C3Affine.valid donors) = true := by decide +kernel
def images40 : List C3Affine.Entry := [(13946323427390694539,696100211127526539,10,[(0,4),(1,3)]),(13946323427524911243,263757945032192139,27,[(1,3)]),(13946323478393435275,263757945569058955,48,[(0,1),(1,3),(2,4)]),(13946323478527651979,9484878182610149515,27,[(1,3)]),(13946323478663963787,263845614441504907,48,[(0,1),(1,3),(2,4)]),(13946323478798180491,9484878182073290891,27,[(1,3)]),(13946323478829637771,13862975086048628875,18,[(0,1),(1,2),(2,3)]),(13946323478930302091,263828297133367435,48,[(0,1),(1,3),(2,4)])]
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem transferred40 : images40.all (C3Affine.valid donors) = true := by decide +kernel
def images41 : List C3Affine.Entry := [(13946323479064518795,9484878182073282699,27,[(1,3)]),(13946561127957709963,1282186965364555915,20,[(1,3)]),(13946561128224048267,1273777762998460555,20,[(0,3),(1,3)]),(13946842585754551435,129265529477185675,20,[(1,3)]),(13946842586020889739,120856327111090315,20,[(0,3),(1,3)]),(13951075431530913995,9483504601231835275,43,[(2,4),(3,5)]),(13951075431533002955,9414009142891557003,48,[(0,5),(1,5)]),(13951075431533035659,9414009143964250251,27,[(0,3),(1,3),(2,4),(3,5)])]
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem transferred41 : images41.all (C3Affine.valid donors) = true := by decide +kernel
def images42 : List C3Affine.Entry := [(13951076531044630731,9846354707119124619,48,[(0,5),(1,5)]),(13951076531044663435,9846354708191817867,25,[(0,5),(1,5)]),(13951093985791721675,12116168919313854603,25,[(0,5),(1,5)]),(13951093985791754379,9846354707119124619,25,[(0,5),(1,5)]),(13953078826294883467,696100211127526539,48,[(0,2),(1,3),(2,4),(3,4)]),(13953078826429100171,263828297133367435,27,[(1,3)]),(13953078826731085963,13864937714304209035,18,[(0,1),(1,2),(2,3)]),(13953078826831750283,9917220448168617099,10,[(0,4),(1,3)])]
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem transferred42 : images42.all (C3Affine.valid donors) = true := by decide +kernel
def images43 : List C3Affine.Entry := [(13953078826965966987,263828296596500619,27,[(1,3)]),(13953078877834491019,263757945032192139,48,[(0,1),(1,3),(2,4)]),(13953078877968707723,9484878182073282699,48,[(0,1),(1,3),(2,4)]),(13953078878270693515,13862967389467234443,18,[(0,1),(1,2),(2,3)]),(13953078878371357835,263828296596500619,48,[(0,1),(1,3),(2,4)]),(13953078878505574539,9484948533637591179,27,[(1,3)]),(13953562818269725835,1271455680339943563,20,[(0,3),(1,3)]),(13953597933922337931,1273426005176918155,20,[(0,3),(1,3)])]
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem transferred43 : images43.all (C3Affine.valid donors) = true := by decide +kernel
def images44 : List C3Affine.Entry := [(13953613327085126795,1237960158111375499,20,[(0,3),(1,3)]),(13953623154190499979,9827741985877053579,45,[(0,1),(1,2)]),(13953627277359071435,9414009005517615243,36,[(0,3),(1,3)]),(13953627277359104139,9341937135767306379,27,[(0,1),(2,5)]),(13989666089487085707,13935416203202818251,36,[(1,4),(2,5)]),(13991636414324060299,13937667985836634315,36,[(1,4),(2,5)]),(14007469381764010187,5957144587311285387,62,[(0,4),(1,4),(2,3),(4,5)]),(14007469398943617227,5957165355308729483,62,[(0,4),(1,4),(2,3)])]
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem transferred44 : images44.all (C3Affine.valid donors) = true := by decide +kernel
def images45 : List C3Affine.Entry := [(14007475978833776843,5957451075237749899,48,[(0,1),(3,4)]),(14018024985417011339,13946246667869397131,62,[(1,3)]),(14018024985570091147,4741073388842537163,18,[(0,1),(1,3)]),(14018024985687531659,13946246667332530315,37,[]),(14018032681998397579,13946246667869397131,27,[(1,3)]),(14018032681998405771,13946246667603058827,27,[(1,3)]),(14018032682151485579,4884907101941682379,18,[(0,1),(1,3)]),(14018032682268926091,13946246667332538507,27,[(1,3)])]
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem transferred45 : images45.all (C3Affine.valid donors) = true := by decide +kernel
def images46 : List C3Affine.Entry := [(14018032682535264395,13946246667332530315,27,[(1,3)]),(14018050136898576523,277724683141664971,18,[(0,1),(1,3)]),(14018050137016017035,4884907101941682379,37,[(0,3)]),(14018050137282355339,4741073388842537163,37,[(0,3)]),(14018059070277472395,129248022382301323,37,[(0,3),(1,2)]),(14024805536723411083,4741073386728607947,37,[(0,3)]),(14025694886441037963,9483504601231835275,45,[(0,1),(1,5),(2,4),(3,5)]),(14025702583022432395,9483504601231802571,45,[(0,1),(1,5),(2,4),(3,5)])]
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem transferred46 : images46.all (C3Affine.valid donors) = true := by decide +kernel
def images47 : List C3Affine.Entry := [(14057577305035010251,1822597084097070219,34,[(0,4),(1,5),(2,4),(4,5)]),(14059715977404502219,1822597084097070219,25,[(0,1),(1,4),(2,4),(4,5)]),(14059829104848433355,1829352483538125963,25,[(0,1),(1,5),(2,5)]),(14059830187163676875,1829369938018878603,25,[(0,3),(1,5),(2,3),(3,5)]),(14061519174362222795,1831340262855853195,25,[(0,5),(1,3),(2,5)]),(14061661013476135115,14061518092030464203,62,[(1,5),(4,5)]),(14063691809338732683,13937670184859889867,36,[(1,4),(2,5)]),(14078293547093905547,13920146443249950859,20,[(0,3),(1,3),(2,3),(3,5)])]
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem transferred47 : images47.all (C3Affine.valid donors) = true := by decide +kernel
def images48 : List C3Affine.Entry := [(14078407672964862155,6352128744547983499,20,[(0,3),(1,3),(2,3),(3,5)]),(14079392835383349451,13991644110905454731,63,[(1,3),(3,5),(4,5)]),(14079392835383373963,13937670184859889867,27,[(2,4),(3,5),(4,5)]),(14079392835383382155,13937667985836634315,27,[(2,4),(3,5),(4,5)]),(14079392837463724235,678114331336167563,48,[(0,5),(1,2),(2,3),(3,5),(4,5)]),(14079393952325202123,14061731380072853643,36,[(1,4),(2,5)]),(14079393954188513483,14061518092030464203,56,[(1,2),(2,5)]),(14079427951035961547,13989673786068480139,63,[(1,3),(3,5),(4,5)])]
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem transferred48 : images48.all (C3Affine.valid donors) = true := by decide +kernel
def images49 : List C3Affine.Entry := [(14079427951035994251,13935416203202818251,27,[(2,4),(3,5),(4,5)]),(14079427953116336331,9899234568377258123,45,[(0,3),(1,4),(2,5)]),(14079524776778682571,5957152283892679819,62,[(0,4),(1,4),(2,3),(4,5)]),(14079524793958289611,5957165355426169995,62,[(0,4),(1,4),(2,3)]),(14079529174825193675,5957451075237749899,20,[(0,4),(1,4),(2,5),(3,4)]),(14079530291767046347,13989673786068480139,36,[(1,4),(2,5)]),(14079533572737487051,4856161536016928971,36,[(1,4),(2,5)]),(14079533572804595915,678139621865197707,48,[(0,5),(1,2),(2,3),(3,5)])]
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem transferred49 : images49.all (C3Affine.valid donors) = true := by decide +kernel
def images50 : List C3Affine.Entry := [(14079533572838150347,13991644110905454731,51,[(1,3),(2,5),(3,5)]),(14079533572871442635,1831340262855853195,56,[(0,2),(1,3),(3,4)]),(14079533573105545419,13937670184859889867,51,[(1,4),(2,4),(3,4)]),(14079533573373972683,13937667985836634315,51,[(1,4),(2,4),(3,4)]),(14079675411985354955,14061379555679293643,36,[(1,4),(2,5)]),(14079813948336525515,14061518092030464203,36,[(1,4),(2,5)]),(14081644637277147339,9452084957862449355,36,[(1,4),(2,5)]),(14081679752929759435,678114331336167563,45,[(0,3),(1,4),(2,5)])]
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem transferred50 : images50.all (C3Affine.valid donors) = true := by decide +kernel
def images51 : List C3Affine.Entry := [(14081782074400862411,13991644110905454731,36,[(1,4),(2,5)]),(14081785372618019019,9452084955748520139,36,[(1,4),(2,5)]),(14090080380431675531,14018024985953869963,27,[(1,3)]),(14090080380431683723,13946246667332530315,62,[(1,3)]),(14090080380702204043,13946246667869397131,37,[]),(14090080380968542347,14018024985417003147,27,[(1,3)]),(14095156396269269195,1831340262855853195,34,[(0,4),(1,5),(2,4),(4,5)]),(14095156413448876235,1829369938018878603,34,[(0,4),(1,5),(2,4),(4,5)])]
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem transferred51 : images51.all (C3Affine.valid donors) = true := by decide +kernel
def images52 : List C3Affine.Entry := [(14095181822356115659,1831288723514639499,25,[(0,1),(1,4),(2,4),(3,5),(4,5)]),(14095181822356148363,1759248721662755979,25,[(0,1),(1,4),(2,4),(3,5),(4,5)]),(14095181839535722699,5957165355426169995,43,[(0,3),(1,3),(2,4),(3,5),(4,5)]),(14095181839535755403,5957165355308729483,43,[(0,3),(1,3),(2,4),(3,5),(4,5)]),(14095190619589992651,9483504601231802571,43,[(2,4),(3,5)]),(14095190619592081611,9414016839472951435,27,[(0,3),(1,3),(2,4),(3,5)]),(14095190619592114315,9414009142891557003,27,[(0,3),(1,3),(2,4),(3,5)]),(14096282725523959947,10488210839036772555,42,[(1,4),(2,4)])]
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem transferred52 : images52.all (C3Affine.valid donors) = true := by decide +kernel
def images53 : List C3Affine.Entry := [(14096282725523968139,10503973437732569291,42,[(1,4),(2,4)]),(14096282726060826763,10487647889083351243,42,[(1,4),(2,4)]),(14096634277187072139,13862967389467234443,48,[(1,4),(2,4)]),(14096634277723938955,13862975086048628875,48,[(1,4),(2,4)]),(14413519180671272075,10503973437732569291,20,[(1,3)]),(14413535810784642187,10487647889083351243,20,[(1,3)]),(14413553265531733131,10488210839036772555,20,[(1,3)]),(14421453376519976075,6362208878120191115,48,[(2,4),(3,4)])]
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem transferred53 : images53.all (C3Affine.valid donors) = true := by decide +kernel
def images54 : List C3Affine.Entry := [(14421453376838738059,6362225559773168779,48,[(2,4),(3,4)]),(14421453377056842891,6362242962980652171,48,[(2,4),(3,4)]),(14423348952064893067,4741073386728607947,18,[(0,1),(1,2),(2,3)]),(14431533424561898699,9279556189529587915,37,[(1,3)]),(14431533424561931403,9279558388552843467,20,[(1,3)]),(14432668395439703179,129387437828882635,20,[(1,3)]),(14439428003764424843,9414009005517615243,48,[(0,3),(1,3),(2,5),(3,5)]),(14439428004300247179,9341937135767306379,43,[(0,2),(1,2)])]
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem transferred54 : images54.all (C3Affine.valid donors) = true := by decide +kernel
def images55 : List C3Affine.Entry := [(14484503771303163019,5270138933703128203,10,[(0,4),(1,3)]),(14484503771573691531,5270138936387470475,10,[(0,4),(1,3)]),(14484503771840029835,5270138934239995019,10,[(0,4),(1,3)]),(14486711590922273931,399481507056500875,27,[(0,3),(1,3),(2,3)]),(14486711591188612235,255964315900747915,27,[(1,3),(2,3)]),(14486746775023826059,5272109258540102795,10,[(0,4),(1,3)]),(14486746775294354571,5272109261224445067,10,[(0,4),(1,3)]),(14486746775560692875,5272109259076969611,10,[(0,4),(1,3)])]
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem transferred55 : images55.all (C3Affine.valid donors) = true := by decide +kernel
def images56 : List C3Affine.Entry := [(14492948020604482699,13864945410885603467,51,[(0,4),(1,4),(2,4)]),(14492948021141349515,13864937714304209035,51,[(0,4),(1,4),(2,4)]),(14493229495581193355,6388422474426777739,38,[(0,2),(1,4),(3,4)]),(14493229496118060171,6352956627361235083,38,[(0,2),(1,4),(3,4)]),(14493440601813726347,1237960158111375499,41,[(0,1),(2,4),(3,4)]),(14493440602350593163,1273426005176918155,41,[(0,1),(2,4),(3,4)]),(14493440602350601355,1271455680339943563,41,[(0,1),(2,4),(3,4)]),(14493502174464881803,6388422474426777739,62,[(0,2),(1,2),(2,4)])]
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem transferred56 : images56.all (C3Affine.valid donors) = true := by decide +kernel
def images57 : List C3Affine.Entry := [(14493502175001748619,6352956627361235083,62,[(0,2),(1,2),(2,4)]),(14493508771534648459,6362208878120191115,34,[(0,4),(1,3),(2,4),(3,4)]),(14493508772071515275,6362242962980652171,34,[(0,4),(1,3),(2,4),(3,4)]),(14493510695679997067,5937441081556758731,36,[(1,4)]),(14493510696216863883,5937448778138153163,36,[(1,4)]),(14493510781579342987,696100211127534731,48,[(0,2),(1,3),(2,4),(3,4)]),(14493510782116209803,9881754601103074443,10,[(0,4),(1,3)]),(14493510833118950539,263757947179667595,48,[(0,1),(1,3),(2,4)])]
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem transferred57 : images57.all (C3Affine.valid donors) = true := by decide +kernel
def images58 : List C3Affine.Entry := [(14493510833655817355,263828298743976075,48,[(0,1),(1,3),(2,4)]),(14493510901838427275,1237960158111375499,56,[(0,3),(1,4),(2,3)]),(14493510902375294091,1273426005176918155,56,[(0,3),(1,4),(2,3)]),(14493527188891280523,14493509871046276235,41,[(0,3),(1,3),(3,4)]),(14494073645631321227,6513338881761374411,36,[(1,4),(2,5)]),(14510920586264629387,13935416203202818251,34,[(0,3),(1,4),(2,4),(3,4)]),(14510920586800451723,13989673786068480139,48,[(0,3),(1,3),(2,5),(3,5)]),(15026856453429567627,129265477937578123,56,[(0,1),(1,2),(2,3)])]
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem transferred58 : images58.all (C3Affine.valid donors) = true := by decide +kernel
def images59 : List C3Affine.Entry := [(15026856453461024907,129265529477185675,56,[(0,1),(1,2),(2,3)]),(15026856453547008139,129248023190487179,56,[(0,1),(1,2),(2,3)]),(15026856453578465419,129248074730094731,56,[(0,1),(1,2),(2,3)]),(15027135729383022731,205666075491455179,18,[(0,1),(1,3)]),(15027135729414480011,9267051460158574795,18,[(0,1),(1,2),(2,3)]),(15027135729500463243,11568388945034399883,27,[(1,3)]),(15027135729531920523,9267051460158607499,18,[(0,1),(1,2),(2,3)]),(15027425038409188491,129387439134625995,36,[(1,2),(2,3)])]
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem transferred59 : images59.all (C3Affine.valid donors) = true := by decide +kernel
def images60 : List C3Affine.Entry := [(15027425038526629003,273221152233771211,36,[(1,2),(2,3)]),(15027432734990582923,9478429546376384651,45,[(0,1),(1,2),(2,3)]),(15027432735108023435,9334595833277239435,45,[(0,1),(1,2),(2,3)]),(15033611852902080651,120856327111090315,56,[(0,2),(2,3)]),(15033611853019521163,120839009802952843,56,[(0,2),(2,3)]),(15033891128855535755,9267043763577180363,18,[(0,1),(1,2),(2,3)]),(15033891128972976267,9267043763577213067,18,[(0,1),(1,2),(2,3)]),(15061491207290012811,9334595833842421899,45,[(0,1),(1,2),(2,3)])]
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem transferred60 : images60.all (C3Affine.valid donors) = true := by decide +kernel
def images61 : List C3Affine.Entry := [(15063453835545592971,1282184783521169547,20,[(1,3)]),(15069902471244849291,9334595833842421899,18,[(0,1),(1,2),(2,3)]),(15070042933850042571,6344281532157689995,20,[(0,3),(1,3),(2,3)]),(15071865099500429451,129246974410281099,18,[(0,1),(1,2),(2,3)]),(15072576208625496267,14063972184803554443,36,[(1,4),(2,5)]),(15097230832750871691,1282151798172336267,20,[(1,3)]),(15097511208215954571,1264137468382331019,20,[(1,3)]),(15098356732494398603,1282165181290430603,60,[(0,2),(1,3)])]
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem transferred61 : images61.all (C3Affine.valid donors) = true := by decide +kernel
def images62 : List C3Affine.Entry := [(15098356732657714315,1282169390358380683,20,[(1,3)]),(15098886697233195147,129248022382301323,56,[(0,1),(1,2),(2,3)]),(15098886697264652427,129248073921908875,18,[(0,1),(1,2),(2,3)]),(15098919665267950731,399455273396256907,27,[(0,3),(1,3),(2,3)]),(15098919665431266443,129248023190487179,20,[(1,3)]),(15099447448192468107,1279935182730739851,20,[(1,3)]),(15099456106846536843,10502744269632094347,20,[(1,3)]),(15099480433541301387,1246158185525461131,20,[(1,3)])]
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem transferred62 : images62.all (C3Affine.valid donors) = true := by decide +kernel
def images63 : List C3Affine.Entry := [(15099481533052929163,1264172584034943115,20,[(1,3)]),(15099482357686617291,1210129388389056651,20,[(1,3)]),(15099482357686649995,1210129388506497163,20,[(1,3)]),(15099482495125603467,241695954842177739,51,[(0,2),(1,2),(2,4),(3,4)]),(15099482563845080203,1281905507567714443,20,[(1,3)]),(15099482615384687755,129265477937578123,20,[(1,3)]),(15105085743822053515,13928265237557203083,18,[(0,1),(1,2),(2,3)]),(15105089042356936843,13946279636066685067,18,[(0,1),(1,2),(2,3)])]
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem transferred63 : images63.all (C3Affine.valid donors) = true := by decide +kernel
def images64 : List C3Affine.Entry := [(15105368318310391947,9334593634819166347,18,[(0,1),(1,2),(2,3)]),(15132972519649484939,277575235459633355,18,[(0,1),(1,3)]),(15132972519766925451,11640447346526179467,27,[(1,3)]),(15134942844486459531,277584014372786379,18,[(0,1),(1,3)]),(15134942844603900043,277575235459633355,45,[(0,1),(1,3),(2,4)]),(15142513119360763019,2435080929803554955,36,[(1,4),(2,5),(3,4),(4,5)]),(15142520815942157451,9482941652182257867,18,[(0,1),(1,4),(3,4),(4,5)]),(15142798719768096971,5288153057468658827,10,[(0,1),(1,3),(2,5),(3,4)])]
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem transferred64 : images64.all (C3Affine.valid donors) = true := by decide +kernel
def images65 : List C3Affine.Entry := [(15142806416349491403,5288153058005525643,10,[(0,1),(1,3),(2,5),(3,4)]),(15144483444197737611,2435089708716707979,27,[(1,4),(3,4),(4,5)]),(15144491140779132043,2435080929803554955,27,[(1,4),(3,4),(4,5)]),(15168719841691738251,277715955768119499,18,[(0,1),(1,3)]),(15168719841809178763,1282176124867100811,42,[(0,3),(1,4),(2,4)]),(15170408691552002187,277720353814630603,18,[(0,1),(1,3)]),(15170408691669442699,1804582756155688075,60,[(0,2),(1,3)]),(15170946352737984651,129387439134625995,18,[(0,1),(1,3)])]
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem transferred65 : images65.all (C3Affine.valid donors) = true := by decide +kernel
def images66 : List C3Affine.Entry := [(15170946352855425163,9478429546376384651,27,[(1,3)]),(15170954049319379083,273221152233771211,18,[(0,1),(1,3)]),(15170954049436819595,9334595833277239435,27,[(1,3)]),(15170962845412401291,133609563785285835,18,[(0,1),(1,3)]),(15170962845529841803,9846095172126941323,50,[(0,4),(1,3),(2,3)]),(15170967243442136203,840326383305786507,10,[(0,4),(1,3)]),(15170967243442144395,9810840225135501451,34,[(0,2),(2,3),(3,4)]),(15170967243458912395,277161801907720395,18,[(0,1),(1,3)])]
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem transferred66 : images66.all (C3Affine.valid donors) = true := by decide +kernel
def images67 : List C3Affine.Entry := [(15170967243576352907,10999790320602882187,34,[(0,2),(2,3),(3,4)]),(15170969442482167947,205667157823213771,18,[(0,1),(1,3)]),(15170969442599608459,205666075491455179,57,[(0,3)]),(15170971366627516555,241695954842177739,18,[(0,1),(1,3)]),(15170971366744957067,10502744269632094347,48,[(0,3),(1,4),(2,4)]),(15170971486886600843,4851130173455880395,18,[(0,1),(1,3)]),(15170971572785946763,259710353351659723,18,[(0,1),(1,3)]),(15170971572903387275,2417066805636157579,27,[(1,3)])]
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem transferred67 : images67.all (C3Affine.valid donors) = true := by decide +kernel
def images68 : List C3Affine.Entry := [(15170971624325554315,275472952047456459,18,[(0,1),(1,3)]),(15170971624442994827,4851130173455880395,49,[(0,1),(1,3),(2,4)]),(15170976176974120075,9334593635564437643,27,[(0,3),(1,3),(2,3)]),(15171505041961960587,3009298661206446219,36,[(1,4),(2,5),(3,4),(4,5)]),(15171505041964057739,7584955882614870155,36,[(1,4),(2,5),(3,4),(4,5)]),(15171512738543355019,7584955882614870155,49,[(1,3),(2,5),(4,5)]),(15171512738545452171,14057464194770686155,45,[(0,1),(1,4),(2,5),(3,4),(4,5)]),(15178260441405113483,1822597084065612939,37,[(0,4),(1,2),(3,4)])]
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem transferred68 : images68.all (C3Affine.valid donors) = true := by decide +kernel
def images69 : List C3Affine.Entry := [(15178268137986507915,1822597084097070219,37,[(0,4),(1,2),(3,4)]),(15178285592349820043,1759248721662755979,37,[(0,4),(1,2)]),(15178285592467260555,1831288723514639499,37,[(0,4),(1,2)]),(15178541916377629835,1831041333366932619,48,[(0,3),(1,5),(2,5)]),(15178549612959024267,9448038755070136523,45,[(0,1),(1,4),(2,5),(3,4),(4,5)]),(15178567067322336395,9339492646033322187,34,[(0,1),(1,4)]),(15178567067439776907,9483504600021749963,45,[(0,1),(1,4),(2,5),(3,4),(4,5)]),(15214301058406052043,14079675409837896843,27,[(1,3),(2,5),(3,4)])]
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem transferred69 : images69.all (C3Affine.valid donors) = true := by decide +kernel
def images70 : List C3Affine.Entry := [(15214439596871151819,14079673210848195723,36,[(1,4),(2,5)]),(15240197031146594443,5846532633413329035,62,[(0,3),(1,3),(2,3)]),(15242448693521326219,1804582754008220811,60,[(0,2),(1,3)]),(15242470821058626699,1282165180216689803,60,[(0,2),(1,3)]),(15565894365438067851,10487647768824266955,20,[(1,3)]),(15566439585766491275,4711660643231781003,56,[(0,1),(1,4),(3,4)]),(15567856993693648011,129387437020696779,36,[(1,2),(2,3)]),(15574305629392904331,9334736296452837579,18,[(0,1),(1,2),(2,3)])]
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem transferred70 : images70.all (C3Affine.valid donors) = true := by decide +kernel
def images71 : List C3Affine.Entry := [(15574322946701041803,9338676946126786763,18,[(0,1),(1,2),(2,3)]),(15576268257648484491,129387437020696779,18,[(0,1),(1,2),(2,3)]),(15576285781115052171,133609561671356619,18,[(0,1),(1,2),(2,3)]),(15636826059523277963,9334593634819166347,34,[(0,2)]),(15637388992296830091,1264137468319416459,27,[(0,3),(1,3),(2,3)]),(15638788687778858123,1273758315386544267,60,[(0,3),(1,2),(2,3)]),(15639351620552410251,399472728143347851,27,[(0,3),(1,3),(2,3)]),(15718696519972712651,5288716007419982987,10,[(0,1),(1,3),(2,5),(3,4)])]
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem transferred71 : images71.all (C3Affine.valid donors) = true := by decide +kernel
def images72 : List C3Affine.Entry := [(16213844264085672075,15170971487004041355,27,[(1,3)]),(16222893038489613451,696100213275001995,48,[(0,2),(1,3),(2,4),(3,4)]),(16222893038623830155,263845614441504907,27,[(1,3)]),(16222893090029221003,263757945032200331,48,[(0,1),(1,3),(2,4)]),(16222893090163437707,9484878182073290891,48,[(0,1),(1,3),(2,4)])]
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem transferred72 : images72.all (C3Affine.valid donors) = true := by decide +kernel
def imgs := images0 ++ images1 ++ images2 ++ images3 ++ images4 ++ images5 ++ images6 ++ images7 ++ images8 ++ images9 ++ images10 ++ images11 ++ images12 ++ images13 ++ images14 ++ images15 ++ images16 ++ images17 ++ images18 ++ images19 ++ images20 ++ images21 ++ images22 ++ images23 ++ images24 ++ images25 ++ images26 ++ images27 ++ images28 ++ images29 ++ images30 ++ images31 ++ images32 ++ images33 ++ images34 ++ images35 ++ images36 ++ images37 ++ images38 ++ images39 ++ images40 ++ images41 ++ images42 ++ images43 ++ images44 ++ images45 ++ images46 ++ images47 ++ images48 ++ images49 ++ images50 ++ images51 ++ images52 ++ images53 ++ images54 ++ images55 ++ images56 ++ images57 ++ images58 ++ images59 ++ images60 ++ images61 ++ images62 ++ images63 ++ images64 ++ images65 ++ images66 ++ images67 ++ images68 ++ images69 ++ images70 ++ images71 ++ images72
def available := donors ++ imgs.map Prod.fst
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem imgsOK : imgs.all (C3Affine.valid donors) = true := by
  simp only [imgs,List.all_append,Bool.and_self,transferred0,transferred1,transferred2,transferred3,transferred4,transferred5,transferred6,transferred7,transferred8,transferred9,transferred10,transferred11,transferred12,transferred13,transferred14,transferred15,transferred16,transferred17,transferred18,transferred19,transferred20,transferred21,transferred22,transferred23,transferred24,transferred25,transferred26,transferred27,transferred28,transferred29,transferred30,transferred31,transferred32,transferred33,transferred34,transferred35,transferred36,transferred37,transferred38,transferred39,transferred40,transferred41,transferred42,transferred43,transferred44,transferred45,transferred46,transferred47,transferred48,transferred49,transferred50,transferred51,transferred52,transferred53,transferred54,transferred55,transferred56,transferred57,transferred58,transferred59,transferred60,transferred61,transferred62,transferred63,transferred64,transferred65,transferred66,transferred67,transferred68,transferred69,transferred70,transferred71,transferred72]
def hits := bundle.flatMap Prod.snd
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem route0 : ((hits.drop 0).take 70).all available.contains = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem route1 : ((hits.drop 70).take 70).all available.contains = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem route2 : ((hits.drop 140).take 70).all available.contains = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem route3 : ((hits.drop 210).take 70).all available.contains = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem route4 : ((hits.drop 280).take 70).all available.contains = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem route5 : ((hits.drop 350).take 70).all available.contains = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem route6 : ((hits.drop 420).take 70).all available.contains = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem route7 : (hits.drop 490).all available.contains = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem linked : (bundle.flatMap Prod.snd).all available.contains = true := by
  change hits.all available.contains = true
  have cut (n : Nat) (xs : List Nat) (a : (xs.take n).all available.contains = true)
      (b : (xs.drop n).all available.contains = true) : xs.all available.contains = true := by
    rw [← List.take_append_drop n xs,List.all_append,a,b]; rfl
  apply cut 70
  · simpa only [List.drop_drop,List.drop_zero] using route0
  apply cut 70
  · simpa only [List.drop_drop,List.drop_zero] using route1
  apply cut 70
  · simpa only [List.drop_drop,List.drop_zero] using route2
  apply cut 70
  · simpa only [List.drop_drop,List.drop_zero] using route3
  apply cut 70
  · simpa only [List.drop_drop,List.drop_zero] using route4
  apply cut 70
  · simpa only [List.drop_drop,List.drop_zero] using route5
  apply cut 70
  · simpa only [List.drop_drop,List.drop_zero] using route6
  simpa only [List.drop_drop] using route7
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem checkedBlock  : Needs 0 := by
  have cert : bundle.all pass = true :=
    (coverAtStep coverAt0 (coverAtStep coverAt1 (coverAtStep coverAt2 (coverAtStep coverAt3 (coverAtStep coverAt4 (coverAtStep coverAt5 (coverAtStep coverAt6 (coverAtStep coverAt7 (coverAtStep coverAt8 (coverAtStep coverAt9 (coverAtStep coverAt10 (coverAtStep coverAt11 (coverAtStep coverAt12 (coverAtStep coverAt13 (coverAtStep coverAt14 (coverAtStep coverAt15 (coverAtStep coverAt16 (coverAtStep coverAt17 (coverAtStep coverAt18 (coverAtStep coverAt19 (coverAtStep coverAt20 (coverAtStep coverAt21 (coverAtStep coverAt22 (coverAtStep coverAt23 (coverAtStep coverAt24 (coverAtStep coverAt25 (coverAtStep coverAt26 (coverAtStep coverAt27 (coverAtStep coverAt28 (coverAtStep coverAt29 (coverAtStep coverAt30 (coverAtStep coverAt31 (coverAtStep coverAt32 (coverAtStep coverAt33 (coverAtStep coverAt34 (coverAtStep coverAt35 (coverAtStep coverAt36 (coverAtStep coverAt37 (coverAtStep coverAt38 (coverAtStep coverAt39 (coverAtStep coverAt40 (coverAtStep coverAt41 (coverAtStep coverAt42 (coverAtStep coverAt43 (coverAtStep coverAt44 (coverAtStep coverAt45 (coverAtStep coverAt46 (coverAtStep coverAt47 (coverAtStep coverAt48 (coverAtStep coverAt49 (coverAtStep coverAt50 (coverAtStep coverAt51 (coverAtStep coverAt52 (coverAtStep coverAt53 (coverAtStep coverAt54 (coverAtStep coverAt55 (coverAtStep coverAt56 (coverAtStep coverAt57 (coverAtStep coverAt58 (coverAtStep coverAt59 (coverAtStep coverAt60 (coverAtStep coverAt61 (coverAtStep coverAt62 (coverAtStep coverAt63 (coverAtStep coverAt64 (coverAtStep coverAt65 (coverAtStep coverAt66 (coverAtStep coverAt67 (coverAtStep coverAt68 (coverAtStep coverAt69 (coverAtStep coverAt70 (coverAtStep coverAt71 (coverAtStep coverAt72 (coverAtStep coverAt73 (coverAtStep coverAt74 (coverAtStep coverAt75 (coverAtStep coverAt76 (coverAtStep coverAt77 (coverAtStep coverAt78 (coverAtStep coverAt79 (coverAtStep coverAt80 (coverAtStep coverAt81 (coverAtStep coverAt82 (coverAtStep coverAt83 (show ([] : List (Row)).all pass = true from rfl)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  have bank24OK : originals.all goodPair = true :=
    (donorAtStep donorAt0 (donorAtStep donorAt1 (donorAtStep donorAt2 (donorAtStep donorAt3 (donorAtStep donorAt4 (donorAtStep donorAt5 (donorAtStep donorAt6 (donorAtStep donorAt7 (donorAtStep donorAt8 (donorAtStep donorAt9 (donorAtStep donorAt10 (donorAtStep donorAt11 (donorAtStep donorAt12 (donorAtStep donorAt13 (donorAtStep donorAt14 (donorAtStep donorAt15 (donorAtStep donorAt16 (donorAtStep donorAt17 (donorAtStep donorAt18 (donorAtStep donorAt19 (donorAtStep donorAt20 (donorAtStep donorAt21 (donorAtStep donorAt22 (donorAtStep donorAt23 (donorAtStep donorAt24 (donorAtStep donorAt25 (donorAtStep donorAt26 (donorAtStep donorAt27 (donorAtStep donorAt28 (donorAtStep donorAt29 (donorAtStep donorAt30 (donorAtStep donorAt31 (donorAtStep donorAt32 (donorAtStep donorAt33 (donorAtStep donorAt34 (donorAtStep donorAt35 (donorAtStep donorAt36 (donorAtStep donorAt37 (donorAtStep donorAt38 (donorAtStep donorAt39 (donorAtStep donorAt40 (donorAtStep donorAt41 (donorAtStep donorAt42 (donorAtStep donorAt43 (donorAtStep donorAt44 (donorAtStep donorAt45 (donorAtStep donorAt46 (donorAtStep donorAt47 (donorAtStep donorAt48 (donorAtStep donorAt49 (donorAtStep donorAt50 (donorAtStep donorAt51 (donorAtStep donorAt52 (donorAtStep donorAt53 (donorAtStep donorAt54 (donorAtStep donorAt55 (donorAtStep donorAt56 (donorAtStep donorAt57 (donorAtStep donorAt58 (donorAtStep donorAt59 (donorAtStep donorAt60 (donorAtStep donorAt61 (donorAtStep donorAt62 (donorAtStep donorAt63 (donorAtStep donorAt64 (donorAtStep donorAt65 (donorAtStep donorAt66 (donorAtStep donorAt67 (donorAtStep donorAt68 (donorAtStep donorAt69 (donorAtStep donorAt70 (donorAtStep donorAt71 (donorAtStep donorAt72 (donorAtStep donorAt73 (donorAtStep donorAt74 (donorAtStep donorAt75 (donorAtStep donorAt76 (donorAtStep donorAt77 (donorAtStep donorAt78 (donorAtStep donorAt79 (donorAtStep donorAt80 (donorAtStep donorAt81 (donorAtStep donorAt82 (donorAtStep donorAt83 (donorAtStep donorAt84 (donorAtStep donorAt85 (donorAtStep donorAt86 (donorAtStep donorAt87 (donorAtStep donorAt88 (donorAtStep donorAt89 (donorAtStep donorAt90 (donorAtStep donorAt91 (donorAtStep donorAt92 (donorAtStep donorAt93 (donorAtStep donorAt94 (donorAtStep donorAt95 (donorAtStep donorAt96 (donorAtStep donorAt97 (donorAtStep donorAt98 (donorAtStep donorAt99 (donorAtStep donorAt100 (donorAtStep donorAt101 (donorAtStep donorAt102 (donorAtStep donorAt103 (donorAtStep donorAt104 (donorAtStep donorAt105 (donorAtStep donorAt106 (donorAtStep donorAt107 (donorAtStep donorAt108 (donorAtStep donorAt109 (donorAtStep donorAt110 (donorAtStep donorAt111 (donorAtStep donorAt112 (donorAtStep donorAt113 (donorAtStep donorAt114 (donorAtStep donorAt115 (donorAtStep donorAt116 (donorAtStep donorAt117 (donorAtStep donorAt118 (donorAtStep donorAt119 (donorAtStep donorAt120 (donorAtStep donorAt121 (donorAtStep donorAt122 (donorAtStep donorAt123 (donorAtStep donorAt124 (donorAtStep donorAt125 (donorAtStep donorAt126 (donorAtStep donorAt127 (donorAtStep donorAt128 (donorAtStep donorAt129 (donorAtStep donorAt130 (donorAtStep donorAt131 (donorAtStep donorAt132 (donorAtStep donorAt133 (donorAtStep donorAt134 (donorAtStep donorAt135 (donorAtStep donorAt136 (donorAtStep donorAt137 (donorAtStep donorAt138 (donorAtStep donorAt139 (donorAtStep donorAt140 (donorAtStep donorAt141 (donorAtStep donorAt142 (donorAtStep donorAt143 (donorAtStep donorAt144 (donorAtStep donorAt145 (donorAtStep donorAt146 (donorAtStep donorAt147 (donorAtStep donorAt148 (donorAtStep donorAt149 (donorAtStep donorAt150 (donorAtStep donorAt151 (donorAtStep donorAt152 (donorAtStep donorAt153 (donorAtStep donorAt154 (donorAtStep donorAt155 (donorAtStep donorAt156 (donorAtStep donorAt157 (donorAtStep donorAt158 (donorAtStep donorAt159 (donorAtStep donorAt160 (donorAtStep donorAt161 (donorAtStep donorAt162 (donorAtStep donorAt163 (donorAtStep donorAt164 (donorAtStep donorAt165 (donorAtStep donorAt166 (donorAtStep donorAt167 (donorAtStep donorAt168 (donorAtStep donorAt169 (donorAtStep donorAt170 (donorAtStep donorAt171 (donorAtStep donorAt172 (donorAtStep donorAt173 (donorAtStep donorAt174 (donorAtStep donorAt175 (donorAtStep donorAt176 (donorAtStep donorAt177 (donorAtStep donorAt178 (donorAtStep donorAt179 (donorAtStep donorAt180 (donorAtStep donorAt181 (donorAtStep donorAt182 (donorAtStep donorAt183 (donorAtStep donorAt184 (donorAtStep donorAt185 (donorAtStep donorAt186 (donorAtStep donorAt187 (donorAtStep donorAt188 (donorAtStep donorAt189 (donorAtStep donorAt190 (donorAtStep donorAt191 (donorAtStep donorAt192 (donorAtStep donorAt193 (donorAtStep donorAt194 (donorAtStep donorAt195 (donorAtStep donorAt196 (donorAtStep donorAt197 (donorAtStep donorAt198 (donorAtStep donorAt199 (donorAtStep donorAt200 (donorAtStep donorAt201 (donorAtStep donorAt202 (donorAtStep donorAt203 (donorAtStep donorAt204 (donorAtStep donorAt205 (donorAtStep donorAt206 (donorAtStep donorAt207 (donorAtStep donorAt208 (donorAtStep donorAt209 (donorAtStep donorAt210 (donorAtStep donorAt211 (donorAtStep donorAt212 (donorAtStep donorAt213 (donorAtStep donorAt214 (donorAtStep donorAt215 (donorAtStep donorAt216 (donorAtStep donorAt217 (donorAtStep donorAt218 (donorAtStep donorAt219 (donorAtStep donorAt220 (donorAtStep donorAt221 (donorAtStep donorAt222 (donorAtStep donorAt223 (donorAtStep donorAt224 (donorAtStep donorAt225 (donorAtStep donorAt226 (donorAtStep donorAt227 (donorAtStep donorAt228 (donorAtStep donorAt229 (donorAtStep donorAt230 (donorAtStep donorAt231 (donorAtStep donorAt232 (donorAtStep donorAt233 (donorAtStep donorAt234 (donorAtStep donorAt235 (donorAtStep donorAt236 (donorAtStep donorAt237 (donorAtStep donorAt238 (donorAtStep donorAt239 (donorAtStep donorAt240 (donorAtStep donorAt241 (donorAtStep donorAt242 (donorAtStep donorAt243 (donorAtStep donorAt244 (donorAtStep donorAt245 (donorAtStep donorAt246 (donorAtStep donorAt247 (donorAtStep donorAt248 (donorAtStep donorAt249 (donorAtStep donorAt250 (donorAtStep donorAt251 (donorAtStep donorAt252 (donorAtStep donorAt253 (donorAtStep donorAt254 (donorAtStep donorAt255 (donorAtStep donorAt256 (show ([] : List (Nat × Nat)).all goodPair = true from rfl))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  intro v hv hit m hm x y z mark
  have mem : v ∈ (front 9 (starting l6,startAvailable l6)).filter
      (fun t => whichBlock t.1.selected == 0) := List.mem_filter.mpr ⟨hv,beq_iff_eq.mpr hit⟩
  rw [selected] at mem
  obtain ⟨e,he,rfl⟩ := List.mem_map.mp mem
  have sheetProof : bundle.all sheet = true := cert
  have found : m ∈ e.2 := List.contains_iff_mem.mp (List.all_eq_true.mp (List.all_eq_true.mp sheetProof e he) m hm)
  have hm' : m ∈ available := List.contains_iff_mem.mp (List.all_eq_true.mp linked m (List.mem_flatMap.mpr ⟨e,he,found⟩))
  have donor : ∀ u ∈ donors, ∀ x y z, Marked 24 12 u x y z → LightExcluded 12 24 u x y z := by
    intro u hu X Y Z h
    obtain ⟨⟨j,d⟩,hj,rfl⟩ := List.mem_map.mp hu
    exact Pool.applyCheck (lo:=12) (d:=d) (List.all_eq_true.mp bank24OK (j,d) hj) (by decide) h
  rcases List.mem_append.mp hm' with h | h
  · exact donor _ h _ _ _ mark
  obtain ⟨⟨a,d,b,ps⟩,ha,rfl⟩ := List.mem_map.mp h
  exact useAny (List.all_eq_true.mp imgsOK (a,d,b,ps) ha) donor mark
end Dispatch3
end
section
open Dispatch3
open SnakeCut SnakeOneCrossing SnakeTwoForest SnakeCross45 SnakeTwoCrossings
  SnakeCrossingCaps SnakeCross3Completion SnakeCross3PortColor SnakePairPacking
  SnakeJointNormal SnakePairFirst SnakePairLink SnakePairRoute SnakeForestCert
  SFE SPL SPP C3Banks
open C3Rank12 C3Rows SnakePairTail SnakePairSecond LeftToSolvePilot
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem OMA.solution  : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H2_R1_H1_R1_H4_R1.H1 := by
  intro s q inj rel a b c d total seq ac le rank w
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
  have g := good
  have r := win
  have mb := interior_min p g (p 0).1 r.ha r.hb r.hc r.ra r.rb r.rc
  have mc := interior_min p g (!(p 0).1) r.hb r.hc r.hd r.rb (by simpa using r.rc) r.rd
  let H : Separate (@wordAdj 6) a c :=
    ⟨_,_,same_run p g r.ha _ r.ra,same_run p g r.hc _ r.rc,
     apart_runs p g r.ha r.hc (by omega) _ r.ra r.rc⟩
  let W := H
  obtain ⟨f,iso,o,norm⟩ := orient W.left W.leftOrdered
  refine ⟨f,iso,o,(sequence_iff _ _ _).mpr norm,?_⟩
  intro z hit
  obtain ⟨v,hv,sel,hm⟩ := C3Geometry.oriented W (by omega) (by omega) (f:=f) iso o norm
  have key : whichBlock v.1.selected = 0 := by
    rw [sel,← bits_eq]
    exact hit
  let m := drawn (occupied (f ∘ W.left) ++ occupied (f ∘ W.right))
  have supp : Support H f m := by
    intro u
    unfold m
    rw [drawn_spec,List.mem_append,containsSite,containsSite]
    rfl
  have ranked : min a c = 12 := by omega
  change m ∈ eM l6 c 24 (a-9) v.1 v.2 at hm
  rw [show a-9=3 by omega,show c=12 by omega] at hm
  have rows := Dispatch3.checkedBlock v hv key m hm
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
  have mark : Marked 24 12 m (pack (f (B 0))) (pack (f (B (Fin.last b)))) (pack (f (D 0))) := by
    refine ⟨a,c,H,f,ac,ranked,mc,iso,supp,?_,?_,?_⟩
    · exact congrArg (fun v => pack (f v)) ((ab (Fin.last a) 0).mpr ⟨rfl,rfl⟩)
    · exact congrArg (fun v => pack (f v)) ((bc (Fin.last b) 0).mpr ⟨rfl,rfl⟩).symm
    · exact congrArg (fun v => pack (f v)) ((cd' (Fin.last c) 0).mpr ⟨rfl,rfl⟩)
  refine applyLight (rows _ _ _ mark) (by omega : b+d=24) mb (by omega)
    (f ∘ B) (f ∘ D) (moved3 iso (same_run p g r.hb _ r.rb))
    (moved3 iso (same_run p g r.hd _ r.rd)) rfl rfl rfl ?_ ?_ ?_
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
end
