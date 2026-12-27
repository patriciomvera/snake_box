import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H1_R1_H2_R1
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

namespace Joint24
open SnakePairParity SPP SPL SFS SnakePairCounts SnakePairSecond SnakePairTail SnakeForestJointBudget LeftToSolvePilot
def after (c : Config) (x p : Nat) := p &&& (c.all ^^^ c.adj[x]!)
def lastArm (c : Config) : Nat → Nat → Nat → Bool
| 0,_,_ => false
| k+1,x,p =>
  let f := after c x p
  decide (popBytes 8 f < k) || (List.range 6).all fun i =>
    let v := x ^^^ 2^i
    !p.testBit v || lastArm c k v f
def room (c : Config) (n f : Nat) : Bool :=
  let k := (n-3)/2
  decide (k ≤ popBytes 8 (f &&& c.odd)) &&
    decide (k ≤ popBytes 8 (f &&& c.even)) &&
    decide (n ≤ popBytes 8 f + 2)
def both (c : Config) (y : Nat) : Nat → Nat → Nat → Nat → Nat → Bool
| 0,n,_,_,q => lastArm c n y q
| a+1,n,x,p,q =>
  let f := after c x p
  !room c n (f ||| after c y q) ||
    (lastArm c n y q && (List.range 6).all fun i =>
      let v := x ^^^ 2^i
      !p.testBit v || both c y a (n-1) v f (xS c v q))

theorem count {f : Nat} {xs : List Nat} (nd : xs.Nodup)
    (fit : ∀ v ∈ xs, v < 64 ∧ f.testBit v = true) : xs.length ≤ popBytes 8 f := by
  rw [popBytes_exact,countBits,List.countP_eq_length_filter]
  exact nd.length_le_of_subset (fun v h =>
    List.mem_filter.mpr ⟨List.mem_range.mpr (fit v h).1,(fit v h).2⟩)

theorem finish {x p : Nat} {l : List Nat} (path : Tail x p l) :
    lastArm cfg l.length x p = false := by
  induction path with
  | nil => rfl
  | @cons x p v t i hi hx step good rest ih =>
    have size := count (List.nodup_cons.mp good.1).2 (tail_fits rest)
    change t.length ≤ popBytes 8 (after cfg x p) at size
    simp only [List.length_cons,lastArm,decide_eq_false (Nat.not_lt.mpr size),Bool.false_or]
    apply Bool.eq_false_iff.mpr
    intro h
    have z := List.all_eq_true.mp h i (List.mem_range.mpr hi)
    simp only [←step,(good.2.1 v (by simp)).2,Bool.not_true,Bool.false_or] at z
    exact Bool.false_ne_true (ih.symm.trans z)

theorem afterFit {x p : Nat} {l : List Nat} (t : Tail x p l) :
    ∀ v ∈ l.tail, v < 64 ∧ (after cfg x p).testBit v = true := by
  cases t with
  | nil => simp
  | cons i hi hx step good rest => exact tail_fits rest

theorem lower {x p : Nat} {l : List Nat} (t : Tail x p l) (b : Bool) :
    l.tail.length / 2 ≤ countColor b (l.tail.map color) := by
  cases t with
  | nil => simp [countColor]
  | cons i hi hx step good rest =>
    exact color_at_least_half good.2.2.2 b

theorem jointSize {x p y q : Nat} {l r : List Nat}
    (lp : Tail x p l) (rp : Tail y q r) (nd : l.Nodup) (nr : r.Nodup)
    (sep : ∀ u ∈ l, ∀ v ∈ r, v ≠ u ∧ singleFlip 6 u v = false) :
    room cfg (l.length + r.length) (after cfg x p ||| after cfg y q) = true := by
  have unique : (l.tail ++ r.tail).Nodup := by
    apply List.nodup_append.mpr
    refine ⟨nd.tail,nr.tail,?_⟩
    intro v a w b eq
    exact (sep v (List.mem_of_mem_tail a) w (List.mem_of_mem_tail b)).1 eq.symm
  let f := after cfg x p ||| after cfg y q
  have fit : ∀ v ∈ l.tail ++ r.tail, v < 64 ∧ f.testBit v = true := by
    unfold f
    intro v hv
    rw [Nat.testBit_or]
    rcases List.mem_append.mp hv with a|b
    · exact ⟨(afterFit lp v a).1, by simp [(afterFit lp v a).2]⟩
    · exact ⟨(afterFit rp v b).1, by simp [(afterFit rp v b).2]⟩
  have h := count unique fit
  have per (b : Bool) : (l.length+r.length-3)/2 ≤ popBytes 8 (f &&& palette b) := by
    rw [popBytes_exact]
    have hn := fits_color _ f b unique fit
    rw [count_append_color] at hn
    have u := lower lp b
    have v := lower rp b
    rw [List.length_tail] at u v
    exact Nat.le_trans (by omega) hn
  rw [List.length_append,List.length_tail,List.length_tail] at h
  have total : l.length + r.length ≤ popBytes 8 f + 2 := by omega
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr
    ⟨decide_eq_true (per true),decide_eq_true (per false)⟩,decide_eq_true total⟩

theorem sound {x p y q fuel : Nat} {l r : List Nat}
    (lp : Tail x p l) (hy : y < 64) (right : InducedSuffix y r) (nr : r.Nodup)
    (fit : ∀ v ∈ r, v<64 ∧ q.testBit v=true)
    (sep : ∀ u ∈ l, ∀ v ∈ r, v ≠ u ∧ singleFlip 6 u v = false)
    (le : l.length ≤ fuel) : both cfg y fuel (l.length+r.length) x p q = false := by
  induction lp generalizing q fuel with
  | @nil x p =>
    have endOK := finish (suffix_has_trace hy right nr fit)
    cases fuel with
    | zero => simpa [both] using endOK
    | succ a =>
      have bound := jointSize (Tail.nil x p) (suffix_has_trace hy right nr fit) (by simp) nr sep
      simp only [List.length_nil,Nat.zero_add] at bound ⊢
      simp [both, endOK, bound]
  | @cons x p v t i hi hx step good rest ih =>
    cases fuel with
    | zero => simp at le
    | succ a =>
      have bound := jointSize (Tail.cons i hi hx step good rest) (suffix_has_trace hy right nr fit) good.1 nr sep
      have kept : ∀ w ∈ r, w<64 ∧ (xS cfg v q).testBit w=true := by
        intro w hw
        obtain ⟨ne,no⟩ := sep v (by simp) w hw
        exact ⟨(fit w hw).1,excludeSite_preserves (good.2.1 v (by simp)).1 (fit w hw).1 (fit w hw).2 ne no⟩
      have child := ih kept (fun u hu => sep u (by simp [hu])) (by simpa using le)
      rw [both,bound,Bool.not_true,Bool.false_or]
      apply Bool.eq_false_iff.mpr
      intro h
      have z := List.all_eq_true.mp (Bool.and_eq_true_iff.mp h).2 i (List.mem_range.mpr hi)
      simp only [←step,(good.2.1 v (by simp)).2,Bool.not_true,Bool.false_or,List.length_cons,Nat.succ_add] at z
      exact Bool.false_ne_true (child.symm.trans z)

def verify (mask tip : Nat) : Bool :=
  let unused := l6.all ^^^ mask
  both l6 tip 12 25 0 (xS l6 tip unused) (xS l6 0 unused)
end Joint24
namespace Joint24
open SnakeCut SnakeOneCrossing SnakeTwoCrossings SnakePairRoute SnakePairPacking
  SnakeJointNormal SnakePairSecond SnakePairTail SnakePairFirst SPP
  SnakePairPrunedFirst SnakePairLink SPL SnakeCenter SnakeTwoJoin
  SFS LeftToSolvePilot SnakeCenterCert

set_option maxHeartbeats 600000000 in
set_option maxRecDepth 50000 in
theorem exclude {a b c : Nat} (bm : b=24) (sm : a ≤ c)
    (size : a+b+c=49)
    (checked : ∀ p ∈ endpoints l6 b (starting l6),
      verify p.1 p.2 = true) :
    ¬ Nonempty (ThreeRuns (@wordAdj 6) a b c) := by
  have pos : 0 < b := by omega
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
  have yes := checked (mask,endpoint) terminal
  change verify mask endpoint = true at yes
  unfold verify at yes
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
  have no := sound (fuel:=12) leftTrail endBound rightTrail
    (numeric_segment_nodup ro c 0 (by omega)) rightApart between (by rw [pathList_length]; omega)
  rw [show 25 = (pathList l).length + (pathList r).length by rw [pathList_length,pathList_length]; omega,no] at yes
  cases yes
end Joint24
end
namespace Center24Buckets
def buckets : Array (List Nat) := #[[], [], [], [], [], [], [], [], [], [], [29060438523151499, 31030763360126091, 99992132389995659, 197124036936901771, 269179431951574155, 605482568888919179, 658945513796711563, 669675632894968971, 669693087642059915, 669763387666760843, 676396945175000203, 676396945711867019, 676959895126324363, 1417583233131119755, 1822597137750590603, 1831288774483817611, 1831288775020684427, 1831288777168159883, 5281449131216241803, 5957248697318540427, 6425523362874827915, 6425593713365656715, 6425593715513132171, 6425627748850500747, 9407006355364283531, 9479063949368657035, 9486021384054543499, 9810840363344102539, 9810874448204563595, 9810910663368803467, 9810944748229264523, 9828854607236859019, 9828854744673715339, 9828888829534176395, 9828925044698416267, 9828959129558877323, 9850598633455789195, 9899820523401020555, 9899890823425721483, 9994705025438622859, 10062524190530253963, 10062524191067120779, 10062524191602947211, 10062524192139814027, 10062541508375258251, 10062541509447951499, 10066760420453295243, 10631985453958726795, 11034957582295139467, 11052971963624752267, 11070986377163486347, 11070986377700353163, 12111687122181727371, 14097744869861667979, 14422519629362799755, 14422526380948366475, 14494003570285782155, 14494073920776610955, 14638177013957178507], [], [99992080850391179, 99992080883945611, 99992081285812363, 129265186806731915, 192607433021231243, 192615129602625675, 226673601816072331, 244353490844946571, 244617631581115531, 244634948625011851, 244714319884883083, 264662828035903627, 606363502835437707, 651645720963879051, 1252896130992476299, 1252966482556784779, 1282169580105536651, 1417594228275712139, 1831307279637713035, 4856400063434364043, 9406373053863335051, 9406443405427643531, 9412556569602986123, 9484614163607359627, 9486074435490582667, 9694603430015045771, 9694673781579354251, 9829712449644040331, 9829782801208348811, 9899787538052191371, 9899822808320741515, 9900350350566659211, 9900385466219271307, 9971027181371954315, 9972103655009326219, 9972117690748277899, 9972152806400889995, 10026495395723777163, 10043084775376327819, 10044159050023998603, 10044175284752651403, 10044210400405263499, 10631985454020596875, 11052691588160722059, 11054654216416302219, 11054670519863383179, 13935049843974116491, 13987729851488179339, 14061757701645702283], [], [], [], [], [], [224807456846659787, 493896432215150795, 606340410742460555, 606340411262554251, 669667934515548299, 676396945677537419, 676399144700792971, 1282169580508447883, 1831342601413099659, 2889946828625989771, 2907961158415995019, 2912183282517201035, 2957498761452245131, 2964279313787289739, 5270138935144915083, 5272109259864449163, 5276612722052866187, 5307575106929991819, 5312078569118408843, 6370947933789278347, 6422991187699081355, 6423271563162075275, 6424953815954661515, 6460419663020204171, 9445355963844677835, 9449859494754668747, 9454363094379942091, 9555274124528734411, 9555281821110128843, 13912926793275556043, 13987790186351968459, 14006791122508354699, 14022528448811278475, 14022536145392672907, 14057041981334634699, 14094583843825950859, 14417191413193392331, 14417191413193425035, 14438583716273246347, 14438583716809068683, 14489218358227288203, 14493441719829569675, 14493722095292563595, 14494073920442118283, 14495404348085149835, 14498225557480980619, 14499907810273566859, 14511448214407000203, 14511448214407008395, 14511448214942830731, 14582663771382396043, 14654719166397068427, 15177138939539796107, 15177138939539804299, 15177146636121190539, 15177146636121198731], [], [264901147210323083, 264943202628314251, 264960519936451723, 269105490981581003, 280663745906119819, 1237995137883193547, 1238133676348293323, 1273460984948736203, 1273599523413835979, 1282169580106581131, 1289223583644532939, 1289362122109632715, 1417530198002279563, 1417594228276756619, 1417714709392539851, 1417714711472914635, 1433477308088336587, 1433477310168711371, 1831342601413886091, 2435090894814232715, 2893311334207767691, 2893311335017259147, 2893381635041960075, 2911325715537380491, 2912170140119385227, 2912732952633853067, 2957498762260430987, 2957506458724384907, 2957506459800469643, 2957523913471475851, 2957523914547560587, 2957576811364778123, 2964788523545183371, 2964788524354674827, 2966758849074208907, 2967104078662901899, 2967111775126855819, 2967129092434993291, 2973833089822802059, 2975803414542336139, 2982802904874796171, 2982891690191265931, 3010706311654457483, 5270138935145701515, 5272109259865235595, 5281353953746927755, 5281361650210881675, 5281379104957972619, 5288134503996375179, 5307575106930778251, 5849734052056432779, 5849734052459085963, 5885199899121975435, 5885199899524628619, 5957169617440907403, 6352076810876919947, 6370935616012592267, 6370935618160067723, 6370970733812679819, 6414579923745292427, 6416542552000872587, 6416620601105219723, 6422991187699867787, 6424953815955447947, 6460419663020990603, 9234520194428454091, 9236490519265428683, 9313033914334605515, 9313036113357861067, 9454898419288273099, 9483636559401992395, 9490391753087541451, 9522750570579903691, 9524720895416878283, 9810840209243522251, 9850598633237684363, 9918064872813535371, 9918397886892131467, 9918397887965872267, 9918410102402228363, 9994671766050726091, 10492414064755765451, 10492416263779021003, 10492442670311432395, 10631985454021641355, 11054705841672324235, 11070986377164539019, 11071004794240147595, 13924748536136622283, 13935050187567301771, 13946561128846901387, 13951066652617498827, 14007916884974146699, 14095181840676577483, 14441378451679126667, 14485030455875780747, 14485047910622871691, 14486993084131360907, 14491498607901958347, 14493441719830356107, 14495404348085936267, 14500505738437222603, 15170960646403826827, 15171539126820324491, 15177716045844882571, 15249193235182298251], [], [], [], [224806374531416267, 224823829278507211, 587468325252022411, 587502410112483467, 2957506458661470347, 2957523913408561291, 5272672209786413195, 5277175671974830219, 6416620601073762443, 6423375948572557451, 7578515218998009995, 7583018629647605899, 7583018681186427019, 9846024734597496971, 9846058819457958027, 9918397887902957707, 12111687122198503563, 13879011257604915403, 13879011257604948107, 13879018954186309835, 13879018954186342539, 13879036408933400779, 13879036408933433483, 14022528448827793547, 14022536145409187979, 14419443212889374923, 14419443212889407627, 14422526380931596427, 14422526380965142667, 14422560465792057483, 14493722095263195275, 14498225557451612299, 15140690730495013067, 15141698245538119819, 15142261058019033227, 15147302113237037259, 15147309809818431691, 15714192714187960523, 15723199913441652939], [], [], [192607430873755787, 192607431946449035, 192615127455150219, 192615128527843467, 197110894134866059, 197118590716260491, 224807453556232395, 226673599668596875, 244617629433640075, 244705316831273099, 264662825888428171, 264662826961121419, 269166289149538443, 388222507987026059, 1237995135739936907, 1252896128845009035, 1252913584902553739, 1273460982805479563, 1397274994897100939, 1417594226128236683, 1417594226665103499, 2957498762197516427, 5270701885066879115, 6423271563132706955, 7576544894278475915, 9483636558529581259, 9483636559603318987, 9918410102100242571, 9918410102637109387, 9918410103172935819, 9918410103709802635, 10492414064724308171, 10492416263747563723, 10636528153288536267, 11645221581421068427, 11645223643005370507, 11717318739905261707, 11717326436486656139, 11789374134919934091, 12188224314294972555, 12188224315367665803, 13879011257722355915, 13879011257722388619, 13879018954303750347, 13879018954303783051, 13879036409050841291, 13879036409050873995, 13938230729631625419, 13938232928654880971, 14022528448945234059, 14022536145526628491, 14079559909543792843, 14080096316633141451, 14080096316900536523, 14080096317168963787, 14094583843959906443, 14097759970933387403, 15073138952420487371, 15140690730612453579, 15215002340666142923, 15250329649266585803], [], [224806372451041483, 224807454766285003, 224823827198132427, 605482568888927371, 669667934283547787, 669667934549886091, 669675630747501707, 669693085494592651, 676396945711875211, 1822597135603123339, 1831288775020692619, 1831342600339112075, 9339521371714109643, 9879953326998569163, 9918064873886236811, 9918397887427953803, 9918397888501694603, 9922568336074653835, 10021816715244224715, 10638799968619741387, 11070986377700361355, 11071004795312849035, 11071039910965461131], [9918064873886228619, 9918410103474921611, 9922568336074645643, 11071004795312840843], [], [], [], [277723461914222795, 584160924950372491, 584160926023852171, 584160927097847947, 584195011958309003, 592886649228402827, 592886650301882507, 592886651375878283, 592920736236339339, 628352496293945483, 628352497367425163, 628352498441420939, 628386583301881995, 651653552683667595, 651653553994121355, 651661250458075275, 651661251565617291, 651678705205166219, 651678706312708235, 651749006337409163, 658382563845648523, 658382563845656715, 658382564382515339, 658434104243568779, 676396756734627979, 1804582753737688203, 1813274393155257483, 1829352483101921419, 1829352483102704779, 1829369937583457419, 1831315111357501579, 1831315111358284939, 1831340262302991499, 1831340264986542219, 1848740240220800139, 2894155759008138379, 2910481170352358539, 2929621606073681035, 2975510754518680715, 2975510754784235659, 2975510754785019019, 2975518450982634635, 2975526147681469579, 2975526147947807883, 2982239765946224779, 2982239765947008139, 5276612670514045067, 5312078517579587723, 6370934602397172875, 6370935633191673995, 6370935635339149451, 6370947658915565707, 6370968687257633931, 6370970750991761547, 9234520211388908747, 9234520211623789771, 9236490536225883339, 9236490536460764363, 9240993998414300363, 9240993998649181387, 9267043765137199307, 9267043765170753739, 9267051461718593739, 9267051461752148171, 9267184295597850827, 9267184295715291339, 9267199688760639691, 9267199688878080203, 9267452644080764107, 9267452644198204619, 9267452644464542923, 9267452645154504907, 9267452645271945419, 9339378436276241611, 9483492524840469707, 9483509979587560651, 9699106754894254283, 9699245291245424843, 9807616250882310347, 9807631644045099211, 9810840226203976907, 9810840226438857931, 9849472733335036043, 9849472734408515723, 9879810391560701131, 9917789857887068299, 9917860157911769227, 10387441509655921867, 10389411834492896459, 10393915434301670603, 10420374079968134347, 10420374080085574859, 10420374081041875147, 10420374081159315659, 10423470305094681803, 10461451836344779979, 10461478224623846603, 10492414081937458379, 10492414083011199179, 10492440470216525003, 10492440471290265803, 10852028259500052683, 10852166795851223243, 11069860477261890699, 11640416714955736203, 11640416715222074507, 11928663720950288523, 12131332919742746763, 12180848670240195723, 12180848670506534027, 13863376200949318859, 13863376201250260171, 13863376201367700683, 13863376201485141195, 14006791002267095179, 14306268418405605515, 14306268418671943819, 14306285048248455307, 14313023818112999563, 14422526243557646475, 14439696215764387019, 14439696215764419723, 14439696216065328331, 14439696216065361035, 14439696216300209355, 14439696216300242059, 14441378468858208395, 14441378469093089419, 14441398191046054027, 14583241857355260043, 14583802607747220683, 14583802607747253387, 14583802608283043019, 14583802608283075723, 15141135158179299467, 15170956248359421067, 15170976176703587467], [], [129235704154735755, 129235704420290699, 129235704421074059, 129247800779113611, 129265255526204555, 192607293499814027, 192614990081208459, 220303856612167883, 224806235012096203, 224807317327339723, 264602097511592139, 264662688514486411, 264901009773466763, 264943063979308171, 269105559700009163, 280364696207388875, 280663608469263499, 676396808274235531, 676399007297491083, 856875887400870091, 1282169305634735243, 1417594090839900299, 2316934129206460555, 2316941825787854987, 2318904454043435147, 2318912150624829579, 2354370301108977803, 2354377997690372235, 2388436469606023307, 2894168952745021579, 2929634799810564235, 2964822471224639627, 2966785099480219787, 2975510806058288267, 2975510806323843211, 2975510806324626571, 2975518502522242187, 2982239817485832331, 2982239817486615691, 2982242016509087883, 2982802630001083531, 5957214679091949707, 5957214681177555083, 5957222375673344139, 5957222377758949515, 9241007192352510155, 9241007192386064587, 9274221238044348619, 9308530520864616651, 9308532719887872203, 9313033983053033675, 9313036182076289227, 9339521234275164363, 9342026041096696011, 9342026041365123275, 9342028240119951563, 9342028240388378827, 9450395025818284235, 9454898488006701259, 9483610016909115595, 9490391821805969611, 9529237551324352715, 9555414722598162635, 9879953189559623883, 9888960388813316299, 9917776663210668171, 9917776663210676363, 9917776663747534987, 9917847014774976651, 9917847015311843467, 9918397596414820491, 9918399812647018699, 9918409964726300811, 10021816577805279435, 10030823777058971851, 10062524053156312203, 10461452025320460491, 10461454224343716043, 10487526943444206731, 10492414133474193611, 10492416332497449163, 10492442739029860555, 10494966118217695435, 10638643838874570955, 10638782375225741515, 10638799831182885067, 11071004657875992715, 12134697476864132235, 12187590875405398155, 12187590875405406347, 12187661226969706635, 12188224176921030795, 12206168069249217675, 12206168206686073995, 13864118218826744971, 13864220471260628171, 13864220471561569483, 13864220471679009995, 13864220471796450507, 13866088543663719563, 13866190796097602763, 13866190796398544075, 13866190796515984587, 13866190796633425099, 13924748604855050443, 13935049912693589131, 13938230935620186315, 13938233134643441867, 13953627277760676043, 13953627277760708747, 14007891613536243915, 14007899310117638347, 14007916747537290379, 14007943153012737163, 14024287511624593547, 14024295208205987979, 14096342906639265931, 14097760176892588171, 14097760177429454987, 14440540486075696331, 14440540486075729035, 14440540486376637643, 14440540486376670347, 14440540486611518667, 14440540486611551371, 14440574570936157387, 14440574570936190091, 14440574571237098699, 14440574571237131403, 14440574571471979723, 14440574571472012427, 14493504098744447115, 14493504099281313931, 14511448128509490315, 14511448129046357131, 14511448265946346635, 14511506264803034251, 15073139158409048267, 15106204771775967435, 15142798719617093835, 15142806416198488267, 15142944952549658827, 15170971349430871179], [], [], [], [152749860761911499, 2975508744739541131, 5937623512188735691, 5957210555923345547, 6352128744307863691, 6352128744844730507, 9267463777709736139, 9267463777827176651, 9376113119573594315, 9448166298418958539, 9483632143370571979, 9483632143506883787, 9483632143773222091, 9483632144580624587, 9664343478545436875, 9699246373577183435, 9807895732994195659, 10529034624179392715, 10817264983151235275, 10852167878182981835, 11717598016964702347, 13987799137063551179, 14008038722628767947, 14023157351105998987, 14025409099382173835, 14029912699007447179, 14079555494384783563, 14095212746120671371, 14097464494396846219, 14101968094022119563, 14166955742929637579, 14166955742929670283, 14422579276359708811, 14422579276438352011, 14422579276740337803, 14422579276896575627, 14422579276975218827, 14493499975575842955, 14493499976112709771, 14494062925527167115, 15005583841215934667, 15005583841333375179, 15005586040239190219, 15005586040356630731, 15027425038791918731, 15142972371620876491, 15178260441400127627, 15178260441400135819, 15178260441802785931, 15574586004537132171, 15574586005072954507, 15718692396519965835, 15718692397055788171], [], [], [17551797905301643, 17551798022742155, 29021816619058315, 30992141456032907, 53017644970844299, 53017645088284811, 99936193441222795, 99936193442006155, 99938392464478347, 242834842464568523, 242834842730906827, 244335054979117195, 244335054979125387, 244615430443938955, 264951998581878923, 269293488293823691, 277737739576689867, 277737739843028171, 417474052026847371, 565949630454452427, 1282165180481979531, 1282182291370591371, 1417592027138535563, 1417592029224140939, 2435089984429015179, 2964837864387428491, 2971348004450115723, 4732521729690214539, 5846915196302688395, 5849695911181328523, 5885161758246871179, 5957218252504739979, 9448157365023294667, 9448157365289632971, 9918080129612169355, 9922654028189442187, 11071000534707388555, 11645195193544654987, 11645195193578201227, 11717605713546096779, 13864079873657554123, 13864079873892435147, 13866050198494528715, 13866050198729409739, 13878786732890300555, 13878786733007741067, 13882094425712140427, 13882094425829580939, 13920146445095436427, 13935713054179214539, 13951038202756251787, 13951038202789798027, 13951108553280626827, 13953571615166996619, 13953623154592104587, 14023165047687393419, 14025416795963568267, 14029920395588841611, 14095152291354026123, 14095222641844854923, 14095239959152992395, 14166963439511032011, 14166963439511064715, 15027432735373313163, 15106211643723653259, 15178268137981522059, 15178268137981530251, 15178268138384180363, 15178285592864933003, 15575444585996928139], [], [99964729203937419, 249577048031645899, 264776694126366923, 269280293751640267, 280539292822163659, 281102245423239371, 606340273859252363, 651655751706923147, 651655753017376907, 651663449481330827, 651663450588872843, 651680904228421771, 651680905335963787, 651733802153181323, 658436303266824331, 1822599336773846155, 1829372138182721675, 1831317310380757131, 1831342462902255755, 1831342464009797771, 9450422307302691019, 9454925906927964363, 9828891028557431947, 9899822722424276107, 9918386892954452107, 9922594723951067275, 10487516240385705099, 10487586591950013579, 10492442670313521355, 10631349953484850315, 10631420305049158795, 11027948195670164619, 11028018547234473099, 11054705704235467915, 11071039773528604811, 13951064591035318411, 13951066652619587787, 13951066652619620491, 14095181840678666443, 14095181840678699147, 14491496546319777931, 14491498607904047307, 14491498607904080011, 14500503745573470347, 14511483536717959307], [651731603129925771, 658452915409957003, 658452915946823819, 2971332611287326859, 9918416699035791499, 9918416699572658315, 9918416700108484747, 9918416700171399307, 9918416700645351563, 9918416700708266123, 9922638635026653323, 12188230911230521483, 12188230912303214731, 12188230912366129291], [], [27909334189265035, 27917030770659467, 154608309082828939, 154616005664223371, 192888906985812107, 192896603567206539, 279537846405338251, 279564320179786891, 345413159454036107, 345420856035430539, 597601406629758091, 597618036743128203, 597635491490219147, 675833995759767691, 675836194783023243, 696093613655109771, 696093613655117963, 696093614191976587, 696163965219418251, 696163965756285067, 731069061352697995, 840207702085121163, 840207702621987979, 840207704769463435, 840278053649429643, 840278054186296459, 840278056333771915, 840295371494433931, 840295373641909387, 840330489294521483, 855996399685506187, 856031515338118283, 856057970324186251, 1288379432031010955, 1828809325668253835, 2478420364067116171, 2478420501503972491, 2903457558792818827, 2910199815634732171, 2910762628149200011, 2963716362527096971, 2972707189111967883, 2981677004971364491, 2981679203994620043, 3198430191652226187, 4056379062862794891, 5957451075299615883, 6362208586066609291, 6362242670927070347, 9414009144921587851, 9414016841502982283, 9414034158811119755, 9484895484214809739, 9484922026846356619, 9827765214551249035, 9846306208262177931, 9846306208563119243, 9846306208798000267, 9846306209636860043, 9846340293122638987, 9846340293423580299, 9846340293658461323, 9846340294497321099, 9917213850696200331, 9917213850696208523, 9917213851233067147, 9917284202260508811, 9917284202797375627, 9954441100237504651, 9972385130002547851, 9972400248056743051, 9972435363709355147, 9972469517289292939, 9972489514887709835, 9972504632941905035, 9990412600245011595, 9990412600780833931, 9990446685105472651, 9990446685641294987, 10061327939126211723, 10061327939663078539, 10061398290690520203, 10061398291227387019, 10061415608535524491, 10980686719158091915, 11856610524958871691, 12116120420456907915, 12126829594993283211, 12133571851835196555, 12134134801786520715, 12178056048008286347, 12187028062890930315, 12187028062890938507, 12187098414455238795, 12205042444220281995, 13862992593797809291, 13863657658746160331, 13863657659047101643, 13863657659164542155, 13863657659281982667, 14025694680347619467, 14025702376929013899, 14439408127194473611, 14439414723609937035, 14439414723911131275, 14439414724146012299, 14439416922934386827, 14439416923169267851, 14439428141183193227, 14439428141216747659, 14439428141703286923, 14439977673561228491, 14439977673561261195, 14439977673862169803, 14439977673862202507, 14439977674097050827, 14439977674097083531, 14510885453431878795, 14584084065544062155, 14584084065544094859, 14584084066079884491, 14584084066079917195, 15027126933273224331, 15132981455041627275, 15567558888557683851, 15709422276819854475], [], [], [29879659026239627, 29887355607634059, 93207182013678731, 93207182279233675, 93207182280017035, 93219278638056587, 93236733385147531, 156578633919803531, 156586330501197963, 191411179469713547, 191411179469721739, 191418876051107979, 191418876051116171, 191481531034022027, 191489227615416459, 224244503636365515, 228634028934475915, 228748034546356427, 228914404399297675, 233251634171629771, 246675641550807179, 246675642222936203, 263466574484385931, 263466574484394123, 263536926048694411, 390192832706560139, 390192833378680971, 605777461344784523, 1246140783091811467, 1254883909622087819, 1254883910294208651, 1254883910327763083, 1399509461024933003, 1399526777396700299, 1399526778068829323, 1416397976809799819, 1416468328374108299, 1830725825069368459, 1830779651495329931, 2480390688904090763, 2480390826340947083, 2497279342125813899, 5849171102105108619, 6415494701234028683, 9447607763658100939, 9452111294568091851, 9456614894193365195, 13864962918634783883, 13865627983583134923, 13865627983884076235, 13865627984001516747, 13865627984118957259, 13915178593088979147, 14059293781148057803, 14094030789493694603, 14130931345517465803, 14130939042098860235, 15134951779878601867], [], [244634948891350155, 244635086328206475, 767923473897260171, 821155073212064907, 5270701885098336395, 5272672209817870475, 5277175620467466379, 5277175672006287499, 6423271563164164235, 14422526380996599947, 14493722095294652555, 14494055109876564107, 14494073920444215435, 14494073920981082251, 14498225557483069579, 14498295856435077259, 15141135295618252939], [244510633242153163, 1252913584965468299, 9252534592718521547, 9252534592953402571, 9254504917555496139, 9254504917790377163, 9467873893263888587, 9468410300353237195, 9828854607533589707, 9828854607768470731, 10405455890985534667, 10407426215822509259, 10479466217674392779, 10479492605953459403], [], [], [240007104981913803, 249014235517178059, 264776834212974795, 280539432908771531, 493896434463035595, 9411570015057232075, 9445355963878232267, 9449859494788223179, 9454363094413496523, 10564491450944602315, 15170960646372369547], [9555274124109041867, 9555281820690436299], [], [1345528937628074123, 1345536634209468555, 1759285007442280587, 1802893905322098827, 1804856533577678987, 1811585544738881675, 10559294558470177931, 10559364910034486411, 10565478074209829003, 10847524934621888651, 10847595286186197131, 10982633954250883211, 10982704305815191691, 11123948685978797195, 11125025159616169099, 11125039195355120779, 11125074311007732875], [], [], [9267325239244636363, 9267325239244669067, 9267325239362076875, 9267325239362109579, 9267332935826030795, 9267332935826063499, 9267332935943471307, 9267332935943504011, 9267350390573121739, 9267350390573154443, 9267350390690562251, 9267350390690594955, 9334875110423707787, 9376104167991689419, 9411475730725122187, 9411483427306516619, 9411757206774263947, 9411764903355658379, 9412531416510804107, 9412531416510812299, 9412539113092198539, 9412539113092206731, 9412601768075112587, 9412609464656507019, 9445355962974355659, 9483531125739794571, 9483541021463978123, 9483558338772115595, 9484586811525476491, 9484586811525484683, 9484657163089784971, 9486074433343107211, 9486074433879974027, 9486074434415800459, 9486074434478715019, 9486074434952667275, 9486074435015581835, 9486091751188111499, 9486091752260804747, 9486091752323719307, 9555274122548760779, 9555274122548793483, 9555281819130155211, 9555281819130187915, 9694603427867578507, 9706474650129703051, 9805844113018364043, 9807757194529095883, 9807757194529128587, 9810840361196635275, 9810840361497576587, 9810840361732457611, 9810840362571317387, 9810874446057096331, 9810874446358037643, 9810874446592918667, 9810874447431778443, 9826897698385875083, 9828848008673928331, 9828854605089391755, 9828854606464065675, 9828854742526248075, 9828854742827189387, 9828854743062070411, 9828854743900930187, 9828856805487321227, 9828856942924185739, 9828888827386709131, 9828888827687650443, 9828888827922531467, 9828888828761391243, 9828917277906478219, 9828926074719871115, 9829712447496573067, 9873344437452587147, 9873361892199678091, 9875307065708167307, 9882036076869369995, 9882381305146290315, 9886539539057787019, 9899762196519637131, 9899762384960009355, 9899762385496876171, 9899820521253553291, 9900325334911333515, 9972103652861850763, 10026495393576301707, 10044159047876523147, 10044245652958912651, 10044527110738977931, 10420271826460491979, 10420271826460524683, 10420271826577932491, 10420271826577965195, 10458937458637684939, 10465955416943915211, 10465957615967170763, 10487498508883764363, 10487498509957244043, 10487796614402458763, 10487825820808167563, 10492302138980458699, 10492311828278829259, 10494581220248436875, 10529025603879059659, 10564397235330920587, 10564404931912315019, 10631332221982909579, 10631332223056389259, 11027930464168223883, 11027930465241703563, 11034957580147672203, 11034957580683494539, 11051846062110459019, 11052691586013246603, 11052691586550113419, 11052709041030866059, 11052709042104345739, 11052971961477285003, 11052971962013107339, 11052990396838748299, 11053271854618813579, 11054654214268826763, 11054654214805693579]]
def known24 (p : Nat × Nat) : Bool := (buckets[p.2]?.getD []).contains p.1
end Center24Buckets
section
open SnakeCenter SPP SPL SnakePairPrunedFirst Center24Buckets
def pinned24 : List State := [⟨29,18446620054636462080,536899787,5⟩,⟨29,17293733734383878144,805327051,5⟩,⟨24,17293733734383878144,285233355,5⟩,⟨20,17293733734383878144,269504715,5⟩,⟨60,17293733734383878144,1152921504875303115,6⟩,⟨27,18158438057583321088,201344203,5⟩,⟨24,18158438057583321088,83903691,5⟩,⟨18,18158438057583321088,67388619,5⟩,⟨58,18158438057583321088,288230376218838219,6⟩,⟨29,4611614773563629568,3758112971,5⟩,⟨27,4611614773563629568,3355459787,5⟩,⟨63,4611614773563629568,9223372040076017867,6⟩,⟨29,12682065305927950336,1879064779,5⟩,⟨24,12682065305927950336,1358971083,5⟩,⟨20,12682065305927950336,1343242443,5⟩,⟨60,12682065305927950336,1152921505949040843,6⟩,⟨27,13546756434786525184,1275085003,5⟩,⟨24,13546756434786525184,1157644491,5⟩,⟨18,13546756434786525184,1141129419,5⟩,⟨58,13546756434786525184,288230377292579019,6⟩,⟨63,3152448494966677504,13835058056355922123,6⟩,⟨60,3152448494966677504,5764607524107993291,6⟩,⟨58,3152448494966677504,4899916395652858059,6⟩,⟨54,3152448494966677504,4629700418010628299,6⟩,⟨29,17293593269630140416,805359755,5⟩,⟨24,17293593269630140416,285266059,5⟩,⟨20,17293593269630140416,269537419,5⟩,⟨60,17293593269630140416,1152921504875335819,6⟩,⟨27,18158297592829575168,201376907,5⟩,⟨24,18158297592829575168,83936395,5⟩,⟨18,18158297592829575168,67421323,5⟩,⟨58,18158297592829575168,288230376218870923,6⟩,⟨29,12681924843317493760,1879097483,5⟩,⟨24,12681924843317493760,1359003787,5⟩,⟨20,12681924843317493760,1343275147,5⟩,⟨60,12681924843317493760,1152921505949073547,6⟩,⟨27,13546615972176068608,1275117707,5⟩,⟨24,13546615972176068608,1157677195,5⟩,⟨18,13546615972176068608,1141162123,5⟩,⟨58,13546615972176068608,288230377292611723,6⟩,⟨20,13816831949968244736,1079033995,5⟩,⟨18,13816831949968244736,1078247563,5⟩,⟨54,13816831949968244736,18014399587467403,6⟩,⟨63,3152308032356220928,13835058056355954827,6⟩,⟨60,3152308032356220928,5764607524108025995,6⟩,⟨58,3152308032356220928,4899916395652890763,6⟩,⟨54,3152308032356220928,4629700418010661003,6⟩,⟨30,17293628454002230272,1342222475,5⟩,⟨24,17293628454002230272,285257867,5⟩,⟨20,17293628454002230272,269529227,5⟩,⟨60,17293628454002230272,1152921504875327627,6⟩,⟨30,14987803036938929152,1879089291,5⟩,⟨24,14987803036938929152,822124683,5⟩,⟨20,14987803036938929152,806396043,5⟩,⟨60,14987803036938929152,1152921505412194443,6⟩,⟨24,15996609354410492928,587243659,5⟩,⟨27,15996609354410492928,704684171,5⟩,⟨57,15996609354410492928,144115188646322315,6⟩,⟨20,16131717343381554176,540057739,5⟩,⟨53,16131717343381554176,9007199793750155,6⟩,⟨60,5611308613845124096,3458764514357452939,6⟩,⟨63,5611308613845124096,11529215046605381771,6⟩,⟨57,5611308613845124096,2449958197826461835,6⟩,⟨53,5611308613845124096,2314850209005346955,6⟩,⟨24,3458623175072678912,3506471051,5⟩,⟨20,3458623175072678912,3490742411,5⟩,⟨12,3458623175072678912,3489697931,5⟩,⟨60,3458623175072678912,1152921508096540811,6⟩,⟨24,4323314303528603648,3305144459,5⟩,⟨18,4323314303528603648,3288629387,5⟩,⟨10,4323314303528603648,3288368267,5⟩,⟨58,4323314303528603648,288230379440078987,6⟩,⟨20,4593530281186563072,3226501259,5⟩,⟨18,4593530281186563072,3225714827,5⟩,⟨54,4593530281186563072,18014401734934667,6⟩,⟨60,3152308031685137408,5764607526255493259,6⟩,⟨58,3152308031685137408,4899916397800358027,6⟩,⟨54,3152308031685137408,4629700420158128267,6⟩,⟨46,3152308031685137408,4611756390392823947,6⟩,⟨24,5764466184322024448,2969600139,5⟩,⟨20,5764466184322024448,2953871499,5⟩,⟨12,5764466184322024448,2952827019,5⟩,⟨60,5764466184322024448,1152921507559669899,6⟩,⟨24,6773272500854068224,2734719115,5⟩,⟨57,6773272500854068224,144115190793797771,6⟩,⟨20,6908380489690911744,2687533195,5⟩,⟨53,6908380489690911744,9007201941225611,6⟩,⟨60,5611308612637168640,3458764516504928395,6⟩,⟨57,5611308612637168640,2449958199973937291,6⟩,⟨53,5611308612637168640,2314850211152822411,6⟩,⟨45,5611308612637168640,2305878196270170251,6⟩,⟨24,8358539569891643392,2365620363,5⟩,⟨18,8358539569891643392,2349105291,5⟩,⟨10,8358539569891643392,2348844171,5⟩,⟨58,8358539569891643392,288230378500554891,6⟩,⟨24,8502654757967762432,2332065931,5⟩,⟨57,8502654757967762432,144115190391144587,6⟩,⟨58,8212163785926120448,864691130736869515,6⟩,⟨57,8212163785926120448,720575942661013643,6⟩,⟨51,8212163785926120448,578712554398843019,6⟩,⟨43,8212163785926120448,576469550678179979,6⟩,⟨60,233975473488794624,14987979562036527243,6⟩,⟨58,233975473488794624,14123288433581392011,6⟩,⟨54,233975473488794624,13853072455939162251,6⟩,⟨46,233975473488794624,13835128426173857931,6⟩,⟨60,387133045191480320,12682136552822833291,6⟩,⟨57,387133045191480320,11673330236291842187,6⟩,⟨53,387133045191480320,11538222247470727307,6⟩,⟨45,387133045191480320,11529250232588075147,6⟩,⟨58,1258605961366737920,10088063167457427595,6⟩,⟨57,1258605961366737920,9943947979381571723,6⟩,⟨51,1258605961366737920,9802084591119401099,6⟩,⟨43,1258605961366737920,9799841587398738059,6⟩,⟨54,1663938723923104768,9277415234530738315,6⟩,⟨53,1663938723923104768,9268408035275997323,6⟩,⟨51,1663938723923104768,9261652635834941579,6⟩]
set_option maxHeartbeats 600000000 in
theorem fixed_front : q7Frontier l6 16 8 (starting l6) = pinned24 := by decide +kernel


def catalogueRows : List (Nat × Nat) :=
  (List.range Center24Buckets.buckets.size).flatMap fun t =>
    ((Center24Buckets.buckets[t]?).getD []).map (fun m => (m,t))

namespace Joint24
open SPL SPP SFS SnakePairTail SnakePairSecond LeftToSolvePilot SnakeCenter SnakePairPrunedFirst Center24Buckets
def visit (p : Nat → Bool) : Nat → Nat → Bool
| 0,m => m == 0
| k+1,m => m == 0 || (p m.log2 && visit p k (m ^^^ oneBit m.log2))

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


def cover : Nat → Nat → Nat → Nat → Bool
| 0,x,_,m => known24 (m,x)
| k+1,x,f,m =>
  !stay l6 (k+1) ⟨x,f,0,0⟩ || visit (fun y =>
    cover k y (f &&& (l6.all ^^^ l6.adj[x]!)) (m ||| oneBit y)) 6 (f &&& l6.adj[x]!)
theorem cover_ok {k : Nat} {s : State} (hx : s.x < 64)
    (h : cover k s.x s.free s.selected = true) :
    (endpoints l6 k s).all known24 = true := by
  induction k generalizing s with
  | zero => simpa [endpoints,cover] using h
  | succ k ih =>
    apply List.all_eq_true.mpr
    intro m hm
    rw [endpoints] at hm
    split at hm
    · rename_i gate
      have allow : stay l6 (k+1) ⟨s.x,s.free,0,0⟩ = true := gate
      rw [cover,allow,Bool.not_true,Bool.false_or] at h
      obtain ⟨t,ht,u⟩ := List.mem_flatMap.mp hm
      obtain ⟨i,hi,eq⟩ := List.mem_filterMap.mp ht
      dsimp only at eq
      split at eq
      · rename_i free
        simp only [Option.some.injEq] at eq
        subst t
        have dim : i < 6 := Nat.lt_of_lt_of_le (List.mem_range.mp hi) (Nat.min_le_left _ _)
        let y := s.x ^^^ 2^i
        have hy : y < 64 := Nat.xor_lt_two_pow (n:=6) hx (Nat.pow_lt_pow_right (by decide) dim)
        have adj : l6.adj[s.x]!.testBit y = true := by
          rw [← configure6_exact]
          exact (neighbors_exact hx).trans (List.any_eq_true.mpr ⟨i,List.mem_range.mpr dim,by simp [y,Nat.shiftLeft_eq]⟩)
        have fy : (s.free &&& l6.adj[s.x]!).testBit y = true := by
          rw [Nat.testBit_and,adj,Bool.and_true]; exact free
        have child := visit_ok h fy
        exact List.all_eq_true.mp (ih hy child) m u
      · simp at eq
    · simp at hm
theorem branch {k : Nat} {s : State}
    (checks : ∀ t ∈ next l6 s, (endpoints l6 k t).all known24 = true) :
    (endpoints l6 (k+1) s).all known24 = true := by
  rw [endpoints]
  split
  · rw [List.all_flatMap]; exact List.all_eq_true.mpr checks
  · rfl
end Joint24
section
open SPP SPL SFS
namespace Joint24
abbrev Entry := Nat × Nat
def roomAt (p : Entry) :=
  let unused := l6.all ^^^ p.1
  room l6 25 (after l6 0 (xS l6 p.2 unused) ||| after l6 p.2 (xS l6 0 unused))
def alive := catalogueRows.filter roomAt
def gone := catalogueRows.filter fun p => !roomAt p
theorem cut {p : Entry} (h : roomAt p = false) : verify p.1 p.2 = true := by
  unfold verify
  rw [both]
  unfold roomAt at h
  simp only [h,Bool.not_false,Bool.true_or]
theorem rejects (p : Entry) (h : p ∈ gone) : verify p.1 p.2 = true :=
  cut (by simpa using (List.mem_filter.mp h).2)
theorem lift (hs : ∀ p ∈ alive, verify p.1 p.2 = true) (p : Entry) (h : p ∈ catalogueRows) :
    verify p.1 p.2 = true := by
  cases e : roomAt p with
  | false => exact cut e
  | true => exact hs p (List.mem_filter.mpr ⟨h,e⟩)
end Joint24
end
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
theorem node0 : (endpoints l6 16 ⟨29,18446620054636462080,536899787,5⟩).all known24 = true := by decide +kernel
theorem k1_0 : (endpoints l6 15 ⟨31,14987890722987048960,2952810699,5⟩).all known24 = true := by
  apply Joint24.cover_ok (by decide)
  decide +kernel
theorem k1_1 : (endpoints l6 15 ⟨25,14987890722987048960,838881483,5⟩).all known24 = true := by
  apply Joint24.cover_ok (by decide)
  decide +kernel
theorem k1_2 : (endpoints l6 15 ⟨21,14987890722987048960,807424203,5⟩).all known24 = true := by
  apply Joint24.cover_ok (by decide)
  decide +kernel
theorem k1_3 : (endpoints l6 15 ⟨61,14987890722987048960,2305843010019021003,6⟩).all known24 = true := by
  apply Joint24.cover_ok (by decide)
  decide +kernel
theorem node1 : (endpoints l6 16 ⟨29,17293733734383878144,805327051,5⟩).all known24 = true := by
  apply Joint24.branch
  intro t ht
  rw [show next l6 ⟨29,17293733734383878144,805327051,5⟩ = [⟨31,14987890722987048960,2952810699,5⟩,⟨25,14987890722987048960,838881483,5⟩,⟨21,14987890722987048960,807424203,5⟩,⟨61,14987890722987048960,2305843010019021003,6⟩] by decide +kernel] at ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact k1_0
  · exact k1_1
  · exact k1_2
  · exact k1_3
theorem k2_0 : (endpoints l6 15 ⟨25,17221676140245286912,318787787,5⟩).all known24 = true := by
  apply Joint24.cover_ok (by decide)
  decide +kernel
theorem k2_1 : (endpoints l6 15 ⟨26,17221676140245286912,352342219,5⟩).all known24 = true := by
  apply Joint24.cover_ok (by decide)
  decide +kernel
theorem k2_2 : (endpoints l6 15 ⟨56,17221676140245286912,72057594323161291,6⟩).all known24 = true := by
  apply Joint24.cover_ok (by decide)
  decide +kernel
theorem node2 : (endpoints l6 16 ⟨24,17293733734383878144,285233355,5⟩).all known24 = true := by
  apply Joint24.branch
  intro t ht
  rw [show next l6 ⟨24,17293733734383878144,285233355,5⟩ = [⟨25,17221676140245286912,318787787,5⟩,⟨26,17221676140245286912,352342219,5⟩,⟨56,17221676140245286912,72057594323161291,6⟩] by decide +kernel] at ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact k2_0
  · exact k2_1
  · exact k2_2
theorem k3_0 : (endpoints l6 15 ⟨21,17289230134754410496,271601867,5⟩).all known24 = true := by
  apply Joint24.cover_ok (by decide)
  decide +kernel
theorem k3_1 : (endpoints l6 15 ⟨52,17289230134754410496,4503599896875211,6⟩).all known24 = true := by
  apply Joint24.cover_ok (by decide)
  decide +kernel
theorem node3 : (endpoints l6 16 ⟨20,17293733734383878144,269504715,5⟩).all known24 = true := by
  apply Joint24.branch
  intro t ht
  rw [show next l6 ⟨20,17293733734383878144,269504715,5⟩ = [⟨21,17289230134754410496,271601867,5⟩,⟨52,17289230134754410496,4503599896875211,6⟩] by decide +kernel] at ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl | rfl
  · exact k3_0
  · exact k3_1
theorem k4_0 : (endpoints l6 15 ⟨61,10299643513077497856,3458764514088997067,6⟩).all known24 = true := by
  apply Joint24.cover_ok (by decide)
  decide +kernel
theorem k4_1 : (endpoints l6 15 ⟨62,10299643513077497856,5764607523302691019,6⟩).all known24 = true := by
  apply Joint24.cover_ok (by decide)
  decide +kernel
theorem k4_2 : (endpoints l6 15 ⟨56,10299643513077497856,1224979098913231051,6⟩).all known24 = true := by
  apply Joint24.cover_ok (by decide)
  decide +kernel
theorem k4_3 : (endpoints l6 15 ⟨52,10299643513077497856,1157425104502673611,6⟩).all known24 = true := by
  apply Joint24.cover_ok (by decide)
  decide +kernel
theorem node4 : (endpoints l6 16 ⟨60,17293733734383878144,1152921504875303115,6⟩).all known24 = true := by
  apply Joint24.branch
  intro t ht
  rw [show next l6 ⟨60,17293733734383878144,1152921504875303115,6⟩ = [⟨61,10299643513077497856,3458764514088997067,6⟩,⟨62,10299643513077497856,5764607523302691019,6⟩,⟨56,10299643513077497856,1224979098913231051,6⟩,⟨52,10299643513077497856,1157425104502673611,6⟩] by decide +kernel] at ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact k4_0
  · exact k4_1
  · exact k4_2
  · exact k4_3
theorem k5_0 : (endpoints l6 15 ⟨25,17581977303098859520,234898635,5⟩).all known24 = true := by
  apply Joint24.cover_ok (by decide)
  decide +kernel
theorem k5_1 : (endpoints l6 15 ⟨31,17581977303098859520,2348827851,5⟩).all known24 = true := by
  apply Joint24.cover_ok (by decide)
  decide +kernel
theorem k5_2 : (endpoints l6 15 ⟨59,17581977303098859520,576460752504767691,6⟩).all known24 = true := by
  apply Joint24.cover_ok (by decide)
  decide +kernel
theorem node5 : (endpoints l6 16 ⟨27,18158438057583321088,201344203,5⟩).all known24 = true := by
  apply Joint24.branch
  intro t ht
  rw [show next l6 ⟨27,18158438057583321088,201344203,5⟩ = [⟨25,17581977303098859520,234898635,5⟩,⟨31,17581977303098859520,2348827851,5⟩,⟨59,17581977303098859520,576460752504767691,6⟩] by decide +kernel] at ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact k5_0
  · exact k5_1
  · exact k5_2
theorem k6_0 : (endpoints l6 15 ⟨25,18086380463243403264,117458123,5⟩).all known24 = true := by
  apply Joint24.cover_ok (by decide)
  decide +kernel
theorem k6_1 : (endpoints l6 15 ⟨28,18086380463243403264,352339147,5⟩).all known24 = true := by
  apply Joint24.cover_ok (by decide)
  decide +kernel
theorem k6_2 : (endpoints l6 15 ⟨56,18086380463243403264,72057594121831627,6⟩).all known24 = true := by
  apply Joint24.cover_ok (by decide)
  decide +kernel
theorem node6 : (endpoints l6 16 ⟨24,18158438057583321088,83903691,5⟩).all known24 = true := by
  apply Joint24.branch
  intro t ht
  rw [show next l6 ⟨24,18158438057583321088,83903691,5⟩ = [⟨25,18086380463243403264,117458123,5⟩,⟨28,18086380463243403264,352339147,5⟩,⟨56,18086380463243403264,72057594121831627,6⟩] by decide +kernel] at ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact k6_0
  · exact k6_1
  · exact k6_2
theorem k7_0 : (endpoints l6 15 ⟨50,18157312157676478464,1125899974231243,6⟩).all known24 = true := by
  apply Joint24.cover_ok (by decide)
  decide +kernel
theorem node7 : (endpoints l6 16 ⟨18,18158438057583321088,67388619,5⟩).all known24 = true := by
  apply Joint24.branch
  intro t ht
  rw [show next l6 ⟨18,18158438057583321088,67388619,5⟩ = [⟨50,18157312157676478464,1125899974231243,6⟩] by decide +kernel] at ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl
  · exact k7_0
theorem k8_0 : (endpoints l6 15 ⟨59,12897107792907739136,864691128522261707,6⟩).all known24 = true := by
  apply Joint24.cover_ok (by decide)
  decide +kernel
theorem k8_1 : (endpoints l6 15 ⟨56,12897107792907739136,360287970256766155,6⟩).all known24 = true := by
  apply Joint24.cover_ok (by decide)
  decide +kernel
theorem k8_2 : (endpoints l6 15 ⟨62,12897107792907739136,4899916394646226123,6⟩).all known24 = true := by
  apply Joint24.cover_ok (by decide)
  decide +kernel
theorem k8_3 : (endpoints l6 15 ⟨50,12897107792907739136,289356276125680843,6⟩).all known24 = true := by
  apply Joint24.cover_ok (by decide)
  decide +kernel
theorem node8 : (endpoints l6 16 ⟨58,18158438057583321088,288230376218838219,6⟩).all known24 = true := by
  apply Joint24.branch
  intro t ht
  rw [show next l6 ⟨58,18158438057583321088,288230376218838219,6⟩ = [⟨59,12897107792907739136,864691128522261707,6⟩,⟨56,12897107792907739136,360287970256766155,6⟩,⟨62,12897107792907739136,4899916394646226123,6⟩,⟨50,12897107792907739136,289356276125680843,6⟩] by decide +kernel] at ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact k8_0
  · exact k8_1
  · exact k8_2
  · exact k8_3
theorem k9_0 : (endpoints l6 15 ⟨25,2305771764314275840,3791667403,5⟩).all known24 = true := by
  apply Joint24.cover_ok (by decide)
  decide +kernel
theorem k9_1 : (endpoints l6 15 ⟨21,2305771764314275840,3760210123,5⟩).all known24 = true := by
  apply Joint24.cover_ok (by decide)
  decide +kernel
theorem k9_2 : (endpoints l6 15 ⟨13,2305771764314275840,3758121163,5⟩).all known24 = true := by
  apply Joint24.cover_ok (by decide)
  decide +kernel
theorem k9_3 : (endpoints l6 15 ⟨61,2305771764314275840,2305843012971806923,6⟩).all known24 = true := by
  apply Joint24.cover_ok (by decide)
  decide +kernel
theorem node9 : (endpoints l6 16 ⟨29,4611614773563629568,3758112971,5⟩).all known24 = true := by
  apply Joint24.branch
  intro t ht
  rw [show next l6 ⟨29,4611614773563629568,3758112971,5⟩ = [⟨25,2305771764314275840,3791667403,5⟩,⟨21,2305771764314275840,3760210123,5⟩,⟨13,2305771764314275840,3758121163,5⟩,⟨61,2305771764314275840,2305843012971806923,6⟩] by decide +kernel] at ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact k9_0
  · exact k9_1
  · exact k9_2
  · exact k9_3
theorem k10_0 : (endpoints l6 15 ⟨25,4035154021226651648,3389014219,5⟩).all known24 = true := by
  apply Joint24.cover_ok (by decide)
  decide +kernel
theorem k10_1 : (endpoints l6 15 ⟨59,4035154021226651648,576460755658883275,6⟩).all known24 = true := by
  apply Joint24.cover_ok (by decide)
  decide +kernel
theorem node10 : (endpoints l6 16 ⟨27,4611614773563629568,3355459787,5⟩).all known24 = true := by
  apply Joint24.branch
  intro t ht
  rw [show next l6 ⟨27,4611614773563629568,3355459787,5⟩ = [⟨25,4035154021226651648,3389014219,5⟩,⟨59,4035154021226651648,576460755658883275,6⟩] by decide +kernel] at ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl | rfl
  · exact k10_0
  · exact k10_1
theorem k11_0 : (endpoints l6 15 ⟨61,1693141477539192832,11529215049289711819,6⟩).all known24 = true := by
  apply Joint24.cover_ok (by decide)
  decide +kernel
theorem k11_1 : (endpoints l6 15 ⟨59,1693141477539192832,9799832792379441355,6⟩).all known24 = true := by
  apply Joint24.cover_ok (by decide)
  decide +kernel
theorem k11_2 : (endpoints l6 15 ⟨55,1693141477539192832,9259400837094981835,6⟩).all known24 = true := by
  apply Joint24.cover_ok (by decide)
  decide +kernel
theorem k11_3 : (endpoints l6 15 ⟨47,1693141477539192832,9223512777564373195,6⟩).all known24 = true := by
  apply Joint24.cover_ok (by decide)
  decide +kernel
theorem node11 : (endpoints l6 16 ⟨63,4611614773563629568,9223372040076017867,6⟩).all known24 = true := by
  apply Joint24.branch
  intro t ht
  rw [show next l6 ⟨63,4611614773563629568,9223372040076017867,6⟩ = [⟨61,1693141477539192832,11529215049289711819,6⟩,⟨59,1693141477539192832,9799832792379441355,6⟩,⟨55,1693141477539192832,9259400837094981835,6⟩,⟨47,1693141477539192832,9223512777564373195,6⟩] by decide +kernel] at ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact k11_0
  · exact k11_1
  · exact k11_2
  · exact k11_3
theorem k12_0 : (endpoints l6 15 ⟨25,10376222296678596608,1912619211,5⟩).all known24 = true := by
  apply Joint24.cover_ok (by decide)
  decide +kernel
theorem k12_1 : (endpoints l6 15 ⟨21,10376222296678596608,1881161931,5⟩).all known24 = true := by
  apply Joint24.cover_ok (by decide)
  decide +kernel
theorem k12_2 : (endpoints l6 15 ⟨13,10376222296678596608,1879072971,5⟩).all known24 = true := by
  apply Joint24.cover_ok (by decide)
  decide +kernel
theorem k12_3 : (endpoints l6 15 ⟨61,10376222296678596608,2305843011092758731,6⟩).all known24 = true := by
  apply Joint24.cover_ok (by decide)
  decide +kernel
theorem node12 : (endpoints l6 16 ⟨29,12682065305927950336,1879064779,5⟩).all known24 = true := by
  apply Joint24.branch
  intro t ht
  rw [show next l6 ⟨29,12682065305927950336,1879064779,5⟩ = [⟨25,10376222296678596608,1912619211,5⟩,⟨21,10376222296678596608,1881161931,5⟩,⟨13,10376222296678596608,1879072971,5⟩,⟨61,10376222296678596608,2305843011092758731,6⟩] by decide +kernel] at ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact k12_0
  · exact k12_1
  · exact k12_2
  · exact k12_3
theorem k13_0 : (endpoints l6 15 ⟨25,12610007711856467968,1392525515,5⟩).all known24 = true := by
  apply Joint24.cover_ok (by decide)
  decide +kernel
theorem k13_1 : (endpoints l6 15 ⟨56,12610007711856467968,72057595396899019,6⟩).all known24 = true := by
  apply Joint24.cover_ok (by decide)
  decide +kernel
theorem node13 : (endpoints l6 16 ⟨24,12682065305927950336,1358971083,5⟩).all known24 = true := by
  apply Joint24.branch
  intro t ht
  rw [show next l6 ⟨24,12682065305927950336,1358971083,5⟩ = [⟨25,12610007711856467968,1392525515,5⟩,⟨56,12610007711856467968,72057595396899019,6⟩] by decide +kernel] at ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl | rfl
  · exact k13_0
  · exact k13_1
theorem k14_0 : (endpoints l6 15 ⟨21,12677561706298482688,1345339595,5⟩).all known24 = true := by
  apply Joint24.cover_ok (by decide)
  decide +kernel
theorem k14_1 : (endpoints l6 15 ⟨52,12677561706298482688,4503600970612939,6⟩).all known24 = true := by
  apply Joint24.cover_ok (by decide)
  decide +kernel
theorem node14 : (endpoints l6 16 ⟨20,12682065305927950336,1343242443,5⟩).all known24 = true := by
  apply Joint24.branch
  intro t ht
  rw [show next l6 ⟨20,12682065305927950336,1343242443,5⟩ = [⟨21,12677561706298482688,1345339595,5⟩,⟨52,12677561706298482688,4503600970612939,6⟩] by decide +kernel] at ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl | rfl
  · exact k14_0
  · exact k14_1
theorem k15_0 : (endpoints l6 15 ⟨61,10299643510862913536,3458764515162734795,6⟩).all known24 = true := by
  apply Joint24.cover_ok (by decide)
  decide +kernel
theorem k15_1 : (endpoints l6 15 ⟨56,10299643510862913536,1224979099986968779,6⟩).all known24 = true := by
  apply Joint24.cover_ok (by decide)
  decide +kernel
theorem k15_2 : (endpoints l6 15 ⟨52,10299643510862913536,1157425105576411339,6⟩).all known24 = true := by
  apply Joint24.cover_ok (by decide)
  decide +kernel
theorem k15_3 : (endpoints l6 15 ⟨44,10299643510862913536,1152939098135085259,6⟩).all known24 = true := by
  apply Joint24.cover_ok (by decide)
  decide +kernel
theorem node15 : (endpoints l6 16 ⟨60,12682065305927950336,1152921505949040843,6⟩).all known24 = true := by
  apply Joint24.branch
  intro t ht
  rw [show next l6 ⟨60,12682065305927950336,1152921505949040843,6⟩ = [⟨61,10299643510862913536,3458764515162734795,6⟩,⟨56,10299643510862913536,1224979099986968779,6⟩,⟨52,10299643510862913536,1157425105576411339,6⟩,⟨44,10299643510862913536,1152939098135085259,6⟩] by decide +kernel] at ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact k15_0
  · exact k15_1
  · exact k15_2
  · exact k15_3
theorem k16_0 : (endpoints l6 15 ⟨25,12970295682449547264,1308639435,5⟩).all known24 = true := by
  apply Joint24.cover_ok (by decide)
  decide +kernel
theorem k16_1 : (endpoints l6 15 ⟨59,12970295682449547264,576460753578508491,6⟩).all known24 = true := by
  apply Joint24.cover_ok (by decide)
  decide +kernel
theorem node16 : (endpoints l6 16 ⟨27,13546756434786525184,1275085003,5⟩).all known24 = true := by
  apply Joint24.branch
  intro t ht
  rw [show next l6 ⟨27,13546756434786525184,1275085003,5⟩ = [⟨25,12970295682449547264,1308639435,5⟩,⟨59,12970295682449547264,576460753578508491,6⟩] by decide +kernel] at ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl | rfl
  · exact k16_0
  · exact k16_1
theorem k17_0 : (endpoints l6 15 ⟨25,13474698840715042816,1191198923,5⟩).all known24 = true := by
  apply Joint24.cover_ok (by decide)
  decide +kernel
theorem k17_1 : (endpoints l6 15 ⟨56,13474698840715042816,72057595195572427,6⟩).all known24 = true := by
  apply Joint24.cover_ok (by decide)
  decide +kernel
theorem node17 : (endpoints l6 16 ⟨24,13546756434786525184,1157644491,5⟩).all known24 = true := by
  apply Joint24.branch
  intro t ht
  rw [show next l6 ⟨24,13546756434786525184,1157644491,5⟩ = [⟨25,13474698840715042816,1191198923,5⟩,⟨56,13474698840715042816,72057595195572427,6⟩] by decide +kernel] at ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl | rfl
  · exact k17_0
  · exact k17_1
theorem k18_0 : (endpoints l6 15 ⟨50,13545630534879682560,1125901047972043,6⟩).all known24 = true := by
  apply Joint24.cover_ok (by decide)
  decide +kernel
theorem node18 : (endpoints l6 16 ⟨18,13546756434786525184,1141129419,5⟩).all known24 = true := by
  apply Joint24.branch
  intro t ht
  rw [show next l6 ⟨18,13546756434786525184,1141129419,5⟩ = [⟨50,13545630534879682560,1125901047972043,6⟩] by decide +kernel] at ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl
  · exact k18_0
theorem k19_0 : (endpoints l6 15 ⟨59,12897107790491820032,864691129596002507,6⟩).all known24 = true := by
  apply Joint24.cover_ok (by decide)
  decide +kernel
theorem k19_1 : (endpoints l6 15 ⟨56,12897107790491820032,360287971330506955,6⟩).all known24 = true := by
  apply Joint24.cover_ok (by decide)
  decide +kernel
theorem k19_2 : (endpoints l6 15 ⟨50,12897107790491820032,289356277199421643,6⟩).all known24 = true := by
  apply Joint24.cover_ok (by decide)
  decide +kernel
theorem k19_3 : (endpoints l6 15 ⟨42,12897107790491820032,288234775339090123,6⟩).all known24 = true := by
  apply Joint24.cover_ok (by decide)
  decide +kernel
theorem node19 : (endpoints l6 16 ⟨58,13546756434786525184,288230377292579019,6⟩).all known24 = true := by
  apply Joint24.branch
  intro t ht
  rw [show next l6 ⟨58,13546756434786525184,288230377292579019,6⟩ = [⟨59,12897107790491820032,864691129596002507,6⟩,⟨56,12897107790491820032,360287971330506955,6⟩,⟨50,12897107790491820032,289356277199421643,6⟩,⟨42,12897107790491820032,288234775339090123,6⟩] by decide +kernel] at ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact k19_0
  · exact k19_1
  · exact k19_2
  · exact k19_3
theorem k20_0 : (endpoints l6 15 ⟨61,233975198942240768,16140901065569616075,6⟩).all known24 = true := by
  apply Joint24.cover_ok (by decide)
  decide +kernel
theorem k20_1 : (endpoints l6 15 ⟨59,233975198942240768,14411518808659345611,6⟩).all known24 = true := by
  apply Joint24.cover_ok (by decide)
  decide +kernel
theorem k20_2 : (endpoints l6 15 ⟨55,233975198942240768,13871086853374886091,6⟩).all known24 = true := by
  apply Joint24.cover_ok (by decide)
  decide +kernel
theorem k20_3 : (endpoints l6 15 ⟨47,233975198942240768,13835198793844277451,6⟩).all known24 = true := by
  apply Joint24.cover_ok (by decide)
  decide +kernel
theorem node20 : (endpoints l6 16 ⟨63,3152448494966677504,13835058056355922123,6⟩).all known24 = true := by
  apply Joint24.branch
  intro t ht
  rw [show next l6 ⟨63,3152448494966677504,13835058056355922123,6⟩ = [⟨61,233975198942240768,16140901065569616075,6⟩,⟨59,233975198942240768,14411518808659345611,6⟩,⟨55,233975198942240768,13871086853374886091,6⟩,⟨47,233975198942240768,13835198793844277451,6⟩] by decide +kernel] at ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact k20_0
  · exact k20_1
  · exact k20_2
  · exact k20_3
theorem k21_0 : (endpoints l6 15 ⟨61,770026699901640704,8070450533321687243,6⟩).all known24 = true := by
  apply Joint24.cover_ok (by decide)
  decide +kernel
theorem k21_1 : (endpoints l6 15 ⟨56,770026699901640704,5836665118145921227,6⟩).all known24 = true := by
  apply Joint24.cover_ok (by decide)
  decide +kernel
theorem k21_2 : (endpoints l6 15 ⟨52,770026699901640704,5769111123735363787,6⟩).all known24 = true := by
  apply Joint24.cover_ok (by decide)
  decide +kernel
theorem k21_3 : (endpoints l6 15 ⟨44,770026699901640704,5764625116294037707,6⟩).all known24 = true := by
  apply Joint24.cover_ok (by decide)
  decide +kernel
theorem node21 : (endpoints l6 16 ⟨60,3152448494966677504,5764607524107993291,6⟩).all known24 = true := by
  apply Joint24.branch
  intro t ht
  rw [show next l6 ⟨60,3152448494966677504,5764607524107993291,6⟩ = [⟨61,770026699901640704,8070450533321687243,6⟩,⟨56,770026699901640704,5836665118145921227,6⟩,⟨52,770026699901640704,5769111123735363787,6⟩,⟨44,770026699901640704,5764625116294037707,6⟩] by decide +kernel] at ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact k21_0
  · exact k21_1
  · exact k21_2
  · exact k21_3
theorem k22_0 : (endpoints l6 15 ⟨59,2502799850671972352,5476377147956281547,6⟩).all known24 = true := by
  apply Joint24.cover_ok (by decide)
  decide +kernel
theorem k22_1 : (endpoints l6 15 ⟨56,2502799850671972352,4971973989690785995,6⟩).all known24 = true := by
  apply Joint24.cover_ok (by decide)
  decide +kernel
theorem k22_2 : (endpoints l6 15 ⟨50,2502799850671972352,4901042295559700683,6⟩).all known24 = true := by
  apply Joint24.cover_ok (by decide)
  decide +kernel
theorem k22_3 : (endpoints l6 15 ⟨42,2502799850671972352,4899920793699369163,6⟩).all known24 = true := by
  apply Joint24.cover_ok (by decide)
  decide +kernel
theorem node22 : (endpoints l6 16 ⟨58,3152448494966677504,4899916395652858059,6⟩).all known24 = true := by
  apply Joint24.branch
  intro t ht
  rw [show next l6 ⟨58,3152448494966677504,4899916395652858059,6⟩ = [⟨59,2502799850671972352,5476377147956281547,6⟩,⟨56,2502799850671972352,4971973989690785995,6⟩,⟨50,2502799850671972352,4901042295559700683,6⟩,⟨42,2502799850671972352,4899920793699369163,6⟩] by decide +kernel] at ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact k22_0
  · exact k22_1
  · exact k22_2
  · exact k22_3
theorem k23_0 : (endpoints l6 15 ⟨55,3110790198413500416,4665729215029592267,6⟩).all known24 = true := by
  apply Joint24.cover_ok (by decide)
  decide +kernel
theorem k23_1 : (endpoints l6 15 ⟨52,3110790198413500416,4634204017637998795,6⟩).all known24 = true := by
  apply Joint24.cover_ok (by decide)
  decide +kernel
theorem k23_2 : (endpoints l6 15 ⟨50,3110790198413500416,4630826317917470923,6⟩).all known24 = true := by
  apply Joint24.cover_ok (by decide)
  decide +kernel
theorem node23 : (endpoints l6 16 ⟨54,3152448494966677504,4629700418010628299,6⟩).all known24 = true := by
  apply Joint24.branch
  intro t ht
  rw [show next l6 ⟨54,3152448494966677504,4629700418010628299,6⟩ = [⟨55,3110790198413500416,4665729215029592267,6⟩,⟨52,3110790198413500416,4634204017637998795,6⟩,⟨50,3110790198413500416,4630826317917470923,6⟩] by decide +kernel] at ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact k23_0
  · exact k23_1
  · exact k23_2
theorem k24_0 : (endpoints l6 15 ⟨25,14987750260380794880,838914187,5⟩).all known24 = true := by
  apply Joint24.cover_ok (by decide)
  decide +kernel
theorem k24_1 : (endpoints l6 15 ⟨21,14987750260380794880,807456907,5⟩).all known24 = true := by
  apply Joint24.cover_ok (by decide)
  decide +kernel
theorem k24_2 : (endpoints l6 15 ⟨61,14987750260380794880,2305843010019053707,6⟩).all known24 = true := by
  apply Joint24.cover_ok (by decide)
  decide +kernel
theorem node24 : (endpoints l6 16 ⟨29,17293593269630140416,805359755,5⟩).all known24 = true := by
  apply Joint24.branch
  intro t ht
  rw [show next l6 ⟨29,17293593269630140416,805359755,5⟩ = [⟨25,14987750260380794880,838914187,5⟩,⟨21,14987750260380794880,807456907,5⟩,⟨61,14987750260380794880,2305843010019053707,6⟩] by decide +kernel] at ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact k24_0
  · exact k24_1
  · exact k24_2
theorem k25_0 : (endpoints l6 15 ⟨25,17221535675491549184,318820491,5⟩).all known24 = true := by
  apply Joint24.cover_ok (by decide)
  decide +kernel
theorem k25_1 : (endpoints l6 15 ⟨26,17221535675491549184,352374923,5⟩).all known24 = true := by
  apply Joint24.cover_ok (by decide)
  decide +kernel
theorem k25_2 : (endpoints l6 15 ⟨56,17221535675491549184,72057594323193995,6⟩).all known24 = true := by
  apply Joint24.cover_ok (by decide)
  decide +kernel
theorem node25 : (endpoints l6 16 ⟨24,17293593269630140416,285266059,5⟩).all known24 = true := by
  apply Joint24.branch
  intro t ht
  rw [show next l6 ⟨24,17293593269630140416,285266059,5⟩ = [⟨25,17221535675491549184,318820491,5⟩,⟨26,17221535675491549184,352374923,5⟩,⟨56,17221535675491549184,72057594323193995,6⟩] by decide +kernel] at ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact k25_0
  · exact k25_1
  · exact k25_2
theorem k26_0 : (endpoints l6 15 ⟨21,17289089669996478464,271634571,5⟩).all known24 = true := by
  apply Joint24.cover_ok (by decide)
  decide +kernel
theorem k26_1 : (endpoints l6 15 ⟨22,17289089669996478464,273731723,5⟩).all known24 = true := by
  apply Joint24.cover_ok (by decide)
  decide +kernel
theorem k26_2 : (endpoints l6 15 ⟨52,17289089669996478464,4503599896907915,6⟩).all known24 = true := by
  apply Joint24.cover_ok (by decide)
  decide +kernel
theorem node26 : (endpoints l6 16 ⟨20,17293593269630140416,269537419,5⟩).all known24 = true := by
  apply Joint24.branch
  intro t ht
  rw [show next l6 ⟨20,17293593269630140416,269537419,5⟩ = [⟨21,17289089669996478464,271634571,5⟩,⟨22,17289089669996478464,273731723,5⟩,⟨52,17289089669996478464,4503599896907915,6⟩] by decide +kernel] at ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact k26_0
  · exact k26_1
  · exact k26_2
theorem k27_0 : (endpoints l6 15 ⟨61,10299503048323760128,3458764514089029771,6⟩).all known24 = true := by
  apply Joint24.cover_ok (by decide)
  decide +kernel
theorem k27_1 : (endpoints l6 15 ⟨62,10299503048323760128,5764607523302723723,6⟩).all known24 = true := by
  apply Joint24.cover_ok (by decide)
  decide +kernel
theorem k27_2 : (endpoints l6 15 ⟨56,10299503048323760128,1224979098913263755,6⟩).all known24 = true := by
  apply Joint24.cover_ok (by decide)
  decide +kernel
theorem k27_3 : (endpoints l6 15 ⟨52,10299503048323760128,1157425104502706315,6⟩).all known24 = true := by
  apply Joint24.cover_ok (by decide)
  decide +kernel
theorem node27 : (endpoints l6 16 ⟨60,17293593269630140416,1152921504875335819,6⟩).all known24 = true := by
  apply Joint24.branch
  intro t ht
  rw [show next l6 ⟨60,17293593269630140416,1152921504875335819,6⟩ = [⟨61,10299503048323760128,3458764514089029771,6⟩,⟨62,10299503048323760128,5764607523302723723,6⟩,⟨56,10299503048323760128,1224979098913263755,6⟩,⟨52,10299503048323760128,1157425104502706315,6⟩] by decide +kernel] at ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact k27_0
  · exact k27_1
  · exact k27_2
  · exact k27_3
theorem k28_0 : (endpoints l6 15 ⟨25,17581836840492597248,234931339,5⟩).all known24 = true := by
  apply Joint24.cover_ok (by decide)
  decide +kernel
theorem k28_1 : (endpoints l6 15 ⟨59,17581836840492597248,576460752504800395,6⟩).all known24 = true := by
  apply Joint24.cover_ok (by decide)
  decide +kernel
theorem node28 : (endpoints l6 16 ⟨27,18158297592829575168,201376907,5⟩).all known24 = true := by
  apply Joint24.branch
  intro t ht
  rw [show next l6 ⟨27,18158297592829575168,201376907,5⟩ = [⟨25,17581836840492597248,234931339,5⟩,⟨59,17581836840492597248,576460752504800395,6⟩] by decide +kernel] at ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl | rfl
  · exact k28_0
  · exact k28_1
theorem k29_0 : (endpoints l6 15 ⟨25,18086239998489657344,117490827,5⟩).all known24 = true := by
  apply Joint24.cover_ok (by decide)
  decide +kernel
theorem k29_1 : (endpoints l6 15 ⟨28,18086239998489657344,352371851,5⟩).all known24 = true := by
  apply Joint24.cover_ok (by decide)
  decide +kernel
theorem k29_2 : (endpoints l6 15 ⟨56,18086239998489657344,72057594121864331,6⟩).all known24 = true := by
  apply Joint24.cover_ok (by decide)
  decide +kernel
theorem node29 : (endpoints l6 16 ⟨24,18158297592829575168,83936395,5⟩).all known24 = true := by
  apply Joint24.branch
  intro t ht
  rw [show next l6 ⟨24,18158297592829575168,83936395,5⟩ = [⟨25,18086239998489657344,117490827,5⟩,⟨28,18086239998489657344,352371851,5⟩,⟨56,18086239998489657344,72057594121864331,6⟩] by decide +kernel] at ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact k29_0
  · exact k29_1
  · exact k29_2
theorem k30_0 : (endpoints l6 15 ⟨22,18157171692918538240,71615627,5⟩).all known24 = true := by
  apply Joint24.cover_ok (by decide)
  decide +kernel
theorem k30_1 : (endpoints l6 15 ⟨50,18157171692918538240,1125899974263947,6⟩).all known24 = true := by
  apply Joint24.cover_ok (by decide)
  decide +kernel
theorem node30 : (endpoints l6 16 ⟨18,18158297592829575168,67421323,5⟩).all known24 = true := by
  apply Joint24.branch
  intro t ht
  rw [show next l6 ⟨18,18158297592829575168,67421323,5⟩ = [⟨22,18157171692918538240,71615627,5⟩,⟨50,18157171692918538240,1125899974263947,6⟩] by decide +kernel] at ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl | rfl
  · exact k30_0
  · exact k30_1
theorem k31_0 : (endpoints l6 15 ⟨59,12896967328153993216,864691128522294411,6⟩).all known24 = true := by
  apply Joint24.cover_ok (by decide)
  decide +kernel
theorem k31_1 : (endpoints l6 15 ⟨56,12896967328153993216,360287970256798859,6⟩).all known24 = true := by
  apply Joint24.cover_ok (by decide)
  decide +kernel
theorem k31_2 : (endpoints l6 15 ⟨62,12896967328153993216,4899916394646258827,6⟩).all known24 = true := by
  apply Joint24.cover_ok (by decide)
  decide +kernel
theorem k31_3 : (endpoints l6 15 ⟨50,12896967328153993216,289356276125713547,6⟩).all known24 = true := by
  apply Joint24.cover_ok (by decide)
  decide +kernel
theorem node31 : (endpoints l6 16 ⟨58,18158297592829575168,288230376218870923,6⟩).all known24 = true := by
  apply Joint24.branch
  intro t ht
  rw [show next l6 ⟨58,18158297592829575168,288230376218870923,6⟩ = [⟨59,12896967328153993216,864691128522294411,6⟩,⟨56,12896967328153993216,360287970256798859,6⟩,⟨62,12896967328153993216,4899916394646258827,6⟩,⟨50,12896967328153993216,289356276125713547,6⟩] by decide +kernel] at ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact k31_0
  · exact k31_1
  · exact k31_2
  · exact k31_3
theorem k32_0 : (endpoints l6 15 ⟨25,10376081834068148224,1912651915,5⟩).all known24 = true := by
  apply Joint24.cover_ok (by decide)
  decide +kernel
theorem k32_1 : (endpoints l6 15 ⟨21,10376081834068148224,1881194635,5⟩).all known24 = true := by
  apply Joint24.cover_ok (by decide)
  decide +kernel
theorem k32_2 : (endpoints l6 15 ⟨61,10376081834068148224,2305843011092791435,6⟩).all known24 = true := by
  apply Joint24.cover_ok (by decide)
  decide +kernel
theorem node32 : (endpoints l6 16 ⟨29,12681924843317493760,1879097483,5⟩).all known24 = true := by
  apply Joint24.branch
  intro t ht
  rw [show next l6 ⟨29,12681924843317493760,1879097483,5⟩ = [⟨25,10376081834068148224,1912651915,5⟩,⟨21,10376081834068148224,1881194635,5⟩,⟨61,10376081834068148224,2305843011092791435,6⟩] by decide +kernel] at ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact k32_0
  · exact k32_1
  · exact k32_2
theorem k33_0 : (endpoints l6 15 ⟨25,12609867249246011392,1392558219,5⟩).all known24 = true := by
  apply Joint24.cover_ok (by decide)
  decide +kernel
theorem k33_1 : (endpoints l6 15 ⟨56,12609867249246011392,72057595396931723,6⟩).all known24 = true := by
  apply Joint24.cover_ok (by decide)
  decide +kernel
theorem node33 : (endpoints l6 16 ⟨24,12681924843317493760,1359003787,5⟩).all known24 = true := by
  apply Joint24.branch
  intro t ht
  rw [show next l6 ⟨24,12681924843317493760,1359003787,5⟩ = [⟨25,12609867249246011392,1392558219,5⟩,⟨56,12609867249246011392,72057595396931723,6⟩] by decide +kernel] at ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl | rfl
  · exact k33_0
  · exact k33_1
theorem k34_0 : (endpoints l6 15 ⟨21,12677421243688026112,1345372299,5⟩).all known24 = true := by
  apply Joint24.cover_ok (by decide)
  decide +kernel
theorem k34_1 : (endpoints l6 15 ⟨52,12677421243688026112,4503600970645643,6⟩).all known24 = true := by
  apply Joint24.cover_ok (by decide)
  decide +kernel
theorem node34 : (endpoints l6 16 ⟨20,12681924843317493760,1343275147,5⟩).all known24 = true := by
  apply Joint24.branch
  intro t ht
  rw [show next l6 ⟨20,12681924843317493760,1343275147,5⟩ = [⟨21,12677421243688026112,1345372299,5⟩,⟨52,12677421243688026112,4503600970645643,6⟩] by decide +kernel] at ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl | rfl
  · exact k34_0
  · exact k34_1
theorem k35_0 : (endpoints l6 15 ⟨61,10299503048252456960,3458764515162767499,6⟩).all known24 = true := by
  apply Joint24.cover_ok (by decide)
  decide +kernel
theorem k35_1 : (endpoints l6 15 ⟨56,10299503048252456960,1224979099987001483,6⟩).all known24 = true := by
  apply Joint24.cover_ok (by decide)
  decide +kernel
theorem k35_2 : (endpoints l6 15 ⟨52,10299503048252456960,1157425105576444043,6⟩).all known24 = true := by
  apply Joint24.cover_ok (by decide)
  decide +kernel
theorem k35_3 : (endpoints l6 15 ⟨44,10299503048252456960,1152939098135117963,6⟩).all known24 = true := by
  apply Joint24.cover_ok (by decide)
  decide +kernel
theorem node35 : (endpoints l6 16 ⟨60,12681924843317493760,1152921505949073547,6⟩).all known24 = true := by
  apply Joint24.branch
  intro t ht
  rw [show next l6 ⟨60,12681924843317493760,1152921505949073547,6⟩ = [⟨61,10299503048252456960,3458764515162767499,6⟩,⟨56,10299503048252456960,1224979099987001483,6⟩,⟨52,10299503048252456960,1157425105576444043,6⟩,⟨44,10299503048252456960,1152939098135117963,6⟩] by decide +kernel] at ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact k35_0
  · exact k35_1
  · exact k35_2
  · exact k35_3
theorem k36_0 : (endpoints l6 15 ⟨25,12970155219839090688,1308672139,5⟩).all known24 = true := by
  apply Joint24.cover_ok (by decide)
  decide +kernel
theorem k36_1 : (endpoints l6 15 ⟨59,12970155219839090688,576460753578541195,6⟩).all known24 = true := by
  apply Joint24.cover_ok (by decide)
  decide +kernel
theorem node36 : (endpoints l6 16 ⟨27,13546615972176068608,1275117707,5⟩).all known24 = true := by
  apply Joint24.branch
  intro t ht
  rw [show next l6 ⟨27,13546615972176068608,1275117707,5⟩ = [⟨25,12970155219839090688,1308672139,5⟩,⟨59,12970155219839090688,576460753578541195,6⟩] by decide +kernel] at ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl | rfl
  · exact k36_0
  · exact k36_1
theorem k37_0 : (endpoints l6 15 ⟨25,13474558378104586240,1191231627,5⟩).all known24 = true := by
  apply Joint24.cover_ok (by decide)
  decide +kernel
theorem k37_1 : (endpoints l6 15 ⟨56,13474558378104586240,72057595195605131,6⟩).all known24 = true := by
  apply Joint24.cover_ok (by decide)
  decide +kernel
theorem node37 : (endpoints l6 16 ⟨24,13546615972176068608,1157677195,5⟩).all known24 = true := by
  apply Joint24.branch
  intro t ht
  rw [show next l6 ⟨24,13546615972176068608,1157677195,5⟩ = [⟨25,13474558378104586240,1191231627,5⟩,⟨56,13474558378104586240,72057595195605131,6⟩] by decide +kernel] at ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl | rfl
  · exact k37_0
  · exact k37_1
theorem k38_0 : (endpoints l6 15 ⟨50,13545490072269225984,1125901048004747,6⟩).all known24 = true := by
  apply Joint24.cover_ok (by decide)
  decide +kernel
theorem node38 : (endpoints l6 16 ⟨18,13546615972176068608,1141162123,5⟩).all known24 = true := by
  apply Joint24.branch
  intro t ht
  rw [show next l6 ⟨18,13546615972176068608,1141162123,5⟩ = [⟨50,13545490072269225984,1125901048004747,6⟩] by decide +kernel] at ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl
  · exact k38_0
theorem k39_0 : (endpoints l6 15 ⟨59,12896967327881363456,864691129596035211,6⟩).all known24 = true := by
  apply Joint24.cover_ok (by decide)
  decide +kernel
theorem k39_1 : (endpoints l6 15 ⟨56,12896967327881363456,360287971330539659,6⟩).all known24 = true := by
  apply Joint24.cover_ok (by decide)
  decide +kernel
theorem k39_2 : (endpoints l6 15 ⟨50,12896967327881363456,289356277199454347,6⟩).all known24 = true := by
  apply Joint24.cover_ok (by decide)
  decide +kernel
theorem k39_3 : (endpoints l6 15 ⟨42,12896967327881363456,288234775339122827,6⟩).all known24 = true := by
  apply Joint24.cover_ok (by decide)
  decide +kernel
theorem node39 : (endpoints l6 16 ⟨58,13546615972176068608,288230377292611723,6⟩).all known24 = true := by
  apply Joint24.branch
  intro t ht
  rw [show next l6 ⟨58,13546615972176068608,288230377292611723,6⟩ = [⟨59,12896967327881363456,864691129596035211,6⟩,⟨56,12896967327881363456,360287971330539659,6⟩,⟨50,12896967327881363456,289356277199454347,6⟩,⟨42,12896967327881363456,288234775339122827,6⟩] by decide +kernel] at ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact k39_0
  · exact k39_1
  · exact k39_2
  · exact k39_3
theorem k40_0 : (endpoints l6 15 ⟨21,13812328350338777088,1081131147,5⟩).all known24 = true := by
  apply Joint24.cover_ok (by decide)
  decide +kernel
theorem k40_1 : (endpoints l6 15 ⟨52,13812328350338777088,4503600706404491,6⟩).all known24 = true := by
  apply Joint24.cover_ok (by decide)
  decide +kernel
theorem node40 : (endpoints l6 16 ⟨20,13816831949968244736,1079033995,5⟩).all known24 = true := by
  apply Joint24.branch
  intro t ht
  rw [show next l6 ⟨20,13816831949968244736,1079033995,5⟩ = [⟨21,13812328350338777088,1081131147,5⟩,⟨52,13812328350338777088,4503600706404491,6⟩] by decide +kernel] at ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl | rfl
  · exact k40_0
  · exact k40_1
theorem k41_0 : (endpoints l6 15 ⟨50,13815706050061402112,1125900985090187,6⟩).all known24 = true := by
  apply Joint24.cover_ok (by decide)
  decide +kernel
theorem node41 : (endpoints l6 16 ⟨18,13816831949968244736,1078247563,5⟩).all known24 = true := by
  apply Joint24.branch
  intro t ht
  rw [show next l6 ⟨18,13816831949968244736,1078247563,5⟩ = [⟨50,13815706050061402112,1125900985090187,6⟩] by decide +kernel] at ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl
  · exact k41_0
theorem k42_0 : (endpoints l6 15 ⟨55,13775173378537160704,54043196606431371,6⟩).all known24 = true := by
  apply Joint24.cover_ok (by decide)
  decide +kernel
theorem k42_1 : (endpoints l6 15 ⟨52,13775173378537160704,22517999214837899,6⟩).all known24 = true := by
  apply Joint24.cover_ok (by decide)
  decide +kernel
theorem k42_2 : (endpoints l6 15 ⟨50,13775173378537160704,19140299494310027,6⟩).all known24 = true := by
  apply Joint24.cover_ok (by decide)
  decide +kernel
theorem k42_3 : (endpoints l6 15 ⟨38,13775173378537160704,18014674465374347,6⟩).all known24 = true := by
  apply Joint24.cover_ok (by decide)
  decide +kernel
theorem node42 : (endpoints l6 16 ⟨54,13816831949968244736,18014399587467403,6⟩).all known24 = true := by
  apply Joint24.branch
  intro t ht
  rw [show next l6 ⟨54,13816831949968244736,18014399587467403,6⟩ = [⟨55,13775173378537160704,54043196606431371,6⟩,⟨52,13775173378537160704,22517999214837899,6⟩,⟨50,13775173378537160704,19140299494310027,6⟩,⟨38,13775173378537160704,18014674465374347,6⟩] by decide +kernel] at ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact k42_0
  · exact k42_1
  · exact k42_2
  · exact k42_3
theorem k43_0 : (endpoints l6 15 ⟨61,233975473820139520,16140901065569648779,6⟩).all known24 = true := by
  apply Joint24.cover_ok (by decide)
  decide +kernel
theorem k43_1 : (endpoints l6 15 ⟨59,233975473820139520,14411518808659378315,6⟩).all known24 = true := by
  apply Joint24.cover_ok (by decide)
  decide +kernel
theorem k43_2 : (endpoints l6 15 ⟨55,233975473820139520,13871086853374918795,6⟩).all known24 = true := by
  apply Joint24.cover_ok (by decide)
  decide +kernel
theorem node43 : (endpoints l6 16 ⟨63,3152308032356220928,13835058056355954827,6⟩).all known24 = true := by
  apply Joint24.branch
  intro t ht
  rw [show next l6 ⟨63,3152308032356220928,13835058056355954827,6⟩ = [⟨61,233975473820139520,16140901065569648779,6⟩,⟨59,233975473820139520,14411518808659378315,6⟩,⟨55,233975473820139520,13871086853374918795,6⟩] by decide +kernel] at ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact k43_0
  · exact k43_1
  · exact k43_2
theorem k44_0 : (endpoints l6 15 ⟨61,769886237291184128,8070450533321719947,6⟩).all known24 = true := by
  apply Joint24.cover_ok (by decide)
  decide +kernel
theorem k44_1 : (endpoints l6 15 ⟨56,769886237291184128,5836665118145953931,6⟩).all known24 = true := by
  apply Joint24.cover_ok (by decide)
  decide +kernel
theorem k44_2 : (endpoints l6 15 ⟨52,769886237291184128,5769111123735396491,6⟩).all known24 = true := by
  apply Joint24.cover_ok (by decide)
  decide +kernel
theorem k44_3 : (endpoints l6 15 ⟨44,769886237291184128,5764625116294070411,6⟩).all known24 = true := by
  apply Joint24.cover_ok (by decide)
  decide +kernel
theorem node44 : (endpoints l6 16 ⟨60,3152308032356220928,5764607524108025995,6⟩).all known24 = true := by
  apply Joint24.branch
  intro t ht
  rw [show next l6 ⟨60,3152308032356220928,5764607524108025995,6⟩ = [⟨61,769886237291184128,8070450533321719947,6⟩,⟨56,769886237291184128,5836665118145953931,6⟩,⟨52,769886237291184128,5769111123735396491,6⟩,⟨44,769886237291184128,5764625116294070411,6⟩] by decide +kernel] at ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact k44_0
  · exact k44_1
  · exact k44_2
  · exact k44_3
theorem k45_0 : (endpoints l6 15 ⟨59,2502659388061515776,5476377147956314251,6⟩).all known24 = true := by
  apply Joint24.cover_ok (by decide)
  decide +kernel
theorem k45_1 : (endpoints l6 15 ⟨56,2502659388061515776,4971973989690818699,6⟩).all known24 = true := by
  apply Joint24.cover_ok (by decide)
  decide +kernel
theorem k45_2 : (endpoints l6 15 ⟨50,2502659388061515776,4901042295559733387,6⟩).all known24 = true := by
  apply Joint24.cover_ok (by decide)
  decide +kernel
theorem k45_3 : (endpoints l6 15 ⟨42,2502659388061515776,4899920793699401867,6⟩).all known24 = true := by
  apply Joint24.cover_ok (by decide)
  decide +kernel
theorem node45 : (endpoints l6 16 ⟨58,3152308032356220928,4899916395652890763,6⟩).all known24 = true := by
  apply Joint24.branch
  intro t ht
  rw [show next l6 ⟨58,3152308032356220928,4899916395652890763,6⟩ = [⟨59,2502659388061515776,5476377147956314251,6⟩,⟨56,2502659388061515776,4971973989690818699,6⟩,⟨50,2502659388061515776,4901042295559733387,6⟩,⟨42,2502659388061515776,4899920793699401867,6⟩] by decide +kernel] at ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact k45_0
  · exact k45_1
  · exact k45_2
  · exact k45_3
theorem k46_0 : (endpoints l6 15 ⟨55,3110649460925136896,4665729215029624971,6⟩).all known24 = true := by
  apply Joint24.cover_ok (by decide)
  decide +kernel
theorem k46_1 : (endpoints l6 15 ⟨52,3110649460925136896,4634204017638031499,6⟩).all known24 = true := by
  apply Joint24.cover_ok (by decide)
  decide +kernel
theorem k46_2 : (endpoints l6 15 ⟨50,3110649460925136896,4630826317917503627,6⟩).all known24 = true := by
  apply Joint24.cover_ok (by decide)
  decide +kernel
theorem k46_3 : (endpoints l6 15 ⟨38,3110649460925136896,4629700692888567947,6⟩).all known24 = true := by
  apply Joint24.cover_ok (by decide)
  decide +kernel
theorem node46 : (endpoints l6 16 ⟨54,3152308032356220928,4629700418010661003,6⟩).all known24 = true := by
  apply Joint24.branch
  intro t ht
  rw [show next l6 ⟨54,3152308032356220928,4629700418010661003,6⟩ = [⟨55,3110649460925136896,4665729215029624971,6⟩,⟨52,3110649460925136896,4634204017638031499,6⟩,⟨50,3110649460925136896,4630826317917503627,6⟩,⟨38,3110649460925136896,4629700692888567947,6⟩] by decide +kernel] at ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact k46_0
  · exact k46_1
  · exact k46_2
  · exact k46_3
theorem k47_0 : (endpoints l6 15 ⟨26,12681942435503539200,1409331339,5⟩).all known24 = true := by
  apply Joint24.cover_ok (by decide)
  decide +kernel
theorem k47_1 : (endpoints l6 15 ⟨22,12681942435503539200,1346416779,5⟩).all known24 = true := by
  apply Joint24.cover_ok (by decide)
  decide +kernel
theorem k47_2 : (endpoints l6 15 ⟨62,12681942435503539200,4611686019769610379,6⟩).all known24 = true := by
  apply Joint24.cover_ok (by decide)
  decide +kernel
theorem node47 : (endpoints l6 16 ⟨30,17293628454002230272,1342222475,5⟩).all known24 = true := by
  apply Joint24.branch
  intro t ht
  rw [show next l6 ⟨30,17293628454002230272,1342222475,5⟩ = [⟨26,12681942435503539200,1409331339,5⟩,⟨22,12681942435503539200,1346416779,5⟩,⟨62,12681942435503539200,4611686019769610379,6⟩] by decide +kernel] at ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact k47_0
  · exact k47_1
  · exact k47_2
theorem k48_0 : (endpoints l6 15 ⟨25,17221570859863639040,318812299,5⟩).all known24 = true := by
  apply Joint24.cover_ok (by decide)
  decide +kernel
theorem k48_1 : (endpoints l6 15 ⟨26,17221570859863639040,352366731,5⟩).all known24 = true := by
  apply Joint24.cover_ok (by decide)
  decide +kernel
theorem k48_2 : (endpoints l6 15 ⟨56,17221570859863639040,72057594323185803,6⟩).all known24 = true := by
  apply Joint24.cover_ok (by decide)
  decide +kernel
theorem node48 : (endpoints l6 16 ⟨24,17293628454002230272,285257867,5⟩).all known24 = true := by
  apply Joint24.branch
  intro t ht
  rw [show next l6 ⟨24,17293628454002230272,285257867,5⟩ = [⟨25,17221570859863639040,318812299,5⟩,⟨26,17221570859863639040,352366731,5⟩,⟨56,17221570859863639040,72057594323185803,6⟩] by decide +kernel] at ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact k48_0
  · exact k48_1
  · exact k48_2
theorem k49_0 : (endpoints l6 15 ⟨21,17289124854368568320,271626379,5⟩).all known24 = true := by
  apply Joint24.cover_ok (by decide)
  decide +kernel
theorem k49_1 : (endpoints l6 15 ⟨22,17289124854368568320,273723531,5⟩).all known24 = true := by
  apply Joint24.cover_ok (by decide)
  decide +kernel
theorem k49_2 : (endpoints l6 15 ⟨52,17289124854368568320,4503599896899723,6⟩).all known24 = true := by
  apply Joint24.cover_ok (by decide)
  decide +kernel
theorem node49 : (endpoints l6 16 ⟨20,17293628454002230272,269529227,5⟩).all known24 = true := by
  apply Joint24.branch
  intro t ht
  rw [show next l6 ⟨20,17293628454002230272,269529227,5⟩ = [⟨21,17289124854368568320,271626379,5⟩,⟨22,17289124854368568320,273723531,5⟩,⟨52,17289124854368568320,4503599896899723,6⟩] by decide +kernel] at ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact k49_0
  · exact k49_1
  · exact k49_2
theorem k50_0 : (endpoints l6 15 ⟨61,10299538232695849984,3458764514089021579,6⟩).all known24 = true := by
  apply Joint24.cover_ok (by decide)
  decide +kernel
theorem k50_1 : (endpoints l6 15 ⟨62,10299538232695849984,5764607523302715531,6⟩).all known24 = true := by
  apply Joint24.cover_ok (by decide)
  decide +kernel
theorem k50_2 : (endpoints l6 15 ⟨56,10299538232695849984,1224979098913255563,6⟩).all known24 = true := by
  apply Joint24.cover_ok (by decide)
  decide +kernel
theorem k50_3 : (endpoints l6 15 ⟨52,10299538232695849984,1157425104502698123,6⟩).all known24 = true := by
  apply Joint24.cover_ok (by decide)
  decide +kernel
theorem node50 : (endpoints l6 16 ⟨60,17293628454002230272,1152921504875327627,6⟩).all known24 = true := by
  apply Joint24.branch
  intro t ht
  rw [show next l6 ⟨60,17293628454002230272,1152921504875327627,6⟩ = [⟨61,10299538232695849984,3458764514089021579,6⟩,⟨62,10299538232695849984,5764607523302715531,6⟩,⟨56,10299538232695849984,1224979098913255563,6⟩,⟨52,10299538232695849984,1157425104502698123,6⟩] by decide +kernel] at ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact k50_0
  · exact k50_1
  · exact k50_2
  · exact k50_3
theorem k51_0 : (endpoints l6 15 ⟨26,10376117018440238080,1946198155,5⟩).all known24 = true := by
  apply Joint24.cover_ok (by decide)
  decide +kernel
theorem k51_1 : (endpoints l6 15 ⟨22,10376117018440238080,1883283595,5⟩).all known24 = true := by
  apply Joint24.cover_ok (by decide)
  decide +kernel
theorem k51_2 : (endpoints l6 15 ⟨62,10376117018440238080,4611686020306477195,6⟩).all known24 = true := by
  apply Joint24.cover_ok (by decide)
  decide +kernel
theorem node51 : (endpoints l6 16 ⟨30,14987803036938929152,1879089291,5⟩).all known24 = true := by
  apply Joint24.branch
  intro t ht
  rw [show next l6 ⟨30,14987803036938929152,1879089291,5⟩ = [⟨26,10376117018440238080,1946198155,5⟩,⟨22,10376117018440238080,1883283595,5⟩,⟨62,10376117018440238080,4611686020306477195,6⟩] by decide +kernel] at ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact k51_0
  · exact k51_1
  · exact k51_2
theorem k52_0 : (endpoints l6 15 ⟨26,14915745442833892352,889233547,5⟩).all known24 = true := by
  apply Joint24.cover_ok (by decide)
  decide +kernel
theorem k52_1 : (endpoints l6 15 ⟨56,14915745442833892352,72057594860052619,6⟩).all known24 = true := by
  apply Joint24.cover_ok (by decide)
  decide +kernel
theorem node52 : (endpoints l6 16 ⟨24,14987803036938929152,822124683,5⟩).all known24 = true := by
  apply Joint24.branch
  intro t ht
  rw [show next l6 ⟨24,14987803036938929152,822124683,5⟩ = [⟨26,14915745442833892352,889233547,5⟩,⟨56,14915745442833892352,72057594860052619,6⟩] by decide +kernel] at ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl | rfl
  · exact k52_0
  · exact k52_1
theorem k53_0 : (endpoints l6 15 ⟨22,14983299437307364352,810590347,5⟩).all known24 = true := by
  apply Joint24.cover_ok (by decide)
  decide +kernel
theorem k53_1 : (endpoints l6 15 ⟨52,14983299437307364352,4503600433766539,6⟩).all known24 = true := by
  apply Joint24.cover_ok (by decide)
  decide +kernel
theorem node53 : (endpoints l6 16 ⟨20,14987803036938929152,806396043,5⟩).all known24 = true := by
  apply Joint24.branch
  intro t ht
  rw [show next l6 ⟨20,14987803036938929152,806396043,5⟩ = [⟨22,14983299437307364352,810590347,5⟩,⟨52,14983299437307364352,4503600433766539,6⟩] by decide +kernel] at ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl | rfl
  · exact k53_0
  · exact k53_1
theorem k54_0 : (endpoints l6 15 ⟨62,10299538232660198400,5764607523839582347,6⟩).all known24 = true := by
  apply Joint24.cover_ok (by decide)
  decide +kernel
theorem k54_1 : (endpoints l6 15 ⟨56,10299538232660198400,1224979099450122379,6⟩).all known24 = true := by
  apply Joint24.cover_ok (by decide)
  decide +kernel
theorem k54_2 : (endpoints l6 15 ⟨52,10299538232660198400,1157425105039564939,6⟩).all known24 = true := by
  apply Joint24.cover_ok (by decide)
  decide +kernel
theorem k54_3 : (endpoints l6 15 ⟨44,10299538232660198400,1152939097598238859,6⟩).all known24 = true := by
  apply Joint24.cover_ok (by decide)
  decide +kernel
theorem node54 : (endpoints l6 16 ⟨60,14987803036938929152,1152921505412194443,6⟩).all known24 = true := by
  apply Joint24.branch
  intro t ht
  rw [show next l6 ⟨60,14987803036938929152,1152921505412194443,6⟩ = [⟨62,10299538232660198400,5764607523839582347,6⟩,⟨56,10299538232660198400,1224979099450122379,6⟩,⟨52,10299538232660198400,1157425105039564939,6⟩,⟨44,10299538232660198400,1152939097598238859,6⟩] by decide +kernel] at ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact k54_0
  · exact k54_1
  · exact k54_2
  · exact k54_3
theorem k55_0 : (endpoints l6 15 ⟨26,15924551760305456128,654352523,5⟩).all known24 = true := by
  apply Joint24.cover_ok (by decide)
  decide +kernel
theorem k55_1 : (endpoints l6 15 ⟨56,15924551760305456128,72057594625171595,6⟩).all known24 = true := by
  apply Joint24.cover_ok (by decide)
  decide +kernel
theorem node55 : (endpoints l6 16 ⟨24,15996609354410492928,587243659,5⟩).all known24 = true := by
  apply Joint24.branch
  intro t ht
  rw [show next l6 ⟨24,15996609354410492928,587243659,5⟩ = [⟨26,15924551760305456128,654352523,5⟩,⟨56,15924551760305456128,72057594625171595,6⟩] by decide +kernel] at ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl | rfl
  · exact k55_0
  · exact k55_1
theorem k56_0 : (endpoints l6 15 ⟨26,15420148602039960576,771793035,5⟩).all known24 = true := by
  apply Joint24.cover_ok (by decide)
  decide +kernel
theorem k56_1 : (endpoints l6 15 ⟨59,15420148602039960576,576460753008107659,6⟩).all known24 = true := by
  apply Joint24.cover_ok (by decide)
  decide +kernel
theorem node56 : (endpoints l6 16 ⟨27,15996609354410492928,704684171,5⟩).all known24 = true := by
  apply Joint24.branch
  intro t ht
  rw [show next l6 ⟨27,15996609354410492928,704684171,5⟩ = [⟨26,15420148602039960576,771793035,5⟩,⟨59,15420148602039960576,576460753008107659,6⟩] by decide +kernel] at ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl | rfl
  · exact k56_0
  · exact k56_1
theorem k57_0 : (endpoints l6 15 ⟨56,15347525859092464640,216172782684250251,6⟩).all known24 = true := by
  apply Joint24.cover_ok (by decide)
  decide +kernel
theorem k57_1 : (endpoints l6 15 ⟨59,15347525859092464640,720575940949745803,6⟩).all known24 = true := by
  apply Joint24.cover_ok (by decide)
  decide +kernel
theorem k57_2 : (endpoints l6 15 ⟨49,15347525859092464640,144678138599743627,6⟩).all known24 = true := by
  apply Joint24.cover_ok (by decide)
  decide +kernel
theorem k57_3 : (endpoints l6 15 ⟨41,15347525859092464640,144117387669577867,6⟩).all known24 = true := by
  apply Joint24.cover_ok (by decide)
  decide +kernel
theorem node57 : (endpoints l6 16 ⟨57,15996609354410492928,144115188646322315,6⟩).all known24 = true := by
  apply Joint24.branch
  intro t ht
  rw [show next l6 ⟨57,15996609354410492928,144115188646322315,6⟩ = [⟨56,15347525859092464640,216172782684250251,6⟩,⟨59,15347525859092464640,720575940949745803,6⟩,⟨49,15347525859092464640,144678138599743627,6⟩,⟨41,15347525859092464640,144117387669577867,6⟩] by decide +kernel] at ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact k57_0
  · exact k57_1
  · exact k57_2
  · exact k57_3
theorem k58_0 : (endpoints l6 15 ⟨22,16127213743749989376,544252043,5⟩).all known24 = true := by
  apply Joint24.cover_ok (by decide)
  decide +kernel
theorem k58_1 : (endpoints l6 15 ⟨52,16127213743749989376,4503600167428235,6⟩).all known24 = true := by
  apply Joint24.cover_ok (by decide)
  decide +kernel
theorem node58 : (endpoints l6 16 ⟨20,16131717343381554176,540057739,5⟩).all known24 = true := by
  apply Joint24.branch
  intro t ht
  rw [show next l6 ⟨20,16131717343381554176,540057739,5⟩ = [⟨22,16127213743749989376,544252043,5⟩,⟨52,16127213743749989376,4503600167428235,6⟩] by decide +kernel] at ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl | rfl
  · exact k58_0
  · exact k58_1
theorem k59_0 : (endpoints l6 15 ⟨52,16090621859342844928,13510799421120651,6⟩).all known24 = true := by
  apply Joint24.cover_ok (by decide)
  decide +kernel
theorem k59_1 : (endpoints l6 15 ⟨55,16090621859342844928,45035996812714123,6⟩).all known24 = true := by
  apply Joint24.cover_ok (by decide)
  decide +kernel
theorem k59_2 : (endpoints l6 15 ⟨49,16090621859342844928,9570149747171467,6⟩).all known24 = true := by
  apply Joint24.cover_ok (by decide)
  decide +kernel
theorem k59_3 : (endpoints l6 15 ⟨37,16090621859342844928,9007337232703627,6⟩).all known24 = true := by
  apply Joint24.cover_ok (by decide)
  decide +kernel
theorem node59 : (endpoints l6 16 ⟨53,16131717343381554176,9007199793750155,6⟩).all known24 = true := by
  apply Joint24.branch
  intro t ht
  rw [show next l6 ⟨53,16131717343381554176,9007199793750155,6⟩ = [⟨52,16090621859342844928,13510799421120651,6⟩,⟨55,16090621859342844928,45035996812714123,6⟩,⟨49,16090621859342844928,9570149747171467,6⟩,⟨37,16090621859342844928,9007337232703627,6⟩] by decide +kernel] at ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact k59_0
  · exact k59_1
  · exact k59_2
  · exact k59_3
theorem k60_0 : (endpoints l6 15 ⟨62,923043809566393344,8070450532784840843,6⟩).all known24 = true := by
  apply Joint24.cover_ok (by decide)
  decide +kernel
theorem k60_1 : (endpoints l6 15 ⟨56,923043809566393344,3530822108395380875,6⟩).all known24 = true := by
  apply Joint24.cover_ok (by decide)
  decide +kernel
theorem k60_2 : (endpoints l6 15 ⟨52,923043809566393344,3463268113984823435,6⟩).all known24 = true := by
  apply Joint24.cover_ok (by decide)
  decide +kernel
theorem k60_3 : (endpoints l6 15 ⟨44,923043809566393344,3458782106543497355,6⟩).all known24 = true := by
  apply Joint24.cover_ok (by decide)
  decide +kernel
theorem node60 : (endpoints l6 16 ⟨60,5611308613845124096,3458764514357452939,6⟩).all known24 = true := by
  apply Joint24.branch
  intro t ht
  rw [show next l6 ⟨60,5611308613845124096,3458764514357452939,6⟩ = [⟨62,923043809566393344,8070450532784840843,6⟩,⟨56,923043809566393344,3530822108395380875,6⟩,⟨52,923043809566393344,3463268113984823435,6⟩,⟨44,923043809566393344,3458782106543497355,6⟩] by decide +kernel] at ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact k60_0
  · exact k60_1
  · exact k60_2
  · exact k60_3
theorem k61_0 : (endpoints l6 15 ⟨62,387133046095348736,16140901065032769675,6⟩).all known24 = true := by
  apply Joint24.cover_ok (by decide)
  decide +kernel
theorem k61_1 : (endpoints l6 15 ⟨59,387133046095348736,12105675798908805259,6⟩).all known24 = true := by
  apply Joint24.cover_ok (by decide)
  decide +kernel
theorem k61_2 : (endpoints l6 15 ⟨55,387133046095348736,11565243843624345739,6⟩).all known24 = true := by
  apply Joint24.cover_ok (by decide)
  decide +kernel
theorem node61 : (endpoints l6 16 ⟨63,5611308613845124096,11529215046605381771,6⟩).all known24 = true := by
  apply Joint24.branch
  intro t ht
  rw [show next l6 ⟨63,5611308613845124096,11529215046605381771,6⟩ = [⟨62,387133046095348736,16140901065032769675,6⟩,⟨59,387133046095348736,12105675798908805259,6⟩,⟨55,387133046095348736,11565243843624345739,6⟩] by decide +kernel] at ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact k61_0
  · exact k61_1
  · exact k61_2
theorem k62_0 : (endpoints l6 15 ⟨56,4962225118527095808,2522015791864389771,6⟩).all known24 = true := by
  apply Joint24.cover_ok (by decide)
  decide +kernel
theorem k62_1 : (endpoints l6 15 ⟨59,4962225118527095808,3026418950129885323,6⟩).all known24 = true := by
  apply Joint24.cover_ok (by decide)
  decide +kernel
theorem k62_2 : (endpoints l6 15 ⟨49,4962225118527095808,2450521147779883147,6⟩).all known24 = true := by
  apply Joint24.cover_ok (by decide)
  decide +kernel
theorem k62_3 : (endpoints l6 15 ⟨41,4962225118527095808,2449960396849717387,6⟩).all known24 = true := by
  apply Joint24.cover_ok (by decide)
  decide +kernel
theorem node62 : (endpoints l6 16 ⟨57,5611308613845124096,2449958197826461835,6⟩).all known24 = true := by
  apply Joint24.branch
  intro t ht
  rw [show next l6 ⟨57,5611308613845124096,2449958197826461835,6⟩ = [⟨56,4962225118527095808,2522015791864389771,6⟩,⟨59,4962225118527095808,3026418950129885323,6⟩,⟨49,4962225118527095808,2450521147779883147,6⟩,⟨41,4962225118527095808,2449960396849717387,6⟩] by decide +kernel] at ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact k62_0
  · exact k62_1
  · exact k62_2
  · exact k62_3
theorem k63_0 : (endpoints l6 15 ⟨52,5570213129806414848,2319353808632717451,6⟩).all known24 = true := by
  apply Joint24.cover_ok (by decide)
  decide +kernel
theorem k63_1 : (endpoints l6 15 ⟨55,5570213129806414848,2350879006024310923,6⟩).all known24 = true := by
  apply Joint24.cover_ok (by decide)
  decide +kernel
theorem k63_2 : (endpoints l6 15 ⟨49,5570213129806414848,2315413158958768267,6⟩).all known24 = true := by
  apply Joint24.cover_ok (by decide)
  decide +kernel
theorem k63_3 : (endpoints l6 15 ⟨37,5570213129806414848,2314850346444300427,6⟩).all known24 = true := by
  apply Joint24.cover_ok (by decide)
  decide +kernel
theorem node63 : (endpoints l6 16 ⟨53,5611308613845124096,2314850209005346955,6⟩).all known24 = true := by
  apply Joint24.branch
  intro t ht
  rw [show next l6 ⟨53,5611308613845124096,2314850209005346955,6⟩ = [⟨52,5570213129806414848,2319353808632717451,6⟩,⟨55,5570213129806414848,2350879006024310923,6⟩,⟨49,5570213129806414848,2315413158958768267,6⟩,⟨37,5570213129806414848,2314850346444300427,6⟩] by decide +kernel] at ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact k63_0
  · exact k63_1
  · exact k63_2
  · exact k63_3
theorem k64_0 : (endpoints l6 15 ⟨25,3386565581001196544,3540025483,5⟩).all known24 = true := by
  apply Joint24.cover_ok (by decide)
  decide +kernel
theorem k64_1 : (endpoints l6 15 ⟨56,3386565581001196544,72057597544398987,6⟩).all known24 = true := by
  apply Joint24.cover_ok (by decide)
  decide +kernel
theorem node64 : (endpoints l6 16 ⟨24,3458623175072678912,3506471051,5⟩).all known24 = true := by
  apply Joint24.branch
  intro t ht
  rw [show next l6 ⟨24,3458623175072678912,3506471051,5⟩ = [⟨25,3386565581001196544,3540025483,5⟩,⟨56,3386565581001196544,72057597544398987,6⟩] by decide +kernel] at ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl | rfl
  · exact k64_0
  · exact k64_1
theorem k65_0 : (endpoints l6 15 ⟨21,3454119575443211264,3492839563,5⟩).all known24 = true := by
  apply Joint24.cover_ok (by decide)
  decide +kernel
theorem k65_1 : (endpoints l6 15 ⟨52,3454119575443211264,4503603118112907,6⟩).all known24 = true := by
  apply Joint24.cover_ok (by decide)
  decide +kernel
theorem node65 : (endpoints l6 16 ⟨20,3458623175072678912,3490742411,5⟩).all known24 = true := by
  apply Joint24.branch
  intro t ht
  rw [show next l6 ⟨20,3458623175072678912,3490742411,5⟩ = [⟨21,3454119575443211264,3492839563,5⟩,⟨52,3454119575443211264,4503603118112907,6⟩] by decide +kernel] at ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl | rfl
  · exact k65_0
  · exact k65_1
theorem k66_0 : (endpoints l6 15 ⟨44,3458605582886634496,17595675742347,6⟩).all known24 = true := by
  apply Joint24.cover_ok (by decide)
  decide +kernel
theorem node66 : (endpoints l6 16 ⟨12,3458623175072678912,3489697931,5⟩).all known24 = true := by
  apply Joint24.branch
  intro t ht
  rw [show next l6 ⟨12,3458623175072678912,3489697931,5⟩ = [⟨44,3458605582886634496,17595675742347,6⟩] by decide +kernel] at ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl
  · exact k66_0
theorem k67_0 : (endpoints l6 15 ⟨61,1076201380007642112,3458764517310234763,6⟩).all known24 = true := by
  apply Joint24.cover_ok (by decide)
  decide +kernel
theorem k67_1 : (endpoints l6 15 ⟨56,1076201380007642112,1224979102134468747,6⟩).all known24 = true := by
  apply Joint24.cover_ok (by decide)
  decide +kernel
theorem k67_2 : (endpoints l6 15 ⟨52,1076201380007642112,1157425107723911307,6⟩).all known24 = true := by
  apply Joint24.cover_ok (by decide)
  decide +kernel
theorem k67_3 : (endpoints l6 15 ⟨44,1076201380007642112,1152939100282585227,6⟩).all known24 = true := by
  apply Joint24.cover_ok (by decide)
  decide +kernel
theorem node67 : (endpoints l6 16 ⟨60,3458623175072678912,1152921508096540811,6⟩).all known24 = true := by
  apply Joint24.branch
  intro t ht
  rw [show next l6 ⟨60,3458623175072678912,1152921508096540811,6⟩ = [⟨61,1076201380007642112,3458764517310234763,6⟩,⟨56,1076201380007642112,1224979102134468747,6⟩,⟨52,1076201380007642112,1157425107723911307,6⟩,⟨44,1076201380007642112,1152939100282585227,6⟩] by decide +kernel] at ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact k67_0
  · exact k67_1
  · exact k67_2
  · exact k67_3
theorem k68_0 : (endpoints l6 15 ⟨25,4251256709457121280,3338698891,5⟩).all known24 = true := by
  apply Joint24.cover_ok (by decide)
  decide +kernel
theorem k68_1 : (endpoints l6 15 ⟨56,4251256709457121280,72057597343072395,6⟩).all known24 = true := by
  apply Joint24.cover_ok (by decide)
  decide +kernel
theorem node68 : (endpoints l6 16 ⟨24,4323314303528603648,3305144459,5⟩).all known24 = true := by
  apply Joint24.branch
  intro t ht
  rw [show next l6 ⟨24,4323314303528603648,3305144459,5⟩ = [⟨25,4251256709457121280,3338698891,5⟩,⟨56,4251256709457121280,72057597343072395,6⟩] by decide +kernel] at ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl | rfl
  · exact k68_0
  · exact k68_1
theorem k69_0 : (endpoints l6 15 ⟨50,4322188403621761024,1125903195472011,6⟩).all known24 = true := by
  apply Joint24.cover_ok (by decide)
  decide +kernel
theorem node69 : (endpoints l6 16 ⟨18,4323314303528603648,3288629387,5⟩).all known24 = true := by
  apply Joint24.branch
  intro t ht
  rw [show next l6 ⟨18,4323314303528603648,3288629387,5⟩ = [⟨50,4322188403621761024,1125903195472011,6⟩] by decide +kernel] at ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl
  · exact k69_0
theorem k70_0 : (endpoints l6 15 ⟨42,4323309905482092544,4401334879371,6⟩).all known24 = true := by
  apply Joint24.cover_ok (by decide)
  decide +kernel
theorem node70 : (endpoints l6 16 ⟨10,4323314303528603648,3288368267,5⟩).all known24 = true := by
  apply Joint24.branch
  intro t ht
  rw [show next l6 ⟨10,4323314303528603648,3288368267,5⟩ = [⟨42,4323309905482092544,4401334879371,6⟩] by decide +kernel] at ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl
  · exact k70_0
theorem k71_0 : (endpoints l6 15 ⟨59,3673665659233898496,864691131743502475,6⟩).all known24 = true := by
  apply Joint24.cover_ok (by decide)
  decide +kernel
theorem k71_1 : (endpoints l6 15 ⟨56,3673665659233898496,360287973478006923,6⟩).all known24 = true := by
  apply Joint24.cover_ok (by decide)
  decide +kernel
theorem k71_2 : (endpoints l6 15 ⟨50,3673665659233898496,289356279346921611,6⟩).all known24 = true := by
  apply Joint24.cover_ok (by decide)
  decide +kernel
theorem k71_3 : (endpoints l6 15 ⟨42,3673665659233898496,288234777486590091,6⟩).all known24 = true := by
  apply Joint24.cover_ok (by decide)
  decide +kernel
theorem node71 : (endpoints l6 16 ⟨58,4323314303528603648,288230379440078987,6⟩).all known24 = true := by
  apply Joint24.branch
  intro t ht
  rw [show next l6 ⟨58,4323314303528603648,288230379440078987,6⟩ = [⟨59,3673665659233898496,864691131743502475,6⟩,⟨56,3673665659233898496,360287973478006923,6⟩,⟨50,3673665659233898496,289356279346921611,6⟩,⟨42,3673665659233898496,288234777486590091,6⟩] by decide +kernel] at ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact k71_0
  · exact k71_1
  · exact k71_2
  · exact k71_3
theorem k72_0 : (endpoints l6 15 ⟨21,4589026681557095424,3228598411,5⟩).all known24 = true := by
  apply Joint24.cover_ok (by decide)
  decide +kernel
theorem k72_1 : (endpoints l6 15 ⟨52,4589026681557095424,4503602853871755,6⟩).all known24 = true := by
  apply Joint24.cover_ok (by decide)
  decide +kernel
theorem node72 : (endpoints l6 16 ⟨20,4593530281186563072,3226501259,5⟩).all known24 = true := by
  apply Joint24.branch
  intro t ht
  rw [show next l6 ⟨20,4593530281186563072,3226501259,5⟩ = [⟨21,4589026681557095424,3228598411,5⟩,⟨52,4589026681557095424,4503602853871755,6⟩] by decide +kernel] at ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl | rfl
  · exact k72_0
  · exact k72_1
theorem k73_0 : (endpoints l6 15 ⟨50,4592404381279720448,1125903132557451,6⟩).all known24 = true := by
  apply Joint24.cover_ok (by decide)
  decide +kernel
theorem node73 : (endpoints l6 16 ⟨18,4593530281186563072,3225714827,5⟩).all known24 = true := by
  apply Joint24.branch
  intro t ht
  rw [show next l6 ⟨18,4593530281186563072,3225714827,5⟩ = [⟨50,4592404381279720448,1125903132557451,6⟩] by decide +kernel] at ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl
  · exact k73_0
theorem k74_0 : (endpoints l6 15 ⟨55,4551871709755479040,54043198753898635,6⟩).all known24 = true := by
  apply Joint24.cover_ok (by decide)
  decide +kernel
theorem k74_1 : (endpoints l6 15 ⟨52,4551871709755479040,22518001362305163,6⟩).all known24 = true := by
  apply Joint24.cover_ok (by decide)
  decide +kernel
theorem k74_2 : (endpoints l6 15 ⟨50,4551871709755479040,19140301641777291,6⟩).all known24 = true := by
  apply Joint24.cover_ok (by decide)
  decide +kernel
theorem k74_3 : (endpoints l6 15 ⟨38,4551871709755479040,18014676612841611,6⟩).all known24 = true := by
  apply Joint24.cover_ok (by decide)
  decide +kernel
theorem node74 : (endpoints l6 16 ⟨54,4593530281186563072,18014401734934667,6⟩).all known24 = true := by
  apply Joint24.branch
  intro t ht
  rw [show next l6 ⟨54,4593530281186563072,18014401734934667,6⟩ = [⟨55,4551871709755479040,54043198753898635,6⟩,⟨52,4551871709755479040,22518001362305163,6⟩,⟨50,4551871709755479040,19140301641777291,6⟩,⟨38,4551871709755479040,18014676612841611,6⟩] by decide +kernel] at ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact k74_0
  · exact k74_1
  · exact k74_2
  · exact k74_3
theorem k75_0 : (endpoints l6 15 ⟨61,769886236620100608,8070450535469187211,6⟩).all known24 = true := by
  apply Joint24.cover_ok (by decide)
  decide +kernel
theorem k75_1 : (endpoints l6 15 ⟨56,769886236620100608,5836665120293421195,6⟩).all known24 = true := by
  apply Joint24.cover_ok (by decide)
  decide +kernel
theorem k75_2 : (endpoints l6 15 ⟨52,769886236620100608,5769111125882863755,6⟩).all known24 = true := by
  apply Joint24.cover_ok (by decide)
  decide +kernel
theorem k75_3 : (endpoints l6 15 ⟨44,769886236620100608,5764625118441537675,6⟩).all known24 = true := by
  apply Joint24.cover_ok (by decide)
  decide +kernel
theorem node75 : (endpoints l6 16 ⟨60,3152308031685137408,5764607526255493259,6⟩).all known24 = true := by
  apply Joint24.branch
  intro t ht
  rw [show next l6 ⟨60,3152308031685137408,5764607526255493259,6⟩ = [⟨61,769886236620100608,8070450535469187211,6⟩,⟨56,769886236620100608,5836665120293421195,6⟩,⟨52,769886236620100608,5769111125882863755,6⟩,⟨44,769886236620100608,5764625118441537675,6⟩] by decide +kernel] at ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact k75_0
  · exact k75_1
  · exact k75_2
  · exact k75_3
theorem k76_0 : (endpoints l6 15 ⟨59,2502659387390432256,5476377150103781515,6⟩).all known24 = true := by
  apply Joint24.cover_ok (by decide)
  decide +kernel
theorem k76_1 : (endpoints l6 15 ⟨56,2502659387390432256,4971973991838285963,6⟩).all known24 = true := by
  apply Joint24.cover_ok (by decide)
  decide +kernel
theorem k76_2 : (endpoints l6 15 ⟨50,2502659387390432256,4901042297707200651,6⟩).all known24 = true := by
  apply Joint24.cover_ok (by decide)
  decide +kernel
theorem k76_3 : (endpoints l6 15 ⟨42,2502659387390432256,4899920795846869131,6⟩).all known24 = true := by
  apply Joint24.cover_ok (by decide)
  decide +kernel
theorem node76 : (endpoints l6 16 ⟨58,3152308031685137408,4899916397800358027,6⟩).all known24 = true := by
  apply Joint24.branch
  intro t ht
  rw [show next l6 ⟨58,3152308031685137408,4899916397800358027,6⟩ = [⟨59,2502659387390432256,5476377150103781515,6⟩,⟨56,2502659387390432256,4971973991838285963,6⟩,⟨50,2502659387390432256,4901042297707200651,6⟩,⟨42,2502659387390432256,4899920795846869131,6⟩] by decide +kernel] at ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact k76_0
  · exact k76_1
  · exact k76_2
  · exact k76_3
theorem k77_0 : (endpoints l6 15 ⟨55,3110649460254053376,4665729217177092235,6⟩).all known24 = true := by
  apply Joint24.cover_ok (by decide)
  decide +kernel
theorem k77_1 : (endpoints l6 15 ⟨52,3110649460254053376,4634204019785498763,6⟩).all known24 = true := by
  apply Joint24.cover_ok (by decide)
  decide +kernel
theorem k77_2 : (endpoints l6 15 ⟨50,3110649460254053376,4630826320064970891,6⟩).all known24 = true := by
  apply Joint24.cover_ok (by decide)
  decide +kernel
theorem k77_3 : (endpoints l6 15 ⟨38,3110649460254053376,4629700695036035211,6⟩).all known24 = true := by
  apply Joint24.cover_ok (by decide)
  decide +kernel
theorem node77 : (endpoints l6 16 ⟨54,3152308031685137408,4629700420158128267,6⟩).all known24 = true := by
  apply Joint24.branch
  intro t ht
  rw [show next l6 ⟨54,3152308031685137408,4629700420158128267,6⟩ = [⟨55,3110649460254053376,4665729217177092235,6⟩,⟨52,3110649460254053376,4634204019785498763,6⟩,⟨50,3110649460254053376,4630826320064970891,6⟩,⟨38,3110649460254053376,4629700695036035211,6⟩] by decide +kernel] at ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact k77_0
  · exact k77_1
  · exact k77_2
  · exact k77_3
theorem k78_0 : (endpoints l6 15 ⟨44,3152285766574674944,4611773982578868363,6⟩).all known24 = true := by
  apply Joint24.cover_ok (by decide)
  decide +kernel
theorem k78_1 : (endpoints l6 15 ⟨42,3152285766574674944,4611760788439335051,6⟩).all known24 = true := by
  apply Joint24.cover_ok (by decide)
  decide +kernel
theorem k78_2 : (endpoints l6 15 ⟨38,3152285766574674944,4611756665270730891,6⟩).all known24 = true := by
  apply Joint24.cover_ok (by decide)
  decide +kernel
theorem node78 : (endpoints l6 16 ⟨46,3152308031685137408,4611756390392823947,6⟩).all known24 = true := by
  apply Joint24.branch
  intro t ht
  rw [show next l6 ⟨46,3152308031685137408,4611756390392823947,6⟩ = [⟨44,3152285766574674944,4611773982578868363,6⟩,⟨42,3152285766574674944,4611760788439335051,6⟩,⟨38,3152285766574674944,4611756665270730891,6⟩] by decide +kernel] at ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact k78_0
  · exact k78_1
  · exact k78_2
theorem k79_0 : (endpoints l6 15 ⟨26,5692408590216987648,3036709003,5⟩).all known24 = true := by
  apply Joint24.cover_ok (by decide)
  decide +kernel
theorem k79_1 : (endpoints l6 15 ⟨56,5692408590216987648,72057597007528075,6⟩).all known24 = true := by
  apply Joint24.cover_ok (by decide)
  decide +kernel
theorem node79 : (endpoints l6 16 ⟨24,5764466184322024448,2969600139,5⟩).all known24 = true := by
  apply Joint24.branch
  intro t ht
  rw [show next l6 ⟨24,5764466184322024448,2969600139,5⟩ = [⟨26,5692408590216987648,3036709003,5⟩,⟨56,5692408590216987648,72057597007528075,6⟩] by decide +kernel] at ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl | rfl
  · exact k79_0
  · exact k79_1
theorem k80_0 : (endpoints l6 15 ⟨22,5759962584690459648,2958065803,5⟩).all known24 = true := by
  apply Joint24.cover_ok (by decide)
  decide +kernel
theorem k80_1 : (endpoints l6 15 ⟨52,5759962584690459648,4503602581241995,6⟩).all known24 = true := by
  apply Joint24.cover_ok (by decide)
  decide +kernel
theorem node80 : (endpoints l6 16 ⟨20,5764466184322024448,2953871499,5⟩).all known24 = true := by
  apply Joint24.branch
  intro t ht
  rw [show next l6 ⟨20,5764466184322024448,2953871499,5⟩ = [⟨22,5759962584690459648,2958065803,5⟩,⟨52,5759962584690459648,4503602581241995,6⟩] by decide +kernel] at ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl | rfl
  · exact k80_0
  · exact k80_1
theorem k81_0 : (endpoints l6 15 ⟨44,5764448592135980032,17595138871435,6⟩).all known24 = true := by
  apply Joint24.cover_ok (by decide)
  decide +kernel
theorem node81 : (endpoints l6 16 ⟨12,5764466184322024448,2952827019,5⟩).all known24 = true := by
  apply Joint24.branch
  intro t ht
  rw [show next l6 ⟨12,5764466184322024448,2952827019,5⟩ = [⟨44,5764448592135980032,17595138871435,6⟩] by decide +kernel] at ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl
  · exact k81_0
theorem k82_0 : (endpoints l6 15 ⟨62,1076201380043293696,5764607525987057803,6⟩).all known24 = true := by
  apply Joint24.cover_ok (by decide)
  decide +kernel
theorem k82_1 : (endpoints l6 15 ⟨56,1076201380043293696,1224979101597597835,6⟩).all known24 = true := by
  apply Joint24.cover_ok (by decide)
  decide +kernel
theorem k82_2 : (endpoints l6 15 ⟨52,1076201380043293696,1157425107187040395,6⟩).all known24 = true := by
  apply Joint24.cover_ok (by decide)
  decide +kernel
theorem k82_3 : (endpoints l6 15 ⟨44,1076201380043293696,1152939099745714315,6⟩).all known24 = true := by
  apply Joint24.cover_ok (by decide)
  decide +kernel
theorem node82 : (endpoints l6 16 ⟨60,5764466184322024448,1152921507559669899,6⟩).all known24 = true := by
  apply Joint24.branch
  intro t ht
  rw [show next l6 ⟨60,5764466184322024448,1152921507559669899,6⟩ = [⟨62,1076201380043293696,5764607525987057803,6⟩,⟨56,1076201380043293696,1224979101597597835,6⟩,⟨52,1076201380043293696,1157425107187040395,6⟩,⟨44,1076201380043293696,1152939099745714315,6⟩] by decide +kernel] at ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact k82_0
  · exact k82_1
  · exact k82_2
  · exact k82_3
theorem k83_0 : (endpoints l6 15 ⟨26,6701214906749031424,2801827979,5⟩).all known24 = true := by
  apply Joint24.cover_ok (by decide)
  decide +kernel
theorem k83_1 : (endpoints l6 15 ⟨56,6701214906749031424,72057596772647051,6⟩).all known24 = true := by
  apply Joint24.cover_ok (by decide)
  decide +kernel
theorem node83 : (endpoints l6 16 ⟨24,6773272500854068224,2734719115,5⟩).all known24 = true := by
  apply Joint24.branch
  intro t ht
  rw [show next l6 ⟨24,6773272500854068224,2734719115,5⟩ = [⟨26,6701214906749031424,2801827979,5⟩,⟨56,6701214906749031424,72057596772647051,6⟩] by decide +kernel] at ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl | rfl
  · exact k83_0
  · exact k83_1
theorem k84_0 : (endpoints l6 15 ⟨56,6124189005536039936,216172784831725707,6⟩).all known24 = true := by
  apply Joint24.cover_ok (by decide)
  decide +kernel
theorem k84_1 : (endpoints l6 15 ⟨59,6124189005536039936,720575943097221259,6⟩).all known24 = true := by
  apply Joint24.cover_ok (by decide)
  decide +kernel
theorem k84_2 : (endpoints l6 15 ⟨49,6124189005536039936,144678140747219083,6⟩).all known24 = true := by
  apply Joint24.cover_ok (by decide)
  decide +kernel
theorem k84_3 : (endpoints l6 15 ⟨41,6124189005536039936,144117389817053323,6⟩).all known24 = true := by
  apply Joint24.cover_ok (by decide)
  decide +kernel
theorem node84 : (endpoints l6 16 ⟨57,6773272500854068224,144115190793797771,6⟩).all known24 = true := by
  apply Joint24.branch
  intro t ht
  rw [show next l6 ⟨57,6773272500854068224,144115190793797771,6⟩ = [⟨56,6124189005536039936,216172784831725707,6⟩,⟨59,6124189005536039936,720575943097221259,6⟩,⟨49,6124189005536039936,144678140747219083,6⟩,⟨41,6124189005536039936,144117389817053323,6⟩] by decide +kernel] at ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact k84_0
  · exact k84_1
  · exact k84_2
  · exact k84_3
theorem k85_0 : (endpoints l6 15 ⟨22,6903876890059346944,2691727499,5⟩).all known24 = true := by
  apply Joint24.cover_ok (by decide)
  decide +kernel
theorem k85_1 : (endpoints l6 15 ⟨52,6903876890059346944,4503602314903691,6⟩).all known24 = true := by
  apply Joint24.cover_ok (by decide)
  decide +kernel
theorem node85 : (endpoints l6 16 ⟨20,6908380489690911744,2687533195,5⟩).all known24 = true := by
  apply Joint24.branch
  intro t ht
  rw [show next l6 ⟨20,6908380489690911744,2687533195,5⟩ = [⟨22,6903876890059346944,2691727499,5⟩,⟨52,6903876890059346944,4503602314903691,6⟩] by decide +kernel] at ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl | rfl
  · exact k85_0
  · exact k85_1
theorem k86_0 : (endpoints l6 15 ⟨52,6867285005652202496,13510801568596107,6⟩).all known24 = true := by
  apply Joint24.cover_ok (by decide)
  decide +kernel
theorem k86_1 : (endpoints l6 15 ⟨55,6867285005652202496,45035998960189579,6⟩).all known24 = true := by
  apply Joint24.cover_ok (by decide)
  decide +kernel
theorem k86_2 : (endpoints l6 15 ⟨49,6867285005652202496,9570151894646923,6⟩).all known24 = true := by
  apply Joint24.cover_ok (by decide)
  decide +kernel
theorem k86_3 : (endpoints l6 15 ⟨37,6867285005652202496,9007339380179083,6⟩).all known24 = true := by
  apply Joint24.cover_ok (by decide)
  decide +kernel
theorem node86 : (endpoints l6 16 ⟨53,6908380489690911744,9007201941225611,6⟩).all known24 = true := by
  apply Joint24.branch
  intro t ht
  rw [show next l6 ⟨53,6908380489690911744,9007201941225611,6⟩ = [⟨52,6867285005652202496,13510801568596107,6⟩,⟨55,6867285005652202496,45035998960189579,6⟩,⟨49,6867285005652202496,9570151894646923,6⟩,⟨37,6867285005652202496,9007339380179083,6⟩] by decide +kernel] at ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact k86_0
  · exact k86_1
  · exact k86_2
  · exact k86_3
theorem k87_0 : (endpoints l6 15 ⟨62,923043808358437888,8070450534932316299,6⟩).all known24 = true := by
  apply Joint24.cover_ok (by decide)
  decide +kernel
theorem k87_1 : (endpoints l6 15 ⟨56,923043808358437888,3530822110542856331,6⟩).all known24 = true := by
  apply Joint24.cover_ok (by decide)
  decide +kernel
theorem k87_2 : (endpoints l6 15 ⟨52,923043808358437888,3463268116132298891,6⟩).all known24 = true := by
  apply Joint24.cover_ok (by decide)
  decide +kernel
theorem k87_3 : (endpoints l6 15 ⟨44,923043808358437888,3458782108690972811,6⟩).all known24 = true := by
  apply Joint24.cover_ok (by decide)
  decide +kernel
theorem node87 : (endpoints l6 16 ⟨60,5611308612637168640,3458764516504928395,6⟩).all known24 = true := by
  apply Joint24.branch
  intro t ht
  rw [show next l6 ⟨60,5611308612637168640,3458764516504928395,6⟩ = [⟨62,923043808358437888,8070450534932316299,6⟩,⟨56,923043808358437888,3530822110542856331,6⟩,⟨52,923043808358437888,3463268116132298891,6⟩,⟨44,923043808358437888,3458782108690972811,6⟩] by decide +kernel] at ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact k87_0
  · exact k87_1
  · exact k87_2
  · exact k87_3
theorem k88_0 : (endpoints l6 15 ⟨56,4962225117319140352,2522015794011865227,6⟩).all known24 = true := by
  apply Joint24.cover_ok (by decide)
  decide +kernel
theorem k88_1 : (endpoints l6 15 ⟨59,4962225117319140352,3026418952277360779,6⟩).all known24 = true := by
  apply Joint24.cover_ok (by decide)
  decide +kernel
theorem k88_2 : (endpoints l6 15 ⟨49,4962225117319140352,2450521149927358603,6⟩).all known24 = true := by
  apply Joint24.cover_ok (by decide)
  decide +kernel
theorem k88_3 : (endpoints l6 15 ⟨41,4962225117319140352,2449960398997192843,6⟩).all known24 = true := by
  apply Joint24.cover_ok (by decide)
  decide +kernel
theorem node88 : (endpoints l6 16 ⟨57,5611308612637168640,2449958199973937291,6⟩).all known24 = true := by
  apply Joint24.branch
  intro t ht
  rw [show next l6 ⟨57,5611308612637168640,2449958199973937291,6⟩ = [⟨56,4962225117319140352,2522015794011865227,6⟩,⟨59,4962225117319140352,3026418952277360779,6⟩,⟨49,4962225117319140352,2450521149927358603,6⟩,⟨41,4962225117319140352,2449960398997192843,6⟩] by decide +kernel] at ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact k88_0
  · exact k88_1
  · exact k88_2
  · exact k88_3
theorem k89_0 : (endpoints l6 15 ⟨52,5570213128598459392,2319353810780192907,6⟩).all known24 = true := by
  apply Joint24.cover_ok (by decide)
  decide +kernel
theorem k89_1 : (endpoints l6 15 ⟨55,5570213128598459392,2350879008171786379,6⟩).all known24 = true := by
  apply Joint24.cover_ok (by decide)
  decide +kernel
theorem k89_2 : (endpoints l6 15 ⟨49,5570213128598459392,2315413161106243723,6⟩).all known24 = true := by
  apply Joint24.cover_ok (by decide)
  decide +kernel
theorem k89_3 : (endpoints l6 15 ⟨37,5570213128598459392,2314850348591775883,6⟩).all known24 = true := by
  apply Joint24.cover_ok (by decide)
  decide +kernel
theorem node89 : (endpoints l6 16 ⟨53,5611308612637168640,2314850211152822411,6⟩).all known24 = true := by
  apply Joint24.branch
  intro t ht
  rw [show next l6 ⟨53,5611308612637168640,2314850211152822411,6⟩ = [⟨52,5570213128598459392,2319353810780192907,6⟩,⟨55,5570213128598459392,2350879008171786379,6⟩,⟨49,5570213128598459392,2315413161106243723,6⟩,⟨37,5570213128598459392,2314850348591775883,6⟩] by decide +kernel] at ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact k89_0
  · exact k89_1
  · exact k89_2
  · exact k89_3
theorem k90_0 : (endpoints l6 15 ⟨44,5611288683988915200,2305895788456214667,6⟩).all known24 = true := by
  apply Joint24.cover_ok (by decide)
  decide +kernel
theorem k90_1 : (endpoints l6 15 ⟨41,5611288683988915200,2305880395293425803,6⟩).all known24 = true := by
  apply Joint24.cover_ok (by decide)
  decide +kernel
theorem k90_2 : (endpoints l6 15 ⟨37,5611288683988915200,2305878333709123723,6⟩).all known24 = true := by
  apply Joint24.cover_ok (by decide)
  decide +kernel
theorem node90 : (endpoints l6 16 ⟨45,5611308612637168640,2305878196270170251,6⟩).all known24 = true := by
  apply Joint24.branch
  intro t ht
  rw [show next l6 ⟨45,5611308612637168640,2305878196270170251,6⟩ = [⟨44,5611288683988915200,2305895788456214667,6⟩,⟨41,5611288683988915200,2305880395293425803,6⟩,⟨37,5611288683988915200,2305878333709123723,6⟩] by decide +kernel] at ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact k90_0
  · exact k90_1
  · exact k90_2
theorem k91_0 : (endpoints l6 15 ⟨28,8286481975585280000,2634055819,5⟩).all known24 = true := by
  apply Joint24.cover_ok (by decide)
  decide +kernel
theorem k91_1 : (endpoints l6 15 ⟨56,8286481975585280000,72057596403548299,6⟩).all known24 = true := by
  apply Joint24.cover_ok (by decide)
  decide +kernel
theorem node91 : (endpoints l6 16 ⟨24,8358539569891643392,2365620363,5⟩).all known24 = true := by
  apply Joint24.branch
  intro t ht
  rw [show next l6 ⟨24,8358539569891643392,2365620363,5⟩ = [⟨28,8286481975585280000,2634055819,5⟩,⟨56,8286481975585280000,72057596403548299,6⟩] by decide +kernel] at ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl | rfl
  · exact k91_0
  · exact k91_1
theorem k92_0 : (endpoints l6 15 ⟨22,8357413669980606464,2353299595,5⟩).all known24 = true := by
  apply Joint24.cover_ok (by decide)
  decide +kernel
theorem k92_1 : (endpoints l6 15 ⟨50,8357413669980606464,1125902255947915,6⟩).all known24 = true := by
  apply Joint24.cover_ok (by decide)
  decide +kernel
theorem node92 : (endpoints l6 16 ⟨18,8358539569891643392,2349105291,5⟩).all known24 = true := by
  apply Joint24.branch
  intro t ht
  rw [show next l6 ⟨18,8358539569891643392,2349105291,5⟩ = [⟨22,8357413669980606464,2353299595,5⟩,⟨50,8357413669980606464,1125902255947915,6⟩] by decide +kernel] at ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl | rfl
  · exact k92_0
  · exact k92_1
theorem k93_0 : (endpoints l6 15 ⟨42,8358535171845132288,4400395355275,6⟩).all known24 = true := by
  apply Joint24.cover_ok (by decide)
  decide +kernel
theorem node93 : (endpoints l6 16 ⟨10,8358539569891643392,2348844171,5⟩).all known24 = true := by
  apply Joint24.branch
  intro t ht
  rw [show next l6 ⟨10,8358539569891643392,2348844171,5⟩ = [⟨42,8358535171845132288,4400395355275,6⟩] by decide +kernel] at ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl
  · exact k93_0
theorem k94_0 : (endpoints l6 15 ⟨56,3673665659472973824,360287972538482827,6⟩).all known24 = true := by
  apply Joint24.cover_ok (by decide)
  decide +kernel
theorem k94_1 : (endpoints l6 15 ⟨62,3673665659472973824,4899916396927942795,6⟩).all known24 = true := by
  apply Joint24.cover_ok (by decide)
  decide +kernel
theorem k94_2 : (endpoints l6 15 ⟨50,3673665659472973824,289356278407397515,6⟩).all known24 = true := by
  apply Joint24.cover_ok (by decide)
  decide +kernel
theorem k94_3 : (endpoints l6 15 ⟨42,3673665659472973824,288234776547065995,6⟩).all known24 = true := by
  apply Joint24.cover_ok (by decide)
  decide +kernel
theorem node94 : (endpoints l6 16 ⟨58,8358539569891643392,288230378500554891,6⟩).all known24 = true := by
  apply Joint24.branch
  intro t ht
  rw [show next l6 ⟨58,8358539569891643392,288230378500554891,6⟩ = [⟨56,3673665659472973824,360287972538482827,6⟩,⟨62,3673665659472973824,4899916396927942795,6⟩,⟨50,3673665659472973824,289356278407397515,6⟩,⟨42,3673665659472973824,288234776547065995,6⟩] by decide +kernel] at ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact k94_0
  · exact k94_1
  · exact k94_2
  · exact k94_3
theorem k95_0 : (endpoints l6 15 ⟨28,8430597163661399040,2600501387,5⟩).all known24 = true := by
  apply Joint24.cover_ok (by decide)
  decide +kernel
theorem k95_1 : (endpoints l6 15 ⟨56,8430597163661399040,72057596369993867,6⟩).all known24 = true := by
  apply Joint24.cover_ok (by decide)
  decide +kernel
theorem node95 : (endpoints l6 16 ⟨24,8502654757967762432,2332065931,5⟩).all known24 = true := by
  apply Joint24.branch
  intro t ht
  rw [show next l6 ⟨24,8502654757967762432,2332065931,5⟩ = [⟨28,8430597163661399040,2600501387,5⟩,⟨56,8430597163661399040,72057596369993867,6⟩] by decide +kernel] at ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl | rfl
  · exact k95_0
  · exact k95_1
theorem k96_0 : (endpoints l6 15 ⟨56,6124189005739463680,216172784429072523,6⟩).all known24 = true := by
  apply Joint24.cover_ok (by decide)
  decide +kernel
theorem k96_1 : (endpoints l6 15 ⟨61,6124189005739463680,2449958199604838539,6⟩).all known24 = true := by
  apply Joint24.cover_ok (by decide)
  decide +kernel
theorem k96_2 : (endpoints l6 15 ⟨49,6124189005739463680,144678140344565899,6⟩).all known24 = true := by
  apply Joint24.cover_ok (by decide)
  decide +kernel
theorem k96_3 : (endpoints l6 15 ⟨41,6124189005739463680,144117389414400139,6⟩).all known24 = true := by
  apply Joint24.cover_ok (by decide)
  decide +kernel
theorem node96 : (endpoints l6 16 ⟨57,8502654757967762432,144115190391144587,6⟩).all known24 = true := by
  apply Joint24.branch
  intro t ht
  rw [show next l6 ⟨57,8502654757967762432,144115190391144587,6⟩ = [⟨56,6124189005739463680,216172784429072523,6⟩,⟨61,6124189005739463680,2449958199604838539,6⟩,⟨49,6124189005739463680,144678140344565899,6⟩,⟨41,6124189005739463680,144117389414400139,6⟩] by decide +kernel] at ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact k96_0
  · exact k96_1
  · exact k96_2
  · exact k96_3
theorem k97_0 : (endpoints l6 15 ⟨56,3527289875507450880,936748724774797451,6⟩).all known24 = true := by
  apply Joint24.cover_ok (by decide)
  decide +kernel
theorem k97_1 : (endpoints l6 15 ⟨62,3527289875507450880,5476377149164257419,6⟩).all known24 = true := by
  apply Joint24.cover_ok (by decide)
  decide +kernel
theorem k97_2 : (endpoints l6 15 ⟨50,3527289875507450880,865817030643712139,6⟩).all known24 = true := by
  apply Joint24.cover_ok (by decide)
  decide +kernel
theorem k97_3 : (endpoints l6 15 ⟨42,3527289875507450880,864695528783380619,6⟩).all known24 = true := by
  apply Joint24.cover_ok (by decide)
  decide +kernel
theorem node97 : (endpoints l6 16 ⟨58,8212163785926120448,864691130736869515,6⟩).all known24 = true := by
  apply Joint24.branch
  intro t ht
  rw [show next l6 ⟨58,8212163785926120448,864691130736869515,6⟩ = [⟨56,3527289875507450880,936748724774797451,6⟩,⟨62,3527289875507450880,5476377149164257419,6⟩,⟨50,3527289875507450880,865817030643712139,6⟩,⟨42,3527289875507450880,864695528783380619,6⟩] by decide +kernel] at ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact k97_0
  · exact k97_1
  · exact k97_2
  · exact k97_3
theorem k98_0 : (endpoints l6 15 ⟨56,5833698033697821696,792633536698941579,6⟩).all known24 = true := by
  apply Joint24.cover_ok (by decide)
  decide +kernel
theorem k98_1 : (endpoints l6 15 ⟨61,5833698033697821696,3026418951874707595,6⟩).all known24 = true := by
  apply Joint24.cover_ok (by decide)
  decide +kernel
theorem k98_2 : (endpoints l6 15 ⟨49,5833698033697821696,721138892614434955,6⟩).all known24 = true := by
  apply Joint24.cover_ok (by decide)
  decide +kernel
theorem k98_3 : (endpoints l6 15 ⟨41,5833698033697821696,720578141684269195,6⟩).all known24 = true := by
  apply Joint24.cover_ok (by decide)
  decide +kernel
theorem node98 : (endpoints l6 16 ⟨57,8212163785926120448,720575942661013643,6⟩).all known24 = true := by
  apply Joint24.branch
  intro t ht
  rw [show next l6 ⟨57,8212163785926120448,720575942661013643,6⟩ = [⟨56,5833698033697821696,792633536698941579,6⟩,⟨61,5833698033697821696,3026418951874707595,6⟩,⟨49,5833698033697821696,721138892614434955,6⟩,⟨41,5833698033697821696,720578141684269195,6⟩] by decide +kernel] at ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact k98_0
  · exact k98_1
  · exact k98_2
  · exact k98_3
theorem k99_0 : (endpoints l6 15 ⟨50,8174446139046892544,579838454305685643,6⟩).all known24 = true := by
  apply Joint24.cover_ok (by decide)
  decide +kernel
theorem k99_1 : (endpoints l6 15 ⟨49,8174446139046892544,579275504352264331,6⟩).all known24 = true := by
  apply Joint24.cover_ok (by decide)
  decide +kernel
theorem k99_2 : (endpoints l6 15 ⟨55,8174446139046892544,614741351417806987,6⟩).all known24 = true := by
  apply Joint24.cover_ok (by decide)
  decide +kernel
theorem node99 : (endpoints l6 16 ⟨51,8212163785926120448,578712554398843019,6⟩).all known24 = true := by
  apply Joint24.branch
  intro t ht
  rw [show next l6 ⟨51,8212163785926120448,578712554398843019,6⟩ = [⟨50,8174446139046892544,579838454305685643,6⟩,⟨49,8174446139046892544,579275504352264331,6⟩,⟨55,8174446139046892544,614741351417806987,6⟩] by decide +kernel] at ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact k99_0
  · exact k99_1
  · exact k99_2
theorem k100_0 : (endpoints l6 15 ⟨42,8212157188856353792,576473948724691083,6⟩).all known24 = true := by
  apply Joint24.cover_ok (by decide)
  decide +kernel
theorem k100_1 : (endpoints l6 15 ⟨41,8212157188856353792,576471749701435531,6⟩).all known24 = true := by
  apply Joint24.cover_ok (by decide)
  decide +kernel
theorem node100 : (endpoints l6 16 ⟨43,8212163785926120448,576469550678179979,6⟩).all known24 = true := by
  apply Joint24.branch
  intro t ht
  rw [show next l6 ⟨43,8212163785926120448,576469550678179979,6⟩ = [⟨42,8212157188856353792,576473948724691083,6⟩,⟨41,8212157188856353792,576471749701435531,6⟩] by decide +kernel] at ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl | rfl
  · exact k100_0
  · exact k100_1
theorem k101_0 : (endpoints l6 15 ⟨56,157396687369016320,15060037156074455179,6⟩).all known24 = true := by
  apply Joint24.cover_ok (by decide)
  decide +kernel
theorem k101_1 : (endpoints l6 15 ⟨52,157396687369016320,14992483161663897739,6⟩).all known24 = true := by
  apply Joint24.cover_ok (by decide)
  decide +kernel
theorem k101_2 : (endpoints l6 15 ⟨44,157396687369016320,14987997154222571659,6⟩).all known24 = true := by
  apply Joint24.cover_ok (by decide)
  decide +kernel
theorem k101_3 : (endpoints l6 15 ⟨28,157396687369016320,14987979562304962699,6⟩).all known24 = true := by
  apply Joint24.cover_ok (by decide)
  decide +kernel
theorem node101 : (endpoints l6 16 ⟨60,233975473488794624,14987979562036527243,6⟩).all known24 = true := by
  apply Joint24.branch
  intro t ht
  rw [show next l6 ⟨60,233975473488794624,14987979562036527243,6⟩ = [⟨56,157396687369016320,15060037156074455179,6⟩,⟨52,157396687369016320,14992483161663897739,6⟩,⟨44,157396687369016320,14987997154222571659,6⟩,⟨28,157396687369016320,14987979562304962699,6⟩] by decide +kernel] at ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact k101_0
  · exact k101_1
  · exact k101_2
  · exact k101_3
theorem k102_0 : (endpoints l6 15 ⟨56,160787581430404096,14195346027619319947,6⟩).all known24 = true := by
  apply Joint24.cover_ok (by decide)
  decide +kernel
theorem k102_1 : (endpoints l6 15 ⟨50,160787581430404096,14124414333488234635,6⟩).all known24 = true := by
  apply Joint24.cover_ok (by decide)
  decide +kernel
theorem k102_2 : (endpoints l6 15 ⟨42,160787581430404096,14123292831627903115,6⟩).all known24 = true := by
  apply Joint24.cover_ok (by decide)
  decide +kernel
theorem k102_3 : (endpoints l6 15 ⟨26,160787581430404096,14123288433648500875,6⟩).all known24 = true := by
  apply Joint24.cover_ok (by decide)
  decide +kernel
theorem node102 : (endpoints l6 16 ⟨58,233975473488794624,14123288433581392011,6⟩).all known24 = true := by
  apply Joint24.branch
  intro t ht
  rw [show next l6 ⟨58,233975473488794624,14123288433581392011,6⟩ = [⟨56,160787581430404096,14195346027619319947,6⟩,⟨50,160787581430404096,14124414333488234635,6⟩,⟨42,160787581430404096,14123292831627903115,6⟩,⟨26,160787581430404096,14123288433648500875,6⟩] by decide +kernel] at ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact k102_0
  · exact k102_1
  · exact k102_2
  · exact k102_3
theorem k103_0 : (endpoints l6 15 ⟨52,228345699072480256,13857576055566532747,6⟩).all known24 = true := by
  apply Joint24.cover_ok (by decide)
  decide +kernel
theorem k103_1 : (endpoints l6 15 ⟨50,228345699072480256,13854198355846004875,6⟩).all known24 = true := by
  apply Joint24.cover_ok (by decide)
  decide +kernel
theorem k103_2 : (endpoints l6 15 ⟨38,228345699072480256,13853072730817069195,6⟩).all known24 = true := by
  apply Joint24.cover_ok (by decide)
  decide +kernel
theorem k103_3 : (endpoints l6 15 ⟨22,228345699072480256,13853072455943356555,6⟩).all known24 = true := by
  apply Joint24.cover_ok (by decide)
  decide +kernel
theorem node103 : (endpoints l6 16 ⟨54,233975473488794624,13853072455939162251,6⟩).all known24 = true := by
  apply Joint24.branch
  intro t ht
  rw [show next l6 ⟨54,233975473488794624,13853072455939162251,6⟩ = [⟨52,228345699072480256,13857576055566532747,6⟩,⟨50,228345699072480256,13854198355846004875,6⟩,⟨38,228345699072480256,13853072730817069195,6⟩,⟨22,228345699072480256,13853072455943356555,6⟩] by decide +kernel] at ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact k103_0
  · exact k103_1
  · exact k103_2
  · exact k103_3
theorem k104_0 : (endpoints l6 15 ⟨44,233953208378332160,13835146018359902347,6⟩).all known24 = true := by
  apply Joint24.cover_ok (by decide)
  decide +kernel
theorem k104_1 : (endpoints l6 15 ⟨42,233953208378332160,13835132824220369035,6⟩).all known24 = true := by
  apply Joint24.cover_ok (by decide)
  decide +kernel
theorem k104_2 : (endpoints l6 15 ⟨38,233953208378332160,13835128701051764875,6⟩).all known24 = true := by
  apply Joint24.cover_ok (by decide)
  decide +kernel
theorem node104 : (endpoints l6 16 ⟨46,233975473488794624,13835128426173857931,6⟩).all known24 = true := by
  apply Joint24.branch
  intro t ht
  rw [show next l6 ⟨46,233975473488794624,13835128426173857931,6⟩ = [⟨44,233953208378332160,13835146018359902347,6⟩,⟨42,233953208378332160,13835132824220369035,6⟩,⟨38,233953208378332160,13835128701051764875,6⟩] by decide +kernel] at ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact k104_0
  · exact k104_1
  · exact k104_2
theorem k105_0 : (endpoints l6 15 ⟨56,310554259071702016,12754194146860761227,6⟩).all known24 = true := by
  apply Joint24.cover_ok (by decide)
  decide +kernel
theorem k105_1 : (endpoints l6 15 ⟨52,310554259071702016,12686640152450203787,6⟩).all known24 = true := by
  apply Joint24.cover_ok (by decide)
  decide +kernel
theorem k105_2 : (endpoints l6 15 ⟨44,310554259071702016,12682154145008877707,6⟩).all known24 = true := by
  apply Joint24.cover_ok (by decide)
  decide +kernel
theorem k105_3 : (endpoints l6 15 ⟨28,310554259071702016,12682136553091268747,6⟩).all known24 = true := by
  apply Joint24.cover_ok (by decide)
  decide +kernel
theorem node105 : (endpoints l6 16 ⟨60,387133045191480320,12682136552822833291,6⟩).all known24 = true := by
  apply Joint24.branch
  intro t ht
  rw [show next l6 ⟨60,387133045191480320,12682136552822833291,6⟩ = [⟨56,310554259071702016,12754194146860761227,6⟩,⟨52,310554259071702016,12686640152450203787,6⟩,⟨44,310554259071702016,12682154145008877707,6⟩,⟨28,310554259071702016,12682136553091268747,6⟩] by decide +kernel] at ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact k105_0
  · exact k105_1
  · exact k105_2
  · exact k105_3
theorem k106_0 : (endpoints l6 15 ⟨56,314510302143321088,11745387830329770123,6⟩).all known24 = true := by
  apply Joint24.cover_ok (by decide)
  decide +kernel
theorem k106_1 : (endpoints l6 15 ⟨49,314510302143321088,11673893186245263499,6⟩).all known24 = true := by
  apply Joint24.cover_ok (by decide)
  decide +kernel
theorem k106_2 : (endpoints l6 15 ⟨41,314510302143321088,11673332435315097739,6⟩).all known24 = true := by
  apply Joint24.cover_ok (by decide)
  decide +kernel
theorem k106_3 : (endpoints l6 15 ⟨25,314510302143321088,11673330236325396619,6⟩).all known24 = true := by
  apply Joint24.cover_ok (by decide)
  decide +kernel
theorem node106 : (endpoints l6 16 ⟨57,387133045191480320,11673330236291842187,6⟩).all known24 = true := by
  apply Joint24.branch
  intro t ht
  rw [show next l6 ⟨57,387133045191480320,11673330236291842187,6⟩ = [⟨56,314510302143321088,11745387830329770123,6⟩,⟨49,314510302143321088,11673893186245263499,6⟩,⟨41,314510302143321088,11673332435315097739,6⟩,⟨25,314510302143321088,11673330236325396619,6⟩] by decide +kernel] at ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact k106_0
  · exact k106_1
  · exact k106_2
  · exact k106_3
theorem k107_0 : (endpoints l6 15 ⟨52,382066358169637888,11542725847098097803,6⟩).all known24 = true := by
  apply Joint24.cover_ok (by decide)
  decide +kernel
theorem k107_1 : (endpoints l6 15 ⟨49,382066358169637888,11538785197424148619,6⟩).all known24 = true := by
  apply Joint24.cover_ok (by decide)
  decide +kernel
theorem k107_2 : (endpoints l6 15 ⟨37,382066358169637888,11538222384909680779,6⟩).all known24 = true := by
  apply Joint24.cover_ok (by decide)
  decide +kernel
theorem k107_3 : (endpoints l6 15 ⟨21,382066358169637888,11538222247472824459,6⟩).all known24 = true := by
  apply Joint24.cover_ok (by decide)
  decide +kernel
theorem node107 : (endpoints l6 16 ⟨53,387133045191480320,11538222247470727307,6⟩).all known24 = true := by
  apply Joint24.branch
  intro t ht
  rw [show next l6 ⟨53,387133045191480320,11538222247470727307,6⟩ = [⟨52,382066358169637888,11542725847098097803,6⟩,⟨49,382066358169637888,11538785197424148619,6⟩,⟨37,382066358169637888,11538222384909680779,6⟩,⟨21,382066358169637888,11538222247472824459,6⟩] by decide +kernel] at ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact k107_0
  · exact k107_1
  · exact k107_2
  · exact k107_3
theorem k108_0 : (endpoints l6 15 ⟨44,387113116543226880,11529267824774119563,6⟩).all known24 = true := by
  apply Joint24.cover_ok (by decide)
  decide +kernel
theorem k108_1 : (endpoints l6 15 ⟨41,387113116543226880,11529252431611330699,6⟩).all known24 = true := by
  apply Joint24.cover_ok (by decide)
  decide +kernel
theorem k108_2 : (endpoints l6 15 ⟨37,387113116543226880,11529250370027028619,6⟩).all known24 = true := by
  apply Joint24.cover_ok (by decide)
  decide +kernel
theorem node108 : (endpoints l6 16 ⟨45,387133045191480320,11529250232588075147,6⟩).all known24 = true := by
  apply Joint24.branch
  intro t ht
  rw [show next l6 ⟨45,387133045191480320,11529250232588075147,6⟩ = [⟨44,387113116543226880,11529267824774119563,6⟩,⟨41,387113116543226880,11529252431611330699,6⟩,⟨37,387113116543226880,11529250370027028619,6⟩] by decide +kernel] at ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact k108_0
  · exact k108_1
  · exact k108_2
theorem k109_0 : (endpoints l6 15 ⟨56,1185418069308347392,10160120761495355531,6⟩).all known24 = true := by
  apply Joint24.cover_ok (by decide)
  decide +kernel
theorem k109_1 : (endpoints l6 15 ⟨50,1185418069308347392,10089189067364270219,6⟩).all known24 = true := by
  apply Joint24.cover_ok (by decide)
  decide +kernel
theorem k109_2 : (endpoints l6 15 ⟨42,1185418069308347392,10088067565503938699,6⟩).all known24 = true := by
  apply Joint24.cover_ok (by decide)
  decide +kernel
theorem k109_3 : (endpoints l6 15 ⟨26,1185418069308347392,10088063167524536459,6⟩).all known24 = true := by
  apply Joint24.cover_ok (by decide)
  decide +kernel
theorem node109 : (endpoints l6 16 ⟨58,1258605961366737920,10088063167457427595,6⟩).all known24 = true := by
  apply Joint24.branch
  intro t ht
  rw [show next l6 ⟨58,1258605961366737920,10088063167457427595,6⟩ = [⟨56,1185418069308347392,10160120761495355531,6⟩,⟨50,1185418069308347392,10089189067364270219,6⟩,⟨42,1185418069308347392,10088067565503938699,6⟩,⟨26,1185418069308347392,10088063167524536459,6⟩] by decide +kernel] at ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact k109_0
  · exact k109_1
  · exact k109_2
  · exact k109_3
theorem k110_0 : (endpoints l6 15 ⟨56,1185983218318578688,10016005573419499659,6⟩).all known24 = true := by
  apply Joint24.cover_ok (by decide)
  decide +kernel
theorem k110_1 : (endpoints l6 15 ⟨49,1185983218318578688,9944510929334993035,6⟩).all known24 = true := by
  apply Joint24.cover_ok (by decide)
  decide +kernel
theorem k110_2 : (endpoints l6 15 ⟨41,1185983218318578688,9943950178404827275,6⟩).all known24 = true := by
  apply Joint24.cover_ok (by decide)
  decide +kernel
theorem k110_3 : (endpoints l6 15 ⟨25,1185983218318578688,9943947979415126155,6⟩).all known24 = true := by
  apply Joint24.cover_ok (by decide)
  decide +kernel
theorem node110 : (endpoints l6 16 ⟨57,1258605961366737920,9943947979381571723,6⟩).all known24 = true := by
  apply Joint24.branch
  intro t ht
  rw [show next l6 ⟨57,1258605961366737920,9943947979381571723,6⟩ = [⟨56,1185983218318578688,10016005573419499659,6⟩,⟨49,1185983218318578688,9944510929334993035,6⟩,⟨41,1185983218318578688,9943950178404827275,6⟩,⟨25,1185983218318578688,9943947979415126155,6⟩] by decide +kernel] at ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact k110_0
  · exact k110_1
  · exact k110_2
  · exact k110_3
theorem k111_0 : (endpoints l6 15 ⟨50,1256917111506473984,9803210491026243723,6⟩).all known24 = true := by
  apply Joint24.cover_ok (by decide)
  decide +kernel
theorem k111_1 : (endpoints l6 15 ⟨49,1256917111506473984,9802647541072822411,6⟩).all known24 = true := by
  apply Joint24.cover_ok (by decide)
  decide +kernel
theorem node111 : (endpoints l6 16 ⟨51,1258605961366737920,9802084591119401099,6⟩).all known24 = true := by
  apply Joint24.branch
  intro t ht
  rw [show next l6 ⟨51,1258605961366737920,9802084591119401099,6⟩ = [⟨50,1256917111506473984,9803210491026243723,6⟩,⟨49,1256917111506473984,9802647541072822411,6⟩] by decide +kernel] at ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl | rfl
  · exact k111_0
  · exact k111_1
theorem k112_0 : (endpoints l6 15 ⟨42,1258599364296971264,9799845985445249163,6⟩).all known24 = true := by
  apply Joint24.cover_ok (by decide)
  decide +kernel
theorem k112_1 : (endpoints l6 15 ⟨41,1258599364296971264,9799843786421993611,6⟩).all known24 = true := by
  apply Joint24.cover_ok (by decide)
  decide +kernel
theorem node112 : (endpoints l6 16 ⟨43,1258605961366737920,9799841587398738059,6⟩).all known24 = true := by
  apply Joint24.branch
  intro t ht
  rw [show next l6 ⟨43,1258605961366737920,9799841587398738059,6⟩ = [⟨42,1258599364296971264,9799845985445249163,6⟩,⟨41,1258599364296971264,9799843786421993611,6⟩] by decide +kernel] at ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl | rfl
  · exact k112_0
  · exact k112_1
theorem k113_0 : (endpoints l6 15 ⟨52,1658308949506790400,9281918834158108811,6⟩).all known24 = true := by
  apply Joint24.cover_ok (by decide)
  decide +kernel
theorem k113_1 : (endpoints l6 15 ⟨50,1658308949506790400,9278541134437580939,6⟩).all known24 = true := by
  apply Joint24.cover_ok (by decide)
  decide +kernel
theorem k113_2 : (endpoints l6 15 ⟨38,1658308949506790400,9277415509408645259,6⟩).all known24 = true := by
  apply Joint24.cover_ok (by decide)
  decide +kernel
theorem k113_3 : (endpoints l6 15 ⟨22,1658308949506790400,9277415234534932619,6⟩).all known24 = true := by
  apply Joint24.cover_ok (by decide)
  decide +kernel
theorem node113 : (endpoints l6 16 ⟨54,1663938723923104768,9277415234530738315,6⟩).all known24 = true := by
  apply Joint24.branch
  intro t ht
  rw [show next l6 ⟨54,1663938723923104768,9277415234530738315,6⟩ = [⟨52,1658308949506790400,9281918834158108811,6⟩,⟨50,1658308949506790400,9278541134437580939,6⟩,⟨38,1658308949506790400,9277415509408645259,6⟩,⟨22,1658308949506790400,9277415234534932619,6⟩] by decide +kernel] at ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact k113_0
  · exact k113_1
  · exact k113_2
  · exact k113_3
theorem k114_0 : (endpoints l6 15 ⟨52,1658872036901262336,9272911634903367819,6⟩).all known24 = true := by
  apply Joint24.cover_ok (by decide)
  decide +kernel
theorem k114_1 : (endpoints l6 15 ⟨49,1658872036901262336,9268970985229418635,6⟩).all known24 = true := by
  apply Joint24.cover_ok (by decide)
  decide +kernel
theorem k114_2 : (endpoints l6 15 ⟨37,1658872036901262336,9268408172714950795,6⟩).all known24 = true := by
  apply Joint24.cover_ok (by decide)
  decide +kernel
theorem k114_3 : (endpoints l6 15 ⟨21,1658872036901262336,9268408035278094475,6⟩).all known24 = true := by
  apply Joint24.cover_ok (by decide)
  decide +kernel
theorem node114 : (endpoints l6 16 ⟨53,1663938723923104768,9268408035275997323,6⟩).all known24 = true := by
  apply Joint24.branch
  intro t ht
  rw [show next l6 ⟨53,1663938723923104768,9268408035275997323,6⟩ = [⟨52,1658872036901262336,9272911634903367819,6⟩,⟨49,1658872036901262336,9268970985229418635,6⟩,⟨37,1658872036901262336,9268408172714950795,6⟩,⟨21,1658872036901262336,9268408035278094475,6⟩] by decide +kernel] at ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact k114_0
  · exact k114_1
  · exact k114_2
  · exact k114_3
theorem k115_0 : (endpoints l6 15 ⟨50,1662249874062840832,9262778535741784203,6⟩).all known24 = true := by
  apply Joint24.cover_ok (by decide)
  decide +kernel
theorem k115_1 : (endpoints l6 15 ⟨49,1662249874062840832,9262215585788362891,6⟩).all known24 = true := by
  apply Joint24.cover_ok (by decide)
  decide +kernel
theorem node115 : (endpoints l6 16 ⟨51,1663938723923104768,9261652635834941579,6⟩).all known24 = true := by
  apply Joint24.branch
  intro t ht
  rw [show next l6 ⟨51,1663938723923104768,9261652635834941579,6⟩ = [⟨50,1662249874062840832,9262778535741784203,6⟩,⟨49,1662249874062840832,9262215585788362891,6⟩] by decide +kernel] at ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl | rfl
  · exact k115_0
  · exact k115_1
theorem pinned24_checked : (endpoints l6 24 (starting l6)).all known24 = true := by
  apply checked_centers (a:=16) (d:=8) (s:=starting l6) (rows:=pinned24) (pass:=known24) fixed_front
  apply List.all_eq_true.mp
  simp only [pinned24,List.all_cons,List.all_nil,Bool.and_self,node0,node1,node2,node3,node4,node5,node6,node7,node8,node9,node10,node11,node12,node13,node14,node15,node16,node17,node18,node19,node20,node21,node22,node23,node24,node25,node26,node27,node28,node29,node30,node31,node32,node33,node34,node35,node36,node37,node38,node39,node40,node41,node42,node43,node44,node45,node46,node47,node48,node49,node50,node51,node52,node53,node54,node55,node56,node57,node58,node59,node60,node61,node62,node63,node64,node65,node66,node67,node68,node69,node70,node71,node72,node73,node74,node75,node76,node77,node78,node79,node80,node81,node82,node83,node84,node85,node86,node87,node88,node89,node90,node91,node92,node93,node94,node95,node96,node97,node98,node99,node100,node101,node102,node103,node104,node105,node106,node107,node108,node109,node110,node111,node112,node113,node114,node115]
theorem arm0 : Joint24.verify 29060438523151499 10 = true := by decide +kernel
theorem arm1 : Joint24.verify 31030763360126091 10 = true := by decide +kernel
theorem arm2 : Joint24.verify 99992132389995659 10 = true := by decide +kernel
theorem arm3 : Joint24.verify 197124036936901771 10 = true := by decide +kernel
theorem arm4 : Joint24.verify 269179431951574155 10 = true := by decide +kernel
theorem arm5 : Joint24.verify 605482568888919179 10 = true := by decide +kernel
theorem arm6 : Joint24.verify 658945513796711563 10 = true := by decide +kernel
theorem arm7 : Joint24.verify 669675632894968971 10 = true := by decide +kernel
theorem arm8 : Joint24.verify 669693087642059915 10 = true := by decide +kernel
theorem arm9 : Joint24.verify 669763387666760843 10 = true := by decide +kernel
theorem arm10 : Joint24.verify 676396945175000203 10 = true := by decide +kernel
theorem arm11 : Joint24.verify 676396945711867019 10 = true := by decide +kernel
theorem arm12 : Joint24.verify 676959895126324363 10 = true := by decide +kernel
theorem arm13 : Joint24.verify 1417583233131119755 10 = true := by decide +kernel
theorem arm14 : Joint24.verify 1822597137750590603 10 = true := by decide +kernel
theorem arm15 : Joint24.verify 1831288774483817611 10 = true := by decide +kernel
theorem arm16 : Joint24.verify 1831288775020684427 10 = true := by decide +kernel
theorem arm17 : Joint24.verify 1831288777168159883 10 = true := by decide +kernel
theorem arm18 : Joint24.verify 5281449131216241803 10 = true := by decide +kernel
theorem arm19 : Joint24.verify 5957248697318540427 10 = true := by decide +kernel
theorem arm20 : Joint24.verify 6425523362874827915 10 = true := by decide +kernel
theorem arm21 : Joint24.verify 6425593713365656715 10 = true := by decide +kernel
theorem arm22 : Joint24.verify 6425593715513132171 10 = true := by decide +kernel
theorem arm23 : Joint24.verify 6425627748850500747 10 = true := by decide +kernel
theorem arm24 : Joint24.verify 9407006355364283531 10 = true := by decide +kernel
theorem arm25 : Joint24.verify 9479063949368657035 10 = true := by decide +kernel
theorem arm26 : Joint24.verify 9486021384054543499 10 = true := by decide +kernel
theorem arm27 : Joint24.verify 9810840363344102539 10 = true := by decide +kernel
theorem arm28 : Joint24.verify 9810874448204563595 10 = true := by decide +kernel
theorem arm29 : Joint24.verify 9810910663368803467 10 = true := by decide +kernel
theorem arm30 : Joint24.verify 9810944748229264523 10 = true := by decide +kernel
theorem arm31 : Joint24.verify 9828854607236859019 10 = true := by decide +kernel
theorem arm32 : Joint24.verify 9828854744673715339 10 = true := by decide +kernel
theorem arm33 : Joint24.verify 9828888829534176395 10 = true := by decide +kernel
theorem arm34 : Joint24.verify 9828925044698416267 10 = true := by decide +kernel
theorem arm35 : Joint24.verify 9828959129558877323 10 = true := by decide +kernel
theorem arm36 : Joint24.verify 9850598633455789195 10 = true := by decide +kernel
theorem arm37 : Joint24.verify 9899820523401020555 10 = true := by decide +kernel
theorem arm38 : Joint24.verify 9899890823425721483 10 = true := by decide +kernel
theorem arm39 : Joint24.verify 9994705025438622859 10 = true := by decide +kernel
theorem arm40 : Joint24.verify 10062524190530253963 10 = true := by decide +kernel
theorem arm41 : Joint24.verify 10062524191067120779 10 = true := by decide +kernel
theorem arm42 : Joint24.verify 10062524191602947211 10 = true := by decide +kernel
theorem arm43 : Joint24.verify 10062524192139814027 10 = true := by decide +kernel
theorem arm44 : Joint24.verify 10062541508375258251 10 = true := by decide +kernel
theorem arm45 : Joint24.verify 10062541509447951499 10 = true := by decide +kernel
theorem arm46 : Joint24.verify 10066760420453295243 10 = true := by decide +kernel
theorem arm47 : Joint24.verify 10631985453958726795 10 = true := by decide +kernel
theorem arm48 : Joint24.verify 11034957582295139467 10 = true := by decide +kernel
theorem arm49 : Joint24.verify 11052971963624752267 10 = true := by decide +kernel
theorem arm50 : Joint24.verify 11070986377163486347 10 = true := by decide +kernel
theorem arm51 : Joint24.verify 11070986377700353163 10 = true := by decide +kernel
theorem arm52 : Joint24.verify 12111687122181727371 10 = true := by decide +kernel
theorem arm53 : Joint24.verify 14097744869861667979 10 = true := by decide +kernel
theorem arm54 : Joint24.verify 14422519629362799755 10 = true := by decide +kernel
theorem arm55 : Joint24.verify 14422526380948366475 10 = true := by decide +kernel
theorem arm56 : Joint24.verify 14494003570285782155 10 = true := by decide +kernel
theorem arm57 : Joint24.verify 14494073920776610955 10 = true := by decide +kernel
theorem arm58 : Joint24.verify 14638177013957178507 10 = true := by decide +kernel
theorem arm59 : Joint24.verify 99992080850391179 12 = true := by decide +kernel
theorem arm60 : Joint24.verify 99992080883945611 12 = true := by decide +kernel
theorem arm61 : Joint24.verify 99992081285812363 12 = true := by decide +kernel
theorem arm62 : Joint24.verify 129265186806731915 12 = true := by decide +kernel
theorem arm63 : Joint24.verify 192607433021231243 12 = true := by decide +kernel
theorem arm64 : Joint24.verify 192615129602625675 12 = true := by decide +kernel
theorem arm65 : Joint24.verify 226673601816072331 12 = true := by decide +kernel
theorem arm66 : Joint24.verify 244353490844946571 12 = true := by decide +kernel
theorem arm67 : Joint24.verify 244617631581115531 12 = true := by decide +kernel
theorem arm68 : Joint24.verify 244634948625011851 12 = true := by decide +kernel
theorem arm69 : Joint24.verify 244714319884883083 12 = true := by decide +kernel
theorem arm70 : Joint24.verify 264662828035903627 12 = true := by decide +kernel
theorem arm71 : Joint24.verify 606363502835437707 12 = true := by decide +kernel
theorem arm72 : Joint24.verify 651645720963879051 12 = true := by decide +kernel
theorem arm73 : Joint24.verify 1252896130992476299 12 = true := by decide +kernel
theorem arm74 : Joint24.verify 1252966482556784779 12 = true := by decide +kernel
theorem arm75 : Joint24.verify 1282169580105536651 12 = true := by decide +kernel
theorem arm76 : Joint24.verify 1417594228275712139 12 = true := by decide +kernel
theorem arm77 : Joint24.verify 1831307279637713035 12 = true := by decide +kernel
theorem arm78 : Joint24.verify 4856400063434364043 12 = true := by decide +kernel
theorem arm79 : Joint24.verify 9406373053863335051 12 = true := by decide +kernel
theorem arm80 : Joint24.verify 9406443405427643531 12 = true := by decide +kernel
theorem arm81 : Joint24.verify 9412556569602986123 12 = true := by decide +kernel
theorem arm82 : Joint24.verify 9484614163607359627 12 = true := by decide +kernel
theorem arm83 : Joint24.verify 9486074435490582667 12 = true := by decide +kernel
theorem arm84 : Joint24.verify 9694603430015045771 12 = true := by decide +kernel
theorem arm85 : Joint24.verify 9694673781579354251 12 = true := by decide +kernel
theorem arm86 : Joint24.verify 9829712449644040331 12 = true := by decide +kernel
theorem arm87 : Joint24.verify 9829782801208348811 12 = true := by decide +kernel
theorem arm88 : Joint24.verify 9899787538052191371 12 = true := by decide +kernel
theorem arm89 : Joint24.verify 9899822808320741515 12 = true := by decide +kernel
theorem arm90 : Joint24.verify 9900350350566659211 12 = true := by decide +kernel
theorem arm91 : Joint24.verify 9900385466219271307 12 = true := by decide +kernel
theorem arm92 : Joint24.verify 9971027181371954315 12 = true := by decide +kernel
theorem arm93 : Joint24.verify 9972103655009326219 12 = true := by decide +kernel
theorem arm94 : Joint24.verify 9972117690748277899 12 = true := by decide +kernel
theorem arm95 : Joint24.verify 9972152806400889995 12 = true := by decide +kernel
theorem arm96 : Joint24.verify 10026495395723777163 12 = true := by decide +kernel
theorem arm97 : Joint24.verify 10043084775376327819 12 = true := by decide +kernel
theorem arm98 : Joint24.verify 10044159050023998603 12 = true := by decide +kernel
theorem arm99 : Joint24.verify 10044175284752651403 12 = true := by decide +kernel
theorem arm100 : Joint24.verify 10044210400405263499 12 = true := by decide +kernel
theorem arm101 : Joint24.verify 10631985454020596875 12 = true := by decide +kernel
theorem arm102 : Joint24.verify 11052691588160722059 12 = true := by decide +kernel
theorem arm103 : Joint24.verify 11054654216416302219 12 = true := by decide +kernel
theorem arm104 : Joint24.verify 11054670519863383179 12 = true := by decide +kernel
theorem arm105 : Joint24.verify 13935049843974116491 12 = true := by decide +kernel
theorem arm106 : Joint24.verify 13987729851488179339 12 = true := by decide +kernel
theorem arm107 : Joint24.verify 14061757701645702283 12 = true := by decide +kernel
theorem arm108 : Joint24.verify 224807456846659787 18 = true := by decide +kernel
theorem arm109 : Joint24.verify 493896432215150795 18 = true := by decide +kernel
theorem arm110 : Joint24.verify 606340410742460555 18 = true := by decide +kernel
theorem arm111 : Joint24.verify 606340411262554251 18 = true := by decide +kernel
theorem arm112 : Joint24.verify 669667934515548299 18 = true := by decide +kernel
theorem arm113 : Joint24.verify 676396945677537419 18 = true := by decide +kernel
theorem arm114 : Joint24.verify 676399144700792971 18 = true := by decide +kernel
theorem arm115 : Joint24.verify 1282169580508447883 18 = true := by decide +kernel
theorem arm116 : Joint24.verify 1831342601413099659 18 = true := by decide +kernel
theorem arm117 : Joint24.verify 2889946828625989771 18 = true := by decide +kernel
theorem arm118 : Joint24.verify 2907961158415995019 18 = true := by decide +kernel
theorem arm119 : Joint24.verify 2912183282517201035 18 = true := by decide +kernel
theorem arm120 : Joint24.verify 2957498761452245131 18 = true := by decide +kernel
theorem arm121 : Joint24.verify 2964279313787289739 18 = true := by decide +kernel
theorem arm122 : Joint24.verify 5270138935144915083 18 = true := by decide +kernel
theorem arm123 : Joint24.verify 5272109259864449163 18 = true := by decide +kernel
theorem arm124 : Joint24.verify 5276612722052866187 18 = true := by decide +kernel
theorem arm125 : Joint24.verify 5307575106929991819 18 = true := by decide +kernel
theorem arm126 : Joint24.verify 5312078569118408843 18 = true := by decide +kernel
theorem arm127 : Joint24.verify 6370947933789278347 18 = true := by decide +kernel
theorem arm128 : Joint24.verify 6422991187699081355 18 = true := by decide +kernel
theorem arm129 : Joint24.verify 6423271563162075275 18 = true := by decide +kernel
theorem arm130 : Joint24.verify 6424953815954661515 18 = true := by decide +kernel
theorem arm131 : Joint24.verify 6460419663020204171 18 = true := by decide +kernel
theorem arm132 : Joint24.verify 9445355963844677835 18 = true := by decide +kernel
theorem arm133 : Joint24.verify 9449859494754668747 18 = true := by decide +kernel
theorem arm134 : Joint24.verify 9454363094379942091 18 = true := by decide +kernel
theorem arm135 : Joint24.verify 9555274124528734411 18 = true := by decide +kernel
theorem arm136 : Joint24.verify 9555281821110128843 18 = true := by decide +kernel
theorem arm137 : Joint24.verify 13912926793275556043 18 = true := by decide +kernel
theorem arm138 : Joint24.verify 13987790186351968459 18 = true := by decide +kernel
theorem arm139 : Joint24.verify 14006791122508354699 18 = true := by decide +kernel
theorem arm140 : Joint24.verify 14022528448811278475 18 = true := by decide +kernel
theorem arm141 : Joint24.verify 14022536145392672907 18 = true := by decide +kernel
theorem arm142 : Joint24.verify 14057041981334634699 18 = true := by decide +kernel
theorem arm143 : Joint24.verify 14094583843825950859 18 = true := by decide +kernel
theorem arm144 : Joint24.verify 14417191413193392331 18 = true := by decide +kernel
theorem arm145 : Joint24.verify 14417191413193425035 18 = true := by decide +kernel
theorem arm146 : Joint24.verify 14438583716273246347 18 = true := by decide +kernel
theorem arm147 : Joint24.verify 14438583716809068683 18 = true := by decide +kernel
theorem arm148 : Joint24.verify 14489218358227288203 18 = true := by decide +kernel
theorem arm149 : Joint24.verify 14493441719829569675 18 = true := by decide +kernel
theorem arm150 : Joint24.verify 14493722095292563595 18 = true := by decide +kernel
theorem arm151 : Joint24.verify 14494073920442118283 18 = true := by decide +kernel
theorem arm152 : Joint24.verify 14495404348085149835 18 = true := by decide +kernel
theorem arm153 : Joint24.verify 14498225557480980619 18 = true := by decide +kernel
theorem arm154 : Joint24.verify 14499907810273566859 18 = true := by decide +kernel
theorem arm155 : Joint24.verify 14511448214407000203 18 = true := by decide +kernel
theorem arm156 : Joint24.verify 14511448214407008395 18 = true := by decide +kernel
theorem arm157 : Joint24.verify 14511448214942830731 18 = true := by decide +kernel
theorem arm158 : Joint24.verify 14582663771382396043 18 = true := by decide +kernel
theorem arm159 : Joint24.verify 14654719166397068427 18 = true := by decide +kernel
theorem arm160 : Joint24.verify 15177138939539796107 18 = true := by decide +kernel
theorem arm161 : Joint24.verify 15177138939539804299 18 = true := by decide +kernel
theorem arm162 : Joint24.verify 15177146636121190539 18 = true := by decide +kernel
theorem arm163 : Joint24.verify 15177146636121198731 18 = true := by decide +kernel
theorem arm164 : Joint24.verify 264901147210323083 20 = true := by decide +kernel
theorem arm165 : Joint24.verify 264943202628314251 20 = true := by decide +kernel
theorem arm166 : Joint24.verify 264960519936451723 20 = true := by decide +kernel
theorem arm167 : Joint24.verify 269105490981581003 20 = true := by decide +kernel
theorem arm168 : Joint24.verify 280663745906119819 20 = true := by decide +kernel
theorem arm169 : Joint24.verify 1237995137883193547 20 = true := by decide +kernel
theorem arm170 : Joint24.verify 1238133676348293323 20 = true := by decide +kernel
theorem arm171 : Joint24.verify 1273460984948736203 20 = true := by decide +kernel
theorem arm172 : Joint24.verify 1273599523413835979 20 = true := by decide +kernel
theorem arm173 : Joint24.verify 1282169580106581131 20 = true := by decide +kernel
theorem arm174 : Joint24.verify 1289223583644532939 20 = true := by decide +kernel
theorem arm175 : Joint24.verify 1289362122109632715 20 = true := by decide +kernel
theorem arm176 : Joint24.verify 1417530198002279563 20 = true := by decide +kernel
theorem arm177 : Joint24.verify 1417594228276756619 20 = true := by decide +kernel
theorem arm178 : Joint24.verify 1417714709392539851 20 = true := by decide +kernel
theorem arm179 : Joint24.verify 1417714711472914635 20 = true := by decide +kernel
theorem arm180 : Joint24.verify 1433477308088336587 20 = true := by decide +kernel
theorem arm181 : Joint24.verify 1433477310168711371 20 = true := by decide +kernel
theorem arm182 : Joint24.verify 1831342601413886091 20 = true := by decide +kernel
theorem arm183 : Joint24.verify 2435090894814232715 20 = true := by decide +kernel
theorem arm184 : Joint24.verify 2893311334207767691 20 = true := by decide +kernel
theorem arm185 : Joint24.verify 2893311335017259147 20 = true := by decide +kernel
theorem arm186 : Joint24.verify 2893381635041960075 20 = true := by decide +kernel
theorem arm187 : Joint24.verify 2911325715537380491 20 = true := by decide +kernel
theorem arm188 : Joint24.verify 2912170140119385227 20 = true := by decide +kernel
theorem arm189 : Joint24.verify 2912732952633853067 20 = true := by decide +kernel
theorem arm190 : Joint24.verify 2957498762260430987 20 = true := by decide +kernel
theorem arm191 : Joint24.verify 2957506458724384907 20 = true := by decide +kernel
theorem arm192 : Joint24.verify 2957506459800469643 20 = true := by decide +kernel
theorem arm193 : Joint24.verify 2957523913471475851 20 = true := by decide +kernel
theorem arm194 : Joint24.verify 2957523914547560587 20 = true := by decide +kernel
theorem arm195 : Joint24.verify 2957576811364778123 20 = true := by decide +kernel
theorem arm196 : Joint24.verify 2964788523545183371 20 = true := by decide +kernel
theorem arm197 : Joint24.verify 2964788524354674827 20 = true := by decide +kernel
theorem arm198 : Joint24.verify 2966758849074208907 20 = true := by decide +kernel
theorem arm199 : Joint24.verify 2967104078662901899 20 = true := by decide +kernel
theorem arm200 : Joint24.verify 2967111775126855819 20 = true := by decide +kernel
theorem arm201 : Joint24.verify 2967129092434993291 20 = true := by decide +kernel
theorem arm202 : Joint24.verify 2973833089822802059 20 = true := by decide +kernel
theorem arm203 : Joint24.verify 2975803414542336139 20 = true := by decide +kernel
theorem arm204 : Joint24.verify 2982802904874796171 20 = true := by decide +kernel
theorem arm205 : Joint24.verify 2982891690191265931 20 = true := by decide +kernel
theorem arm206 : Joint24.verify 3010706311654457483 20 = true := by decide +kernel
theorem arm207 : Joint24.verify 5270138935145701515 20 = true := by decide +kernel
theorem arm208 : Joint24.verify 5272109259865235595 20 = true := by decide +kernel
theorem arm209 : Joint24.verify 5281353953746927755 20 = true := by decide +kernel
theorem arm210 : Joint24.verify 5281361650210881675 20 = true := by decide +kernel
theorem arm211 : Joint24.verify 5281379104957972619 20 = true := by decide +kernel
theorem arm212 : Joint24.verify 5288134503996375179 20 = true := by decide +kernel
theorem arm213 : Joint24.verify 5307575106930778251 20 = true := by decide +kernel
theorem arm214 : Joint24.verify 5849734052056432779 20 = true := by decide +kernel
theorem arm215 : Joint24.verify 5849734052459085963 20 = true := by decide +kernel
theorem arm216 : Joint24.verify 5885199899121975435 20 = true := by decide +kernel
theorem arm217 : Joint24.verify 5885199899524628619 20 = true := by decide +kernel
theorem arm218 : Joint24.verify 5957169617440907403 20 = true := by decide +kernel
theorem arm219 : Joint24.verify 6352076810876919947 20 = true := by decide +kernel
theorem arm220 : Joint24.verify 6370935616012592267 20 = true := by decide +kernel
theorem arm221 : Joint24.verify 6370935618160067723 20 = true := by decide +kernel
theorem arm222 : Joint24.verify 6370970733812679819 20 = true := by decide +kernel
theorem arm223 : Joint24.verify 6414579923745292427 20 = true := by decide +kernel
theorem arm224 : Joint24.verify 6416542552000872587 20 = true := by decide +kernel
theorem arm225 : Joint24.verify 6416620601105219723 20 = true := by decide +kernel
theorem arm226 : Joint24.verify 6422991187699867787 20 = true := by decide +kernel
theorem arm227 : Joint24.verify 6424953815955447947 20 = true := by decide +kernel
theorem arm228 : Joint24.verify 6460419663020990603 20 = true := by decide +kernel
theorem arm229 : Joint24.verify 9234520194428454091 20 = true := by decide +kernel
theorem arm230 : Joint24.verify 9236490519265428683 20 = true := by decide +kernel
theorem arm231 : Joint24.verify 9313033914334605515 20 = true := by decide +kernel
theorem arm232 : Joint24.verify 9313036113357861067 20 = true := by decide +kernel
theorem arm233 : Joint24.verify 9454898419288273099 20 = true := by decide +kernel
theorem arm234 : Joint24.verify 9483636559401992395 20 = true := by decide +kernel
theorem arm235 : Joint24.verify 9490391753087541451 20 = true := by decide +kernel
theorem arm236 : Joint24.verify 9522750570579903691 20 = true := by decide +kernel
theorem arm237 : Joint24.verify 9524720895416878283 20 = true := by decide +kernel
theorem arm238 : Joint24.verify 9810840209243522251 20 = true := by decide +kernel
theorem arm239 : Joint24.verify 9850598633237684363 20 = true := by decide +kernel
theorem arm240 : Joint24.verify 9918064872813535371 20 = true := by decide +kernel
theorem arm241 : Joint24.verify 9918397886892131467 20 = true := by decide +kernel
theorem arm242 : Joint24.verify 9918397887965872267 20 = true := by decide +kernel
theorem arm243 : Joint24.verify 9918410102402228363 20 = true := by decide +kernel
theorem arm244 : Joint24.verify 9994671766050726091 20 = true := by decide +kernel
theorem arm245 : Joint24.verify 10492414064755765451 20 = true := by decide +kernel
theorem arm246 : Joint24.verify 10492416263779021003 20 = true := by decide +kernel
theorem arm247 : Joint24.verify 10492442670311432395 20 = true := by decide +kernel
theorem arm248 : Joint24.verify 10631985454021641355 20 = true := by decide +kernel
theorem arm249 : Joint24.verify 11054705841672324235 20 = true := by decide +kernel
theorem arm250 : Joint24.verify 11070986377164539019 20 = true := by decide +kernel
theorem arm251 : Joint24.verify 11071004794240147595 20 = true := by decide +kernel
theorem arm252 : Joint24.verify 13924748536136622283 20 = true := by decide +kernel
theorem arm253 : Joint24.verify 13935050187567301771 20 = true := by decide +kernel
theorem arm254 : Joint24.verify 13946561128846901387 20 = true := by decide +kernel
theorem arm255 : Joint24.verify 13951066652617498827 20 = true := by decide +kernel
theorem arm256 : Joint24.verify 14007916884974146699 20 = true := by decide +kernel
theorem arm257 : Joint24.verify 14095181840676577483 20 = true := by decide +kernel
theorem arm258 : Joint24.verify 14441378451679126667 20 = true := by decide +kernel
theorem arm259 : Joint24.verify 14485030455875780747 20 = true := by decide +kernel
theorem arm260 : Joint24.verify 14485047910622871691 20 = true := by decide +kernel
theorem arm261 : Joint24.verify 14486993084131360907 20 = true := by decide +kernel
theorem arm262 : Joint24.verify 14491498607901958347 20 = true := by decide +kernel
theorem arm263 : Joint24.verify 14493441719830356107 20 = true := by decide +kernel
theorem arm264 : Joint24.verify 14495404348085936267 20 = true := by decide +kernel
theorem arm265 : Joint24.verify 14500505738437222603 20 = true := by decide +kernel
theorem arm266 : Joint24.verify 15170960646403826827 20 = true := by decide +kernel
theorem arm267 : Joint24.verify 15171539126820324491 20 = true := by decide +kernel
theorem arm268 : Joint24.verify 15177716045844882571 20 = true := by decide +kernel
theorem arm269 : Joint24.verify 15249193235182298251 20 = true := by decide +kernel
theorem arm270 : Joint24.verify 224806374531416267 24 = true := by decide +kernel
theorem arm271 : Joint24.verify 224823829278507211 24 = true := by decide +kernel
theorem arm272 : Joint24.verify 587468325252022411 24 = true := by decide +kernel
theorem arm273 : Joint24.verify 587502410112483467 24 = true := by decide +kernel
theorem arm274 : Joint24.verify 2957506458661470347 24 = true := by decide +kernel
theorem arm275 : Joint24.verify 2957523913408561291 24 = true := by decide +kernel
theorem arm276 : Joint24.verify 5272672209786413195 24 = true := by decide +kernel
theorem arm277 : Joint24.verify 5277175671974830219 24 = true := by decide +kernel
theorem arm278 : Joint24.verify 6416620601073762443 24 = true := by decide +kernel
theorem arm279 : Joint24.verify 6423375948572557451 24 = true := by decide +kernel
theorem arm280 : Joint24.verify 7578515218998009995 24 = true := by decide +kernel
theorem arm281 : Joint24.verify 7583018629647605899 24 = true := by decide +kernel
theorem arm282 : Joint24.verify 7583018681186427019 24 = true := by decide +kernel
theorem arm283 : Joint24.verify 9846024734597496971 24 = true := by decide +kernel
theorem arm284 : Joint24.verify 9846058819457958027 24 = true := by decide +kernel
theorem arm285 : Joint24.verify 9918397887902957707 24 = true := by decide +kernel
theorem arm286 : Joint24.verify 12111687122198503563 24 = true := by decide +kernel
theorem arm287 : Joint24.verify 13879011257604915403 24 = true := by decide +kernel
theorem arm288 : Joint24.verify 13879011257604948107 24 = true := by decide +kernel
theorem arm289 : Joint24.verify 13879018954186309835 24 = true := by decide +kernel
theorem arm290 : Joint24.verify 13879018954186342539 24 = true := by decide +kernel
theorem arm291 : Joint24.verify 13879036408933400779 24 = true := by decide +kernel
theorem arm292 : Joint24.verify 13879036408933433483 24 = true := by decide +kernel
theorem arm293 : Joint24.verify 14022528448827793547 24 = true := by decide +kernel
theorem arm294 : Joint24.verify 14022536145409187979 24 = true := by decide +kernel
theorem arm295 : Joint24.verify 14419443212889374923 24 = true := by decide +kernel
theorem arm296 : Joint24.verify 14419443212889407627 24 = true := by decide +kernel
theorem arm297 : Joint24.verify 14422526380931596427 24 = true := by decide +kernel
theorem arm298 : Joint24.verify 14422526380965142667 24 = true := by decide +kernel
theorem arm299 : Joint24.verify 14422560465792057483 24 = true := by decide +kernel
theorem arm300 : Joint24.verify 14493722095263195275 24 = true := by decide +kernel
theorem arm301 : Joint24.verify 14498225557451612299 24 = true := by decide +kernel
theorem arm302 : Joint24.verify 15140690730495013067 24 = true := by decide +kernel
theorem arm303 : Joint24.verify 15141698245538119819 24 = true := by decide +kernel
theorem arm304 : Joint24.verify 15142261058019033227 24 = true := by decide +kernel
theorem arm305 : Joint24.verify 15147302113237037259 24 = true := by decide +kernel
theorem arm306 : Joint24.verify 15147309809818431691 24 = true := by decide +kernel
theorem arm307 : Joint24.verify 15714192714187960523 24 = true := by decide +kernel
theorem arm308 : Joint24.verify 15723199913441652939 24 = true := by decide +kernel
theorem arm309 : Joint24.verify 277723461914222795 34 = true := by decide +kernel
theorem arm310 : Joint24.verify 584160924950372491 34 = true := by decide +kernel
theorem arm311 : Joint24.verify 584160926023852171 34 = true := by decide +kernel
theorem arm312 : Joint24.verify 584160927097847947 34 = true := by decide +kernel
theorem arm313 : Joint24.verify 584195011958309003 34 = true := by decide +kernel
theorem arm314 : Joint24.verify 592886649228402827 34 = true := by decide +kernel
theorem arm315 : Joint24.verify 592886650301882507 34 = true := by decide +kernel
theorem arm316 : Joint24.verify 592886651375878283 34 = true := by decide +kernel
theorem arm317 : Joint24.verify 592920736236339339 34 = true := by decide +kernel
theorem arm318 : Joint24.verify 628352496293945483 34 = true := by decide +kernel
theorem arm319 : Joint24.verify 628352497367425163 34 = true := by decide +kernel
theorem arm320 : Joint24.verify 628352498441420939 34 = true := by decide +kernel
theorem arm321 : Joint24.verify 628386583301881995 34 = true := by decide +kernel
theorem arm322 : Joint24.verify 651653552683667595 34 = true := by decide +kernel
theorem arm323 : Joint24.verify 651653553994121355 34 = true := by decide +kernel
theorem arm324 : Joint24.verify 651661250458075275 34 = true := by decide +kernel
theorem arm325 : Joint24.verify 651661251565617291 34 = true := by decide +kernel
theorem arm326 : Joint24.verify 651678705205166219 34 = true := by decide +kernel
theorem arm327 : Joint24.verify 651678706312708235 34 = true := by decide +kernel
theorem arm328 : Joint24.verify 651749006337409163 34 = true := by decide +kernel
theorem arm329 : Joint24.verify 658382563845648523 34 = true := by decide +kernel
theorem arm330 : Joint24.verify 658382563845656715 34 = true := by decide +kernel
theorem arm331 : Joint24.verify 658382564382515339 34 = true := by decide +kernel
theorem arm332 : Joint24.verify 658434104243568779 34 = true := by decide +kernel
theorem arm333 : Joint24.verify 676396756734627979 34 = true := by decide +kernel
theorem arm334 : Joint24.verify 1804582753737688203 34 = true := by decide +kernel
theorem arm335 : Joint24.verify 1813274393155257483 34 = true := by decide +kernel
theorem arm336 : Joint24.verify 1829352483101921419 34 = true := by decide +kernel
theorem arm337 : Joint24.verify 1829352483102704779 34 = true := by decide +kernel
theorem arm338 : Joint24.verify 1829369937583457419 34 = true := by decide +kernel
theorem arm339 : Joint24.verify 1831315111357501579 34 = true := by decide +kernel
theorem arm340 : Joint24.verify 1831315111358284939 34 = true := by decide +kernel
theorem arm341 : Joint24.verify 1831340262302991499 34 = true := by decide +kernel
theorem arm342 : Joint24.verify 1831340264986542219 34 = true := by decide +kernel
theorem arm343 : Joint24.verify 1848740240220800139 34 = true := by decide +kernel
theorem arm344 : Joint24.verify 2894155759008138379 34 = true := by decide +kernel
theorem arm345 : Joint24.verify 2910481170352358539 34 = true := by decide +kernel
theorem arm346 : Joint24.verify 2929621606073681035 34 = true := by decide +kernel
theorem arm347 : Joint24.verify 2975510754518680715 34 = true := by decide +kernel
theorem arm348 : Joint24.verify 2975510754784235659 34 = true := by decide +kernel
theorem arm349 : Joint24.verify 2975510754785019019 34 = true := by decide +kernel
theorem arm350 : Joint24.verify 2975518450982634635 34 = true := by decide +kernel
theorem arm351 : Joint24.verify 2975526147681469579 34 = true := by decide +kernel
theorem arm352 : Joint24.verify 2975526147947807883 34 = true := by decide +kernel
theorem arm353 : Joint24.verify 2982239765946224779 34 = true := by decide +kernel
theorem arm354 : Joint24.verify 2982239765947008139 34 = true := by decide +kernel
theorem arm355 : Joint24.verify 5276612670514045067 34 = true := by decide +kernel
theorem arm356 : Joint24.verify 5312078517579587723 34 = true := by decide +kernel
theorem arm357 : Joint24.verify 6370934602397172875 34 = true := by decide +kernel
theorem arm358 : Joint24.verify 6370935633191673995 34 = true := by decide +kernel
theorem arm359 : Joint24.verify 6370935635339149451 34 = true := by decide +kernel
theorem arm360 : Joint24.verify 6370947658915565707 34 = true := by decide +kernel
theorem arm361 : Joint24.verify 6370968687257633931 34 = true := by decide +kernel
theorem arm362 : Joint24.verify 6370970750991761547 34 = true := by decide +kernel
theorem arm363 : Joint24.verify 9234520211388908747 34 = true := by decide +kernel
theorem arm364 : Joint24.verify 9234520211623789771 34 = true := by decide +kernel
theorem arm365 : Joint24.verify 9236490536225883339 34 = true := by decide +kernel
theorem arm366 : Joint24.verify 9236490536460764363 34 = true := by decide +kernel
theorem arm367 : Joint24.verify 9240993998414300363 34 = true := by decide +kernel
theorem arm368 : Joint24.verify 9240993998649181387 34 = true := by decide +kernel
theorem arm369 : Joint24.verify 9267043765137199307 34 = true := by decide +kernel
theorem arm370 : Joint24.verify 9267043765170753739 34 = true := by decide +kernel
theorem arm371 : Joint24.verify 9267051461718593739 34 = true := by decide +kernel
theorem arm372 : Joint24.verify 9267051461752148171 34 = true := by decide +kernel
theorem arm373 : Joint24.verify 9267184295597850827 34 = true := by decide +kernel
theorem arm374 : Joint24.verify 9267184295715291339 34 = true := by decide +kernel
theorem arm375 : Joint24.verify 9267199688760639691 34 = true := by decide +kernel
theorem arm376 : Joint24.verify 9267199688878080203 34 = true := by decide +kernel
theorem arm377 : Joint24.verify 9267452644080764107 34 = true := by decide +kernel
theorem arm378 : Joint24.verify 9267452644198204619 34 = true := by decide +kernel
theorem arm379 : Joint24.verify 9267452644464542923 34 = true := by decide +kernel
theorem arm380 : Joint24.verify 9267452645154504907 34 = true := by decide +kernel
theorem arm381 : Joint24.verify 9267452645271945419 34 = true := by decide +kernel
theorem arm382 : Joint24.verify 9339378436276241611 34 = true := by decide +kernel
theorem arm383 : Joint24.verify 9483492524840469707 34 = true := by decide +kernel
theorem arm384 : Joint24.verify 9483509979587560651 34 = true := by decide +kernel
theorem arm385 : Joint24.verify 9699106754894254283 34 = true := by decide +kernel
theorem arm386 : Joint24.verify 9699245291245424843 34 = true := by decide +kernel
theorem arm387 : Joint24.verify 9807616250882310347 34 = true := by decide +kernel
theorem arm388 : Joint24.verify 9807631644045099211 34 = true := by decide +kernel
theorem arm389 : Joint24.verify 9810840226203976907 34 = true := by decide +kernel
theorem arm390 : Joint24.verify 9810840226438857931 34 = true := by decide +kernel
theorem arm391 : Joint24.verify 9849472733335036043 34 = true := by decide +kernel
theorem arm392 : Joint24.verify 9849472734408515723 34 = true := by decide +kernel
theorem arm393 : Joint24.verify 9879810391560701131 34 = true := by decide +kernel
theorem arm394 : Joint24.verify 9917789857887068299 34 = true := by decide +kernel
theorem arm395 : Joint24.verify 9917860157911769227 34 = true := by decide +kernel
theorem arm396 : Joint24.verify 10387441509655921867 34 = true := by decide +kernel
theorem arm397 : Joint24.verify 10389411834492896459 34 = true := by decide +kernel
theorem arm398 : Joint24.verify 10393915434301670603 34 = true := by decide +kernel
theorem arm399 : Joint24.verify 10420374079968134347 34 = true := by decide +kernel
theorem arm400 : Joint24.verify 10420374080085574859 34 = true := by decide +kernel
theorem arm401 : Joint24.verify 10420374081041875147 34 = true := by decide +kernel
theorem arm402 : Joint24.verify 10420374081159315659 34 = true := by decide +kernel
theorem arm403 : Joint24.verify 10423470305094681803 34 = true := by decide +kernel
theorem arm404 : Joint24.verify 10461451836344779979 34 = true := by decide +kernel
theorem arm405 : Joint24.verify 10461478224623846603 34 = true := by decide +kernel
theorem arm406 : Joint24.verify 10492414081937458379 34 = true := by decide +kernel
theorem arm407 : Joint24.verify 10492414083011199179 34 = true := by decide +kernel
theorem arm408 : Joint24.verify 10492440470216525003 34 = true := by decide +kernel
theorem arm409 : Joint24.verify 10492440471290265803 34 = true := by decide +kernel
theorem arm410 : Joint24.verify 10852028259500052683 34 = true := by decide +kernel
theorem arm411 : Joint24.verify 10852166795851223243 34 = true := by decide +kernel
theorem arm412 : Joint24.verify 11069860477261890699 34 = true := by decide +kernel
theorem arm413 : Joint24.verify 11640416714955736203 34 = true := by decide +kernel
theorem arm414 : Joint24.verify 11640416715222074507 34 = true := by decide +kernel
theorem arm415 : Joint24.verify 11928663720950288523 34 = true := by decide +kernel
theorem arm416 : Joint24.verify 12131332919742746763 34 = true := by decide +kernel
theorem arm417 : Joint24.verify 12180848670240195723 34 = true := by decide +kernel
theorem arm418 : Joint24.verify 12180848670506534027 34 = true := by decide +kernel
theorem arm419 : Joint24.verify 13863376200949318859 34 = true := by decide +kernel
theorem arm420 : Joint24.verify 13863376201250260171 34 = true := by decide +kernel
theorem arm421 : Joint24.verify 13863376201367700683 34 = true := by decide +kernel
theorem arm422 : Joint24.verify 13863376201485141195 34 = true := by decide +kernel
theorem arm423 : Joint24.verify 14006791002267095179 34 = true := by decide +kernel
theorem arm424 : Joint24.verify 14306268418405605515 34 = true := by decide +kernel
theorem arm425 : Joint24.verify 14306268418671943819 34 = true := by decide +kernel
theorem arm426 : Joint24.verify 14306285048248455307 34 = true := by decide +kernel
theorem arm427 : Joint24.verify 14313023818112999563 34 = true := by decide +kernel
theorem arm428 : Joint24.verify 14422526243557646475 34 = true := by decide +kernel
theorem arm429 : Joint24.verify 14439696215764387019 34 = true := by decide +kernel
theorem arm430 : Joint24.verify 14439696215764419723 34 = true := by decide +kernel
theorem arm431 : Joint24.verify 14439696216065328331 34 = true := by decide +kernel
theorem arm432 : Joint24.verify 14439696216065361035 34 = true := by decide +kernel
theorem arm433 : Joint24.verify 14439696216300209355 34 = true := by decide +kernel
theorem arm434 : Joint24.verify 14439696216300242059 34 = true := by decide +kernel
theorem arm435 : Joint24.verify 14441378468858208395 34 = true := by decide +kernel
theorem arm436 : Joint24.verify 14441378469093089419 34 = true := by decide +kernel
theorem arm437 : Joint24.verify 14441398191046054027 34 = true := by decide +kernel
theorem arm438 : Joint24.verify 14583241857355260043 34 = true := by decide +kernel
theorem arm439 : Joint24.verify 14583802607747220683 34 = true := by decide +kernel
theorem arm440 : Joint24.verify 14583802607747253387 34 = true := by decide +kernel
theorem arm441 : Joint24.verify 14583802608283043019 34 = true := by decide +kernel
theorem arm442 : Joint24.verify 14583802608283075723 34 = true := by decide +kernel
theorem arm443 : Joint24.verify 15141135158179299467 34 = true := by decide +kernel
theorem arm444 : Joint24.verify 15170956248359421067 34 = true := by decide +kernel
theorem arm445 : Joint24.verify 15170976176703587467 34 = true := by decide +kernel
theorem arm446 : Joint24.verify 129235704154735755 36 = true := by decide +kernel
theorem arm447 : Joint24.verify 129235704420290699 36 = true := by decide +kernel
theorem arm448 : Joint24.verify 129235704421074059 36 = true := by decide +kernel
theorem arm449 : Joint24.verify 129247800779113611 36 = true := by decide +kernel
theorem arm450 : Joint24.verify 129265255526204555 36 = true := by decide +kernel
theorem arm451 : Joint24.verify 192607293499814027 36 = true := by decide +kernel
theorem arm452 : Joint24.verify 192614990081208459 36 = true := by decide +kernel
theorem arm453 : Joint24.verify 220303856612167883 36 = true := by decide +kernel
theorem arm454 : Joint24.verify 224806235012096203 36 = true := by decide +kernel
theorem arm455 : Joint24.verify 224807317327339723 36 = true := by decide +kernel
theorem arm456 : Joint24.verify 264602097511592139 36 = true := by decide +kernel
theorem arm457 : Joint24.verify 264662688514486411 36 = true := by decide +kernel
theorem arm458 : Joint24.verify 264901009773466763 36 = true := by decide +kernel
theorem arm459 : Joint24.verify 264943063979308171 36 = true := by decide +kernel
theorem arm460 : Joint24.verify 269105559700009163 36 = true := by decide +kernel
theorem arm461 : Joint24.verify 280364696207388875 36 = true := by decide +kernel
theorem arm462 : Joint24.verify 280663608469263499 36 = true := by decide +kernel
theorem arm463 : Joint24.verify 676396808274235531 36 = true := by decide +kernel
theorem arm464 : Joint24.verify 676399007297491083 36 = true := by decide +kernel
theorem arm465 : Joint24.verify 856875887400870091 36 = true := by decide +kernel
theorem arm466 : Joint24.verify 1282169305634735243 36 = true := by decide +kernel
theorem arm467 : Joint24.verify 1417594090839900299 36 = true := by decide +kernel
theorem arm468 : Joint24.verify 2316934129206460555 36 = true := by decide +kernel
theorem arm469 : Joint24.verify 2316941825787854987 36 = true := by decide +kernel
theorem arm470 : Joint24.verify 2318904454043435147 36 = true := by decide +kernel
theorem arm471 : Joint24.verify 2318912150624829579 36 = true := by decide +kernel
theorem arm472 : Joint24.verify 2354370301108977803 36 = true := by decide +kernel
theorem arm473 : Joint24.verify 2354377997690372235 36 = true := by decide +kernel
theorem arm474 : Joint24.verify 2388436469606023307 36 = true := by decide +kernel
theorem arm475 : Joint24.verify 2894168952745021579 36 = true := by decide +kernel
theorem arm476 : Joint24.verify 2929634799810564235 36 = true := by decide +kernel
theorem arm477 : Joint24.verify 2964822471224639627 36 = true := by decide +kernel
theorem arm478 : Joint24.verify 2966785099480219787 36 = true := by decide +kernel
theorem arm479 : Joint24.verify 2975510806058288267 36 = true := by decide +kernel
theorem arm480 : Joint24.verify 2975510806323843211 36 = true := by decide +kernel
theorem arm481 : Joint24.verify 2975510806324626571 36 = true := by decide +kernel
theorem arm482 : Joint24.verify 2975518502522242187 36 = true := by decide +kernel
theorem arm483 : Joint24.verify 2982239817485832331 36 = true := by decide +kernel
theorem arm484 : Joint24.verify 2982239817486615691 36 = true := by decide +kernel
theorem arm485 : Joint24.verify 2982242016509087883 36 = true := by decide +kernel
theorem arm486 : Joint24.verify 2982802630001083531 36 = true := by decide +kernel
theorem arm487 : Joint24.verify 5957214679091949707 36 = true := by decide +kernel
theorem arm488 : Joint24.verify 5957214681177555083 36 = true := by decide +kernel
theorem arm489 : Joint24.verify 5957222375673344139 36 = true := by decide +kernel
theorem arm490 : Joint24.verify 5957222377758949515 36 = true := by decide +kernel
theorem arm491 : Joint24.verify 9241007192352510155 36 = true := by decide +kernel
theorem arm492 : Joint24.verify 9241007192386064587 36 = true := by decide +kernel
theorem arm493 : Joint24.verify 9274221238044348619 36 = true := by decide +kernel
theorem arm494 : Joint24.verify 9308530520864616651 36 = true := by decide +kernel
theorem arm495 : Joint24.verify 9308532719887872203 36 = true := by decide +kernel
theorem arm496 : Joint24.verify 9313033983053033675 36 = true := by decide +kernel
theorem arm497 : Joint24.verify 9313036182076289227 36 = true := by decide +kernel
theorem arm498 : Joint24.verify 9339521234275164363 36 = true := by decide +kernel
theorem arm499 : Joint24.verify 9342026041096696011 36 = true := by decide +kernel
theorem arm500 : Joint24.verify 9342026041365123275 36 = true := by decide +kernel
theorem arm501 : Joint24.verify 9342028240119951563 36 = true := by decide +kernel
theorem arm502 : Joint24.verify 9342028240388378827 36 = true := by decide +kernel
theorem arm503 : Joint24.verify 9450395025818284235 36 = true := by decide +kernel
theorem arm504 : Joint24.verify 9454898488006701259 36 = true := by decide +kernel
theorem arm505 : Joint24.verify 9483610016909115595 36 = true := by decide +kernel
theorem arm506 : Joint24.verify 9490391821805969611 36 = true := by decide +kernel
theorem arm507 : Joint24.verify 9529237551324352715 36 = true := by decide +kernel
theorem arm508 : Joint24.verify 9555414722598162635 36 = true := by decide +kernel
theorem arm509 : Joint24.verify 9879953189559623883 36 = true := by decide +kernel
theorem arm510 : Joint24.verify 9888960388813316299 36 = true := by decide +kernel
theorem arm511 : Joint24.verify 9917776663210668171 36 = true := by decide +kernel
theorem arm512 : Joint24.verify 9917776663210676363 36 = true := by decide +kernel
theorem arm513 : Joint24.verify 9917776663747534987 36 = true := by decide +kernel
theorem arm514 : Joint24.verify 9917847014774976651 36 = true := by decide +kernel
theorem arm515 : Joint24.verify 9917847015311843467 36 = true := by decide +kernel
theorem arm516 : Joint24.verify 9918397596414820491 36 = true := by decide +kernel
theorem arm517 : Joint24.verify 9918399812647018699 36 = true := by decide +kernel
theorem arm518 : Joint24.verify 9918409964726300811 36 = true := by decide +kernel
theorem arm519 : Joint24.verify 10021816577805279435 36 = true := by decide +kernel
theorem arm520 : Joint24.verify 10030823777058971851 36 = true := by decide +kernel
theorem arm521 : Joint24.verify 10062524053156312203 36 = true := by decide +kernel
theorem arm522 : Joint24.verify 10461452025320460491 36 = true := by decide +kernel
theorem arm523 : Joint24.verify 10461454224343716043 36 = true := by decide +kernel
theorem arm524 : Joint24.verify 10487526943444206731 36 = true := by decide +kernel
theorem arm525 : Joint24.verify 10492414133474193611 36 = true := by decide +kernel
theorem arm526 : Joint24.verify 10492416332497449163 36 = true := by decide +kernel
theorem arm527 : Joint24.verify 10492442739029860555 36 = true := by decide +kernel
theorem arm528 : Joint24.verify 10494966118217695435 36 = true := by decide +kernel
theorem arm529 : Joint24.verify 10638643838874570955 36 = true := by decide +kernel
theorem arm530 : Joint24.verify 10638782375225741515 36 = true := by decide +kernel
theorem arm531 : Joint24.verify 10638799831182885067 36 = true := by decide +kernel
theorem arm532 : Joint24.verify 11071004657875992715 36 = true := by decide +kernel
theorem arm533 : Joint24.verify 12134697476864132235 36 = true := by decide +kernel
theorem arm534 : Joint24.verify 12187590875405398155 36 = true := by decide +kernel
theorem arm535 : Joint24.verify 12187590875405406347 36 = true := by decide +kernel
theorem arm536 : Joint24.verify 12187661226969706635 36 = true := by decide +kernel
theorem arm537 : Joint24.verify 12188224176921030795 36 = true := by decide +kernel
theorem arm538 : Joint24.verify 12206168069249217675 36 = true := by decide +kernel
theorem arm539 : Joint24.verify 12206168206686073995 36 = true := by decide +kernel
theorem arm540 : Joint24.verify 13864118218826744971 36 = true := by decide +kernel
theorem arm541 : Joint24.verify 13864220471260628171 36 = true := by decide +kernel
theorem arm542 : Joint24.verify 13864220471561569483 36 = true := by decide +kernel
theorem arm543 : Joint24.verify 13864220471679009995 36 = true := by decide +kernel
theorem arm544 : Joint24.verify 13864220471796450507 36 = true := by decide +kernel
theorem arm545 : Joint24.verify 13866088543663719563 36 = true := by decide +kernel
theorem arm546 : Joint24.verify 13866190796097602763 36 = true := by decide +kernel
theorem arm547 : Joint24.verify 13866190796398544075 36 = true := by decide +kernel
theorem arm548 : Joint24.verify 13866190796515984587 36 = true := by decide +kernel
theorem arm549 : Joint24.verify 13866190796633425099 36 = true := by decide +kernel
theorem arm550 : Joint24.verify 13924748604855050443 36 = true := by decide +kernel
theorem arm551 : Joint24.verify 13935049912693589131 36 = true := by decide +kernel
theorem arm552 : Joint24.verify 13938230935620186315 36 = true := by decide +kernel
theorem arm553 : Joint24.verify 13938233134643441867 36 = true := by decide +kernel
theorem arm554 : Joint24.verify 13953627277760676043 36 = true := by decide +kernel
theorem arm555 : Joint24.verify 13953627277760708747 36 = true := by decide +kernel
theorem arm556 : Joint24.verify 14007891613536243915 36 = true := by decide +kernel
theorem arm557 : Joint24.verify 14007899310117638347 36 = true := by decide +kernel
theorem arm558 : Joint24.verify 14007916747537290379 36 = true := by decide +kernel
theorem arm559 : Joint24.verify 14007943153012737163 36 = true := by decide +kernel
theorem arm560 : Joint24.verify 14024287511624593547 36 = true := by decide +kernel
theorem arm561 : Joint24.verify 14024295208205987979 36 = true := by decide +kernel
theorem arm562 : Joint24.verify 14096342906639265931 36 = true := by decide +kernel
theorem arm563 : Joint24.verify 14097760176892588171 36 = true := by decide +kernel
theorem arm564 : Joint24.verify 14097760177429454987 36 = true := by decide +kernel
theorem arm565 : Joint24.verify 14440540486075696331 36 = true := by decide +kernel
theorem arm566 : Joint24.verify 14440540486075729035 36 = true := by decide +kernel
theorem arm567 : Joint24.verify 14440540486376637643 36 = true := by decide +kernel
theorem arm568 : Joint24.verify 14440540486376670347 36 = true := by decide +kernel
theorem arm569 : Joint24.verify 14440540486611518667 36 = true := by decide +kernel
theorem arm570 : Joint24.verify 14440540486611551371 36 = true := by decide +kernel
theorem arm571 : Joint24.verify 14440574570936157387 36 = true := by decide +kernel
theorem arm572 : Joint24.verify 14440574570936190091 36 = true := by decide +kernel
theorem arm573 : Joint24.verify 14440574571237098699 36 = true := by decide +kernel
theorem arm574 : Joint24.verify 14440574571237131403 36 = true := by decide +kernel
theorem arm575 : Joint24.verify 14440574571471979723 36 = true := by decide +kernel
theorem arm576 : Joint24.verify 14440574571472012427 36 = true := by decide +kernel
theorem arm577 : Joint24.verify 14493504098744447115 36 = true := by decide +kernel
theorem arm578 : Joint24.verify 14493504099281313931 36 = true := by decide +kernel
theorem arm579 : Joint24.verify 14511448128509490315 36 = true := by decide +kernel
theorem arm580 : Joint24.verify 14511448129046357131 36 = true := by decide +kernel
theorem arm581 : Joint24.verify 14511448265946346635 36 = true := by decide +kernel
theorem arm582 : Joint24.verify 14511506264803034251 36 = true := by decide +kernel
theorem arm583 : Joint24.verify 15073139158409048267 36 = true := by decide +kernel
theorem arm584 : Joint24.verify 15106204771775967435 36 = true := by decide +kernel
theorem arm585 : Joint24.verify 15142798719617093835 36 = true := by decide +kernel
theorem arm586 : Joint24.verify 15142806416198488267 36 = true := by decide +kernel
theorem arm587 : Joint24.verify 15142944952549658827 36 = true := by decide +kernel
theorem arm588 : Joint24.verify 15170971349430871179 36 = true := by decide +kernel
theorem arm589 : Joint24.verify 152749860761911499 40 = true := by decide +kernel
theorem arm590 : Joint24.verify 2975508744739541131 40 = true := by decide +kernel
theorem arm591 : Joint24.verify 5937623512188735691 40 = true := by decide +kernel
theorem arm592 : Joint24.verify 5957210555923345547 40 = true := by decide +kernel
theorem arm593 : Joint24.verify 6352128744307863691 40 = true := by decide +kernel
theorem arm594 : Joint24.verify 6352128744844730507 40 = true := by decide +kernel
theorem arm595 : Joint24.verify 9267463777709736139 40 = true := by decide +kernel
theorem arm596 : Joint24.verify 9267463777827176651 40 = true := by decide +kernel
theorem arm597 : Joint24.verify 9376113119573594315 40 = true := by decide +kernel
theorem arm598 : Joint24.verify 9448166298418958539 40 = true := by decide +kernel
theorem arm599 : Joint24.verify 9483632143370571979 40 = true := by decide +kernel
theorem arm600 : Joint24.verify 9483632143506883787 40 = true := by decide +kernel
theorem arm601 : Joint24.verify 9483632143773222091 40 = true := by decide +kernel
theorem arm602 : Joint24.verify 9483632144580624587 40 = true := by decide +kernel
theorem arm603 : Joint24.verify 9664343478545436875 40 = true := by decide +kernel
theorem arm604 : Joint24.verify 9699246373577183435 40 = true := by decide +kernel
theorem arm605 : Joint24.verify 9807895732994195659 40 = true := by decide +kernel
theorem arm606 : Joint24.verify 10529034624179392715 40 = true := by decide +kernel
theorem arm607 : Joint24.verify 10817264983151235275 40 = true := by decide +kernel
theorem arm608 : Joint24.verify 10852167878182981835 40 = true := by decide +kernel
theorem arm609 : Joint24.verify 11717598016964702347 40 = true := by decide +kernel
theorem arm610 : Joint24.verify 13987799137063551179 40 = true := by decide +kernel
theorem arm611 : Joint24.verify 14008038722628767947 40 = true := by decide +kernel
theorem arm612 : Joint24.verify 14023157351105998987 40 = true := by decide +kernel
theorem arm613 : Joint24.verify 14025409099382173835 40 = true := by decide +kernel
theorem arm614 : Joint24.verify 14029912699007447179 40 = true := by decide +kernel
theorem arm615 : Joint24.verify 14079555494384783563 40 = true := by decide +kernel
theorem arm616 : Joint24.verify 14095212746120671371 40 = true := by decide +kernel
theorem arm617 : Joint24.verify 14097464494396846219 40 = true := by decide +kernel
theorem arm618 : Joint24.verify 14101968094022119563 40 = true := by decide +kernel
theorem arm619 : Joint24.verify 14166955742929637579 40 = true := by decide +kernel
theorem arm620 : Joint24.verify 14166955742929670283 40 = true := by decide +kernel
theorem arm621 : Joint24.verify 14422579276359708811 40 = true := by decide +kernel
theorem arm622 : Joint24.verify 14422579276438352011 40 = true := by decide +kernel
theorem arm623 : Joint24.verify 14422579276740337803 40 = true := by decide +kernel
theorem arm624 : Joint24.verify 14422579276896575627 40 = true := by decide +kernel
theorem arm625 : Joint24.verify 14422579276975218827 40 = true := by decide +kernel
theorem arm626 : Joint24.verify 14493499975575842955 40 = true := by decide +kernel
theorem arm627 : Joint24.verify 14493499976112709771 40 = true := by decide +kernel
theorem arm628 : Joint24.verify 14494062925527167115 40 = true := by decide +kernel
theorem arm629 : Joint24.verify 15005583841215934667 40 = true := by decide +kernel
theorem arm630 : Joint24.verify 15005583841333375179 40 = true := by decide +kernel
theorem arm631 : Joint24.verify 15005586040239190219 40 = true := by decide +kernel
theorem arm632 : Joint24.verify 15005586040356630731 40 = true := by decide +kernel
theorem arm633 : Joint24.verify 15027425038791918731 40 = true := by decide +kernel
theorem arm634 : Joint24.verify 15142972371620876491 40 = true := by decide +kernel
theorem arm635 : Joint24.verify 15178260441400127627 40 = true := by decide +kernel
theorem arm636 : Joint24.verify 15178260441400135819 40 = true := by decide +kernel
theorem arm637 : Joint24.verify 15178260441802785931 40 = true := by decide +kernel
theorem arm638 : Joint24.verify 15574586004537132171 40 = true := by decide +kernel
theorem arm639 : Joint24.verify 15574586005072954507 40 = true := by decide +kernel
theorem arm640 : Joint24.verify 15718692396519965835 40 = true := by decide +kernel
theorem arm641 : Joint24.verify 15718692397055788171 40 = true := by decide +kernel
theorem arm642 : Joint24.verify 27909334189265035 48 = true := by decide +kernel
theorem arm643 : Joint24.verify 27917030770659467 48 = true := by decide +kernel
theorem arm644 : Joint24.verify 154608309082828939 48 = true := by decide +kernel
theorem arm645 : Joint24.verify 154616005664223371 48 = true := by decide +kernel
theorem arm646 : Joint24.verify 192888906985812107 48 = true := by decide +kernel
theorem arm647 : Joint24.verify 192896603567206539 48 = true := by decide +kernel
theorem arm648 : Joint24.verify 279537846405338251 48 = true := by decide +kernel
theorem arm649 : Joint24.verify 279564320179786891 48 = true := by decide +kernel
theorem arm650 : Joint24.verify 345413159454036107 48 = true := by decide +kernel
theorem arm651 : Joint24.verify 345420856035430539 48 = true := by decide +kernel
theorem arm652 : Joint24.verify 597601406629758091 48 = true := by decide +kernel
theorem arm653 : Joint24.verify 597618036743128203 48 = true := by decide +kernel
theorem arm654 : Joint24.verify 597635491490219147 48 = true := by decide +kernel
theorem arm655 : Joint24.verify 675833995759767691 48 = true := by decide +kernel
theorem arm656 : Joint24.verify 675836194783023243 48 = true := by decide +kernel
theorem arm657 : Joint24.verify 696093613655109771 48 = true := by decide +kernel
theorem arm658 : Joint24.verify 696093613655117963 48 = true := by decide +kernel
theorem arm659 : Joint24.verify 696093614191976587 48 = true := by decide +kernel
theorem arm660 : Joint24.verify 696163965219418251 48 = true := by decide +kernel
theorem arm661 : Joint24.verify 696163965756285067 48 = true := by decide +kernel
theorem arm662 : Joint24.verify 731069061352697995 48 = true := by decide +kernel
theorem arm663 : Joint24.verify 840207702085121163 48 = true := by decide +kernel
theorem arm664 : Joint24.verify 840207702621987979 48 = true := by decide +kernel
theorem arm665 : Joint24.verify 840207704769463435 48 = true := by decide +kernel
theorem arm666 : Joint24.verify 840278053649429643 48 = true := by decide +kernel
theorem arm667 : Joint24.verify 840278054186296459 48 = true := by decide +kernel
theorem arm668 : Joint24.verify 840278056333771915 48 = true := by decide +kernel
theorem arm669 : Joint24.verify 840295371494433931 48 = true := by decide +kernel
theorem arm670 : Joint24.verify 840295373641909387 48 = true := by decide +kernel
theorem arm671 : Joint24.verify 840330489294521483 48 = true := by decide +kernel
theorem arm672 : Joint24.verify 855996399685506187 48 = true := by decide +kernel
theorem arm673 : Joint24.verify 856031515338118283 48 = true := by decide +kernel
theorem arm674 : Joint24.verify 856057970324186251 48 = true := by decide +kernel
theorem arm675 : Joint24.verify 1288379432031010955 48 = true := by decide +kernel
theorem arm676 : Joint24.verify 1828809325668253835 48 = true := by decide +kernel
theorem arm677 : Joint24.verify 2478420364067116171 48 = true := by decide +kernel
theorem arm678 : Joint24.verify 2478420501503972491 48 = true := by decide +kernel
theorem arm679 : Joint24.verify 2903457558792818827 48 = true := by decide +kernel
theorem arm680 : Joint24.verify 2910199815634732171 48 = true := by decide +kernel
theorem arm681 : Joint24.verify 2910762628149200011 48 = true := by decide +kernel
theorem arm682 : Joint24.verify 2963716362527096971 48 = true := by decide +kernel
theorem arm683 : Joint24.verify 2972707189111967883 48 = true := by decide +kernel
theorem arm684 : Joint24.verify 2981677004971364491 48 = true := by decide +kernel
theorem arm685 : Joint24.verify 2981679203994620043 48 = true := by decide +kernel
theorem arm686 : Joint24.verify 3198430191652226187 48 = true := by decide +kernel
theorem arm687 : Joint24.verify 4056379062862794891 48 = true := by decide +kernel
theorem arm688 : Joint24.verify 5957451075299615883 48 = true := by decide +kernel
theorem arm689 : Joint24.verify 6362208586066609291 48 = true := by decide +kernel
theorem arm690 : Joint24.verify 6362242670927070347 48 = true := by decide +kernel
theorem arm691 : Joint24.verify 9414009144921587851 48 = true := by decide +kernel
theorem arm692 : Joint24.verify 9414016841502982283 48 = true := by decide +kernel
theorem arm693 : Joint24.verify 9414034158811119755 48 = true := by decide +kernel
theorem arm694 : Joint24.verify 9484895484214809739 48 = true := by decide +kernel
theorem arm695 : Joint24.verify 9484922026846356619 48 = true := by decide +kernel
theorem arm696 : Joint24.verify 9827765214551249035 48 = true := by decide +kernel
theorem arm697 : Joint24.verify 9846306208262177931 48 = true := by decide +kernel
theorem arm698 : Joint24.verify 9846306208563119243 48 = true := by decide +kernel
theorem arm699 : Joint24.verify 9846306208798000267 48 = true := by decide +kernel
theorem arm700 : Joint24.verify 9846306209636860043 48 = true := by decide +kernel
theorem arm701 : Joint24.verify 9846340293122638987 48 = true := by decide +kernel
theorem arm702 : Joint24.verify 9846340293423580299 48 = true := by decide +kernel
theorem arm703 : Joint24.verify 9846340293658461323 48 = true := by decide +kernel
theorem arm704 : Joint24.verify 9846340294497321099 48 = true := by decide +kernel
theorem arm705 : Joint24.verify 9917213850696200331 48 = true := by decide +kernel
theorem arm706 : Joint24.verify 9917213850696208523 48 = true := by decide +kernel
theorem arm707 : Joint24.verify 9917213851233067147 48 = true := by decide +kernel
theorem arm708 : Joint24.verify 9917284202260508811 48 = true := by decide +kernel
theorem arm709 : Joint24.verify 9917284202797375627 48 = true := by decide +kernel
theorem arm710 : Joint24.verify 9954441100237504651 48 = true := by decide +kernel
theorem arm711 : Joint24.verify 9972385130002547851 48 = true := by decide +kernel
theorem arm712 : Joint24.verify 9972400248056743051 48 = true := by decide +kernel
theorem arm713 : Joint24.verify 9972435363709355147 48 = true := by decide +kernel
theorem arm714 : Joint24.verify 9972469517289292939 48 = true := by decide +kernel
theorem arm715 : Joint24.verify 9972489514887709835 48 = true := by decide +kernel
theorem arm716 : Joint24.verify 9972504632941905035 48 = true := by decide +kernel
theorem arm717 : Joint24.verify 9990412600245011595 48 = true := by decide +kernel
theorem arm718 : Joint24.verify 9990412600780833931 48 = true := by decide +kernel
theorem arm719 : Joint24.verify 9990446685105472651 48 = true := by decide +kernel
theorem arm720 : Joint24.verify 9990446685641294987 48 = true := by decide +kernel
theorem arm721 : Joint24.verify 10061327939126211723 48 = true := by decide +kernel
theorem arm722 : Joint24.verify 10061327939663078539 48 = true := by decide +kernel
theorem arm723 : Joint24.verify 10061398290690520203 48 = true := by decide +kernel
theorem arm724 : Joint24.verify 10061398291227387019 48 = true := by decide +kernel
theorem arm725 : Joint24.verify 10061415608535524491 48 = true := by decide +kernel
theorem arm726 : Joint24.verify 10980686719158091915 48 = true := by decide +kernel
theorem arm727 : Joint24.verify 11856610524958871691 48 = true := by decide +kernel
theorem arm728 : Joint24.verify 12116120420456907915 48 = true := by decide +kernel
theorem arm729 : Joint24.verify 12126829594993283211 48 = true := by decide +kernel
theorem arm730 : Joint24.verify 12133571851835196555 48 = true := by decide +kernel
theorem arm731 : Joint24.verify 12134134801786520715 48 = true := by decide +kernel
theorem arm732 : Joint24.verify 12178056048008286347 48 = true := by decide +kernel
theorem arm733 : Joint24.verify 12187028062890930315 48 = true := by decide +kernel
theorem arm734 : Joint24.verify 12187028062890938507 48 = true := by decide +kernel
theorem arm735 : Joint24.verify 12187098414455238795 48 = true := by decide +kernel
theorem arm736 : Joint24.verify 12205042444220281995 48 = true := by decide +kernel
theorem arm737 : Joint24.verify 13862992593797809291 48 = true := by decide +kernel
theorem arm738 : Joint24.verify 13863657658746160331 48 = true := by decide +kernel
theorem arm739 : Joint24.verify 13863657659047101643 48 = true := by decide +kernel
theorem arm740 : Joint24.verify 13863657659164542155 48 = true := by decide +kernel
theorem arm741 : Joint24.verify 13863657659281982667 48 = true := by decide +kernel
theorem arm742 : Joint24.verify 14025694680347619467 48 = true := by decide +kernel
theorem arm743 : Joint24.verify 14025702376929013899 48 = true := by decide +kernel
theorem arm744 : Joint24.verify 14439408127194473611 48 = true := by decide +kernel
theorem arm745 : Joint24.verify 14439414723609937035 48 = true := by decide +kernel
theorem arm746 : Joint24.verify 14439414723911131275 48 = true := by decide +kernel
theorem arm747 : Joint24.verify 14439414724146012299 48 = true := by decide +kernel
theorem arm748 : Joint24.verify 14439416922934386827 48 = true := by decide +kernel
theorem arm749 : Joint24.verify 14439416923169267851 48 = true := by decide +kernel
theorem arm750 : Joint24.verify 14439428141183193227 48 = true := by decide +kernel
theorem arm751 : Joint24.verify 14439428141216747659 48 = true := by decide +kernel
theorem arm752 : Joint24.verify 14439428141703286923 48 = true := by decide +kernel
theorem arm753 : Joint24.verify 14439977673561228491 48 = true := by decide +kernel
theorem arm754 : Joint24.verify 14439977673561261195 48 = true := by decide +kernel
theorem arm755 : Joint24.verify 14439977673862169803 48 = true := by decide +kernel
theorem arm756 : Joint24.verify 14439977673862202507 48 = true := by decide +kernel
theorem arm757 : Joint24.verify 14439977674097050827 48 = true := by decide +kernel
theorem arm758 : Joint24.verify 14439977674097083531 48 = true := by decide +kernel
theorem arm759 : Joint24.verify 14510885453431878795 48 = true := by decide +kernel
theorem arm760 : Joint24.verify 14584084065544062155 48 = true := by decide +kernel
theorem arm761 : Joint24.verify 14584084065544094859 48 = true := by decide +kernel
theorem arm762 : Joint24.verify 14584084066079884491 48 = true := by decide +kernel
theorem arm763 : Joint24.verify 14584084066079917195 48 = true := by decide +kernel
theorem arm764 : Joint24.verify 15027126933273224331 48 = true := by decide +kernel
theorem arm765 : Joint24.verify 15132981455041627275 48 = true := by decide +kernel
theorem arm766 : Joint24.verify 15567558888557683851 48 = true := by decide +kernel
theorem arm767 : Joint24.verify 15709422276819854475 48 = true := by decide +kernel
def part0 : List (Nat × Nat) := [(29060438523151499,10),(31030763360126091,10),(99992132389995659,10),(197124036936901771,10),(269179431951574155,10),(605482568888919179,10),(658945513796711563,10),(669675632894968971,10),(669693087642059915,10),(669763387666760843,10),(676396945175000203,10),(676396945711867019,10),(676959895126324363,10),(1417583233131119755,10),(1822597137750590603,10),(1831288774483817611,10),(1831288775020684427,10),(1831288777168159883,10),(5281449131216241803,10),(5957248697318540427,10),(6425523362874827915,10),(6425593713365656715,10),(6425593715513132171,10),(6425627748850500747,10)]
theorem ok0 : part0.all (fun p => Joint24.verify p.1 p.2) = true := by
  simp only [part0,List.all_cons,List.all_nil,Bool.and_self,arm0,arm1,arm2,arm3,arm4,arm5,arm6,arm7,arm8,arm9,arm10,arm11,arm12,arm13,arm14,arm15,arm16,arm17,arm18,arm19,arm20,arm21,arm22,arm23]
def part1 : List (Nat × Nat) := [(9407006355364283531,10),(9479063949368657035,10),(9486021384054543499,10),(9810840363344102539,10),(9810874448204563595,10),(9810910663368803467,10),(9810944748229264523,10),(9828854607236859019,10),(9828854744673715339,10),(9828888829534176395,10),(9828925044698416267,10),(9828959129558877323,10),(9850598633455789195,10),(9899820523401020555,10),(9899890823425721483,10),(9994705025438622859,10),(10062524190530253963,10),(10062524191067120779,10),(10062524191602947211,10),(10062524192139814027,10),(10062541508375258251,10),(10062541509447951499,10),(10066760420453295243,10),(10631985453958726795,10)]
theorem ok1 : part1.all (fun p => Joint24.verify p.1 p.2) = true := by
  simp only [part1,List.all_cons,List.all_nil,Bool.and_self,arm24,arm25,arm26,arm27,arm28,arm29,arm30,arm31,arm32,arm33,arm34,arm35,arm36,arm37,arm38,arm39,arm40,arm41,arm42,arm43,arm44,arm45,arm46,arm47]
def part2 : List (Nat × Nat) := [(11034957582295139467,10),(11052971963624752267,10),(11070986377163486347,10),(11070986377700353163,10),(12111687122181727371,10),(14097744869861667979,10),(14422519629362799755,10),(14422526380948366475,10),(14494003570285782155,10),(14494073920776610955,10),(14638177013957178507,10),(99992080850391179,12),(99992080883945611,12),(99992081285812363,12),(129265186806731915,12),(192607433021231243,12),(192615129602625675,12),(226673601816072331,12),(244353490844946571,12),(244617631581115531,12),(244634948625011851,12),(244714319884883083,12),(264662828035903627,12),(606363502835437707,12)]
theorem ok2 : part2.all (fun p => Joint24.verify p.1 p.2) = true := by
  simp only [part2,List.all_cons,List.all_nil,Bool.and_self,arm48,arm49,arm50,arm51,arm52,arm53,arm54,arm55,arm56,arm57,arm58,arm59,arm60,arm61,arm62,arm63,arm64,arm65,arm66,arm67,arm68,arm69,arm70,arm71]
def part3 : List (Nat × Nat) := [(651645720963879051,12),(1252896130992476299,12),(1252966482556784779,12),(1282169580105536651,12),(1417594228275712139,12),(1831307279637713035,12),(4856400063434364043,12),(9406373053863335051,12),(9406443405427643531,12),(9412556569602986123,12),(9484614163607359627,12),(9486074435490582667,12),(9694603430015045771,12),(9694673781579354251,12),(9829712449644040331,12),(9829782801208348811,12),(9899787538052191371,12),(9899822808320741515,12),(9900350350566659211,12),(9900385466219271307,12),(9971027181371954315,12),(9972103655009326219,12),(9972117690748277899,12),(9972152806400889995,12)]
theorem ok3 : part3.all (fun p => Joint24.verify p.1 p.2) = true := by
  simp only [part3,List.all_cons,List.all_nil,Bool.and_self,arm72,arm73,arm74,arm75,arm76,arm77,arm78,arm79,arm80,arm81,arm82,arm83,arm84,arm85,arm86,arm87,arm88,arm89,arm90,arm91,arm92,arm93,arm94,arm95]
def part4 : List (Nat × Nat) := [(10026495395723777163,12),(10043084775376327819,12),(10044159050023998603,12),(10044175284752651403,12),(10044210400405263499,12),(10631985454020596875,12),(11052691588160722059,12),(11054654216416302219,12),(11054670519863383179,12),(13935049843974116491,12),(13987729851488179339,12),(14061757701645702283,12),(224807456846659787,18),(493896432215150795,18),(606340410742460555,18),(606340411262554251,18),(669667934515548299,18),(676396945677537419,18),(676399144700792971,18),(1282169580508447883,18),(1831342601413099659,18),(2889946828625989771,18),(2907961158415995019,18),(2912183282517201035,18)]
theorem ok4 : part4.all (fun p => Joint24.verify p.1 p.2) = true := by
  simp only [part4,List.all_cons,List.all_nil,Bool.and_self,arm96,arm97,arm98,arm99,arm100,arm101,arm102,arm103,arm104,arm105,arm106,arm107,arm108,arm109,arm110,arm111,arm112,arm113,arm114,arm115,arm116,arm117,arm118,arm119]
def part5 : List (Nat × Nat) := [(2957498761452245131,18),(2964279313787289739,18),(5270138935144915083,18),(5272109259864449163,18),(5276612722052866187,18),(5307575106929991819,18),(5312078569118408843,18),(6370947933789278347,18),(6422991187699081355,18),(6423271563162075275,18),(6424953815954661515,18),(6460419663020204171,18),(9445355963844677835,18),(9449859494754668747,18),(9454363094379942091,18),(9555274124528734411,18),(9555281821110128843,18),(13912926793275556043,18),(13987790186351968459,18),(14006791122508354699,18),(14022528448811278475,18),(14022536145392672907,18),(14057041981334634699,18),(14094583843825950859,18)]
theorem ok5 : part5.all (fun p => Joint24.verify p.1 p.2) = true := by
  simp only [part5,List.all_cons,List.all_nil,Bool.and_self,arm120,arm121,arm122,arm123,arm124,arm125,arm126,arm127,arm128,arm129,arm130,arm131,arm132,arm133,arm134,arm135,arm136,arm137,arm138,arm139,arm140,arm141,arm142,arm143]
def part6 : List (Nat × Nat) := [(14417191413193392331,18),(14417191413193425035,18),(14438583716273246347,18),(14438583716809068683,18),(14489218358227288203,18),(14493441719829569675,18),(14493722095292563595,18),(14494073920442118283,18),(14495404348085149835,18),(14498225557480980619,18),(14499907810273566859,18),(14511448214407000203,18),(14511448214407008395,18),(14511448214942830731,18),(14582663771382396043,18),(14654719166397068427,18),(15177138939539796107,18),(15177138939539804299,18),(15177146636121190539,18),(15177146636121198731,18),(264901147210323083,20),(264943202628314251,20),(264960519936451723,20),(269105490981581003,20)]
theorem ok6 : part6.all (fun p => Joint24.verify p.1 p.2) = true := by
  simp only [part6,List.all_cons,List.all_nil,Bool.and_self,arm144,arm145,arm146,arm147,arm148,arm149,arm150,arm151,arm152,arm153,arm154,arm155,arm156,arm157,arm158,arm159,arm160,arm161,arm162,arm163,arm164,arm165,arm166,arm167]
def part7 : List (Nat × Nat) := [(280663745906119819,20),(1237995137883193547,20),(1238133676348293323,20),(1273460984948736203,20),(1273599523413835979,20),(1282169580106581131,20),(1289223583644532939,20),(1289362122109632715,20),(1417530198002279563,20),(1417594228276756619,20),(1417714709392539851,20),(1417714711472914635,20),(1433477308088336587,20),(1433477310168711371,20),(1831342601413886091,20),(2435090894814232715,20),(2893311334207767691,20),(2893311335017259147,20),(2893381635041960075,20),(2911325715537380491,20),(2912170140119385227,20),(2912732952633853067,20),(2957498762260430987,20),(2957506458724384907,20)]
theorem ok7 : part7.all (fun p => Joint24.verify p.1 p.2) = true := by
  simp only [part7,List.all_cons,List.all_nil,Bool.and_self,arm168,arm169,arm170,arm171,arm172,arm173,arm174,arm175,arm176,arm177,arm178,arm179,arm180,arm181,arm182,arm183,arm184,arm185,arm186,arm187,arm188,arm189,arm190,arm191]
def part8 : List (Nat × Nat) := [(2957506459800469643,20),(2957523913471475851,20),(2957523914547560587,20),(2957576811364778123,20),(2964788523545183371,20),(2964788524354674827,20),(2966758849074208907,20),(2967104078662901899,20),(2967111775126855819,20),(2967129092434993291,20),(2973833089822802059,20),(2975803414542336139,20),(2982802904874796171,20),(2982891690191265931,20),(3010706311654457483,20),(5270138935145701515,20),(5272109259865235595,20),(5281353953746927755,20),(5281361650210881675,20),(5281379104957972619,20),(5288134503996375179,20),(5307575106930778251,20),(5849734052056432779,20),(5849734052459085963,20)]
theorem ok8 : part8.all (fun p => Joint24.verify p.1 p.2) = true := by
  simp only [part8,List.all_cons,List.all_nil,Bool.and_self,arm192,arm193,arm194,arm195,arm196,arm197,arm198,arm199,arm200,arm201,arm202,arm203,arm204,arm205,arm206,arm207,arm208,arm209,arm210,arm211,arm212,arm213,arm214,arm215]
def part9 : List (Nat × Nat) := [(5885199899121975435,20),(5885199899524628619,20),(5957169617440907403,20),(6352076810876919947,20),(6370935616012592267,20),(6370935618160067723,20),(6370970733812679819,20),(6414579923745292427,20),(6416542552000872587,20),(6416620601105219723,20),(6422991187699867787,20),(6424953815955447947,20),(6460419663020990603,20),(9234520194428454091,20),(9236490519265428683,20),(9313033914334605515,20),(9313036113357861067,20),(9454898419288273099,20),(9483636559401992395,20),(9490391753087541451,20),(9522750570579903691,20),(9524720895416878283,20),(9810840209243522251,20),(9850598633237684363,20)]
theorem ok9 : part9.all (fun p => Joint24.verify p.1 p.2) = true := by
  simp only [part9,List.all_cons,List.all_nil,Bool.and_self,arm216,arm217,arm218,arm219,arm220,arm221,arm222,arm223,arm224,arm225,arm226,arm227,arm228,arm229,arm230,arm231,arm232,arm233,arm234,arm235,arm236,arm237,arm238,arm239]
def part10 : List (Nat × Nat) := [(9918064872813535371,20),(9918397886892131467,20),(9918397887965872267,20),(9918410102402228363,20),(9994671766050726091,20),(10492414064755765451,20),(10492416263779021003,20),(10492442670311432395,20),(10631985454021641355,20),(11054705841672324235,20),(11070986377164539019,20),(11071004794240147595,20),(13924748536136622283,20),(13935050187567301771,20),(13946561128846901387,20),(13951066652617498827,20),(14007916884974146699,20),(14095181840676577483,20),(14441378451679126667,20),(14485030455875780747,20),(14485047910622871691,20),(14486993084131360907,20),(14491498607901958347,20),(14493441719830356107,20)]
theorem ok10 : part10.all (fun p => Joint24.verify p.1 p.2) = true := by
  simp only [part10,List.all_cons,List.all_nil,Bool.and_self,arm240,arm241,arm242,arm243,arm244,arm245,arm246,arm247,arm248,arm249,arm250,arm251,arm252,arm253,arm254,arm255,arm256,arm257,arm258,arm259,arm260,arm261,arm262,arm263]
def part11 : List (Nat × Nat) := [(14495404348085936267,20),(14500505738437222603,20),(15170960646403826827,20),(15171539126820324491,20),(15177716045844882571,20),(15249193235182298251,20),(224806374531416267,24),(224823829278507211,24),(587468325252022411,24),(587502410112483467,24),(2957506458661470347,24),(2957523913408561291,24),(5272672209786413195,24),(5277175671974830219,24),(6416620601073762443,24),(6423375948572557451,24),(7578515218998009995,24),(7583018629647605899,24),(7583018681186427019,24),(9846024734597496971,24),(9846058819457958027,24),(9918397887902957707,24),(12111687122198503563,24),(13879011257604915403,24)]
theorem ok11 : part11.all (fun p => Joint24.verify p.1 p.2) = true := by
  simp only [part11,List.all_cons,List.all_nil,Bool.and_self,arm264,arm265,arm266,arm267,arm268,arm269,arm270,arm271,arm272,arm273,arm274,arm275,arm276,arm277,arm278,arm279,arm280,arm281,arm282,arm283,arm284,arm285,arm286,arm287]
def part12 : List (Nat × Nat) := [(13879011257604948107,24),(13879018954186309835,24),(13879018954186342539,24),(13879036408933400779,24),(13879036408933433483,24),(14022528448827793547,24),(14022536145409187979,24),(14419443212889374923,24),(14419443212889407627,24),(14422526380931596427,24),(14422526380965142667,24),(14422560465792057483,24),(14493722095263195275,24),(14498225557451612299,24),(15140690730495013067,24),(15141698245538119819,24),(15142261058019033227,24),(15147302113237037259,24),(15147309809818431691,24),(15714192714187960523,24),(15723199913441652939,24),(277723461914222795,34),(584160924950372491,34),(584160926023852171,34)]
theorem ok12 : part12.all (fun p => Joint24.verify p.1 p.2) = true := by
  simp only [part12,List.all_cons,List.all_nil,Bool.and_self,arm288,arm289,arm290,arm291,arm292,arm293,arm294,arm295,arm296,arm297,arm298,arm299,arm300,arm301,arm302,arm303,arm304,arm305,arm306,arm307,arm308,arm309,arm310,arm311]
def part13 : List (Nat × Nat) := [(584160927097847947,34),(584195011958309003,34),(592886649228402827,34),(592886650301882507,34),(592886651375878283,34),(592920736236339339,34),(628352496293945483,34),(628352497367425163,34),(628352498441420939,34),(628386583301881995,34),(651653552683667595,34),(651653553994121355,34),(651661250458075275,34),(651661251565617291,34),(651678705205166219,34),(651678706312708235,34),(651749006337409163,34),(658382563845648523,34),(658382563845656715,34),(658382564382515339,34),(658434104243568779,34),(676396756734627979,34),(1804582753737688203,34),(1813274393155257483,34)]
theorem ok13 : part13.all (fun p => Joint24.verify p.1 p.2) = true := by
  simp only [part13,List.all_cons,List.all_nil,Bool.and_self,arm312,arm313,arm314,arm315,arm316,arm317,arm318,arm319,arm320,arm321,arm322,arm323,arm324,arm325,arm326,arm327,arm328,arm329,arm330,arm331,arm332,arm333,arm334,arm335]
def part14 : List (Nat × Nat) := [(1829352483101921419,34),(1829352483102704779,34),(1829369937583457419,34),(1831315111357501579,34),(1831315111358284939,34),(1831340262302991499,34),(1831340264986542219,34),(1848740240220800139,34),(2894155759008138379,34),(2910481170352358539,34),(2929621606073681035,34),(2975510754518680715,34),(2975510754784235659,34),(2975510754785019019,34),(2975518450982634635,34),(2975526147681469579,34),(2975526147947807883,34),(2982239765946224779,34),(2982239765947008139,34),(5276612670514045067,34),(5312078517579587723,34),(6370934602397172875,34),(6370935633191673995,34),(6370935635339149451,34)]
theorem ok14 : part14.all (fun p => Joint24.verify p.1 p.2) = true := by
  simp only [part14,List.all_cons,List.all_nil,Bool.and_self,arm336,arm337,arm338,arm339,arm340,arm341,arm342,arm343,arm344,arm345,arm346,arm347,arm348,arm349,arm350,arm351,arm352,arm353,arm354,arm355,arm356,arm357,arm358,arm359]
def part15 : List (Nat × Nat) := [(6370947658915565707,34),(6370968687257633931,34),(6370970750991761547,34),(9234520211388908747,34),(9234520211623789771,34),(9236490536225883339,34),(9236490536460764363,34),(9240993998414300363,34),(9240993998649181387,34),(9267043765137199307,34),(9267043765170753739,34),(9267051461718593739,34),(9267051461752148171,34),(9267184295597850827,34),(9267184295715291339,34),(9267199688760639691,34),(9267199688878080203,34),(9267452644080764107,34),(9267452644198204619,34),(9267452644464542923,34),(9267452645154504907,34),(9267452645271945419,34),(9339378436276241611,34),(9483492524840469707,34)]
theorem ok15 : part15.all (fun p => Joint24.verify p.1 p.2) = true := by
  simp only [part15,List.all_cons,List.all_nil,Bool.and_self,arm360,arm361,arm362,arm363,arm364,arm365,arm366,arm367,arm368,arm369,arm370,arm371,arm372,arm373,arm374,arm375,arm376,arm377,arm378,arm379,arm380,arm381,arm382,arm383]
def part16 : List (Nat × Nat) := [(9483509979587560651,34),(9699106754894254283,34),(9699245291245424843,34),(9807616250882310347,34),(9807631644045099211,34),(9810840226203976907,34),(9810840226438857931,34),(9849472733335036043,34),(9849472734408515723,34),(9879810391560701131,34),(9917789857887068299,34),(9917860157911769227,34),(10387441509655921867,34),(10389411834492896459,34),(10393915434301670603,34),(10420374079968134347,34),(10420374080085574859,34),(10420374081041875147,34),(10420374081159315659,34),(10423470305094681803,34),(10461451836344779979,34),(10461478224623846603,34),(10492414081937458379,34),(10492414083011199179,34)]
theorem ok16 : part16.all (fun p => Joint24.verify p.1 p.2) = true := by
  simp only [part16,List.all_cons,List.all_nil,Bool.and_self,arm384,arm385,arm386,arm387,arm388,arm389,arm390,arm391,arm392,arm393,arm394,arm395,arm396,arm397,arm398,arm399,arm400,arm401,arm402,arm403,arm404,arm405,arm406,arm407]
def part17 : List (Nat × Nat) := [(10492440470216525003,34),(10492440471290265803,34),(10852028259500052683,34),(10852166795851223243,34),(11069860477261890699,34),(11640416714955736203,34),(11640416715222074507,34),(11928663720950288523,34),(12131332919742746763,34),(12180848670240195723,34),(12180848670506534027,34),(13863376200949318859,34),(13863376201250260171,34),(13863376201367700683,34),(13863376201485141195,34),(14006791002267095179,34),(14306268418405605515,34),(14306268418671943819,34),(14306285048248455307,34),(14313023818112999563,34),(14422526243557646475,34),(14439696215764387019,34),(14439696215764419723,34),(14439696216065328331,34)]
theorem ok17 : part17.all (fun p => Joint24.verify p.1 p.2) = true := by
  simp only [part17,List.all_cons,List.all_nil,Bool.and_self,arm408,arm409,arm410,arm411,arm412,arm413,arm414,arm415,arm416,arm417,arm418,arm419,arm420,arm421,arm422,arm423,arm424,arm425,arm426,arm427,arm428,arm429,arm430,arm431]
def part18 : List (Nat × Nat) := [(14439696216065361035,34),(14439696216300209355,34),(14439696216300242059,34),(14441378468858208395,34),(14441378469093089419,34),(14441398191046054027,34),(14583241857355260043,34),(14583802607747220683,34),(14583802607747253387,34),(14583802608283043019,34),(14583802608283075723,34),(15141135158179299467,34),(15170956248359421067,34),(15170976176703587467,34),(129235704154735755,36),(129235704420290699,36),(129235704421074059,36),(129247800779113611,36),(129265255526204555,36),(192607293499814027,36),(192614990081208459,36),(220303856612167883,36),(224806235012096203,36),(224807317327339723,36)]
theorem ok18 : part18.all (fun p => Joint24.verify p.1 p.2) = true := by
  simp only [part18,List.all_cons,List.all_nil,Bool.and_self,arm432,arm433,arm434,arm435,arm436,arm437,arm438,arm439,arm440,arm441,arm442,arm443,arm444,arm445,arm446,arm447,arm448,arm449,arm450,arm451,arm452,arm453,arm454,arm455]
def part19 : List (Nat × Nat) := [(264602097511592139,36),(264662688514486411,36),(264901009773466763,36),(264943063979308171,36),(269105559700009163,36),(280364696207388875,36),(280663608469263499,36),(676396808274235531,36),(676399007297491083,36),(856875887400870091,36),(1282169305634735243,36),(1417594090839900299,36),(2316934129206460555,36),(2316941825787854987,36),(2318904454043435147,36),(2318912150624829579,36),(2354370301108977803,36),(2354377997690372235,36),(2388436469606023307,36),(2894168952745021579,36),(2929634799810564235,36),(2964822471224639627,36),(2966785099480219787,36),(2975510806058288267,36)]
theorem ok19 : part19.all (fun p => Joint24.verify p.1 p.2) = true := by
  simp only [part19,List.all_cons,List.all_nil,Bool.and_self,arm456,arm457,arm458,arm459,arm460,arm461,arm462,arm463,arm464,arm465,arm466,arm467,arm468,arm469,arm470,arm471,arm472,arm473,arm474,arm475,arm476,arm477,arm478,arm479]
def part20 : List (Nat × Nat) := [(2975510806323843211,36),(2975510806324626571,36),(2975518502522242187,36),(2982239817485832331,36),(2982239817486615691,36),(2982242016509087883,36),(2982802630001083531,36),(5957214679091949707,36),(5957214681177555083,36),(5957222375673344139,36),(5957222377758949515,36),(9241007192352510155,36),(9241007192386064587,36),(9274221238044348619,36),(9308530520864616651,36),(9308532719887872203,36),(9313033983053033675,36),(9313036182076289227,36),(9339521234275164363,36),(9342026041096696011,36),(9342026041365123275,36),(9342028240119951563,36),(9342028240388378827,36),(9450395025818284235,36)]
theorem ok20 : part20.all (fun p => Joint24.verify p.1 p.2) = true := by
  simp only [part20,List.all_cons,List.all_nil,Bool.and_self,arm480,arm481,arm482,arm483,arm484,arm485,arm486,arm487,arm488,arm489,arm490,arm491,arm492,arm493,arm494,arm495,arm496,arm497,arm498,arm499,arm500,arm501,arm502,arm503]
def part21 : List (Nat × Nat) := [(9454898488006701259,36),(9483610016909115595,36),(9490391821805969611,36),(9529237551324352715,36),(9555414722598162635,36),(9879953189559623883,36),(9888960388813316299,36),(9917776663210668171,36),(9917776663210676363,36),(9917776663747534987,36),(9917847014774976651,36),(9917847015311843467,36),(9918397596414820491,36),(9918399812647018699,36),(9918409964726300811,36),(10021816577805279435,36),(10030823777058971851,36),(10062524053156312203,36),(10461452025320460491,36),(10461454224343716043,36),(10487526943444206731,36),(10492414133474193611,36),(10492416332497449163,36),(10492442739029860555,36)]
theorem ok21 : part21.all (fun p => Joint24.verify p.1 p.2) = true := by
  simp only [part21,List.all_cons,List.all_nil,Bool.and_self,arm504,arm505,arm506,arm507,arm508,arm509,arm510,arm511,arm512,arm513,arm514,arm515,arm516,arm517,arm518,arm519,arm520,arm521,arm522,arm523,arm524,arm525,arm526,arm527]
def part22 : List (Nat × Nat) := [(10494966118217695435,36),(10638643838874570955,36),(10638782375225741515,36),(10638799831182885067,36),(11071004657875992715,36),(12134697476864132235,36),(12187590875405398155,36),(12187590875405406347,36),(12187661226969706635,36),(12188224176921030795,36),(12206168069249217675,36),(12206168206686073995,36),(13864118218826744971,36),(13864220471260628171,36),(13864220471561569483,36),(13864220471679009995,36),(13864220471796450507,36),(13866088543663719563,36),(13866190796097602763,36),(13866190796398544075,36),(13866190796515984587,36),(13866190796633425099,36),(13924748604855050443,36),(13935049912693589131,36)]
theorem ok22 : part22.all (fun p => Joint24.verify p.1 p.2) = true := by
  simp only [part22,List.all_cons,List.all_nil,Bool.and_self,arm528,arm529,arm530,arm531,arm532,arm533,arm534,arm535,arm536,arm537,arm538,arm539,arm540,arm541,arm542,arm543,arm544,arm545,arm546,arm547,arm548,arm549,arm550,arm551]
def part23 : List (Nat × Nat) := [(13938230935620186315,36),(13938233134643441867,36),(13953627277760676043,36),(13953627277760708747,36),(14007891613536243915,36),(14007899310117638347,36),(14007916747537290379,36),(14007943153012737163,36),(14024287511624593547,36),(14024295208205987979,36),(14096342906639265931,36),(14097760176892588171,36),(14097760177429454987,36),(14440540486075696331,36),(14440540486075729035,36),(14440540486376637643,36),(14440540486376670347,36),(14440540486611518667,36),(14440540486611551371,36),(14440574570936157387,36),(14440574570936190091,36),(14440574571237098699,36),(14440574571237131403,36),(14440574571471979723,36)]
theorem ok23 : part23.all (fun p => Joint24.verify p.1 p.2) = true := by
  simp only [part23,List.all_cons,List.all_nil,Bool.and_self,arm552,arm553,arm554,arm555,arm556,arm557,arm558,arm559,arm560,arm561,arm562,arm563,arm564,arm565,arm566,arm567,arm568,arm569,arm570,arm571,arm572,arm573,arm574,arm575]
def part24 : List (Nat × Nat) := [(14440574571472012427,36),(14493504098744447115,36),(14493504099281313931,36),(14511448128509490315,36),(14511448129046357131,36),(14511448265946346635,36),(14511506264803034251,36),(15073139158409048267,36),(15106204771775967435,36),(15142798719617093835,36),(15142806416198488267,36),(15142944952549658827,36),(15170971349430871179,36),(152749860761911499,40),(2975508744739541131,40),(5937623512188735691,40),(5957210555923345547,40),(6352128744307863691,40),(6352128744844730507,40),(9267463777709736139,40),(9267463777827176651,40),(9376113119573594315,40),(9448166298418958539,40),(9483632143370571979,40)]
theorem ok24 : part24.all (fun p => Joint24.verify p.1 p.2) = true := by
  simp only [part24,List.all_cons,List.all_nil,Bool.and_self,arm576,arm577,arm578,arm579,arm580,arm581,arm582,arm583,arm584,arm585,arm586,arm587,arm588,arm589,arm590,arm591,arm592,arm593,arm594,arm595,arm596,arm597,arm598,arm599]
def part25 : List (Nat × Nat) := [(9483632143506883787,40),(9483632143773222091,40),(9483632144580624587,40),(9664343478545436875,40),(9699246373577183435,40),(9807895732994195659,40),(10529034624179392715,40),(10817264983151235275,40),(10852167878182981835,40),(11717598016964702347,40),(13987799137063551179,40),(14008038722628767947,40),(14023157351105998987,40),(14025409099382173835,40),(14029912699007447179,40),(14079555494384783563,40),(14095212746120671371,40),(14097464494396846219,40),(14101968094022119563,40),(14166955742929637579,40),(14166955742929670283,40),(14422579276359708811,40),(14422579276438352011,40),(14422579276740337803,40)]
theorem ok25 : part25.all (fun p => Joint24.verify p.1 p.2) = true := by
  simp only [part25,List.all_cons,List.all_nil,Bool.and_self,arm600,arm601,arm602,arm603,arm604,arm605,arm606,arm607,arm608,arm609,arm610,arm611,arm612,arm613,arm614,arm615,arm616,arm617,arm618,arm619,arm620,arm621,arm622,arm623]
def part26 : List (Nat × Nat) := [(14422579276896575627,40),(14422579276975218827,40),(14493499975575842955,40),(14493499976112709771,40),(14494062925527167115,40),(15005583841215934667,40),(15005583841333375179,40),(15005586040239190219,40),(15005586040356630731,40),(15027425038791918731,40),(15142972371620876491,40),(15178260441400127627,40),(15178260441400135819,40),(15178260441802785931,40),(15574586004537132171,40),(15574586005072954507,40),(15718692396519965835,40),(15718692397055788171,40),(27909334189265035,48),(27917030770659467,48),(154608309082828939,48),(154616005664223371,48),(192888906985812107,48),(192896603567206539,48)]
theorem ok26 : part26.all (fun p => Joint24.verify p.1 p.2) = true := by
  simp only [part26,List.all_cons,List.all_nil,Bool.and_self,arm624,arm625,arm626,arm627,arm628,arm629,arm630,arm631,arm632,arm633,arm634,arm635,arm636,arm637,arm638,arm639,arm640,arm641,arm642,arm643,arm644,arm645,arm646,arm647]
def part27 : List (Nat × Nat) := [(279537846405338251,48),(279564320179786891,48),(345413159454036107,48),(345420856035430539,48),(597601406629758091,48),(597618036743128203,48),(597635491490219147,48),(675833995759767691,48),(675836194783023243,48),(696093613655109771,48),(696093613655117963,48),(696093614191976587,48),(696163965219418251,48),(696163965756285067,48),(731069061352697995,48),(840207702085121163,48),(840207702621987979,48),(840207704769463435,48),(840278053649429643,48),(840278054186296459,48),(840278056333771915,48),(840295371494433931,48),(840295373641909387,48),(840330489294521483,48)]
theorem ok27 : part27.all (fun p => Joint24.verify p.1 p.2) = true := by
  simp only [part27,List.all_cons,List.all_nil,Bool.and_self,arm648,arm649,arm650,arm651,arm652,arm653,arm654,arm655,arm656,arm657,arm658,arm659,arm660,arm661,arm662,arm663,arm664,arm665,arm666,arm667,arm668,arm669,arm670,arm671]
def part28 : List (Nat × Nat) := [(855996399685506187,48),(856031515338118283,48),(856057970324186251,48),(1288379432031010955,48),(1828809325668253835,48),(2478420364067116171,48),(2478420501503972491,48),(2903457558792818827,48),(2910199815634732171,48),(2910762628149200011,48),(2963716362527096971,48),(2972707189111967883,48),(2981677004971364491,48),(2981679203994620043,48),(3198430191652226187,48),(4056379062862794891,48),(5957451075299615883,48),(6362208586066609291,48),(6362242670927070347,48),(9414009144921587851,48),(9414016841502982283,48),(9414034158811119755,48),(9484895484214809739,48),(9484922026846356619,48)]
theorem ok28 : part28.all (fun p => Joint24.verify p.1 p.2) = true := by
  simp only [part28,List.all_cons,List.all_nil,Bool.and_self,arm672,arm673,arm674,arm675,arm676,arm677,arm678,arm679,arm680,arm681,arm682,arm683,arm684,arm685,arm686,arm687,arm688,arm689,arm690,arm691,arm692,arm693,arm694,arm695]
def part29 : List (Nat × Nat) := [(9827765214551249035,48),(9846306208262177931,48),(9846306208563119243,48),(9846306208798000267,48),(9846306209636860043,48),(9846340293122638987,48),(9846340293423580299,48),(9846340293658461323,48),(9846340294497321099,48),(9917213850696200331,48),(9917213850696208523,48),(9917213851233067147,48),(9917284202260508811,48),(9917284202797375627,48),(9954441100237504651,48),(9972385130002547851,48),(9972400248056743051,48),(9972435363709355147,48),(9972469517289292939,48),(9972489514887709835,48),(9972504632941905035,48),(9990412600245011595,48),(9990412600780833931,48),(9990446685105472651,48)]
theorem ok29 : part29.all (fun p => Joint24.verify p.1 p.2) = true := by
  simp only [part29,List.all_cons,List.all_nil,Bool.and_self,arm696,arm697,arm698,arm699,arm700,arm701,arm702,arm703,arm704,arm705,arm706,arm707,arm708,arm709,arm710,arm711,arm712,arm713,arm714,arm715,arm716,arm717,arm718,arm719]
def part30 : List (Nat × Nat) := [(9990446685641294987,48),(10061327939126211723,48),(10061327939663078539,48),(10061398290690520203,48),(10061398291227387019,48),(10061415608535524491,48),(10980686719158091915,48),(11856610524958871691,48),(12116120420456907915,48),(12126829594993283211,48),(12133571851835196555,48),(12134134801786520715,48),(12178056048008286347,48),(12187028062890930315,48),(12187028062890938507,48),(12187098414455238795,48),(12205042444220281995,48),(13862992593797809291,48),(13863657658746160331,48),(13863657659047101643,48),(13863657659164542155,48),(13863657659281982667,48),(14025694680347619467,48),(14025702376929013899,48)]
theorem ok30 : part30.all (fun p => Joint24.verify p.1 p.2) = true := by
  simp only [part30,List.all_cons,List.all_nil,Bool.and_self,arm720,arm721,arm722,arm723,arm724,arm725,arm726,arm727,arm728,arm729,arm730,arm731,arm732,arm733,arm734,arm735,arm736,arm737,arm738,arm739,arm740,arm741,arm742,arm743]
def part31 : List (Nat × Nat) := [(14439408127194473611,48),(14439414723609937035,48),(14439414723911131275,48),(14439414724146012299,48),(14439416922934386827,48),(14439416923169267851,48),(14439428141183193227,48),(14439428141216747659,48),(14439428141703286923,48),(14439977673561228491,48),(14439977673561261195,48),(14439977673862169803,48),(14439977673862202507,48),(14439977674097050827,48),(14439977674097083531,48),(14510885453431878795,48),(14584084065544062155,48),(14584084065544094859,48),(14584084066079884491,48),(14584084066079917195,48),(15027126933273224331,48),(15132981455041627275,48),(15567558888557683851,48),(15709422276819854475,48)]
theorem ok31 : part31.all (fun p => Joint24.verify p.1 p.2) = true := by
  simp only [part31,List.all_cons,List.all_nil,Bool.and_self,arm744,arm745,arm746,arm747,arm748,arm749,arm750,arm751,arm752,arm753,arm754,arm755,arm756,arm757,arm758,arm759,arm760,arm761,arm762,arm763,arm764,arm765,arm766,arm767]
def residual := part0 ++ part1 ++ part2 ++ part3 ++ part4 ++ part5 ++ part6 ++ part7 ++ part8 ++ part9 ++ part10 ++ part11 ++ part12 ++ part13 ++ part14 ++ part15 ++ part16 ++ part17 ++ part18 ++ part19 ++ part20 ++ part21 ++ part22 ++ part23 ++ part24 ++ part25 ++ part26 ++ part27 ++ part28 ++ part29 ++ part30 ++ part31
theorem residual_eq : residual = Joint24.alive := by decide +kernel
theorem allLive : residual.all (fun p => Joint24.verify p.1 p.2) = true := by
  simp only [residual,List.all_append,Bool.and_self,ok0,ok1,ok2,ok3,ok4,ok5,ok6,ok7,ok8,ok9,ok10,ok11,ok12,ok13,ok14,ok15,ok16,ok17,ok18,ok19,ok20,ok21,ok22,ok23,ok24,ok25,ok26,ok27,ok28,ok29,ok30,ok31]
theorem known_rejected (p : Nat × Nat) (hp : Center24Buckets.known24 p = true) :
    Joint24.verify p.1 p.2 = true := by
  rcases p with ⟨m,t⟩
  change ((Center24Buckets.buckets[t]?).getD []).contains m = true at hp
  have ht : t < Center24Buckets.buckets.size := by
    by_cases h : t < Center24Buckets.buckets.size
    · exact h
    · have hs : Center24Buckets.buckets.size ≤ t := by omega
      rw [Array.getElem?_eq_none hs] at hp
      simp at hp
  have hm : m ∈ (Center24Buckets.buckets[t]?).getD [] :=
    List.contains_iff_mem.mp hp
  have hr : (m,t) ∈ catalogueRows := by
    apply List.mem_flatMap.mpr
    exact ⟨t, List.mem_range.mpr ht, List.mem_map.mpr ⟨m, hm, rfl⟩⟩
  apply Joint24.lift _ (m,t) hr
  intro w hw
  rw [← residual_eq] at hw
  exact List.all_eq_true.mp allLive w hw
end
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H1_R1_H2_R1.H4 := by
  rintro a b c len rfl small ⟨l,m,r,_,_,lo,mo,ro,lm,mr,lr⟩
  apply Joint24.exclude (a:=a) (b:=24) (c:=c) rfl small len
  · intro p hp
    exact known_rejected p (List.all_eq_true.mp pinned24_checked p hp)
  · exact ⟨⟨l,m,r,lo,mo,ro,lm,mr,lr⟩⟩
