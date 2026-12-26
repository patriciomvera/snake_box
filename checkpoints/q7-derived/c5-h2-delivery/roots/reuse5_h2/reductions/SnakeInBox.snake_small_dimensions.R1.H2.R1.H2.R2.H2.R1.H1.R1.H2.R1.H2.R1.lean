import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1
import Mathlib

/- Standalone source-only reduction for C5.H2.H2 via reuse5 (H1 -> H2).
   Reuses ForkEvidence (exclude5, square5) and Redirect (Normal.donor, reuse5).
   No private modules, no C6 code. -/

/- Direct consequences of the no-triangle fork hypotheses at five and
   six crossings. The final theorems specialize their fourth-port tests.
   No private replay modules or assumed exclusions. -/

namespace Wedge
def adjacent (p x: Nat): Bool:= [1,2,4,8,16,32].contains (p ^^^ x)
def odd6 (x: Nat): Bool :=
  ((List.range 6).countP x.testBit % 2 == 1)

abbrev Word (n : Nat) := Fin n → Bool
def FlipAt {n : Nat} (x y : Word n) (i : Fin n) : Prop :=
  x i ≠ y i ∧ ∀ j, j ≠ i → x j = y j
def wordAdj {n : Nat} (x y : Word n) : Prop := ∃ i, FlipAt x y i
def singleFlip (n x y : Nat) := (List.range n).any (fun i => x ^^^ (1 <<< i) == y)

def pack {n : Nat} (w : Word n) : Nat := (BitVec.ofBoolListLE (List.ofFn w)).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pack_lt {n : Nat} (w : Word n) : pack w < 2^n := by
  simpa only [pack,List.length_ofFn] using (BitVec.ofBoolListLE (List.ofFn w)).isLt

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pack_bit {n : Nat} (w : Word n) (i : Fin n) : (pack w).testBit i.val = w i := by
  change (BitVec.ofBoolListLE (List.ofFn w)).getLsbD i.val = w i
  rw [BitVec.getLsbD_ofBoolListLE,List.getD_eq_getElem?_getD,List.getD_getElem?]
  rw [dif_pos (by simp [i.isLt]),List.getElem_ofFn]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pack_injective {n : Nat} : Function.Injective (@pack n) := by
  intro a b he
  funext i
  rw [←pack_bit a i,←pack_bit b i,he]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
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

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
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



abbrev Path := Fin 52 → Bool × Word 6
abbrev col (p : Path) (i : Fin 52) := pack (p i).2
abbrev Good (p : Path) := Function.Injective p ∧
  ∀ i j, (((p i).1 = (p j).1 ∧ wordAdj (p i).2 (p j).2) ∨
    ((p i).1 ≠ (p j).1 ∧ (p i).2 = (p j).2)) ↔ i.val+1=j.val ∨ j.val+1=i.val

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem adj_pack (x y : Word 6) : adjacent (pack x) (pack y) ↔ wordAdj x y := by
  rw [← packAdj, adjacent, List.contains_iff_mem, singleFlip, List.any_eq_true]
  have h : [1,2,4,8,16,32] = (List.range 6).map (fun i => 1 <<< i : Nat → Nat) := by decide
  rw [h,List.mem_map]
  apply exists_congr
  intro i
  rw [beq_iff_eq]
  constructor
  · rintro ⟨m,e⟩
    exact ⟨m, by rw [e, ← Nat.xor_assoc,Nat.xor_self,Nat.zero_xor]⟩
  · rintro ⟨m,e⟩
    exact ⟨m, by rw [← e, ← Nat.xor_assoc,Nat.xor_self,Nat.zero_xor]⟩


def Double (p : Path) (x : Nat) := ∃ i j : Fin 52, i.val+1=j.val ∧
  col p i = x ∧ col p j = x ∧ (p i).1 ≠ (p j).1


def changes : Bool → List Bool → Nat
  | _, [] => 0
  | s, t :: xs => (if s = t then 0 else 1) + changes t xs

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem flip (x y : Nat) (hx : x < 64) (a : adjacent x y) :
    odd6 x != odd6 y := by
  have all : ∀ i : Fin 64, [1,2,4,8,16,32].all
      (fun k => odd6 i.val != odd6 (i.val ^^^ k)) = true := by decide
  have t := List.all_eq_true.mp (all ⟨x,hx⟩) (x ^^^ y) (List.contains_iff_mem.mp a)
  simp only [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor] at t
  exact t

def bit (x : Nat) := if odd6 x then 1 else 0
def tailSides (p : Path) (i : Fin 52) (n : Nat) (h : i.val+n=51) :=
  List.ofFn fun j : Fin n => (p ⟨i.val+j.val+1,by omega⟩).1
def Starts (p : Path) (x : Nat) (u : Nat) :=
  ∃ i j : Fin 52, u ≤ i.val ∧ i.val+1=j.val ∧ col p i=x ∧ col p j=x ∧ (p i).1 ≠ (p j).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem close {p : Path} (g : Good p) {i j : Fin 52} (eq : col p i = col p j) :
    i = j ∨ i.val+1=j.val ∨ j.val+1=i.val := by
  by_cases h : (p i).1 = (p j).1
  · exact .inl (g.1 (Prod.ext h (pack_injective eq)))
  exact .inr ((g.2 i j).mp (.inr ⟨h,pack_injective eq⟩))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem projectAux (p : Path) (g : Good p) (n : Nat) (i : Fin 52) (h : i.val+n=51) :
    ∃ w d : List Nat, w.Nodup ∧ d.Nodup ∧
      (∀ x, x ∈ w ↔ ∃ j : Fin 52, i.val ≤ j.val ∧ col p j = x) ∧
      (∀ x, x ∈ d ↔ Starts p x i.val) ∧
      d.length = changes (p i).1 (tailSides p i n h) ∧
      w.length + d.length = n+1 ∧
      2*w.countP odd6 + 1 = w.length + bit (col p i) + bit (col p 51) := by
  induction n generalizing i with
  | zero =>
    have e : i=51 := Fin.ext (by omega)
    subst i
    refine ⟨[col p 51],[],by simp,by simp,?_,?_,by simp [tailSides,changes],rfl,?_⟩
    · intro x
      simp only [List.mem_singleton]
      exact ⟨fun eq => ⟨51,Nat.le_refl _,eq.symm⟩,fun ⟨j,hj,c⟩ => c.symm.trans (congrArg (col p) (Fin.ext (by omega)))⟩
    · intro x
      simp only [List.not_mem_nil,false_iff]
      rintro ⟨a,b,ha,hb,_⟩
      omega
    · simp [bit]; split <;> omega
  | succ n ih =>
    let j : Fin 52 := ⟨i.val+1,by omega⟩
    have ij : i.val+1=j.val := rfl
    have hj : j.val+n=51 := by omega
    obtain ⟨w,d,nw,nd,mw,md,sz,len,bal⟩ := ih j hj
    have ts : tailSides p i (n+1) h = (p j).1 :: tailSides p j n hj := by
      unfold tailSides
      rw [List.ofFn_succ]
      congr 1
      apply congrArg List.ofFn
      funext a
      exact congrArg (fun l => (p l).1) (Fin.ext (by simp; omega))
    rw [ts, changes]
    have sm (x) : Starts p x i.val ↔
        (col p i=x ∧ col p j=x ∧ (p i).1 ≠ (p j).1) ∨ Starts p x j.val := by
      constructor
      · rintro ⟨a,b,ha,hb,r⟩
        by_cases e : i=a
        · have f : j=b := Fin.ext (by omega)
          exact .inl (e.symm ▸ f.symm ▸ r)
        exact .inr ⟨a,b,by omega,hb,r⟩
      · rintro (r|⟨a,b,ha,hb,r⟩)
        · exact ⟨i,j,Nat.le_refl _,ij,r⟩
        exact ⟨a,b,by omega,hb,r⟩
    have wm (x) : (∃ a : Fin 52, i.val ≤ a.val ∧ col p a=x) ↔ x=col p i ∨ x ∈ w := by
      rw [mw]
      constructor
      · rintro ⟨a,ha,rfl⟩
        by_cases e : a=i
        · exact .inl (congrArg _ e)
        exact .inr ⟨a,by omega,rfl⟩
      · rintro (rfl|⟨a,ha,rfl⟩)
        · exact ⟨i,Nat.le_refl _,rfl⟩
        exact ⟨a,by omega,rfl⟩
    rcases (g.2 i j).mpr (.inl ij) with ⟨s,a⟩|⟨s,a⟩
    · have f := flip (col p i) (col p j) (pack_lt (p i).2) ((adj_pack _ _).mpr a)
      have ne : col p i ≠ col p j := by intro e; rw [e] at f; simp at f
      refine ⟨col p i :: w,d,List.nodup_cons.mpr ⟨?_,nw⟩,nd,fun x => List.mem_cons.trans (wm x).symm,?_,by simp [s,sz],by simp; omega,?_⟩
      · rw [mw]
        rintro ⟨b,hb,e⟩
        have := close g e
        exact ne (e.symm.trans (congrArg _ (Fin.ext (by omega))))
      · intro x
        simp [sm,s,md]
      · simp only [List.countP_cons,List.length_cons,bit] at bal ⊢
        cases u : odd6 (col p i) <;> cases v : odd6 (col p j) <;> simp [u,v] at f bal ⊢ <;> omega
    · have eq : col p i = col p j := congrArg pack a
      refine ⟨w,col p i :: d,nw,List.nodup_cons.mpr ⟨?_,nd⟩,?_,?_,by simp [s,sz,Nat.add_comm],by simp; omega,by rwa [eq]⟩
      · rw [md]
        rintro ⟨a,b,ha,hb,_,e,_⟩
        have := close g e
        omega
      · intro x
        rw [wm]
        exact ⟨Or.inr,fun z => z.elim (fun ex => (mw x).mpr ⟨j,Nat.le_refl _,eq.symm.trans ex.symm⟩) id⟩
      · intro x
        simp [sm,eq,s,md,eq_comm]

structure Sheet (p : Path) (k : Nat) (w d : List Nat) : Prop where
  good : Good p
  nd : w.Nodup
  distinct : d.Nodup
  seen : ∀ x, x ∈ w ↔ ∃ j, col p j = x
  ports : ∀ x, x ∈ d ↔ Double p x
  size : d.length = k
  area : w.length + k = 52
  balance : 2*w.countP odd6 + 1 = w.length + bit (col p 0) + bit (col p 51)


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem projection (p : Path) (ord : Good p) :
    ∃ w d, Sheet p (changes (p 0).1 (tailSides p 0 51 rfl)) w d := by
  obtain ⟨w,d,nw,nd,mw,md,sz,len,bal⟩ := projectAux p ord 51 0 rfl
  refine ⟨w,d,ord,nw,nd,?_,?_,sz,by omega,bal⟩
  · simp [mw]
  · simp [md,Starts,Double]

variable {p : Path} {k : Nat} {w d : List Nat}
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Sheet.bound (h : Sheet p k w d) : ∀ x ∈ w, x < 64 := by
  intro x hx
  obtain ⟨i,rfl⟩ := (h.seen x).mp hx
  exact pack_lt _
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Sheet.degree (h : Sheet p k w d) (x : Nat) (hx : x ∈ d) :
    w.countP (adjacent x) ≤ 2 := by
  have dbl := (h.ports x).mp hx
  obtain ⟨i,j,ij,ci,cj,ne⟩ := dbl
  let l : Fin 52 := ⟨i.val-1,by omega⟩
  let r : Fin 52 := ⟨(j.val+1)%52,by omega⟩
  rw [List.countP_eq_length_filter]
  suffices sub : w.filter (adjacent x) ⊆ [col p l,col p r] from
    (h.nd.sublist List.filter_sublist).length_le_of_subset sub
  intro y mem
  obtain ⟨m,a⟩ := List.mem_filter.mp mem
  obtain ⟨v,rfl⟩ := (h.seen y).mp m
  have sep : col p v ≠ x := by
    intro eq
    rw [eq,adjacent,Nat.xor_self] at a
    contradiction
  have vi : v ≠ i := fun e => sep (e ▸ ci)
  have vj : v ≠ j := fun e => sep (e ▸ cj)
  have close : ∀ u, col p u = x → (p u).1 = (p v).1 →
      u.val+1=v.val ∨ v.val+1=u.val := by
    intro u c s
    rw [← c] at a
    exact (h.good.2 u v).mp (Or.inl ⟨s,(adj_pack _ _).mp a⟩)
  by_cases si : (p i).1 = (p v).1
  · have := close i ci si
    have eq : v = l := Fin.ext (by simp [l]; omega)
    exact List.mem_cons.mpr (Or.inl (congrArg (col p) eq))
  · have sj : (p j).1 = (p v).1 := by
      cases e : (p i).1 <;> cases f : (p j).1 <;> cases g : (p v).1 <;> simp_all
    have := close j cj sj
    have eq : v = r := Fin.ext (by simp [r,Nat.mod_eq_of_lt (show j.val+1<52 by omega)]; omega)
    simp [eq]


def cube := List.range 64
def emptyCols (w : List Nat) := cube.filter fun x => !w.contains x
def shade (b : Bool) (x : Nat) := odd6 x == b
variable {p : Path} {k : Nat} {w d : List Nat}
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem partition (s w : List Nat) (p : Nat → Bool) :
    (s.filter w.contains).countP p + (s.filter (fun x => !w.contains x)).countP p =
      s.countP p := by
  induction s with
  | nil => simp
  | cons x xs ih =>
    cases e : w.contains x <;> simp only [List.filter_cons, e, Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte, List.countP_cons] <;> omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem subsetCount (s w : List Nat) (p : Nat → Bool) (ns : s.Nodup) :
    (s.filter w.contains).countP p ≤ w.countP p := by
  simp only [List.countP_eq_length_filter]
  apply List.Nodup.length_le_of_subset
    ((ns.sublist List.filter_sublist).sublist List.filter_sublist)
  intro x hx
  simp only [List.mem_filter, List.contains_iff_mem] at hx ⊢
  exact ⟨hx.1.2,hx.2⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Sheet.split (h : Sheet p k w d) (f : Nat → Bool) :
    w.countP f + (emptyCols w).countP f = cube.countP f := by
  have a := partition cube w f
  have eq : (cube.filter w.contains).countP f = w.countP f := by
    apply Nat.le_antisymm (subsetCount cube w f List.nodup_range)
    simp only [List.countP_eq_length_filter]
    apply List.Nodup.length_le_of_subset (h.nd.sublist List.filter_sublist)
    intro x hx
    simp only [cube,List.mem_filter,List.contains_iff_mem,List.mem_range] at hx ⊢
    exact ⟨⟨h.bound x hx.1,hx.1⟩,hx.2⟩
  rwa [eq] at a

def cap (k : Nat) := (13+k)/2
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Sheet.capacity (h : Sheet p k w d) :
    (emptyCols w).length = 12+k ∧
    ∀ b, (12+k)/2 ≤ (emptyCols w).countP (shade b) ∧
         (emptyCols w).countP (shade b) ≤ cap k := by
  have ar := h.area
  have a := h.split (fun _ => true)
  have t (l : List Nat) : l.countP (fun _ => true) = l.length := by
    induction l <;> simp_all only [List.countP_cons, List.length_cons, ↓reduceIte, List.countP_nil,List.length_nil]
  rw [t,t,t,show cube.length = 64 by rfl] at a
  have b := h.split odd6
  rw [show cube.countP odd6 = 32 by decide] at b
  have c := h.balance
  have e (x) : bit x ≤ 1 := by unfold bit; split <;> decide
  have e0 := e (col p 0)
  have e1 := e (col p 51)
  have comp (l : List Nat) : l.countP (shade false) + l.countP odd6 = l.length := by
    induction l with
    | nil => rfl
    | cons x l ih => cases hx : odd6 x <;> simp [shade,hx] at * <;> omega
  refine ⟨by omega,?_⟩
  intro z
  have := comp (emptyCols w)
  unfold cap
  cases z
  · omega
  · rw [show shade true = odd6 by funext x; simp [shade]]
    omega

def near (s : List Nat) (x : Nat) := s.any fun y => adjacent y x

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Sheet.union (h : Sheet p k w d) (s : List Nat) (sub : s ⊆ d) :
    w.countP (near s) ≤ 2*s.length := by
  induction s with
  | nil => simp [near]
  | cons y s ih =>
    have add (l : List Nat) : l.countP (near (y::s)) ≤ l.countP (adjacent y) + l.countP (near s) := by
      induction l with
      | nil => simp
      | cons x l il =>
        simp only [List.countP_cons,show near (y::s) x = (adjacent y x || near s x) by simp [near]]
        cases adjacent y x <;> cases near s x <;> simp <;> omega
    have := add w
    have u := ih (fun x hx => sub (by simp [hx]))
    have v := h.degree y (sub (by simp))
    rw [List.length_cons]
    omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Sheet.cut (h : Sheet p k w d) (s : List Nat) (sub : s ⊆ d)
    (b : Bool) (mono : ∀ y ∈ s, odd6 y = b) :
    cube.countP (near s) ≤ 2*s.length + cap k := by
  have a := h.split (near s)
  have c := (h.capacity.2 (!b)).2
  have u := h.union s sub
  have m : (emptyCols w).countP (near s) ≤ (emptyCols w).countP (shade (!b)) := by
    simp only [List.countP_eq_length_filter]
    apply List.Nodup.length_le_of_subset
      ((List.nodup_range.sublist (show List.Sublist (emptyCols w) cube from List.filter_sublist)).sublist List.filter_sublist)
    intro x hx
    obtain ⟨hx,ex⟩ := List.mem_filter.mp hx
    obtain ⟨y,hy,ad⟩ := List.any_eq_true.mp ex
    obtain ⟨i,j,_,e,_⟩ := (h.ports y).mp (sub hy)
    have lt : y<64 := e ▸ (show col p i < 64 from pack_lt _)
    have f := flip y x lt ad
    rw [mono y hy] at f
    exact List.mem_filter.mpr ⟨hx,by cases b <;> cases z : odd6 x <;> simp [shade,z] at *⟩
  omega

end Wedge

namespace Wedge

set_option maxHeartbeats 1000000 in
theorem six (a : Nat) (ha : a < 64) : cube.countP (adjacent a) = 6 := by
  have uniform : ∀ x : Fin 64, cube.countP (adjacent x.val) = 6 := by decide
  exact uniform ⟨a,ha⟩

-- Translate by a. Only the nonzero displacement of the two centers matters.
theorem two (a b : Nat) (ha : a < 64) (hb : b < 64) (ab : a ≠ b) :
    cube.countP (fun x => adjacent a x && adjacent b x) ≤ 2 := by
  let axes : List Nat := [1,2,4,8,16,32]
  have small : ∀ d : Fin 64, d.val ≠ 0 → (axes.filter (adjacent d.val)).length ≤ 2 := by
    decide
  have nz : b ^^^ a ≠ 0 := by
    intro h
    apply ab
    have t := congrArg (fun z => b ^^^ z) h
    simpa only [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor, Nat.xor_zero] using t
  have lt : b ^^^ a < 64 := Nat.xor_lt_two_pow (n := 6) hb ha
  rw [List.countP_eq_length_filter]
  let candidates := (axes.filter (adjacent (b ^^^ a))).map (fun i => a ^^^ i)
  have bound : candidates.length ≤ 2 := by
    unfold candidates
    rw [List.length_map]
    exact small ⟨_,lt⟩ nz
  refine Nat.le_trans ((List.nodup_range.sublist List.filter_sublist).length_le_of_subset ?_) bound
  intro x h
  obtain ⟨h₁,h₂⟩ := Bool.and_eq_true_iff.mp (List.mem_filter.mp h).2
  refine List.mem_map.mpr ⟨a ^^^ x,List.mem_filter.mpr ⟨List.contains_iff_mem.mp h₁,?_⟩,?_⟩
  · rw [adjacent,Nat.xor_assoc,← Nat.xor_assoc a,Nat.xor_self,Nat.zero_xor]
    exact h₂
  · rw [← Nat.xor_assoc,Nat.xor_self,Nat.zero_xor]

theorem triple (d : List Nat) (nd : d.Nodup) (sz : 5 ≤ d.length) (c : Nat → Bool) :
    ∃ a b z, a ∈ d ∧ b ∈ d ∧ z ∈ d ∧ a ≠ b ∧ a ≠ z ∧ b ≠ z ∧ c a = c b ∧ c a = c z := by
  have split (xs : List Nat) :
      (xs.filter c).length + (xs.filter (fun x => !c x)).length = xs.length := by
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      cases h : c x <;> simp [h] <;> omega
  have large : ∃ t : Bool, 3 ≤ (d.filter (fun x => c x == t)).length := by
    by_cases h : 3 ≤ (d.filter c).length
    · exact ⟨true, by simpa using h⟩
    · have h' : 3 ≤ (d.filter (fun x => !c x)).length := by
        have := split d
        omega
      exact ⟨false, by simpa using h'⟩
  obtain ⟨t,ht⟩ := large
  have hn : (d.filter (fun x => c x == t)).Nodup := nd.filter (fun x => c x == t)
  have hm (a : Nat) (h : a ∈ d.filter (fun x => c x == t)) : a ∈ d ∧ c a = t :=
    ⟨(List.mem_filter.mp h).1, eq_of_beq (List.mem_filter.mp h).2⟩
  generalize d.filter (fun x => c x == t) = xs at ht hn hm
  revert ht hn hm
  match xs with
  | a :: b :: z :: _ =>
    intro _ hn hm
    have ha := hm a (by simp)
    have hb := hm b (by simp)
    have hz := hm z (by simp)
    simp only [List.nodup_cons, List.mem_cons, not_or] at hn
    exact ⟨a, b, z, ha.1, hb.1, hz.1, hn.1.1, hn.1.2.1, hn.2.1.1,
      ha.2.trans hb.2.symm, ha.2.trans hz.2.symm⟩
  | [] | [_] | [_, _] => simp


def overlap (a b : Nat) := cube.countP (fun x => adjacent a x && adjacent b x)

-- The first two terms of inclusion-exclusion suffice, even if a column
-- neighbors all three ports.
theorem coverBound (a b c : Nat) :
    cube.countP (adjacent a) + cube.countP (adjacent b) + cube.countP (adjacent c) ≤
    cube.countP (near [a,b,c]) + overlap a b + overlap a c + overlap b c := by
  unfold overlap
  generalize cube = l
  induction l with
  | nil => simp
  | cons x xs ih =>
    have eq : near [a,b,c] x = (adjacent a x || adjacent b x || adjacent c x) := by
      simp [near,Bool.or_assoc]
    simp only [List.countP_cons,eq]
    cases adjacent a x <;> cases adjacent b x <;> cases adjacent c x <;> simp <;> omega

theorem recover (x : Nat) (hx : x < 64) : ∃ u : Word 6, pack u = x := by
  have all : ∀ y : Fin 64, pack (fun i : Fin 6 => y.val.testBit i.val) = y.val := by decide
  exact ⟨_,all ⟨x,hx⟩⟩

def Port (p : Path) (u : Word 6) : Prop :=
  ∃ i j, (p i).1 ≠ (p j).1 ∧ (p i).2 = u ∧ (p j).2 = u
def Near (u v : Word 6) : Prop := u ≠ v ∧ ∃ x, wordAdj u x ∧ wordAdj v x
def Fork (p : Path) : Prop :=
  ∃ u v w, Port p u ∧ Port p v ∧ Port p w ∧ Near u v ∧ Near u w ∧ v ≠ w

theorem liftNear (u v : Word 6) (a b : Nat) (hu : pack u = a) (hv : pack v = b)
    (ab : a ≠ b) (pos : 0 < overlap a b) : Near u v := by
  refine ⟨fun e => ab (hu.symm.trans ((congrArg pack e).trans hv)), ?_⟩
  rw [overlap,List.countP_eq_length_filter] at pos
  obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil _ (List.ne_nil_of_length_pos pos)
  obtain ⟨mem,ex⟩ := List.mem_filter.mp hx
  obtain ⟨z,ez⟩ := recover x (List.mem_range.mp mem)
  obtain ⟨ha,hb⟩ := Bool.and_eq_true_iff.mp ex
  exact ⟨z,(adj_pack _ _).mp (by rw [hu,ez]; exact ha),
           (adj_pack _ _).mp (by rw [hv,ez]; exact hb)⟩

variable {p : Path} {k : Nat} {w d : List Nat}
theorem Sheet.port (h : Sheet p k w d) (a : Nat) (ha : a ∈ d) :
    ∃ u, Port p u ∧ pack u = a := by
  obtain ⟨i,j,_,u,v,neq⟩ := (h.ports a).mp ha
  exact ⟨(p i).2,⟨i,j,neq,rfl,pack_injective (v.trans u.symm)⟩,u⟩

theorem Near.symm {u v} (h : Near u v) : Near v u := by
  obtain ⟨ne,x,hx,hy⟩ := h
  exact ⟨ne.symm,x,hy,hx⟩


end Wedge
namespace Wedge

def jumps : List Bool → Nat
  | [] => 0
  | x :: xs => changes x xs

theorem skipRun (b : Bool) (n : Nat) (xs : List Bool) :
    changes b (List.replicate n b ++ xs) = changes b xs := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ,changes,ih]

theorem stepRun (b t : Bool) (n : Nat) (xs : List Bool) :
    changes b (List.replicate (n+1) t ++ xs) =
    (if b = t then 0 else 1) + changes t xs := by
  rw [List.replicate_succ,List.cons_append,changes,skipRun]

theorem lastRun (b t : Bool) (n : Nat) :
    changes b (List.replicate (n+1) t) = (if b = t then 0 else 1) := by
  simpa only [List.append_nil,changes,Nat.add_zero] using stepRun b t n []

theorem jumpsRun (b : Bool) (n : Nat) (xs : List Bool) :
    jumps (List.replicate (n+1) b ++ xs) = changes b xs := by
  rw [List.replicate_succ,List.cons_append,jumps,skipRun]


end Wedge
namespace Wedge

def Carries (s : Fin 52 → Bool) (q : Fin 52 → Word 6) (n : Nat) :=
  ∃ i j, s i ≠ s j ∧ q i = (fun h => n.testBit h.val) ∧ q j = (fun h => n.testBit h.val)

theorem Carries.port {s : Fin 52 → Bool} {q : Fin 52 → Word 6} {k n : Nat}
    {w d : List Nat} (h : Carries s q n) (lt : n < 64)
    (sh : Sheet (fun i => (s i,q i)) k w d) : n ∈ d := by
  obtain ⟨i,j,ne,u,v⟩ := h
  have tab : ∀ x : Fin 64, pack (fun h : Fin 6 => x.val.testBit h.val) = x.val := by decide
  have eq := tab ⟨n,lt⟩
  have a : pack (q i) = n := (congrArg pack u).trans eq
  have b : pack (q j) = n := (congrArg pack v).trans eq
  apply (sh.ports n).mpr
  rcases (sh.good.2 i j).mp (Or.inr ⟨ne,u.trans v.symm⟩) with e|e
  · exact ⟨i,j,e,a,b,ne⟩
  · exact ⟨j,i,e,b,a,Ne.symm ne⟩

set_option maxHeartbeats 3000000 in
theorem narrowed (s : Fin 52 → Bool) (q : Fin 52 → Word 6)
    (inj : ∀ i j, s i = s j → q i = q j → i = j)
    (adj : ∀ i j, ((s i = s j ∧ wordAdj (q i) (q j)) ∨ (s i ≠ s j ∧ q i = q j)) ↔
      i.val+1=j.val ∨ j.val+1=i.val)
    (count : jumps (List.ofFn s) ≤ 6)
    (p0 : Carries s q 0) (p12 : Carries s q 12) (p48 : Carries s q 48)
    (n : Nat) (hn : n ∈ [3,15,23,29,63]) (pn : Carries s q n) : False := by
  let p : Path := fun i => (s i, q i)
  have g : Good p := ⟨fun i j e => inj i j (congrArg Prod.fst e) (congrArg Prod.snd e),adj⟩
  obtain ⟨w,d,h⟩ := projection p g
  have eq : jumps (List.ofFn s) = changes (p 0).1 (tailSides p 0 51 rfl) := by
    rw [List.ofFn_succ,jumps]
    apply congrArg (changes (s 0))
    unfold tailSides
    apply congrArg List.ofFn
    funext i
    apply congrArg s
    exact Fin.ext (by simp)
  rw [eq] at count
  have facts : n < 64 ∧ odd6 n = false ∧ 18 ≤ cube.countP (near [0,12,48,n]) := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
    rcases hn with rfl|rfl|rfl|rfl|rfl <;> decide
  have sub : [0,12,48,n] ⊆ d := by
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl
    · exact p0.port (by decide) h
    · exact p12.port (by decide) h
    · exact p48.port (by decide) h
    · exact pn.port facts.1 h
  have u := h.cut [0,12,48,n] sub false (by
    intro y hy
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
    rcases hy with rfl|rfl|rfl|rfl
    · decide
    · decide
    · decide
    · exact facts.2.1)
  simp only [List.length_cons,List.length_nil,cap] at u
  omega

def Triangle (p : Path) : Prop :=
  ∃ u v z, Port p u ∧ Port p v ∧ Port p z ∧ Near u v ∧ Near u z ∧ Near v z

def square : List Nat := [0,12,48,60]

def outer : List Nat := [7,11,19,31,35,47,55,59,21,22,25,26,37,38,41,42]

theorem separate (s : Fin 52 → Bool) (q : Fin 52 → (Fin 6 → Bool))
    (rel : ∀ i j, ((s i=s j ∧ (∃ a, (q i) a ≠ (q j) a ∧ ∀ b, b ≠ a → (q i) b = (q j) b)) ∨ (s i ≠ s j ∧ q i=q j)) ↔
      i.val+1=j.val ∨ j.val+1=i.val)
    (x y : (Fin 6 → Bool))
    (px : ∃ i j, s i ≠ s j ∧ q i=x ∧ q j=x)
    (py : ∃ i j, s i ≠ s j ∧ q i=y ∧ q j=y) : ¬ (∃ i, x i ≠ y i ∧ ∀ j, j ≠ i → x j = y j) := by
  intro e
  have both (z : (Fin 6 → Bool)) (h : ∃ i j, s i ≠ s j ∧ q i=z ∧ q j=z) (b : Bool) :
      ∃ i, s i=b ∧ q i=z := by
    obtain ⟨i,j,ne,a,c⟩ := h
    by_cases eq : s i=b
    · exact ⟨i,eq,a⟩
    exact ⟨j,by cases g : s i <;> cases f : s j <;> cases b <;> simp_all,c⟩
  obtain ⟨i,si,ix⟩ := both x px false
  obtain ⟨j,sj,jx⟩ := both x px true
  obtain ⟨l,sl,ly⟩ := both y py false
  obtain ⟨m,sm,my⟩ := both y py true
  have ij := (rel i j).mp (.inr ⟨by simp [si,sj],ix.trans jx.symm⟩)
  have lm := (rel l m).mp (.inr ⟨by simp [sl,sm],ly.trans my.symm⟩)
  have il := (rel i l).mp (.inl ⟨si.trans sl.symm,by rwa [ix,ly]⟩)
  have jm := (rel j m).mp (.inl ⟨sj.trans sm.symm,by rwa [jx,my]⟩)
  have im : i ≠ m := by rintro rfl; simp [si] at sm
  have jl : j ≠ l := by rintro rfl; simp [sj] at sl
  omega

variable {p : Path} {k : Nat} {w d : List Nat}
theorem Sheet.noThird (h : Sheet p k w d) (nt : ¬Triangle p)
    {a b x : Nat} (ha : a ∈ d) (hb : b ∈ d) (hx : x ∈ d)
    (ab : a ≠ b) (ax : x ≠ a) (bx : x ≠ b)
    (pos : 0 < overlap a b) : overlap a x = 0 ∨ overlap b x = 0 := by
  obtain ⟨u,pu,hu⟩ := h.port a ha
  obtain ⟨v,pv,hv⟩ := h.port b hb
  obtain ⟨z,pz,hz⟩ := h.port x hx
  apply Classical.byContradiction; intro no
  exact nt ⟨u,v,z,pu,pv,pz,liftNear _ _ _ _ hu hv ab pos,
    liftNear _ _ _ _ hu hz ax.symm (by omega),liftNear _ _ _ _ hv hz bx.symm (by omega)⟩

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 8192 in
theorem squareData : ∀ t : Fin 64, t.val ∉ square → near square t.val = false →
    (overlap 0 t.val = 0 ∨ overlap 12 t.val = 0) →
    (overlap 0 t.val = 0 ∨ overlap 48 t.val = 0) →
    (overlap 60 t.val = 0 ∨ overlap 12 t.val = 0) →
    (overlap 60 t.val = 0 ∨ overlap 48 t.val = 0) →
    t.val ∈ outer ∨ (odd6 t.val = false ∧ 20 ≤ cube.countP (near [0,12,48,60,t.val])) := by decide

set_option maxHeartbeats 2000000 in
theorem Sheet.squareOuter (h : Sheet p k w d) (hi : k ≤ 6) (nt : ¬Triangle p)
    (sub : square ⊆ d) (x : Nat) (hx : x ∈ d) (nx : x ∉ square) : x ∈ outer := by
  obtain ⟨z,pz,hz⟩ := h.port x hx
  have lt : x < 64 := hz ▸ (show pack z < 64 from pack_lt _)
  have notAdj : near square x = false := by
    apply Classical.byContradiction; intro bad
    obtain ⟨a,ha,adj⟩ := List.any_eq_true.mp (show near square x = true from by cases t : near square x <;> simp [t] at bad ⊢)
    obtain ⟨u,pu,hu⟩ := h.port a (sub ha)
    exact separate (fun i => (p i).1) (fun i => (p i).2) h.good.2 u z pu pz
      ((adj_pack _ _).mp (by rw [hu,hz]; exact adj))
  have noThird (a b : Nat) (as : a ∈ square) (bs : b ∈ square)
      (ne : a ≠ b) (pos : 0 < overlap a b) :=
    h.noThird nt (sub as) (sub bs) hx ne (fun e => nx (e.symm ▸ as))
      (fun e => nx (e.symm ▸ bs)) pos
  rcases squareData ⟨x,lt⟩ nx notAdj
    (noThird 0 12 (by decide) (by decide) (by decide) (by decide))
    (noThird 0 48 (by decide) (by decide) (by decide) (by decide))
    (noThird 60 12 (by decide) (by decide) (by decide) (by decide))
    (noThird 60 48 (by decide) (by decide) (by decide) (by decide)) with fine|⟨mono,large⟩
  · exact fine
  have subs : [0,12,48,60,x] ⊆ d := by
    intro y hy
    by_cases e : y = x
    · exact e.symm ▸ hx
    · exact sub (by simpa [square,e] using hy)
  have u := h.cut [0,12,48,60,x] subs false (by
    intro y hy
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
    rcases hy with rfl|rfl|rfl|rfl|rfl
    · decide
    · decide
    · decide
    · decide
    · exact mono)
  change 20 ≤ cube.countP (near [0,12,48,60,x]) at large
  simp only [List.length_cons,List.length_nil,cap] at u
  omega

def fringe (x : Nat) : Bool := [1,2,13,14,49,50,61,62].contains x
def common (x : Nat) : Bool := [4,8,16,32,28,44,52,56].contains x
def farOdd (x : Nat) : Bool := outer.contains x
def wt (f : Nat → Bool) (x : Nat) := if f x then 1 else 0

set_option maxHeartbeats 5000000 in
theorem squareCounts (l : List Nat) (bd : ∀ x ∈ l, x < 64) :
    l.countP fringe + l.countP common + l.countP farOdd = l.countP odd6 ∧
    l.countP fringe + 2*l.countP common =
      l.countP (adjacent 0) + l.countP (adjacent 12) +
      l.countP (adjacent 48) + l.countP (adjacent 60) := by
  have tab : ∀ x : Fin 64,
      wt fringe x.val + wt common x.val + wt farOdd x.val = wt odd6 x.val ∧
      wt fringe x.val + 2*wt common x.val =
        wt (adjacent 0) x.val + wt (adjacent 12) x.val +
        wt (adjacent 48) x.val + wt (adjacent 60) x.val := by decide
  induction l with
  | nil => decide
  | cons x xs ih =>
    have a := ih (by intro y hy; exact bd y (by simp [hy]))
    -- Identify the bounded entry with the head of this list.
    have t := tab ⟨x,bd x (by simp)⟩
    dsimp only at t
    have row (f : Nat → Bool) : (x :: xs).countP f = xs.countP f + wt f x := by
      cases h : f x <;> simp [wt,h]
    simp only [row]
    omega

set_option maxHeartbeats 2000000 in
theorem Sheet.saturation (h : Sheet p k w d) (hi : k ≤ 6) (sub : square ⊆ d) :
    6 ≤ w.countP fringe ∧ w.countP common ≤ 1 ∧ 15 ≤ w.countP farOdd ∧
    (24 ≤ w.countP odd6 → w.countP fringe = 8 ∧ w.countP common = 0 ∧ w.countP farOdd = 16) := by
  have o := h.split odd6
  have c := (h.capacity.2 true).2
  rw [show shade true = odd6 by funext x; simp [shade]] at c
  rw [show cube.countP odd6 = 32 by decide] at o
  unfold cap at c
  have outerSize := h.split farOdd
  rw [show cube.countP farOdd = 16 by decide] at outerSize
  have sums := squareCounts w h.bound
  have a := h.degree 0 (sub (by decide))
  have b := h.degree 12 (sub (by decide))
  have c12 := h.degree 48 (sub (by decide))
  have d12 := h.degree 60 (sub (by decide))
  omega

theorem flipInj (a b c : Bool) : (a != b) = (a != c) ↔ b = c := by
  cases a <;> cases b <;> cases c <;> decide

theorem isometry (u : (Fin 6 → Bool)) (r t : Fin 6 → Fin 6)
    (back : ∀ i, t (r i) = i) (forth : ∀ i, r (t i) = i) :
    let edge := fun x y : (Fin 6 → Bool) => (∃ i, x i ≠ y i ∧ ∀ j, j ≠ i → x j = y j)
    let f := fun x : (Fin 6 → Bool) => fun j => u (r j) != x (r j)
    (∀ x y, f x = f y ↔ x=y) ∧ (∀ x y, edge (f x) (f y) ↔ edge x y) := by
  intro edge f
  have bit (x y : (Fin 6 → Bool)) (i : Fin 6) : f x i = f y i ↔ x (r i) = y (r i) := flipInj _ _ _
  constructor
  · intro x y
    refine ⟨fun e => ?_,congrArg f⟩
    funext j
    simpa only [forth] using (bit x y (t j)).mp (congrFun e _)
  intro x y
  constructor
  · rintro ⟨i,d,e⟩
    refine ⟨r i,fun same => d ((bit x y i).mpr same),fun j ji => ?_⟩
    have ne : t j ≠ i := fun eq => ji ((forth j).symm.trans (congrArg r eq))
    simpa only [forth] using (bit x y _).mp (e (t j) ne)
  · rintro ⟨i,d,e⟩
    refine ⟨t i,?_, fun j ji => (bit x y _).mpr (e _ ?_)⟩
    · intro same
      apply d
      simpa only [forth] using (bit x y _).mp same
    exact fun eq => ji ((back j).symm.trans (congrArg t eq))

theorem transport (s : Fin 52 → Bool) (q : Fin 52 → (Fin 6 → Bool))
    (inj : ∀ i j, s i=s j → q i=q j → i=j)
    (rel : ∀ i j, ((s i=s j ∧ (∃ a, (q i) a ≠ (q j) a ∧ ∀ b, b ≠ a → (q i) b = (q j) b)) ∨ (s i ≠ s j ∧ q i=q j)) ↔
      i.val+1=j.val ∨ j.val+1=i.val)
    (u : (Fin 6 → Bool)) (r t : Fin 6 → Fin 6)
    (back : ∀ i, t (r i) = i) (forth : ∀ i, r (t i)=i) :
    let edge := fun x y : (Fin 6 → Bool) => (∃ i, x i ≠ y i ∧ ∀ j, j ≠ i → x j = y j)
    let f := fun x : (Fin 6 → Bool) => fun j => u (r j) != x (r j)
    let p := fun i => f (q i)
    let port := fun (z : Fin 52 → (Fin 6 → Bool)) (x : (Fin 6 → Bool)) => ∃ i j, s i ≠ s j ∧ z i=x ∧ z j=x
    let near := fun x y : (Fin 6 → Bool) => x ≠ y ∧ ∃ z, edge x z ∧ edge y z
    let triangle := fun z => ∃ x y w, port z x ∧ port z y ∧ port z w ∧
      near x y ∧ near x w ∧ near y w
    (∀ i j, s i=s j → p i=p j → i=j) ∧
    (∀ i j, ((s i=s j ∧ edge (p i) (p j)) ∨ (s i ≠ s j ∧ p i=p j)) ↔
      i.val+1=j.val ∨ j.val+1=i.val) ∧
    (∀ x, port q x → port p (f x)) ∧ (¬triangle q → ¬triangle p) := by
  intro edge f p port near tri
  obtain ⟨iso,adj⟩ := isometry u r t back forth
  have eq (x y) : f x=f y ↔ x=y := iso _ _
  have ed (x y) : edge (f x) (f y) ↔ edge x y := adj _ _
  refine ⟨fun i j z e => inj i j z ((eq _ _).mp e),?_,?_,?_⟩
  · intro i j
    unfold p
    rw [eq,ed]
    exact rel i j
  · rintro x ⟨i,j,d,e,g⟩
    exact ⟨i,j,d,congrArg f e,congrArg f g⟩
  · intro nt h
    have surj (x : (Fin 6 → Bool)) : ∃ y, f y=x := by
      refine ⟨fun i => u i != x (t i),?_⟩
      funext j
      simp only [f,back]
      cases u (r j) <;> cases x j <;> rfl
    have lift (x) (hp : port p (f x)) : port q x := by
      obtain ⟨i,j,d,e,g⟩ := hp
      exact ⟨i,j,d,(eq _ _).mp e,(eq _ _).mp g⟩
    have liftEdge (x y) (h : near (f x) (f y)) : near x y := by
      obtain ⟨ne,z,a,b⟩ := h
      obtain ⟨z,rfl⟩ := surj z
      exact ⟨fun e => ne (congrArg f e),z,(ed _ _).mp a,(ed _ _).mp b⟩
    obtain ⟨a,b,c,x,y,z,h1,h2,h3⟩ := h
    obtain ⟨a,rfl⟩ := surj a
    obtain ⟨b,rfl⟩ := surj b
    obtain ⟨c,rfl⟩ := surj c
    exact nt ⟨a,b,c,lift _ x,lift _ y,lift _ z,liftEdge _ _ h1,liftEdge _ _ h2,liftEdge _ _ h3⟩

-- The stabilizer of the four even ports has two types of extra port.
-- A translation by a corner and a swap of coordinate pairs, or of the
-- first two coordinates, suffice to send these types to 31 and 21.
def bits (n : Nat) : Word 6 := fun i => n.testBit i.val
def pairSwap (x : Nat) := [7,11,55,59].contains x
def lowSwap (x : Nat) := [22,26,38,42].contains x
def destination (x : Nat) := if [7,11,19,31,35,47,55,59].contains x then 31 else 21
def trans (x : Nat) := x ^^^ (if pairSwap x then 55 else if lowSwap x then 22 else destination x)
def perm (x : Nat) (i : Fin 6) : Fin 6 :=
  if pairSwap x then ([0,1,4,5,2,3] : List (Fin 6))[i.val]'(by simp)
  else if lowSwap x then ([1,0,2,3,4,5] : List (Fin 6))[i.val]'(by simp)
  else i
def action (x : Nat) (z : Word 6) := fun i => bits (trans x) (perm x i) != z (perm x i)
def pre (x y : Nat) := trans x ^^^ (if pairSwap x then if y=12 then 48 else if y=48 then 12 else y else y)

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8192 in
theorem data : ∀ x : Fin 64, x.val ∈ outer →
    let n := x.val
    (∀ i, perm n (perm n i) = i) ∧
    (∀ y ∈ square, pre n y ∈ square ∧ ∀ i, action n (bits (pre n y)) i = bits y i) ∧
    destination n ∈ [21,31] ∧ (∀ i, action n (bits n) i = bits (destination n) i) := by decide

def Normal (s : Fin 52 → Bool) :=
  ∃ (q : Fin 52 → Word 6) (y : Nat),
      Good (fun i => (s i,q i)) ∧ ¬Triangle (fun i => (s i,q i)) ∧
      (∀ a ∈ square, Carries s q a) ∧ y ∈ [21,31] ∧ Carries s q y

set_option maxHeartbeats 4000000 in
theorem normalized (s : Fin 52 → Bool) (q : Fin 52 → Word 6)
    (inj : ∀ i j, s i = s j → q i = q j → i = j)
    (adj : ∀ i j, ((s i = s j ∧ wordAdj (q i) (q j)) ∨ (s i ≠ s j ∧ q i = q j)) ↔
      i.val+1=j.val ∨ j.val+1=i.val)
    (count : 5 ≤ jumps (List.ofFn s) ∧ jumps (List.ofFn s) ≤ 6)
    (nt : ¬Triangle (fun i => (s i,q i)))
    (p0 : Carries s q 0) (p12 : Carries s q 12) (p48 : Carries s q 48)
    (p60 : Carries s q 60) : Normal s := by
  let p : Path := fun i => (s i, q i)
  have g : Good p := ⟨fun i j e => inj i j (congrArg Prod.fst e) (congrArg Prod.snd e),adj⟩
  obtain ⟨w,d,h⟩ := projection p g
  have eq : jumps (List.ofFn s) = changes (p 0).1 (tailSides p 0 51 rfl) := by
    rw [List.ofFn_succ,jumps]
    apply congrArg (changes (s 0))
    unfold tailSides
    apply congrArg List.ofFn
    funext i
    apply congrArg s
    exact Fin.ext (by simp)
  rw [eq] at count
  have all : ∀ a ∈ square, Carries s q a := by
    intro a ha
    simp only [square,List.mem_cons,List.not_mem_nil,or_false] at ha
    rcases ha with rfl|rfl|rfl|rfl <;> assumption
  have sub : square ⊆ d := by
    intro a ha
    exact (all a ha).port (by simp [square] at ha; omega) h
  obtain ⟨x,hx,out⟩ : ∃ x ∈ d, x ∉ square := by
    apply Classical.byContradiction
    intro no
    have small := h.distinct.length_le_of_subset (show d ⊆ square by
      intro a ha
      apply Classical.byContradiction; intro e; exact no ⟨a,ha,e⟩)
    rw [h.size,show square.length = 4 by rfl] at small
    omega
  have xx := h.squareOuter count.2 nt sub x hx out
  obtain ⟨z,pz,hz⟩ := h.port x hx
  have lt : x < 64 := hz ▸ (show pack z < 64 from pack_lt _)
  have ez : z = bits x := by
    funext i
    exact (pack_bit z i).symm.trans (congrArg (fun a : Nat => a.testBit i.val) hz)
  have px : Carries s q x := by rwa [ez] at pz
  obtain ⟨invol,kept,dest,toDest⟩ := data ⟨x,lt⟩ xx
  obtain ⟨inj',adj',lift,nt'⟩ := transport s q inj adj (bits (trans x)) (perm x) (perm x) invol invol
  let q' := fun i => action x (q i)
  have take (a b : Nat) (pa : Carries s q a) (toB : ∀ i, action x (bits a) i = bits b i) :
      Carries s q' b := by
    have pb := lift (bits a) pa
    change Port (fun i => (s i,q' i)) (action x (bits a)) at pb
    rw [funext toB] at pb
    exact pb
  refine ⟨q',destination x,⟨fun i j e => inj' i j (congrArg Prod.fst e) (congrArg Prod.snd e),adj'⟩,
      nt' nt,?_,dest,take _ _ px toDest⟩
  intro y hy
  exact take _ _ (all _ (kept y hy).1) (kept y hy).2

end Wedge

-- Upstream parent SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H1.R1.H2.R1
theorem exclude5 :
  let edge := fun x y : Fin 6 → Bool =>
    ∃ i : Fin 6, x i ≠ y i ∧ ∀ j, j ≠ i → x j = y j
  ∀ (s : Fin 52 → Bool) (q : Fin 52 → Fin 6 → Bool),
    (∀ i j, s i = s j → q i = q j → i = j) →
    (∀ i j, ((s i = s j ∧ edge (q i) (q j)) ∨ (s i ≠ s j ∧ q i = q j)) ↔
       i.val+1=j.val ∨ j.val+1=i.val) →
    ∀ a b c d e f : Nat, a+b+c+d+e+f = 46 → 2 ≤ b → 2 ≤ c → 2 ≤ d → 2 ≤ e →
    List.ofFn s = List.replicate (a+1) false ++ List.replicate (b+1) true ++ List.replicate (c+1) false ++ List.replicate (d+1) true ++ List.replicate (e+1) false ++ List.replicate (f+1) true →
  let port := fun u : Fin 6 → Bool => ∃ i j, s i ≠ s j ∧ q i = u ∧ q j = u
  let near := fun u v : Fin 6 → Bool => u ≠ v ∧ ∃ x, edge u x ∧ edge v x
  let triangle := ∃ u v w, port u ∧ port v ∧ port w ∧
    near u v ∧ near u w ∧ near v w
  ¬triangle →
  let has := fun n : Nat => ∃ i j, s i ≠ s j ∧
    q i = (fun h : Fin 6 => n.testBit h.val) ∧ q j = (fun h : Fin 6 => n.testBit h.val)
  has 0 → has 12 → has 48 → ∀ n ∈ [3,15,23,29,63], has n → False := by
  intro edge s q inj adj a b c d e f _ _ _ _ _ shape
  have h : Wedge.jumps (List.ofFn s) = 5 := by
    rw [shape]
    simp only [List.append_assoc,Wedge.jumpsRun,Wedge.stepRun,Wedge.lastRun]
    decide
  exact fun _ a₀ a₁ a₂ n hn pn =>
    Wedge.narrowed s q inj adj (by omega) a₀ a₁ a₂ n hn pn

theorem square5 :
  let edge := fun x y : Fin 6 → Bool =>
    ∃ i : Fin 6, x i ≠ y i ∧ ∀ j, j ≠ i → x j = y j
  ∀ (s : Fin 52 → Bool) (q : Fin 52 → Fin 6 → Bool),
    (∀ i j, s i = s j → q i = q j → i = j) →
    (∀ i j, ((s i = s j ∧ edge (q i) (q j)) ∨ (s i ≠ s j ∧ q i = q j)) ↔
       i.val+1=j.val ∨ j.val+1=i.val) →
    ∀ a b c d e f : Nat, a+b+c+d+e+f = 46 → 2 ≤ b → 2 ≤ c → 2 ≤ d → 2 ≤ e →
    List.ofFn s = List.replicate (a+1) false ++ List.replicate (b+1) true ++ List.replicate (c+1) false ++ List.replicate (d+1) true ++ List.replicate (e+1) false ++ List.replicate (f+1) true →
  let port := fun u : Fin 6 → Bool => ∃ i j, s i ≠ s j ∧ q i = u ∧ q j = u
  let near := fun u v : Fin 6 → Bool => u ≠ v ∧ ∃ x, edge u x ∧ edge v x
  let triangle := ∃ u v w, port u ∧ port v ∧ port w ∧
    near u v ∧ near u w ∧ near v w
  ¬triangle →
  let has := fun n : Nat => ∃ i j, s i ≠ s j ∧
    q i = (fun h : Fin 6 => n.testBit h.val) ∧ q j = (fun h : Fin 6 => n.testBit h.val)
  has 0 → has 12 → has 48 → has 60 → Wedge.Normal s := by
  intro edge s q inj adj a b c d e f _ _ _ _ _ shape
  have h : Wedge.jumps (List.ofFn s) = 5 := by
    rw [shape]
    simp only [List.append_assoc,Wedge.jumpsRun,Wedge.stepRun,Wedge.lastRun]
    decide
  exact fun nt a₀ a₁ a₂ a₃ =>
    Wedge.normalized s q inj adj (by omega) nt a₀ a₁ a₂ a₃

-- Upstream parent SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H2.R1.H2.R1

namespace Wedge

def light : List Nat := [7,11,19,35,21,22,25,26,37,38,41,42]
def heavy : List Nat := [31,47,55,59,61,62]
def forkBase : List Nat := [0,12,48]

-- A fork-preserving permutation to a donor, plus an optional translation
-- by 12 when the fourth square corner is known to be a port.
def order (n : Nat) (i : Fin 6) : Fin 6 :=
  if n=35 then ([0,1,5,4,3,2] : List (Fin 6))[i.val]'(by simp)
  else if n=19 ∨ n=31 then ([0,1,4,5,2,3] : List (Fin 6))[i.val]'(by simp)
  else if n=11 then ([0,1,3,2,4,5] : List (Fin 6))[i.val]'(by simp)
  else if n=22 then ([1,0,2,3,4,5] : List (Fin 6))[i.val]'(by simp)
  else if n=25 then ([0,1,3,2,4,5] : List (Fin 6))[i.val]'(by simp)
  else if n=26 then ([1,0,3,2,4,5] : List (Fin 6))[i.val]'(by simp)
  else if n=37 then ([0,1,2,3,5,4] : List (Fin 6))[i.val]'(by simp)
  else if n=38 then ([1,0,2,3,5,4] : List (Fin 6))[i.val]'(by simp)
  else if n=41 then ([0,1,3,2,5,4] : List (Fin 6))[i.val]'(by simp)
  else if n=42 then ([1,0,3,2,5,4] : List (Fin 6))[i.val]'(by simp)
  else i

def origin (n : Nat) := if n = 31 then 12 else 0
def sendTo (n : Nat) := if n ∈ [7,11,19,35,31] then 7 else 21
def source12 (n : Nat) := if n = 31 then 60 else if n=19 ∨ n=35 then 48 else 12
def source48 (n : Nat) := if n = 31 then 0 else if n=19 ∨ n=35 then 12 else 48
def shift (n : Nat) (u : Word 6) := fun i => bits (origin n) (order n i) != u (order n i)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem shiftData : ∀ m : Fin 64, m.val ∈ 31 :: light →
    let n := m.val
    let anchor := if n=31 then square else forkBase
    (∀ i, order n (order n i) = i) ∧
    origin n ∈ anchor ∧ source12 n ∈ anchor ∧ source48 n ∈ anchor ∧ sendTo n ∈ [7,21] ∧
    (∀ i, shift n (bits (origin n)) i = bits 0 i) ∧
    (∀ i, shift n (bits (source12 n)) i = bits 12 i) ∧
    (∀ i, shift n (bits (source48 n)) i = bits 48 i) ∧
    (∀ i, shift n (bits n) i = bits (sendTo n) i) := by decide

def AtDonor (s : Fin 52 → Bool) : Prop :=
  ∃ (q : Fin 52 → Word 6) (n : Nat), Good (fun i => (s i,q i)) ∧
    ¬Triangle (fun i => (s i,q i)) ∧ Carries s q 0 ∧ Carries s q 12 ∧
    Carries s q 48 ∧ n ∈ [7,21] ∧ Carries s q n

set_option maxHeartbeats 4000000 in
theorem route (s : Fin 52 → Bool) (q : Fin 52 → Word 6) (n : Nat) (lt : n < 64)
    (g : Good (fun i => (s i,q i))) (nt : ¬Triangle (fun i => (s i,q i)))
    (anch : ∀ a ∈ (if n=31 then square else forkBase), Carries s q a)
    (fine : n ∈ 31 :: light) (pn : Carries s q n) : AtDonor s := by
  obtain ⟨back,a,b,c,slot,v0,v12,v48,vn⟩ := shiftData ⟨n,lt⟩ fine
  obtain ⟨inj,adj,lift,tr⟩ := transport s q (fun i j e f => g.1 (Prod.ext e f)) g.2
    (bits (origin n)) (order n) (order n) back back
  let q' := fun i => shift n (q i)
  have take (a b : Nat) (src : Carries s q a) (dest : ∀ i, shift n (bits a) i = bits b i) :
      Carries s q' b := by
    have h := lift (bits a) src
    change Port (fun i => (s i,q' i)) (shift n (bits a)) at h
    rw [funext dest] at h
    exact h
  exact ⟨q',sendTo n,⟨fun i j e => inj i j (congrArg Prod.fst e) (congrArg Prod.snd e),adj⟩,
    tr nt,take _ _ (anch _ a) v0,take _ _ (anch _ b) v12,take _ _ (anch _ c) v48,
    slot,take _ _ pn vn⟩

theorem Normal.donor {s : Fin 52 → Bool} (given : Normal s) : AtDonor s := by
  obtain ⟨q,n,g,nt,anc,hn,pn⟩ := given
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
  rcases hn with rfl|rfl
  · exact ⟨q,21,g,nt,anc _ (by decide),anc _ (by decide),anc _ (by decide),by decide,pn⟩
  · exact route s q 31 (by decide) g nt anc (by decide) pn
end Wedge


namespace Wedge.Fifth
open Wedge

section FixedS
variable {s : Fin 52 → Bool}

def NearWord (u v : Word 6) : Prop := u ≠ v ∧ ∃ x : Word 6, wordAdj u x ∧ wordAdj v x
def Tri (p : Path) : Prop :=
  ∃ u v w : Word 6, Port p u ∧ Port p v ∧ Port p w ∧ NearWord u v ∧ NearWord u w ∧ NearWord v w

def Banned (_ : Nat) (ps : List Nat) : Prop :=
  ∀ (q : Fin 52 → Word 6),
    Good (fun i => (s i, q i)) →
    ¬Tri (fun i => (s i, q i)) →
    (∀ x ∈ ps, x < 64 ∧ Carries s q x) → False

def Done (r xs : List Nat) : Prop := ∀ x ∈ xs, Banned (s := s) 5 (r ++ [x])

def nextSlots (ps : List Nat) : List Nat :=
  cube.filter (fun x => !ps.contains x && !near ps x)

def moveWord (q : Fin 6 → Fin 6) (c : Nat) (u : Word 6) : Word 6 :=
  fun i => bits c i != u (q i)

def moveNat (q : Fin 6 → Fin 6) (c x : Nat) : Nat :=
  pack (moveWord q c (bits x))

structure Iso where
  q : Fin 6 → Fin 6
  c : Nat
  inj : Function.Injective q
  surj : Function.Surjective q

def move_iso (q : Fin 6 → Fin 6) (c : Nat)
    (hinj : Function.Injective q) (hsurj : Function.Surjective q) : Iso :=
  ⟨q, c, hinj, hsurj⟩

theorem moveWord_inj (g : Iso) : Function.Injective (moveWord g.q g.c) := by
  intro u v h
  funext j
  obtain ⟨i, rfl⟩ := g.surj j
  have hi := congrFun h i
  unfold moveWord at hi
  cases bits g.c i <;> cases u (g.q i) <;> cases v (g.q i) <;> simp_all

theorem moveWord_adj (g : Iso) {u v : Word 6} :
    wordAdj (moveWord g.q g.c u) (moveWord g.q g.c v) ↔ wordAdj u v := by
  constructor
  · rintro ⟨i, hi, rest⟩
    refine ⟨g.q i, ?_, ?_⟩
    · intro eq; apply hi; simp [moveWord, eq]
    · intro j hj
      obtain ⟨k, rfl⟩ := g.surj j
      have ki : k ≠ i := fun e => hj (congrArg g.q e)
      have hk := rest k ki
      unfold moveWord at hk
      cases bits g.c k <;> cases u (g.q k) <;> cases v (g.q k) <;> simp_all
  · rintro ⟨j, hj, rest⟩
    obtain ⟨i, rfl⟩ := g.surj j
    refine ⟨i, ?_, ?_⟩
    · intro eq; apply hj
      unfold moveWord at eq
      cases bits g.c i <;> cases u (g.q i) <;> cases v (g.q i) <;> simp_all
    · intro k ki
      simp [moveWord, rest (g.q k) (fun e => ki (g.inj e))]

theorem transfer {ps ts : List Nat} (g : Iso)
    (hmap : ts.all (fun y => ps.any (fun x => moveNat g.q g.c x == y)) = true)
    (hban : Banned (s := s) 5 ts) : Banned (s := s) 5 ps := by
  intro q good nt has
  let q' : Fin 52 → Word 6 := fun i => moveWord g.q g.c (q i)
  have good' : Good (fun i => (s i, q' i)) := by
    refine ⟨fun i j eq => good.1 (Prod.ext (congrArg Prod.fst eq)
      (moveWord_inj g (congrArg Prod.snd eq))), fun i j => ?_⟩
    rw [← good.2 i j]
    constructor <;> rintro (⟨hs, ha⟩ | ⟨hs, hq⟩)
    · exact Or.inl ⟨hs, (moveWord_adj g).mp ha⟩
    · exact Or.inr ⟨hs, moveWord_inj g hq⟩
    · exact Or.inl ⟨hs, (moveWord_adj g).mpr ha⟩
    · exact Or.inr ⟨hs, congrArg (moveWord g.q g.c) hq⟩
  have nt' : ¬Tri (fun i => (s i, q' i)) := by
    intro ⟨u, v, w, pu, pv, pw, huv, huw, hvw⟩
    have surjW : Function.Surjective (moveWord g.q g.c) := by
      intro z
      refine ⟨fun j => (let ⟨i, _⟩ := g.surj j; bits g.c i != z i), ?_⟩
      funext i
      unfold moveWord
      have hsub : (g.surj (g.q i)).choose = i := g.inj (g.surj (g.q i)).choose_spec
      simp only [hsub]
      cases bits g.c i <;> cases z i <;> rfl
    have liftP : ∀ z, Port (fun i => (s i, q' i)) (moveWord g.q g.c z) → Port (fun i => (s i, q i)) z := by
      rintro z ⟨i, j, hne, hi, hj⟩
      exact ⟨i, j, hne, moveWord_inj g hi, moveWord_inj g hj⟩
    have liftN : ∀ a b, NearWord (moveWord g.q g.c a) (moveWord g.q g.c b) → NearWord a b := by
      rintro a b ⟨hne, x, hax, hbx⟩
      obtain ⟨y, rfl⟩ := surjW x
      exact ⟨fun e => hne (congrArg (moveWord g.q g.c) e), y, (moveWord_adj g).mp hax, (moveWord_adj g).mp hbx⟩
    obtain ⟨a, rfl⟩ := surjW u
    obtain ⟨b, rfl⟩ := surjW v
    obtain ⟨c, rfl⟩ := surjW w
    exact nt ⟨a, b, c, liftP a pu, liftP b pv, liftP c pw, liftN a b huv, liftN a c huw, liftN b c hvw⟩
  apply hban q' good' nt'
  intro y hy
  have h1 := List.all_eq_true.mp hmap y hy
  obtain ⟨x, hx, hxy⟩ := List.any_eq_true.mp h1
  obtain ⟨_, i, j, hne, hi, hj⟩ := has x hx
  have yeq : moveNat g.q g.c x = y := beq_iff_eq.mp hxy
  have ylt : y < 64 := yeq ▸ pack_lt _
  have heq : moveWord g.q g.c (bits x) = bits y := by
    funext k
    have := congrArg (fun n : Nat => n.testBit k.val) yeq
    simpa [moveNat, pack_bit, bits] using this
  exact ⟨ylt, i, j, hne, by simp [q', hi, heq], by simp [q', hj, heq]⟩

variable (cnt : jumps (List.ofFn s) = 5)

theorem capacity {ps t : List Nat} (sub : t ⊆ ps) (b : Bool)
    (col : ∀ x ∈ t, odd6 x = b) (big : 2 * t.length + 9 < cube.countP (near t)) :
    Banned (s := s) 5 ps := by
  intro q good _ has
  obtain ⟨_, d, h⟩ := projection (fun i => (s i, q i)) good
  have eq : jumps (List.ofFn s) = changes (s 0) (tailSides (fun i => (s i, q i)) 0 51 rfl) := by
    rw [List.ofFn_succ, jumps]
    apply congrArg (changes (s 0))
    unfold tailSides
    apply congrArg List.ofFn
    funext i
    exact congrArg s (Fin.ext (by simp))
  rw [← eq, cnt] at h
  have subt : t ⊆ d := fun x hx =>
    let ⟨xlt, px⟩ := has x (sub hx)
    px.port xlt h
  have bound := h.cut t subt b col
  simp only [cap] at bound
  omega

theorem pickExtra {ps : List Nat} (hlen : ps.length = 4)
    (step : ∀ x ∈ nextSlots ps, x ∉ ([] : List Nat) → Banned (s := s) 5 (ps ++ [x])) :
    Banned (s := s) 5 ps := by
  intro q good nt has
  obtain ⟨_, d, h⟩ := projection (fun i => (s i, q i)) good
  have eq : jumps (List.ofFn s) = changes (s 0) (tailSides (fun i => (s i, q i)) 0 51 rfl) := by
    rw [List.ofFn_succ, jumps]
    apply congrArg (changes (s 0))
    unfold tailSides
    apply congrArg List.ofFn
    funext i
    exact congrArg s (Fin.ext (by simp))
  rw [← eq, cnt] at h
  have sub : ps ⊆ d := fun x hx => let ⟨xlt, px⟩ := has x hx; px.port xlt h
  obtain ⟨x, hx, hnx⟩ := h.extra ps (by omega)
  obtain ⟨z, pz, hz⟩ := h.port x hx
  have xlt : x < 64 := hz ▸ pack_lt z
  have ez : z = bits x := by
    funext i
    exact (pack_bit z i).symm.trans (congrArg (fun a : Nat => a.testBit i.val) hz)
  have px : Carries s q x := by rwa [ez] at pz
  have notAdj : near ps x = false := by
    apply Classical.byContradiction; intro bad
    obtain ⟨a, ha, ad⟩ := List.any_eq_true.mp (show near ps x = true from by
      cases t : near ps x <;> simp [t] at bad ⊢)
    obtain ⟨u, pu, hu⟩ := h.port a (sub ha)
    exact separate s q good.2 u z pu pz ((adj_pack _ _).mp (by rw [hu, hz]; exact ad))
  have memNext : x ∈ nextSlots ps := by
    unfold nextSlots
    rw [List.mem_filter]
    refine ⟨List.mem_range.mpr xlt, ?_⟩
    simp [List.contains_iff_mem, hnx, notAdj]
  exact step x memNext (by simp) q good nt (fun y hy => by
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with hy | rfl
    · exact has y hy
    · exact ⟨xlt, px⟩)

set_option maxHeartbeats 80000000
set_option maxRecDepth 8192


theorem noTri {ps : List Nat} (a b c m : Nat)
    (ha : a ∈ ps) (hb : b ∈ ps) (hc : c ∈ ps)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (alt : a < 64) (blt : b < 64) (clt : c < 64) (mlt : m < 64)
    (am : adjacent a m = true) (bm : adjacent b m = true) (cm : adjacent c m = true) :
    Banned (s := s) 5 ps := by
  intro q _ nt has
  have packBits (n : Nat) (hn : n < 64) : pack (bits n) = n := by
    apply Nat.eq_of_testBit_eq; intro k
    by_cases hk : k < 6
    · simpa [bits] using pack_bit (bits n) ⟨k, hk⟩
    · have h1 := Nat.testBit_lt_two_pow (lt_of_lt_of_le (pack_lt (bits n)) (Nat.pow_le_pow_right (by decide) (by omega)))
      have h2 := Nat.testBit_lt_two_pow (lt_of_lt_of_le hn (Nat.pow_le_pow_right (by decide) (by omega)))
      rw [h1, h2]
  have neW (x y : Nat) (hx : x < 64) (hy : y < 64) (hxy : x ≠ y) : bits x ≠ bits y := by
    intro e; apply hxy; rw [← packBits x hx, ← packBits y hy, e]
  have adjW (x : Nat) (hx : x < 64) (hxm : adjacent x m = true) : wordAdj (bits x) (bits m) :=
    (adj_pack (bits x) (bits m)).mp (by rw [packBits x hx, packBits m mlt]; exact hxm)
  exact nt ⟨bits a, bits b, bits c, (has a ha).2, (has b hb).2, (has c hc).2,
    ⟨neW a b alt blt hab, bits m, adjW a alt am, adjW b blt bm⟩,
    ⟨neW a c alt clt hac, bits m, adjW a alt am, adjW c clt cm⟩,
    ⟨neW b c blt clt hbc, bits m, adjW b blt bm, adjW c clt cm⟩⟩

theorem cover1231 (bbase : Banned 5 [0, 12, 31, 47, 48]) (bold : Banned 5 [0, 12, 48, 61]) (h : Done [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60]) : Banned 5 [0, 12, 48, 31] := by
  apply pickExtra cnt (by decide)
  rw [show nextSlots [0, 12, 48, 31] = [3, 5, 6, 7, 9, 10, 11, 17, 18, 19, 20, 21, 22, 24, 25, 26, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 45, 46, 47, 51, 53, 54, 55, 57, 58, 59, 60, 61, 62] by decide +kernel]
  intro x hx _
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact capacity cnt (t:=[12, 48, 3]) (by decide) false (by decide) (by decide +kernel)
  · exact capacity cnt (t:=[12, 48, 5]) (by decide) false (by decide) (by decide +kernel)
  · exact capacity cnt (t:=[12, 48, 6]) (by decide) false (by decide) (by decide +kernel)
  · exact h 7 (by decide)
  · exact capacity cnt (t:=[12, 48, 9]) (by decide) false (by decide) (by decide +kernel)
  · exact capacity cnt (t:=[12, 48, 10]) (by decide) false (by decide) (by decide +kernel)
  · let q : Fin 6 → Fin 6 := fun i => ([0, 1, 3, 2, 4, 5] : List (Fin 6))[i.val]'(by simp)
    apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h 7 (by decide))
    decide +kernel
  · exact capacity cnt (t:=[12, 48, 17]) (by decide) false (by decide) (by decide +kernel)
  · exact capacity cnt (t:=[12, 48, 18]) (by decide) false (by decide) (by decide +kernel)
  · exact h 19 (by decide)
  · exact h 20 (by decide)
  · exact h 21 (by decide)
  · let q : Fin 6 → Fin 6 := fun i => ([1, 0, 2, 3, 4, 5] : List (Fin 6))[i.val]'(by simp)
    apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h 21 (by decide))
    decide +kernel
  · let q : Fin 6 → Fin 6 := fun i => ([0, 1, 3, 2, 4, 5] : List (Fin 6))[i.val]'(by simp)
    apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h 20 (by decide))
    decide +kernel
  · let q : Fin 6 → Fin 6 := fun i => ([0, 1, 3, 2, 4, 5] : List (Fin 6))[i.val]'(by simp)
    apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h 21 (by decide))
    decide +kernel
  · let q : Fin 6 → Fin 6 := fun i => ([1, 0, 3, 2, 4, 5] : List (Fin 6))[i.val]'(by simp)
    apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h 21 (by decide))
    decide +kernel
  · exact capacity cnt (t:=[12, 48, 33]) (by decide) false (by decide) (by decide +kernel)
  · exact capacity cnt (t:=[12, 48, 34]) (by decide) false (by decide) (by decide +kernel)
  · exact h 35 (by decide)
  · exact h 36 (by decide)
  · exact h 37 (by decide)
  · let q : Fin 6 → Fin 6 := fun i => ([1, 0, 2, 3, 4, 5] : List (Fin 6))[i.val]'(by simp)
    apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h 37 (by decide))
    decide +kernel
  · exact capacity cnt (t:=[0, 12, 39]) (by decide) false (by decide) (by decide +kernel)
  · let q : Fin 6 → Fin 6 := fun i => ([0, 1, 3, 2, 4, 5] : List (Fin 6))[i.val]'(by simp)
    apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h 36 (by decide))
    decide +kernel
  · let q : Fin 6 → Fin 6 := fun i => ([0, 1, 3, 2, 4, 5] : List (Fin 6))[i.val]'(by simp)
    apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h 37 (by decide))
    decide +kernel
  · let q : Fin 6 → Fin 6 := fun i => ([1, 0, 3, 2, 4, 5] : List (Fin 6))[i.val]'(by simp)
    apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h 37 (by decide))
    decide +kernel
  · exact capacity cnt (t:=[0, 12, 43]) (by decide) false (by decide) (by decide +kernel)
  · exact capacity cnt (t:=[0, 48, 45]) (by decide) false (by decide) (by decide +kernel)
  · exact capacity cnt (t:=[0, 48, 46]) (by decide) false (by decide) (by decide +kernel)
  · let q : Fin 6 → Fin 6 := fun i => ([0, 1, 2, 3, 4, 5] : List (Fin 6))[i.val]'(by simp)
    apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ bbase
    decide +kernel
  · exact capacity cnt (t:=[0, 12, 51]) (by decide) false (by decide) (by decide +kernel)
  · exact capacity cnt (t:=[0, 12, 53]) (by decide) false (by decide) (by decide +kernel)
  · exact capacity cnt (t:=[0, 12, 54]) (by decide) false (by decide) (by decide +kernel)
  · exact h 55 (by decide)
  · exact capacity cnt (t:=[0, 12, 57]) (by decide) false (by decide) (by decide +kernel)
  · exact capacity cnt (t:=[0, 12, 58]) (by decide) false (by decide) (by decide +kernel)
  · let q : Fin 6 → Fin 6 := fun i => ([0, 1, 3, 2, 4, 5] : List (Fin 6))[i.val]'(by simp)
    apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h 55 (by decide))
    decide +kernel
  · exact h 60 (by decide)
  · let q : Fin 6 → Fin 6 := fun i => ([0, 1, 2, 3, 4, 5] : List (Fin 6))[i.val]'(by simp)
    apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ bold
    decide +kernel
  · let q : Fin 6 → Fin 6 := fun i => ([1, 0, 2, 3, 4, 5] : List (Fin 6))[i.val]'(by simp)
    apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ bold
    decide +kernel

theorem cover1221 (b1231 : Banned 5 [0, 12, 48, 31]) (bold : Banned 5 [0, 12, 48, 61]) (h : Done [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60]) : Banned 5 [0, 12, 48, 21] := by
  apply pickExtra cnt (by decide)
  rw [show nextSlots [0, 12, 48, 21] = [3, 6, 7, 9, 10, 11, 15, 18, 19, 22, 24, 25, 26, 27, 30, 31, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 45, 46, 47, 51, 54, 55, 57, 58, 59, 60, 61, 62, 63] by decide +kernel]
  intro x hx _
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact capacity cnt (t:=[12, 48, 3]) (by decide) false (by decide) (by decide +kernel)
  · exact capacity cnt (t:=[12, 48, 6]) (by decide) false (by decide) (by decide +kernel)
  · exact h 7 (by decide)
  · exact capacity cnt (t:=[12, 48, 9]) (by decide) false (by decide) (by decide +kernel)
  · exact capacity cnt (t:=[12, 48, 10]) (by decide) false (by decide) (by decide +kernel)
  · exact h 11 (by decide)
  · exact capacity cnt (t:=[0, 48, 15]) (by decide) false (by decide) (by decide +kernel)
  · exact capacity cnt (t:=[12, 48, 18]) (by decide) false (by decide) (by decide +kernel)
  · let q : Fin 6 → Fin 6 := fun i => ([0, 1, 4, 5, 2, 3] : List (Fin 6))[i.val]'(by simp)
    apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h 7 (by decide))
    decide +kernel
  · exact h 22 (by decide)
  · exact h 24 (by decide)
  · exact h 25 (by decide)
  · exact h 26 (by decide)
  · exact capacity cnt (t:=[0, 12, 27]) (by decide) false (by decide) (by decide +kernel)
  · exact capacity cnt (t:=[0, 48, 30]) (by decide) false (by decide) (by decide +kernel)
  · let q : Fin 6 → Fin 6 := fun i => ([0, 1, 2, 3, 4, 5] : List (Fin 6))[i.val]'(by simp)
    apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ b1231
    decide +kernel
  · exact capacity cnt (t:=[12, 48, 33]) (by decide) false (by decide) (by decide +kernel)
  · exact capacity cnt (t:=[12, 48, 34]) (by decide) false (by decide) (by decide +kernel)
  · let q : Fin 6 → Fin 6 := fun i => ([0, 1, 4, 5, 2, 3] : List (Fin 6))[i.val]'(by simp)
    apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h 11 (by decide))
    decide +kernel
  · let q : Fin 6 → Fin 6 := fun i => ([0, 1, 4, 2, 5, 3] : List (Fin 6))[i.val]'(by simp)
    apply transfer (move_iso q 24 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h 24 (by decide))
    decide +kernel
  · let q : Fin 6 → Fin 6 := fun i => ([0, 1, 4, 5, 2, 3] : List (Fin 6))[i.val]'(by simp)
    apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h 25 (by decide))
    decide +kernel
  · let q : Fin 6 → Fin 6 := fun i => ([0, 1, 4, 5, 2, 3] : List (Fin 6))[i.val]'(by simp)
    apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h 26 (by decide))
    decide +kernel
  · exact capacity cnt (t:=[0, 12, 39]) (by decide) false (by decide) (by decide +kernel)
  · let q : Fin 6 → Fin 6 := fun i => ([0, 1, 2, 5, 3, 4] : List (Fin 6))[i.val]'(by simp)
    apply transfer (move_iso q 24 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ bold
    decide +kernel
  · exact h 41 (by decide)
  · exact h 42 (by decide)
  · exact capacity cnt (t:=[0, 12, 43]) (by decide) false (by decide) (by decide +kernel)
  · exact capacity cnt (t:=[0, 48, 45]) (by decide) false (by decide) (by decide +kernel)
  · exact capacity cnt (t:=[0, 48, 46]) (by decide) false (by decide) (by decide +kernel)
  · let q : Fin 6 → Fin 6 := fun i => ([0, 1, 2, 3, 5, 4] : List (Fin 6))[i.val]'(by simp)
    apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ b1231
    decide +kernel
  · exact capacity cnt (t:=[0, 12, 51]) (by decide) false (by decide) (by decide +kernel)
  · exact capacity cnt (t:=[0, 12, 54]) (by decide) false (by decide) (by decide +kernel)
  · let q : Fin 6 → Fin 6 := fun i => ([0, 1, 4, 5, 2, 3] : List (Fin 6))[i.val]'(by simp)
    apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ b1231
    decide +kernel
  · exact capacity cnt (t:=[0, 12, 57]) (by decide) false (by decide) (by decide +kernel)
  · exact capacity cnt (t:=[0, 12, 58]) (by decide) false (by decide) (by decide +kernel)
  · let q : Fin 6 → Fin 6 := fun i => ([0, 1, 4, 5, 3, 2] : List (Fin 6))[i.val]'(by simp)
    apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ b1231
    decide +kernel
  · exact h 60 (by decide)
  · let q : Fin 6 → Fin 6 := fun i => ([0, 1, 2, 3, 4, 5] : List (Fin 6))[i.val]'(by simp)
    apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ bold
    decide +kernel
  · let q : Fin 6 → Fin 6 := fun i => ([1, 0, 2, 3, 4, 5] : List (Fin 6))[i.val]'(by simp)
    apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ bold
    decide +kernel
  · exact capacity cnt (t:=[0, 12, 63]) (by decide) false (by decide) (by decide +kernel)

theorem cover127 (b1221 : Banned 5 [0, 12, 48, 21]) (b1231 : Banned 5 [0, 12, 48, 31]) (bold : Banned 5 [0, 12, 48, 61]) (h : Done [0, 12, 48, 7] [11, 19, 20]) : Banned 5 [0, 12, 48, 7] := by
  apply pickExtra cnt (by decide)
  rw [show nextSlots [0, 12, 48, 7] = [9, 10, 11, 17, 18, 19, 20, 21, 22, 24, 25, 26, 27, 29, 30, 31, 33, 34, 35, 36, 37, 38, 40, 41, 42, 43, 45, 46, 47, 51, 53, 54, 55, 57, 58, 59, 60, 61, 62, 63] by decide +kernel]
  intro x hx _
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact capacity cnt (t:=[12, 48, 9]) (by decide) false (by decide) (by decide +kernel)
  · exact capacity cnt (t:=[12, 48, 10]) (by decide) false (by decide) (by decide +kernel)
  · exact h 11 (by decide)
  · exact capacity cnt (t:=[12, 48, 17]) (by decide) false (by decide) (by decide +kernel)
  · exact capacity cnt (t:=[12, 48, 18]) (by decide) false (by decide) (by decide +kernel)
  · exact h 19 (by decide)
  · exact h 20 (by decide)
  · let q : Fin 6 → Fin 6 := fun i => ([0, 1, 2, 3, 4, 5] : List (Fin 6))[i.val]'(by simp)
    apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ b1221
    decide +kernel
  · let q : Fin 6 → Fin 6 := fun i => ([1, 0, 2, 3, 4, 5] : List (Fin 6))[i.val]'(by simp)
    apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ b1221
    decide +kernel
  · let q : Fin 6 → Fin 6 := fun i => ([0, 1, 2, 4, 3, 5] : List (Fin 6))[i.val]'(by simp)
    apply transfer (move_iso q 24 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ b1231
    decide +kernel
  · let q : Fin 6 → Fin 6 := fun i => ([0, 1, 3, 2, 4, 5] : List (Fin 6))[i.val]'(by simp)
    apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ b1221
    decide +kernel
  · let q : Fin 6 → Fin 6 := fun i => ([1, 0, 3, 2, 4, 5] : List (Fin 6))[i.val]'(by simp)
    apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ b1221
    decide +kernel
  · exact capacity cnt (t:=[0, 12, 27]) (by decide) false (by decide) (by decide +kernel)
  · exact capacity cnt (t:=[0, 48, 29]) (by decide) false (by decide) (by decide +kernel)
  · exact capacity cnt (t:=[0, 48, 30]) (by decide) false (by decide) (by decide +kernel)
  · let q : Fin 6 → Fin 6 := fun i => ([0, 1, 2, 3, 4, 5] : List (Fin 6))[i.val]'(by simp)
    apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ b1231
    decide +kernel
  · exact capacity cnt (t:=[12, 48, 33]) (by decide) false (by decide) (by decide +kernel)
  · exact capacity cnt (t:=[12, 48, 34]) (by decide) false (by decide) (by decide +kernel)
  · let q : Fin 6 → Fin 6 := fun i => ([0, 1, 2, 3, 5, 4] : List (Fin 6))[i.val]'(by simp)
    apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h 19 (by decide))
    decide +kernel
  · let q : Fin 6 → Fin 6 := fun i => ([0, 1, 2, 3, 5, 4] : List (Fin 6))[i.val]'(by simp)
    apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h 20 (by decide))
    decide +kernel
  · let q : Fin 6 → Fin 6 := fun i => ([0, 1, 2, 3, 5, 4] : List (Fin 6))[i.val]'(by simp)
    apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ b1221
    decide +kernel
  · let q : Fin 6 → Fin 6 := fun i => ([1, 0, 2, 3, 5, 4] : List (Fin 6))[i.val]'(by simp)
    apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ b1221
    decide +kernel
  · let q : Fin 6 → Fin 6 := fun i => ([0, 1, 2, 5, 3, 4] : List (Fin 6))[i.val]'(by simp)
    apply transfer (move_iso q 24 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ b1231
    decide +kernel
  · let q : Fin 6 → Fin 6 := fun i => ([0, 1, 3, 2, 5, 4] : List (Fin 6))[i.val]'(by simp)
    apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ b1221
    decide +kernel
  · let q : Fin 6 → Fin 6 := fun i => ([1, 0, 3, 2, 5, 4] : List (Fin 6))[i.val]'(by simp)
    apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ b1221
    decide +kernel
  · exact capacity cnt (t:=[0, 12, 43]) (by decide) false (by decide) (by decide +kernel)
  · exact capacity cnt (t:=[0, 48, 45]) (by decide) false (by decide) (by decide +kernel)
  · exact capacity cnt (t:=[0, 48, 46]) (by decide) false (by decide) (by decide +kernel)
  · let q : Fin 6 → Fin 6 := fun i => ([0, 1, 2, 3, 5, 4] : List (Fin 6))[i.val]'(by simp)
    apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ b1231
    decide +kernel
  · exact capacity cnt (t:=[0, 12, 51]) (by decide) false (by decide) (by decide +kernel)
  · exact capacity cnt (t:=[0, 12, 53]) (by decide) false (by decide) (by decide +kernel)
  · exact capacity cnt (t:=[0, 12, 54]) (by decide) false (by decide) (by decide +kernel)
  · let q : Fin 6 → Fin 6 := fun i => ([0, 1, 4, 5, 2, 3] : List (Fin 6))[i.val]'(by simp)
    apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ b1231
    decide +kernel
  · exact capacity cnt (t:=[0, 12, 57]) (by decide) false (by decide) (by decide +kernel)
  · exact capacity cnt (t:=[0, 12, 58]) (by decide) false (by decide) (by decide +kernel)
  · let q : Fin 6 → Fin 6 := fun i => ([0, 1, 4, 5, 3, 2] : List (Fin 6))[i.val]'(by simp)
    apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ b1231
    decide +kernel
  · let q : Fin 6 → Fin 6 := fun i => ([0, 1, 4, 5, 2, 3] : List (Fin 6))[i.val]'(by simp)
    apply transfer (move_iso q 12 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ b1231
    decide +kernel
  · let q : Fin 6 → Fin 6 := fun i => ([0, 1, 2, 3, 4, 5] : List (Fin 6))[i.val]'(by simp)
    apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ bold
    decide +kernel
  · let q : Fin 6 → Fin 6 := fun i => ([1, 0, 2, 3, 4, 5] : List (Fin 6))[i.val]'(by simp)
    apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ bold
    decide +kernel
  · exact capacity cnt (t:=[0, 12, 63]) (by decide) false (by decide) (by decide +kernel)

end FixedS
end Wedge.Fifth

namespace OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1
open Wedge Wedge.Fifth

def H1 : Prop :=
  let edge := fun x y : Fin 6 → Bool =>
    ∃ i : Fin 6, x i ≠ y i ∧ ∀ j, j ≠ i → x j = y j
  ∀ (s : Fin 52 → Bool) (q : Fin 52 → Fin 6 → Bool),
    (∀ i j, s i = s j → q i = q j → i = j) →
    (∀ i j, ((s i = s j ∧ edge (q i) (q j)) ∨ (s i ≠ s j ∧ q i = q j)) ↔
       i.val+1=j.val ∨ j.val+1=i.val) →
    ∀ a b c d e f : Nat, a+b+c+d+e+f = 46 → 2 ≤ b → 2 ≤ c → 2 ≤ d → 2 ≤ e →
    List.ofFn s = List.replicate (a+1) false ++ List.replicate (b+1) true ++ List.replicate (c+1) false ++ List.replicate (d+1) true ++ List.replicate (e+1) false ++ List.replicate (f+1) true →
  (∀ n ∈ ([0, 12, 48, 61] : List Nat), ∃ i j, s i ≠ s j ∧
    q i = (fun h => n.testBit h.val) ∧ q j = (fun h => n.testBit h.val)) → False

def H2 : Prop :=
  let edge := fun x y : Fin 6 → Bool =>
    ∃ i : Fin 6, x i ≠ y i ∧ ∀ j, j ≠ i → x j = y j
  ∀ (s : Fin 52 → Bool) (q : Fin 52 → Fin 6 → Bool),
    (∀ i j, s i = s j → q i = q j → i = j) →
    (∀ i j, ((s i = s j ∧ edge (q i) (q j)) ∨ (s i ≠ s j ∧ q i = q j)) ↔
       i.val+1=j.val ∨ j.val+1=i.val) →
    ∀ a b c d e f : Nat, a+b+c+d+e+f = 46 → 2 ≤ b → 2 ≤ c → 2 ≤ d → 2 ≤ e →
    List.ofFn s = List.replicate (a+1) false ++ List.replicate (b+1) true ++ List.replicate (c+1) false ++ List.replicate (d+1) true ++ List.replicate (e+1) false ++ List.replicate (f+1) true →
  (∀ n ∈ ([0, 12, 31, 47, 48] : List Nat), ∃ i j, s i ≠ s j ∧
    q i = (fun h => n.testBit h.val) ∧ q j = (fun h => n.testBit h.val)) → False

def H3 : Prop :=
  let edge := fun x y : Fin 6 → Bool =>
    ∃ i : Fin 6, x i ≠ y i ∧ ∀ j, j ≠ i → x j = y j
  ∀ (s : Fin 52 → Bool) (q : Fin 52 → Fin 6 → Bool),
    (∀ i j, s i = s j → q i = q j → i = j) →
    (∀ i j, ((s i = s j ∧ edge (q i) (q j)) ∨ (s i ≠ s j ∧ q i = q j)) ↔
       i.val+1=j.val ∨ j.val+1=i.val) →
    ∀ a b c d e f : Nat, a+b+c+d+e+f = 46 → 2 ≤ b → 2 ≤ c → 2 ≤ d → 2 ≤ e →
    List.ofFn s = List.replicate (a+1) false ++ List.replicate (b+1) true ++ List.replicate (c+1) false ++ List.replicate (d+1) true ++ List.replicate (e+1) false ++ List.replicate (f+1) true →
  ∀ y ∈ ([21, 31] : List Nat),
  (∀ n ∈ ([0, 12, 48, 60, y] : List Nat), ∃ i j, s i ≠ s j ∧
    q i = (fun h => n.testBit h.val) ∧ q j = (fun h => n.testBit h.val)) → False

def H4 : Prop :=
  let edge := fun x y : Fin 6 → Bool =>
    ∃ i : Fin 6, x i ≠ y i ∧ ∀ j, j ≠ i → x j = y j
  ∀ (s : Fin 52 → Bool) (q : Fin 52 → Fin 6 → Bool),
    (∀ i j, s i = s j → q i = q j → i = j) →
    (∀ i j, ((s i = s j ∧ edge (q i) (q j)) ∨ (s i ≠ s j ∧ q i = q j)) ↔
       i.val+1=j.val ∨ j.val+1=i.val) →
    ∀ a b c d e f : Nat, a+b+c+d+e+f = 46 → 2 ≤ b → 2 ≤ c → 2 ≤ d → 2 ≤ e →
    List.ofFn s = List.replicate (a+1) false ++ List.replicate (b+1) true ++ List.replicate (c+1) false ++ List.replicate (d+1) true ++ List.replicate (e+1) false ++ List.replicate (f+1) true →
  ∀ p ∈ ([(31,7),(31,19),(31,21),(31,35),(31,37),(31,55),(21,7),(21,11),(21,22),(21,25),(21,26),(21,41),(21,42),(7,11),(7,19)] : List (Nat × Nat)),
  (∀ n ∈ ([0, 12, 48, p.1, p.2] : List Nat), ∃ i j, s i ≠ s j ∧
    q i = (fun h => n.testBit h.val) ∧ q j = (fun h => n.testBit h.val)) → False

set_option maxHeartbeats 80000000 in
theorem main : H1 → H2 → H3 → H4 →
    OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1.H2 := by
  intro h61 hzh5 hsq hrem
  have done : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1.H1 := by
    refine (fun h61 hzh5 hsq hrem => ?_) h61 hzh5 hsq hrem
      intro h61 hzh5 hsq hrem s q inj adj a b c d e f sum b2 c2 d2 e2 shape _ _ _ nt _ p0 p12 p48 n hn pn
      have good : Good (fun i => (s i, q i)) :=
        ⟨fun i j eq => inj i j (congrArg Prod.fst eq) (congrArg Prod.snd eq), adj⟩
      have ntri : ¬Tri (fun i => (s i, q i)) := nt
      have cnt : jumps (List.ofFn s) = 5 := by
        rw [shape]
        simp only [List.append_assoc, jumpsRun, stepRun, lastRun]
        decide
      have b61 : Banned (s := s) 5 [0, 12, 48, 61] := fun q' g' _ has' =>
        h61 s q' (fun i j hs hq => g'.1 (Prod.ext hs hq)) g'.2 a b c d e f sum b2 c2 d2 e2 shape
          (fun x hx => (has' x hx).2)
      have bzh5 : Banned (s := s) 5 [0, 12, 31, 47, 48] := fun q' g' _ has' =>
        hzh5 s q' (fun i j hs hq => g'.1 (Prod.ext hs hq)) g'.2 a b c d e f sum b2 c2 d2 e2 shape
          (fun x hx => (has' x hx).2)
      have d31 : Done (s := s) [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] := by
        intro y hy
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
        rcases hy with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact fun q' g' _ has' => hrem s q' (fun i j hs hq => g'.1 (Prod.ext hs hq)) g'.2 a b c d e f sum b2 c2 d2 e2 shape (31, 7) (by decide) (fun x hx => (has' x (by simp at hx ⊢; tauto)).2)
        · exact fun q' g' _ has' => hrem s q' (fun i j hs hq => g'.1 (Prod.ext hs hq)) g'.2 a b c d e f sum b2 c2 d2 e2 shape (31, 19) (by decide) (fun x hx => (has' x (by simp at hx ⊢; tauto)).2)
        · exact noTri 0 12 20 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        · exact fun q' g' _ has' => hrem s q' (fun i j hs hq => g'.1 (Prod.ext hs hq)) g'.2 a b c d e f sum b2 c2 d2 e2 shape (31, 21) (by decide) (fun x hx => (has' x (by simp at hx ⊢; tauto)).2)
        · exact fun q' g' _ has' => hrem s q' (fun i j hs hq => g'.1 (Prod.ext hs hq)) g'.2 a b c d e f sum b2 c2 d2 e2 shape (31, 35) (by decide) (fun x hx => (has' x (by simp at hx ⊢; tauto)).2)
        · exact noTri 0 48 36 32 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        · exact fun q' g' _ has' => hrem s q' (fun i j hs hq => g'.1 (Prod.ext hs hq)) g'.2 a b c d e f sum b2 c2 d2 e2 shape (31, 37) (by decide) (fun x hx => (has' x (by simp at hx ⊢; tauto)).2)
        · exact fun q' g' _ has' => hrem s q' (fun i j hs hq => g'.1 (Prod.ext hs hq)) g'.2 a b c d e f sum b2 c2 d2 e2 shape (31, 55) (by decide) (fun x hx => (has' x (by simp at hx ⊢; tauto)).2)
        · exact fun q' g' _ has' => hsq s q' (fun i j hs hq => g'.1 (Prod.ext hs hq)) g'.2 a b c d e f sum b2 c2 d2 e2 shape 31 (by decide) (fun x hx => (has' x (by simp at hx ⊢; tauto)).2)
      have d21 : Done (s := s) [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] := by
        intro y hy
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
        rcases hy with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact fun q' g' _ has' => hrem s q' (fun i j hs hq => g'.1 (Prod.ext hs hq)) g'.2 a b c d e f sum b2 c2 d2 e2 shape (21, 7) (by decide) (fun x hx => (has' x (by simp at hx ⊢; tauto)).2)
        · exact fun q' g' _ has' => hrem s q' (fun i j hs hq => g'.1 (Prod.ext hs hq)) g'.2 a b c d e f sum b2 c2 d2 e2 shape (21, 11) (by decide) (fun x hx => (has' x (by simp at hx ⊢; tauto)).2)
        · exact fun q' g' _ has' => hrem s q' (fun i j hs hq => g'.1 (Prod.ext hs hq)) g'.2 a b c d e f sum b2 c2 d2 e2 shape (21, 22) (by decide) (fun x hx => (has' x (by simp at hx ⊢; tauto)).2)
        · exact noTri 0 12 24 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        · exact fun q' g' _ has' => hrem s q' (fun i j hs hq => g'.1 (Prod.ext hs hq)) g'.2 a b c d e f sum b2 c2 d2 e2 shape (21, 25) (by decide) (fun x hx => (has' x (by simp at hx ⊢; tauto)).2)
        · exact fun q' g' _ has' => hrem s q' (fun i j hs hq => g'.1 (Prod.ext hs hq)) g'.2 a b c d e f sum b2 c2 d2 e2 shape (21, 26) (by decide) (fun x hx => (has' x (by simp at hx ⊢; tauto)).2)
        · exact fun q' g' _ has' => hrem s q' (fun i j hs hq => g'.1 (Prod.ext hs hq)) g'.2 a b c d e f sum b2 c2 d2 e2 shape (21, 41) (by decide) (fun x hx => (has' x (by simp at hx ⊢; tauto)).2)
        · exact fun q' g' _ has' => hrem s q' (fun i j hs hq => g'.1 (Prod.ext hs hq)) g'.2 a b c d e f sum b2 c2 d2 e2 shape (21, 42) (by decide) (fun x hx => (has' x (by simp at hx ⊢; tauto)).2)
        · exact fun q' g' _ has' => hsq s q' (fun i j hs hq => g'.1 (Prod.ext hs hq)) g'.2 a b c d e f sum b2 c2 d2 e2 shape 21 (by decide) (fun x hx => (has' x (by simp at hx ⊢; tauto)).2)
      have d7 : Done (s := s) [0, 12, 48, 7] [11, 19, 20] := by
        intro y hy
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
        rcases hy with rfl | rfl | rfl
        · exact fun q' g' _ has' => hrem s q' (fun i j hs hq => g'.1 (Prod.ext hs hq)) g'.2 a b c d e f sum b2 c2 d2 e2 shape (7, 11) (by decide) (fun x hx => (has' x (by simp at hx ⊢; tauto)).2)
        · exact fun q' g' _ has' => hrem s q' (fun i j hs hq => g'.1 (Prod.ext hs hq)) g'.2 a b c d e f sum b2 c2 d2 e2 shape (7, 19) (by decide) (fun x hx => (has' x (by simp at hx ⊢; tauto)).2)
        · exact noTri 0 12 20 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      have b31 : Banned (s := s) 5 [0, 12, 48, 31] := cover1231 cnt bzh5 b61 d31
      have b21 : Banned (s := s) 5 [0, 12, 48, 21] := cover1221 cnt b31 b61 d21
      have b7  : Banned (s := s) 5 [0, 12, 48, 7]  := cover127  cnt b21 b31 b61 d7
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
      rcases hn with rfl | rfl | rfl | rfl
      · exact b7 q good ntri (fun x hx => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl | rfl | rfl <;> exact ⟨by decide, ‹_›⟩)
      · exact b21 q good ntri (fun x hx => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl | rfl | rfl <;> exact ⟨by decide, ‹_›⟩)
      · exact b31 q good ntri (fun x hx => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl | rfl | rfl <;> exact ⟨by decide, ‹_›⟩)
      · exact b61 q good ntri (fun x hx => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl | rfl | rfl <;> exact ⟨by decide, ‹_›⟩)
  intro s q inj adj a b c d e f sum b2 c2 d2 e2 shape port near triangle nt has p0 p12 p48 n hn pn
  by_cases sq : n = 60
  · subst n
    have normal := square5 s q inj adj a b c d e f sum b2 c2 d2 e2 shape nt p0 p12 p48 pn
    obtain ⟨q',r,g,nt',a0,a12,a48,hr,pr⟩ := Normal.donor normal
    refine done s q' (fun i j l m => g.1 (Prod.ext l m)) g.2
      a b c d e f sum b2 c2 d2 e2 shape nt' a0 a12 a48 r ?_ pr
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hr ⊢
    rcases hr with rfl|rfl <;> simp
  · refine exclude5 s q inj adj a b c d e f sum b2 c2 d2 e2 shape nt p0 p12 p48 n ?_ pn
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hn ⊢
    omega

end OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1
