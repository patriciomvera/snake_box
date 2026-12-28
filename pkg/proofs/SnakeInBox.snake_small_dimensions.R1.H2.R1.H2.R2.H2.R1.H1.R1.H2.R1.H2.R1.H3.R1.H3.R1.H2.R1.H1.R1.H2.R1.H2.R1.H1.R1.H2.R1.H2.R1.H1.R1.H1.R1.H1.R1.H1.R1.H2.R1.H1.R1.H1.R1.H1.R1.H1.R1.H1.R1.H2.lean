import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
import Mathlib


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


end Wedge
namespace Replay
def Sat (f : Nat → Bool) (m : Nat) := ∃ i, m.testBit i = true ∧ f (i/2) = (i%2 == 0)
def merge (x y k : Nat) := (x ^^^ 2^(2*k)) ||| (y ^^^ 2^(2*k+1))
theorem correct {f : Nat → Bool} {x y : Nat} (a : Sat f x) (b : Sat f y) (k : Nat) : Sat f (merge x y k) := by
  obtain ⟨i,h,e⟩ := a
  obtain ⟨j,g,d⟩ := b
  by_cases u : 2*k=i
  · by_cases v : 2*k+1=j
    · subst i j
      rw [show 2*k/2=k by omega,show 2*k%2=0 by omega] at e
      rw [show (2*k+1)/2=k by omega,show (2*k+1)%2=1 by omega] at d
      simp_all
    · exact ⟨j,by simp [merge,Nat.testBit_or,Nat.testBit_xor,v,g],d⟩
  · exact ⟨i,by simp [merge,Nat.testBit_or,Nat.testBit_xor,u,h],e⟩
def pivot (x y : Nat) := ((x &&& (y >>> 1)) &&& ((2^1004-1)/3)).log2 / 2
def combine (x y : Nat) := merge x y (pivot x y)
theorem sound {f : Nat → Bool} {x y : Nat} (a : Sat f x) (b : Sat f y) : Sat f (combine x y) :=
  correct a b _
theorem refute {f : Nat → Bool} (h : Sat f 0) : False := by
  obtain ⟨i,a,_⟩ := h
  simp at a
end Replay
namespace Replay
inductive Store where
 | tip : Nat → Store
 | fork : Store → Store → Store
def get : Store → Nat → Nat
 | .tip v, _ => v
 | .fork a b, i => if i%2 = 0 then get a (i/2) else get b (i/2)
def put : Nat → Store → Nat → Nat → Store
 | 0,_,_,x => .tip x
 | n+1,.tip v,i,x => if i%2 = 0 then .fork (put n (.tip v) (i/2) x) (.tip v) else .fork (.tip v) (put n (.tip v) (i/2) x)
 | n+1,.fork a b,i,x => if i%2 = 0 then .fork (put n a (i/2) x) b else .fork a (put n b (i/2) x)
def Good (f : Nat → Bool) (s : Store) := ∀ i, Sat f (get s i)
theorem insert {f : Nat → Bool} (n : Nat) {s : Store} (h : Good f s) (i : Nat) {x : Nat} (a : Sat f x) :
    Good f (put n s i x) := by
  induction n generalizing s i with
  | zero => intro; exact a
  | succ n ih =>
    cases s with
    | tip v =>
      have t := ih h (i/2)
      intro k
      simp only [put]
      split <;> rw [get] <;> split <;> first | exact t (k/2) | exact h 0
    | fork l r =>
      have L : Good f l := by
        intro j
        simpa [get] using h (2*j)
      have R : Good f r := by
        intro j
        have e := h (2*j+1)
        simpa [get,show (2*j+1)%2=1 by omega, show (2*j+1)/2=j by omega] using e
      intro k
      simp only [put]
      split <;> rw [get] <;> split <;> first | exact ih L (i/2) (k/2) | exact ih R (i/2) (k/2) | exact L (k/2) | exact R (k/2)
def run : Nat → Store → Nat → Nat → Store
 | 0,s,_,_ => s
 | n+1,s,i,code => run n (put 15 s i (combine (get s (code%32768)) (get s ((code/32768)%32768)))) (i+1) (code/1073741824)
theorem safe {f : Nat → Bool} (n : Nat) {s : Store} (h : Good f s) (i code : Nat) :
    Good f (run n s i code) := by
  induction n generalizing s i code with
  | zero => exact h
  | succ n ih => exact ih (insert 15 h i (sound (h _) (h _))) _ _
end Replay
namespace Replay
def Claims (f : Nat → Bool) : Store → Prop
 | .tip n => Sat f n
 | .fork a b => Claims f a ∧ Claims f b
theorem init {s : Store} {f : Nat → Bool} (h : Claims f s) : Good f s := by
  induction s with
  | tip m => exact fun _ => h
  | fork a b left right =>
    rw [Claims] at h
    intro i
    rw [get]
    split
    · exact left h.1 _
    · exact right h.2 _
theorem finish {s : Store} {f : Nat → Bool} (h : Good f s) {i : Nat} (e : get s i = 0) : False := by
  have v := h i
  rw [e] at v
  exact refute v
end Replay
namespace Replay
def readBits : Nat → Nat → Nat
 | 0,_ => 0
 | n+1,v => if v=0 then 0 else (2^(v%8192)) ||| readBits n (v/8192)
def val (a : Nat) := readBits 7128 (a/32768)
def fits (s : Store) (a : List Nat) := a.all fun n => get s (n%32768) == val n
def carry (s : Store) : List Nat → Store
 | [] => s
 | n::a => put 15 (carry s a) (n%32768) (val n)
theorem splice {f : Nat → Bool} {s : Store} (h : Good f s) {idx code n : Nat} {a : List Nat}
    (ok : fits (run n s idx code) a = true) : Good f (carry s a) := by
  have r := safe n h idx code
  unfold fits at ok
  induction a with
  | nil => exact h
  | cons b t ih =>
    simp only [List.all_cons,Bool.and_eq_true] at ok
    obtain ⟨p,q⟩ := ok
    apply insert 15 (ih q)
    rw [←eq_of_beq p]
    exact r _
end Replay
namespace Replay.Compact
def word (i c : Nat) : Nat :=
  if c%4 = 0 then i-1 + 32768*((c/4)%32768)
  else if c%4 = 1 then (c/4)%32768 + 32768*(i-1)
  else (c/4)%1073741824
def tailCode (c : Nat) := if c%4 < 2 then c/131072 else c/4294967296
def unpack : Nat → Nat → Nat → Nat
 | 0,_,_ => 0
 | n+1,i,c => word i c + 1073741824 * unpack n (i+1) (tailCode c)
theorem sound {s : Store} {f : Nat → Bool} (h : Good f s) (n i c : Nat) :
    Good f (run n s i (unpack n i c)) := safe n h i _
def pack (i a b t : Nat) : Nat :=
  if a=i-1 then 4*b+131072*t else if b=i-1 then 1+4*a+131072*t
  else 2+4*(a+32768*b)+4294967296*t
theorem round (i a b t : Nat) (ha : a < 32768) (hb : b < 32768) :
    word i (pack i a b t) = a+32768*b ∧ tailCode (pack i a b t) = t := by
  unfold pack
  split
  · unfold word tailCode
    constructor <;> (repeat' split) <;> omega
  · split <;> unfold word tailCode <;> constructor <;> (repeat' split) <;> omega
end Replay.Compact
namespace Replay.Compact

def leaf (v : Nat) : Replay.Store := .tip (Replay.readBits 40 v)

def revLow : Nat → Nat → Nat → Nat
 | 0,_,acc => acc
 | n+1,v,acc => revLow n (v/2) (2*acc+v%2)
def heapKey (i : Nat) : Nat := 2^(i.log2) + revLow (i.log2) i 0

def runHeap : Nat → Replay.Store → Nat → Nat → Replay.Store
 | 0,s,_,_ => s
 | n+1,s,i,c =>
   let w := word i c
   let a := Replay.get s (heapKey (w%32768))
   let b := Replay.get s (heapKey ((w/32768)%32768))
   runHeap n (Replay.put 15 s (heapKey i) (Replay.combine a b)) (i+1) (tailCode c)

theorem runHeap_sound {f : Nat → Bool} (n : Nat) {s : Replay.Store} (h : Replay.Good f s) (i c : Nat) :
    Replay.Good f (runHeap n s i c) := by
  induction n generalizing s i c with
  | zero => exact h
  | succ n ih => exact ih (Replay.insert 15 h (heapKey i) (Replay.sound (h _) (h _))) _ _

def run (s : Replay.Store) (i c n k : Nat) : Nat := Replay.get (runHeap n s i c) (heapKey k)
theorem run_sound (f : Nat → Bool) (s : Replay.Store) (i c n k : Nat) (h : Replay.Claims f s) :
    Replay.Sat f (run s i c n k) :=
  (runHeap_sound n (Replay.init h) i c) (heapKey k)
end Replay.Compact

namespace ReplayFast

private theorem lsb_pow2 (m : Nat) (hm : m ≠ 0) :
    ∃ j, m.testBit j = true ∧ m ^^^ (m &&& (m - 1)) = 2 ^ j := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    by_cases hodd : m % 2 = 1
    · refine ⟨0, by simp [Nat.testBit_zero, hodd], ?_⟩
      apply Nat.eq_of_testBit_eq
      intro k
      rw [Nat.testBit_xor, Nat.testBit_and, Nat.testBit_two_pow]
      cases k with
      | zero =>
        have h0 : (m - 1) % 2 = 0 := by omega
        simp [Nat.testBit_zero, hodd, h0]
      | succ k =>
        have hdiv : (m - 1) / 2 = m / 2 := by omega
        rw [Nat.testBit_succ, Nat.testBit_succ, hdiv]
        cases (m / 2).testBit k <;> simp
    · have heven : m % 2 = 0 := by omega
      have hk_pos : m / 2 ≠ 0 := by omega
      have hk_lt : m / 2 < m := by omega
      obtain ⟨j, hj_bit, hj_eq⟩ := ih (m / 2) hk_lt hk_pos
      refine ⟨j + 1, by simp [Nat.testBit_succ, hj_bit], ?_⟩
      apply Nat.eq_of_testBit_eq
      intro k
      rw [Nat.testBit_xor, Nat.testBit_and, Nat.testBit_two_pow]
      cases k with
      | zero =>
        have h0 : (m - 1) % 2 = 1 := by omega
        simp [Nat.testBit_zero, heven, h0]
      | succ k =>
        have hdiv : (m - 1) / 2 = m / 2 - 1 := by omega
        have hk_eq := congrArg (fun v => v.testBit k) hj_eq
        rw [Nat.testBit_xor, Nat.testBit_and, Nat.testBit_two_pow] at hk_eq
        rw [Nat.testBit_succ, Nat.testBit_succ, hdiv, hk_eq]
        simp

def evenMaskSmall (n : Nat) : Nat := (4 ^ n - 1) / 3

private theorem evenMaskSmall_succ (n : Nat) : evenMaskSmall (n + 1) = 1 + 4 * evenMaskSmall n := by
  have hdiv : ∀ t, 3 ∣ (4 ^ t - 1) := by
    intro t
    induction t with
    | zero => exact ⟨0, rfl⟩
    | succ k ih =>
      obtain ⟨q, hq⟩ := ih
      have hgk : 1 ≤ 4 ^ k := Nat.one_le_pow k 4 (by decide)
      refine ⟨4 * q + 1, ?_⟩
      rw [Nat.pow_succ, Nat.mul_comm]
      omega
  unfold evenMaskSmall
  have h4 : 4 ^ (n + 1) = 4 * 4 ^ n := by rw [Nat.pow_succ, Nat.mul_comm]
  have hge : 1 ≤ 4 ^ n := Nat.one_le_pow n 4 (by decide)
  obtain ⟨q, hq⟩ := hdiv n
  omega

private theorem evenMaskSmall_even (n : Nat) : ∀ k, (evenMaskSmall n).testBit k = true → k % 2 = 0 := by
  induction n with
  | zero => intro k hk; simp [evenMaskSmall] at hk
  | succ n ih =>
    intro k hk
    rw [evenMaskSmall_succ] at hk
    match k with
    | 0 => rfl
    | 1 =>
      have : (1 + 4 * evenMaskSmall n).testBit 1 = false := by
        rw [Nat.testBit_succ]
        have h1 : (1 + 4 * evenMaskSmall n) / 2 = 2 * evenMaskSmall n := by omega
        rw [h1, Nat.testBit_zero]
        have h2 : (2 * evenMaskSmall n) % 2 = 0 := by omega
        simp [h2]
      rw [this] at hk; cases hk
    | k + 2 =>
      rw [Nat.testBit_succ, Nat.testBit_succ] at hk
      have hdiv : (1 + 4 * evenMaskSmall n) / 2 / 2 = evenMaskSmall n := by omega
      rw [hdiv] at hk
      have := ih k hk
      omega

def evenMask : Nat → Nat
  | 0 => 0
  | n + 1 => evenMaskSmall 64 ||| (evenMask n <<< 128)

private theorem evenMask_even (n : Nat) : ∀ k, (evenMask n).testBit k = true → k % 2 = 0 := by
  induction n with
  | zero => intro k hk; simp [evenMask] at hk
  | succ n ih =>
    intro k hk
    rw [evenMask, Nat.testBit_or, Nat.testBit_shiftLeft, Bool.or_eq_true] at hk
    rcases hk with h1 | h2
    · exact evenMaskSmall_even 64 k h1
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at h2
      have := ih (k - 128) h2.2
      omega

private theorem or_sound {f : Nat → Bool} {x y : Nat} (a : Replay.Sat f x) : Replay.Sat f (x ||| y) := by
  obtain ⟨i, h, e⟩ := a
  exact ⟨i, by simp [Nat.testBit_or, h], e⟩

def res (mask x y : Nat) : Nat :=
  let m := (x &&& (y >>> 1)) &&& mask
  if m != 0 then
    let p := m ^^^ (m &&& (m - 1))
    (x ^^^ p) ||| (y ^^^ (p * 2))
  else
    let m2 := ((x >>> 1) &&& y) &&& mask
    if m2 != 0 then
      let p := m2 ^^^ (m2 &&& (m2 - 1))
      (y ^^^ p) ||| (x ^^^ (p * 2))
    else
      x ||| y

theorem res_sound {f : Nat → Bool} {n x y : Nat} (a : Replay.Sat f x) (b : Replay.Sat f y) :
    Replay.Sat f (res (evenMask n) x y) := by
  unfold res; dsimp only; split
  · rename_i hm
    have hm0 : ((x &&& (y >>> 1)) &&& evenMask n) ≠ 0 := by intro h; simp [h] at hm
    obtain ⟨j, hj_bit, hj_eq⟩ := lsb_pow2 _ hm0
    have hmask : (evenMask n).testBit j = true := by simp [Nat.testBit_and] at hj_bit; exact hj_bit.2
    have hev : j % 2 = 0 := evenMask_even n j hmask
    have hj2 : j = 2 * (j / 2) := by omega
    rw [hj_eq, hj2, show 2 ^ (2 * (j / 2)) * 2 = 2 ^ (2 * (j / 2) + 1) by rw [Nat.pow_succ]]
    exact Replay.correct a b (j / 2)
  · split
    · rename_i hm2
      have hm0 : (((x >>> 1) &&& y) &&& evenMask n) ≠ 0 := by intro h; simp [h] at hm2
      obtain ⟨j, hj_bit, hj_eq⟩ := lsb_pow2 _ hm0
      have hmask : (evenMask n).testBit j = true := by simp [Nat.testBit_and] at hj_bit; exact hj_bit.2
      have hev : j % 2 = 0 := evenMask_even n j hmask
      have hj2 : j = 2 * (j / 2) := by omega
      rw [hj_eq, hj2, show 2 ^ (2 * (j / 2)) * 2 = 2 ^ (2 * (j / 2) + 1) by rw [Nat.pow_succ]]
      exact Replay.correct b a (j / 2)
    · exact or_sound a

inductive Store4 where
  | tip : Nat → Store4
  | node : Store4 → Store4 → Store4 → Store4 → Store4

def get4 : Store4 → Nat → Nat
  | .tip v, _ => v
  | .node a b c d, i =>
    let r := i % 4; let q := i / 4
    if r < 2 then if r == 0 then get4 a q else get4 b q
    else if r == 2 then get4 c q else get4 d q

def put4 : Nat → Store4 → Nat → Nat → Store4
  | 0, _, _, x => .tip x
  | n + 1, .tip v, i, x =>
    let t := Store4.tip v; let r := i % 4; let q := i / 4
    if r < 2 then
      if r == 0 then .node (put4 n t q x) t t t else .node t (put4 n t q x) t t
    else
      if r == 2 then .node t t (put4 n t q x) t else .node t t t (put4 n t q x)
  | n + 1, .node a b c d, i, x =>
    let r := i % 4; let q := i / 4
    if r < 2 then
      if r == 0 then .node (put4 n a q x) b c d else .node a (put4 n b q x) c d
    else
      if r == 2 then .node a b (put4 n c q x) d else .node a b c (put4 n d q x)

def Good4 (f : Nat → Bool) (s : Store4) : Prop := ∀ i, Replay.Sat f (get4 s i)

theorem put4_sound {f : Nat → Bool} (n : Nat) {s : Store4} (h : Good4 f s) (i : Nat) {x : Nat} (hx : Replay.Sat f x) :
    Good4 f (put4 n s i x) := by
  induction n generalizing s i with
  | zero => intro _; exact hx
  | succ n ih =>
    cases s with
    | tip v =>
      have hv : Good4 f (.tip v) := h
      have t := ih hv (i / 4)
      intro k; simp only [put4]
      split <;> split <;> (rw [get4]; split <;> split <;> first | exact t (k / 4) | exact hv 0)
    | node a b c d =>
      have ha : Good4 f a := fun j => by
        have := h (4 * j); simpa [get4, show (4 * j) % 4 = 0 by omega, show (4 * j) / 4 = j by omega] using this
      have hb : Good4 f b := fun j => by
        have := h (4 * j + 1); simpa [get4, show (4 * j + 1) % 4 = 1 by omega, show (4 * j + 1) / 4 = j by omega] using this
      have hc : Good4 f c := fun j => by
        have := h (4 * j + 2); simpa [get4, show (4 * j + 2) % 4 = 2 by omega, show (4 * j + 2) / 4 = j by omega] using this
      have hd : Good4 f d := fun j => by
        have := h (4 * j + 3); simpa [get4, show (4 * j + 3) % 4 = 3 by omega, show (4 * j + 3) / 4 = j by omega] using this
      intro k; simp only [put4]
      split <;> split <;> (rw [get4]; split <;> split <;> first
        | exact ih ha (i / 4) (k / 4) | exact ih hb (i / 4) (k / 4)
        | exact ih hc (i / 4) (k / 4) | exact ih hd (i / 4) (k / 4)
        | exact ha (k / 4) | exact hb (k / 4) | exact hc (k / 4) | exact hd (k / 4))

def fromStore2 : Replay.Store → Store4
  | .tip v => .tip v
  | .fork (.tip v) (.tip w) => .node (.tip v) (.tip w) (.tip v) (.tip w)
  | .fork (.tip v) (.fork b d) => .node (.tip v) (fromStore2 b) (.tip v) (fromStore2 d)
  | .fork (.fork a c) (.tip w) => .node (fromStore2 a) (.tip w) (fromStore2 c) (.tip w)
  | .fork (.fork a c) (.fork b d) => .node (fromStore2 a) (fromStore2 b) (fromStore2 c) (fromStore2 d)

theorem get4_fromStore2 (s : Replay.Store) : ∀ i, get4 (fromStore2 s) i = Replay.get s i := by
  match s with
  | .tip v => intro i; rfl
  | .fork (.tip v) (.tip w) =>
    intro i; simp only [fromStore2, get4, Replay.get]
    by_cases h0 : i % 4 = 0
    · have : i % 2 = 0 := by omega
      simp [h0, this]
    · by_cases h1 : i % 4 = 1
      · have : i % 2 = 1 := by omega
        simp [h1, this]
      · by_cases h2 : i % 4 = 2
        · have : i % 2 = 0 := by omega
          simp [h2, this]
        · have h3 : i % 4 = 3 := by omega
          have : i % 2 = 1 := by omega
          simp [h3, this]
  | .fork (.tip v) (.fork b d) =>
    intro i; simp only [fromStore2, get4, Replay.get]
    have ihb := get4_fromStore2 b (i / 4)
    have ihd := get4_fromStore2 d (i / 4)
    by_cases h0 : i % 4 = 0
    · have : i % 2 = 0 := by omega
      simp [h0, this]
    · by_cases h1 : i % 4 = 1
      · have h2 : i % 2 = 1 := by omega
        have h3 : (i / 2) % 2 = 0 := by omega
        have h4 : (i / 2) / 2 = i / 4 := by omega
        simp [h1, h2, h3, h4, ihb]
      · by_cases h2 : i % 4 = 2
        · have : i % 2 = 0 := by omega
          simp [h2, this]
        · have h3 : i % 4 = 3 := by omega
          have h4 : i % 2 = 1 := by omega
          have h5 : (i / 2) % 2 = 1 := by omega
          have h6 : (i / 2) / 2 = i / 4 := by omega
          simp [h3, h4, h5, h6, ihd]
  | .fork (.fork a c) (.tip w) =>
    intro i; simp only [fromStore2, get4, Replay.get]
    have iha := get4_fromStore2 a (i / 4)
    have ihc := get4_fromStore2 c (i / 4)
    by_cases h0 : i % 4 = 0
    · have h2 : i % 2 = 0 := by omega
      have h3 : (i / 2) % 2 = 0 := by omega
      have h4 : (i / 2) / 2 = i / 4 := by omega
      simp [h0, h2, h3, h4, iha]
    · by_cases h1 : i % 4 = 1
      · have : i % 2 = 1 := by omega
        simp [h1, this]
      · by_cases h2 : i % 4 = 2
        · have h3 : i % 2 = 0 := by omega
          have h4 : (i / 2) % 2 = 1 := by omega
          have h5 : (i / 2) / 2 = i / 4 := by omega
          simp [h2, h3, h4, h5, ihc]
        · have h3 : i % 4 = 3 := by omega
          have : i % 2 = 1 := by omega
          simp [h3, this]
  | .fork (.fork a c) (.fork b d) =>
    intro i; simp only [fromStore2, get4, Replay.get]
    have iha := get4_fromStore2 a (i / 4)
    have ihb := get4_fromStore2 b (i / 4)
    have ihc := get4_fromStore2 c (i / 4)
    have ihd := get4_fromStore2 d (i / 4)
    by_cases h0 : i % 4 = 0
    · have h2 : i % 2 = 0 := by omega
      have h3 : (i / 2) % 2 = 0 := by omega
      have h4 : (i / 2) / 2 = i / 4 := by omega
      simp [h0, h2, h3, h4, iha]
    · by_cases h1 : i % 4 = 1
      · have h2 : i % 2 = 1 := by omega
        have h3 : (i / 2) % 2 = 0 := by omega
        have h4 : (i / 2) / 2 = i / 4 := by omega
        simp [h1, h2, h3, h4, ihb]
      · by_cases h2 : i % 4 = 2
        · have h3 : i % 2 = 0 := by omega
          have h4 : (i / 2) % 2 = 1 := by omega
          have h5 : (i / 2) / 2 = i / 4 := by omega
          simp [h2, h3, h4, h5, ihc]
        · have h3 : i % 4 = 3 := by omega
          have h4 : i % 2 = 1 := by omega
          have h5 : (i / 2) % 2 = 1 := by omega
          have h6 : (i / 2) / 2 = i / 4 := by omega
          simp [h3, h4, h5, h6, ihd]

theorem good4_fromStore2 {f : Nat → Bool} {s : Replay.Store} (h : Replay.Good f s) :
    Good4 f (fromStore2 s) := fun i => by rw [get4_fromStore2]; exact h i

inductive Prog where
  | w4 : Nat → Nat → Nat → Nat → Prog
  | seq : Prog → Prog → Prog

def stepTok (depth : Nat) (mask : Nat) (st : Store4 × Nat) (tok : Nat) : Store4 × Nat :=
  let tag := tok &&& 3
  let slot := tok >>> 2
  if tag == 0 then st
  else if tag == 1 then (st.1, get4 st.1 slot)
  else if tag == 2 then (st.1, res mask st.2 (get4 st.1 slot))
  else (put4 depth st.1 slot st.2, st.2)

def stepWord (depth : Nat) (mask : Nat) (st : Store4 × Nat) (w : Nat) : Store4 × Nat :=
  let st := stepTok depth mask st (w &&& 131071)
  let w := w >>> 17
  let st := stepTok depth mask st (w &&& 131071)
  let w := w >>> 17
  let st := stepTok depth mask st (w &&& 131071)
  stepTok depth mask st (w >>> 17)

def runProg (depth : Nat) (mask : Nat) : Store4 × Nat → Prog → Store4 × Nat
  | st, .w4 a b c d =>
    let st := stepWord depth mask st a
    let st := stepWord depth mask st b
    let st := stepWord depth mask st c
    stepWord depth mask st d
  | st, .seq p q => runProg depth mask (runProg depth mask st p) q

theorem stepTok_sound {f : Nat → Bool} (depth n : Nat) {st : Store4 × Nat}
    (hs : Good4 f st.1) (ha : Replay.Sat f st.2) (tok : Nat) :
    Good4 f (stepTok depth (evenMask n) st tok).1 ∧ Replay.Sat f (stepTok depth (evenMask n) st tok).2 := by
  unfold stepTok; dsimp only; split
  · exact ⟨hs, ha⟩
  · split
    · exact ⟨hs, hs _⟩
    · split
      · exact ⟨hs, res_sound ha (hs _)⟩
      · exact ⟨put4_sound depth hs _ ha, ha⟩

theorem stepWord_sound {f : Nat → Bool} (depth n : Nat) {st : Store4 × Nat}
    (hs : Good4 f st.1) (ha : Replay.Sat f st.2) (w : Nat) :
    Good4 f (stepWord depth (evenMask n) st w).1 ∧ Replay.Sat f (stepWord depth (evenMask n) st w).2 := by
  unfold stepWord; dsimp only
  have h1 := stepTok_sound depth n hs ha (w &&& 131071)
  have h2 := stepTok_sound depth n h1.1 h1.2 ((w >>> 17) &&& 131071)
  have h3 := stepTok_sound depth n h2.1 h2.2 (((w >>> 17) >>> 17) &&& 131071)
  exact stepTok_sound depth n h3.1 h3.2 (((w >>> 17) >>> 17) >>> 17)

theorem runProg_sound {f : Nat → Bool} (depth n : Nat) {st : Store4 × Nat}
    (hs : Good4 f st.1) (ha : Replay.Sat f st.2) (p : Prog) :
    Good4 f (runProg depth (evenMask n) st p).1 ∧ Replay.Sat f (runProg depth (evenMask n) st p).2 := by
  induction p generalizing st with
  | w4 a b c d =>
    unfold runProg; dsimp only
    have h1 := stepWord_sound depth n hs ha a
    have h2 := stepWord_sound depth n h1.1 h1.2 b
    have h3 := stepWord_sound depth n h2.1 h2.2 c
    exact stepWord_sound depth n h3.1 h3.2 d
  | seq p q ihp ihq =>
    unfold runProg
    have h1 := ihp hs ha
    exact ihq h1.1 h1.2

theorem finish_target {f : Nat → Bool} (depth n : Nat) {s : Store4} (hs : Good4 f s) (p : Prog)
    {m : Nat} (he : (runProg depth (evenMask n) (s, get4 s 0) p).2 = m) : Replay.Sat f m := by
  have h := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).2
  rw [he] at h
  exact h


-- Existing packedGroup decoder, adjusted from 60-bit words to 68-bit words, no change to Prog.
def packedGroup : Nat → Nat → Prog
  | 0, x =>
    let mask : Nat := 295147905179352825855
    .w4 (x &&& mask) ((x >>> 68) &&& mask)
      ((x >>> 136) &&& mask) (x >>> 204)
  | d + 1, x =>
    let n := 272 * 2 ^ d
    .seq (packedGroup d (x &&& ((1 <<< n) - 1))) (packedGroup d (x >>> n))

end ReplayFast


namespace CertH5
def Valid (f : Nat → Bool) (c : Nat) : Prop :=
  ∃ k, c.testBit k ∧ f (k / 2) = (k % 2 == 0)

def pos (i : Nat) := 2^(2*i)
def neg (i : Nat) := 2^(2*i+1)

theorem resolve (f : Nat → Bool) (a b i : Nat) (u : Valid f a) (v : Valid f b) :
    Valid f ((a ^^^ pos i) ||| (b ^^^ neg i)) := by
  obtain ⟨x,hx,ex⟩ := u
  obtain ⟨y,hy,ey⟩ := v
  by_cases h : 2*i=x
  · by_cases g : 2*i+1=y
    · subst x y
      rw [show 2*i/2=i by omega,show 2*i%2=0 by omega] at ex
      rw [show (2*i+1)/2=i by omega,show (2*i+1)%2=1 by omega] at ey
      simp_all
    · exact ⟨y,by simp [Nat.testBit_or,Nat.testBit_xor,neg,g,hy],ey⟩
  · exact ⟨x,by simp [Nat.testBit_or,Nat.testBit_xor,pos,h,hx],ex⟩

theorem empty (f : Nat → Bool) (h : Valid f 0) : False := by
  obtain ⟨k,hk,_⟩ := h
  simp at hk
end CertH5
namespace Q7.OrbitH5
open Wedge
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
private theorem subsetCount (s w : List Nat) (p : Nat → Bool) (ns : s.Nodup) :
    (s.filter w.contains).countP p ≤ w.countP p := by
  simp only [List.countP_eq_length_filter]
  apply List.Nodup.length_le_of_subset
    ((ns.sublist List.filter_sublist).sublist List.filter_sublist)
  intro x hx
  simp only [List.mem_filter, List.contains_iff_mem] at hx ⊢
  exact ⟨hx.1.2,hx.2⟩


set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def columns (b : Bool) := (List.range 64).filter (fun x => odd6 x == b)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def missing (w l : List Nat) := (l.filter (fun x => !w.contains x)).length

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def mult (z : Nat) := (adjacent 0 z).toNat + (adjacent 12 z).toNat + (adjacent 48 z).toNat + (adjacent 60 z).toNat
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def bad (w : List Nat) (z : Nat) : Bool :=
  if w.contains z then decide (2 ≤ mult z) else decide (mult z = 0)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def costly (w : List Nat) (z : Nat) : Bool := w.contains z && decide (3 ≤ mult z)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def allowance : Nat := 1

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
theorem charge (w l : List Nat) :
    l.countP (fun z => decide (0 < mult z)) + l.countP (bad w) + l.countP (costly w) ≤
      missing w l + (l.filter w.contains).countP (adjacent 0) +
      (l.filter w.contains).countP (adjacent 12) +
      (l.filter w.contains).countP (adjacent 48) +
      (l.filter w.contains).countP (adjacent 60) := by
  unfold missing
  induction l with
  | nil => simp
  | cons z l ih =>
    cases hz : w.contains z <;>
      simp only [List.filter_cons,hz,Bool.not_true,Bool.not_false,if_true,
        Bool.false_eq_true,if_false,List.length_cons,List.countP_cons,bad,costly,mult,
        Bool.true_and,Bool.false_and] at * <;>
      rcases Bool.eq_false_or_eq_true (adjacent 0 z) with a|a <;>
      rcases Bool.eq_false_or_eq_true (adjacent 12 z) with b|b <;>
      rcases Bool.eq_false_or_eq_true (adjacent 48 z) with c|c <;>
      rcases Bool.eq_false_or_eq_true (adjacent 60 z) with e|e <;>

      simp only [a,b,c,e,decide_eq_true_eq,Bool.toNat_true,Bool.toNat_false,ite_true,
        Bool.false_eq_true,ite_false] <;> (repeat' split) <;> omega

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def PoolCut (w : List Nat) (_ : Bool) :=
  (columns true).countP (bad w) + (columns true).countP (costly w) ≤ allowance


set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
theorem geometry {p : Path} {w d} (h : Sheet p 5 w d)
    (sub : [0, 12, 48, 60] ⊆ d) (b : Bool) : PoolCut w b := by
  have nine : missing w (columns true) ≤ 9 := by
    have a := (h.capacity.2 true).2
    rw [List.countP_eq_length_filter] at a
    unfold missing columns
    rw [List.filter_filter]
    simp only [emptyCols,cube,shade,List.filter_filter] at a
    simpa only [Bool.and_comm,show cap 5 = 9 by decide] using a
  have paid := charge w (columns true)
  have total : (columns true).countP (fun z => decide (0 < mult z)) + allowance = 17 := by decide +kernel
  have bound (x : Nat) (hx : x ∈ [0, 12, 48, 60]) :
      ((columns true).filter w.contains).countP (adjacent x) ≤ 2 :=
    Nat.le_trans (subsetCount _ _ _ (by decide)) (h.degree x (sub hx))
  have h0 := bound 0 (by decide)
  have h1 := bound 12 (by decide)
  have h2 := bound 48 (by decide)
  have h3 := bound 60 (by decide)

  unfold PoolCut
  omega
end Q7.OrbitH5

namespace CertH5
open Wedge Q7.OrbitH5
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x s : Nat) := 129+x+64*s
def digit (x s i : Nat) := 257+12*s + 2*i + (x.testBit i).toNat
def ports : List Nat := [0, 12, 31, 48, 60]
def pin (x : Nat) := ports.contains x
def goodNs (x : Nat) (ns : List Nat) : Prop :=
  ns.Nodup ∧ ∀ y ∈ ns, adjacent x y = true
instance (x ns) : Decidable (goodNs x ns) := by unfold goodNs; infer_instance

def present (f : Assignment) (x : Nat) := f (slot x 0) = true ∨ f (slot x 1) = true

def project (x : Nat) := (x-1)%64
def sheet (x : Nat) := (x-1)/64
def near (x y : Nat) : Bool :=
  if sheet x = sheet y then adjacent (project x) (project y) else project x == project y
def cycleOK (xs : List Nat) := xs ≠ [] ∧ xs.Nodup ∧
    ∀ x ∈ xs, 1 ≤ x ∧ x ≤ 128 ∧ 2 ≤ (xs.filter (near x)).length
instance (xs) : Decidable (cycleOK xs) := by unfold cycleOK; infer_instance

def eligible (x s : Nat) := x ∈ columns true ∧ s<2 ∧ mult x ≠ 1
instance (x s) : Decidable (eligible x s) := by unfold eligible; infer_instance
def satisfied (f : Assignment) (x s : Nat) :=
  if mult x = 0 then present f x else f (slot x s) ≠ true

structure Model (f : Assignment) : Prop where
  port : ∀ x s, x ∈ ports → s < 2 → f (slot x s) = true
  sep : ∀ x, x < 64 → x ∉ ports → f (slot x 0) = true → f (slot x 1) = true → False
  upper : ∀ x s ns, x < 64 → s < 2 → goodNs x ns →
    ns.length = (if pin x then 2 else 3) → f (slot x s) = true →
    (∀ y ∈ ns, f (slot y s) = true) → False
  lower : ∀ x s ns, x < 64 → s < 2 → goodNs x ns →
    ns.length = (if pin x then 6 else 5) → f (slot x s) = true →
    (f (endpoint x s) = true) ∨ ∃ y ∈ ns, f (slot y s) = true
  bit : ∀ x s i, x < 64 → s < 2 → i < 6 → f (endpoint x s) = true → f (digit x s i) = true
  conflict : ∀ k, k < 12 → f (257+2*k) = true → f (258+2*k) = true → False
  forest : ∀ xs, cycleOK xs → (∀ x ∈ xs, f x = true) → False
  unit : ∀ x s, eligible x s → allowance = 0 ∨ 3 ≤ mult x → satisfied f x s
  pair : ∀ x s y t, eligible x s → eligible y t → x ≠ y → satisfied f x s ∨ satisfied f y t

def lits (g : Nat → Nat) : List Nat → Nat
  | [] => 0
  | x::xs => g x ||| lits g xs

theorem left {f : Assignment} {a b} (h : Valid f a) : Valid f (a ||| b) := by
  obtain ⟨k,t,e⟩ := h
  exact ⟨k,by simp [Nat.testBit_or,t],e⟩
theorem right {f : Assignment} {a b} (h : Valid f b) : Valid f (a ||| b) := by
  rw [Nat.or_comm]; exact left h
theorem posOk {f : Assignment} {i} (h : f i = true) : Valid f (pos i) :=
  ⟨2*i,by simp [pos],by rw [show 2*i/2=i by omega,show 2*i%2=0 by omega];exact h⟩
theorem negOk {f : Assignment} {i} (h : f i ≠ true) : Valid f (neg i) :=
  ⟨2*i+1,by simp [neg],by rw [show (2*i+1)/2=i by omega,show (2*i+1)%2=1 by omega];exact Bool.eq_false_iff.mpr h⟩
theorem anyOk {f : Assignment} {g xs x} (mem : x ∈ xs) (h : Valid f (g x)) : Valid f (lits g xs) := by
  induction xs with
  | nil => contradiction
  | cons y ys ih =>
    rw [lits]
    rcases List.mem_cons.mp mem with rfl|m
    · exact left h
    · exact right (ih m)

namespace Model
variable {f : Assignment} (m : Model f)
include m
theorem pinC (x s : Nat) (h : x ∈ ports ∧ s < 2) : Valid f (pos (slot x s)) :=
  posOk (m.port x s h.1 h.2)
theorem sepC (x : Nat) (h : x < 64 ∧ x ∉ ports) : Valid f (neg (slot x 0) ||| neg (slot x 1)) := by
  by_cases a : f (slot x 0)
  · exact right (negOk (m.sep x h.1 h.2 a))
  exact left (negOk a)

theorem upC (x s : Nat) (ns : List Nat)
    (h : x < 64 ∧ s < 2 ∧ goodNs x ns ∧ ns.length = (if pin x then 2 else 3)) :
    Valid f (neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) := by
  by_cases a : f (slot x s)
  · apply right
    apply Classical.byContradiction
    intro no
    apply m.upper x s ns h.1 h.2.1 h.2.2.1 h.2.2.2 a
    intro y hy
    exact Classical.byContradiction (fun ne => no (anyOk (g:=fun z => neg (slot z s)) hy (negOk ne)))
  exact left (negOk a)
theorem lowC (x s : Nat) (ns : List Nat)
    (h : x < 64 ∧ s < 2 ∧ goodNs x ns ∧ ns.length = (if pin x then 6 else 5)) :
    Valid f (neg (slot x s) ||| pos (endpoint x s) |||
      lits (fun y => pos (slot y s)) ns) := by
  by_cases a : f (slot x s)
  · rcases m.lower x s ns h.1 h.2.1 h.2.2.1 h.2.2.2 a with b|⟨y,hy,b⟩
    · exact left (right (posOk b))
    · exact right (anyOk (g:=fun z => pos (slot z s)) hy (posOk b))
  exact left (left (negOk a))
theorem bitC (x s i : Nat) (h : x < 64 ∧ s < 2 ∧ i < 6) : Valid f (neg (endpoint x s) ||| pos (digit x s i)) := by
  by_cases a : f (endpoint x s)
  · exact right (posOk (m.bit x s i h.1 h.2.1 h.2.2 a))
  exact left (negOk a)
theorem conC (k : Nat) (h : k < 12) : Valid f (neg (257+2*k) ||| neg (258+2*k)) := by
  by_cases a : f (257+2*k)
  · exact right (negOk (m.conflict k h a))
  exact left (negOk a)
def both (x : Nat) := pos (slot x 0) ||| pos (slot x 1)
theorem cycleC (xs : List Nat) (h : cycleOK xs) : Valid f (lits neg xs) := by
  apply Classical.byContradiction
  intro no
  apply m.forest xs h
  intro x hx
  exact Classical.byContradiction (fun ne => no (anyOk (g:=neg) hx (negOk ne)))
def atom (x s : Nat) := if mult x = 0 then both x else neg (slot x s)
omit m in
theorem atomOk (x s : Nat) (h : satisfied f x s) : Valid f (atom x s) := by
  unfold satisfied at h
  unfold atom
  split
  · rename_i z
    rw [if_pos z] at h
    exact h.elim (fun a => left (posOk a)) (fun a => right (posOk a))
  · rename_i z
    rw [if_neg z] at h
    exact negOk h
theorem unitC (x s : Nat) (h : eligible x s ∧ (allowance = 0 ∨ 3 ≤ mult x)) :
    Valid f (atom x s) := atomOk _ _ (m.unit x s h.1 h.2)
theorem pairC (x s y t : Nat) (h : eligible x s ∧ eligible y t ∧ x ≠ y) :
    Valid f (atom x s ||| atom y t) := by
  rcases m.pair x s y t h.1 h.2.1 h.2.2 with a|a
  · exact left (atomOk _ _ a)
  · exact right (atomOk _ _ a)
end Model
end CertH5
open Wedge
namespace Q7.OrbitH5
open Wedge CertH5
set_option maxHeartbeats 1500000 in
set_option maxRecDepth 4096 in
def layer (p : Path) (i : Fin 52) : Nat := if (p i).1 = (p 0).1 then 0 else 1
set_option maxHeartbeats 1500000 in
set_option maxRecDepth 4096 in
def Seen (p : Path) (x s : Nat) := ∃ i, col p i = x ∧ layer p i = s
set_option maxHeartbeats 1500000 in
set_option maxRecDepth 4096 in
def EndAt (p : Path) (x : Nat) := col p 0 = x ∨ col p 51 = x

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 4096 in
structure Physical (t : List Nat) (p : Path) : Prop where
  ord : Good p
  sh : Wedge.Sheet p 5 t ports
  ne : (p 0).1 ≠ (p 51).1
  dbl : ∀ x ∈ ports, Double p x

variable {p : Path} {t : List Nat}

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 4096 in
theorem layer_eq (p : Path) (i j : Fin 52) : layer p i = layer p j ↔ (p i).1 = (p j).1 := by
  unfold layer
  cases (p i).1 <;> cases (p j).1 <;> cases (p 0).1 <;> decide

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 4096 in
theorem layer_lt (p : Path) (i : Fin 52) : layer p i < 2 := by unfold layer; split <;> decide

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 4096 in
theorem col_lt (p : Path) (i : Fin 52) : col p i < 64 := pack_lt (p i).2
set_option maxHeartbeats 1500000 in
set_option maxRecDepth 4096 in
theorem Physical.both (h : Physical t p) (x s : Nat) (hx : x ∈ ports) (hs : s < 2) :
    Seen p x s := by
  obtain ⟨i,j,_,a,b,c⟩ := h.dbl x hx
  have ne := mt (layer_eq p i j).mp c
  have := layer_lt p i
  have := layer_lt p j
  by_cases g : layer p i = s
  · exact ⟨i,a,g⟩
  exact ⟨j,b,by omega⟩

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 4096 in
theorem Physical.sameCol (h : Physical t p) (i j : Fin 52) (eq : col p i = col p j) (ne : i ≠ j) :
    col p i ∈ ports := by
  have dif : (p i).1 ≠ (p j).1 := fun e => ne (h.ord.1 (Prod.ext e (pack_injective eq)))

  have a : i.val+1=j.val ∨ j.val+1=i.val := (h.ord.2 i j).mp (Or.inr ⟨dif,pack_injective eq⟩)
  apply (h.sh.ports _).mpr
  rcases a with a|a
  · exact ⟨i,j,a,rfl,eq.symm,dif⟩
  · exact ⟨j,i,a,eq.symm,rfl,Ne.symm dif⟩


set_option maxHeartbeats 1500000 in
set_option maxRecDepth 4096 in
theorem Physical.endLayer (h : Physical t p) : layer p 51 = 1 := by
  unfold layer; exact if_neg (Ne.symm h.ne)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 4096 in
def endCol (p : Path) (s : Nat) := if s=0 then col p 0 else col p 51

open scoped Classical
set_option maxHeartbeats 1500000 in
set_option maxRecDepth 4096 in
noncomputable def assign (p : Path) (n : Nat) : Bool := by
  classical
  exact decide (if n ≤ 128 then Seen p ((n-1)%64) ((n-1)/64)
                else if n ≤ 256 then endCol p ((n-129)/64) = (n-129)%64
                else ∃ s i, s < 2 ∧ i < 6 ∧ digit (endCol p s) s i = n)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 4096 in
theorem cell {x s : Nat} (hx : x < 64) (hs : s < 2) :
    assign p (slot x s) = true ↔ Seen p x s := by
  unfold assign slot
  rw [decide_eq_true_eq,if_pos (by omega),show (1+x+64*s-1)%64 = x by omega,
    show (1+x+64*s-1)/64 = s by omega]


set_option maxHeartbeats 1500000 in
set_option maxRecDepth 4096 in
theorem atEnd {x s : Nat} (hx : x < 64) (hs : s < 2) :
    assign p (endpoint x s) = true ↔ endCol p s = x := by
  unfold assign endpoint
  rw [decide_eq_true_eq,if_neg (by omega),if_pos (by omega),
    show (129+x+64*s-129)/64=s by omega,show (129+x+64*s-129)%64=x by omega]

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 4096 in
theorem bits {x s i : Nat} (hx : x < 64) (hs : s < 2) (hi : i < 6)
    (a : assign p (endpoint x s) = true) : assign p (digit x s i) = true := by
  have lo : 256 < digit x s i := by unfold digit; omega
  unfold assign
  rw [decide_eq_true_eq,if_neg (by omega),if_neg (by omega)]
  exact ⟨s,i,hs,hi,by rw [(atEnd hx hs).mp a]⟩

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 4096 in
theorem Physical.conflict (h : Physical t p) (k : Nat) (_ : k < 12)
    (a : assign p (257+2*k) = true) (b : assign p (258+2*k) = true) : False := by
  unfold assign at a b
  rw [decide_eq_true_eq,if_neg (by omega),if_neg (by omega)] at a b
  obtain ⟨s,i,hs,hi,dx⟩ := a
  obtain ⟨u,j,hu,hj,dy⟩ := b
  unfold digit at dx dy
  have eq : s = u ∧ i = j := by
    cases bx : (endCol p s).testBit i <;> cases byy : (endCol p u).testBit j <;>
      simp only [bx,byy,Bool.toNat_false,Bool.toNat_true] at dx dy <;> omega
  rw [eq.1,eq.2] at dx
  omega

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 4096 in
theorem Physical.present_iff (h : Physical t p) {x : Nat} (hx : x<64) :
    present (assign p) x ↔ x ∈ t := by
  rw [present, cell hx (by decide),cell hx (by decide), h.sh.seen]
  constructor
  · rintro (⟨i,e,_⟩ | ⟨i,e,_⟩) <;> exact ⟨i,e⟩
  · rintro ⟨i,e⟩
    have := layer_lt p i
    by_cases a : layer p i = 0
    · exact Or.inl ⟨i,e,a⟩
    · exact Or.inr ⟨i,e,by omega⟩
end Q7.OrbitH5
namespace Q7.OrbitH5
open Wedge
open Wedge CertH5
variable {p : Path} {t : List Nat}

set_option maxHeartbeats 1000000 in
theorem adjBound {x y : Nat} (bx : x < 64) (a : adjacent x y) : y < 64 := by
  have all : ∀ i : Fin 64, [1,2,4,8,16,32].all
      (fun k => decide ((i.val ^^^ k) < 64)) = true := by decide
  have g := List.all_eq_true.mp (all ⟨x,bx⟩) (x ^^^ y) (List.contains_iff_mem.mp a)
  simp [← Nat.xor_assoc] at g
  exact g

set_option maxHeartbeats 1000000 in
theorem sixCap {x : Nat} {ys : List Nat} (nd : ys.Nodup) (ad : ∀ y ∈ ys, adjacent x y) :
    ys.length ≤ 6 := by
  apply List.Nodup.length_le_of_subset nd (l₂:=[1,2,4,8,16,32].map (fun z => x ^^^ z))
  intro y hy
  exact List.mem_map.mpr ⟨x ^^^ y,List.contains_iff_mem.mp (ad y hy),
    by rw [← Nat.xor_assoc,Nat.xor_self,Nat.zero_xor]⟩

set_option maxHeartbeats 1000000 in
theorem Physical.upper (h : Physical t p) (x s : Nat) (ns : List Nat)
    (bx : x<64) (bs : s<2) (n : goodNs x ns) (sz : ns.length = if pin x then 2 else 3)
    (a : assign p (slot x s)) (all : ∀ y ∈ ns, assign p (slot y s) = true) : False := by
  obtain ⟨i,ci,li⟩ := (cell bx bs).mp a
  let l : Fin 52 := ⟨i.val-1,by omega⟩
  let r : Fin 52 := ⟨(i.val+1)%52,by omega⟩
  have close : ∀ j : Fin 52, (i.val+1=j.val ∨ j.val+1=i.val) →
      col p j ∈ [col p l,col p r] := by
    intro j e
    rcases e with e|e
    · have g : j=r := Fin.ext (by simp [r,Nat.mod_eq_of_lt (show i.val+1<52 by omega)]; omega)
      simp [g]
    · have g : j=l := Fin.ext (by simp [l]; omega)
      simp [g]
  have sub : ns ⊆ [col p l,col p r] := by
    intro y hy
    have adj := n.2 y hy
    obtain ⟨j,cj,lj⟩ := (cell (adjBound bx adj) bs).mp (all y hy)
    rw [← ci,← cj] at adj
    rw [← cj]
    exact close j ((h.ord.2 i j).mp (Or.inl ⟨(layer_eq p i j).mp (li.trans lj.symm),
      (adj_pack _ _).mp adj⟩))
  split at sz
  · rename_i hit
    have hp : x ∈ ports := List.contains_iff_mem.mp hit
    have xx : x ∉ ns := by
      intro hx
      have ad := n.2 x hx
      rw [adjacent,Nat.xor_self] at ad; contradiction
    have ox : x ∈ [col p l,col p r] := by
      obtain ⟨j,cj,lj⟩ := h.both x (1-s) hp (by omega)
      have dif : (p i).1 ≠ (p j).1 := by
        intro e
        have := (layer_eq p i j).mpr e
        omega
      rw [← cj]
      exact close j ((h.ord.2 i j).mp (Or.inr ⟨dif,pack_injective (ci.trans cj.symm)⟩))
    have b := (List.nodup_cons.mpr ⟨xx,n.1⟩).length_le_of_subset (List.cons_subset.mpr ⟨ox,sub⟩)
    simp [sz] at b
  · have b := n.1.length_le_of_subset sub
    simp [sz] at b

set_option maxHeartbeats 1000000 in
theorem Physical.lower (h : Physical t p) (x s : Nat) (ns : List Nat)
    (bx : x<64) (bs : s<2) (n : goodNs x ns) (sz : ns.length = if pin x then 6 else 5)
    (a : assign p (slot x s)) :
    assign p (endpoint x s) = true ∨ ∃ y ∈ ns, assign p (slot y s) = true := by
  obtain ⟨i,ci,li⟩ := (cell bx bs).mp a
  by_cases lo : i = 0
  · subst i
    exact Or.inl ((atEnd bx bs).mpr (by rw [←li]; simpa [layer,endCol] using ci))
  by_cases hi : i = 51
  · subst i
    exact Or.inl ((atEnd bx bs).mpr (by rw [←li,h.endLayer]; simpa [endCol] using ci))
  right
  let l : Fin 52 := ⟨i.val-1,by omega⟩
  let r : Fin 52 := ⟨i.val+1,by omega⟩
  have le : l.val+1=i.val := by simp [l]; omega
  have re : i.val+1=r.val := rfl
  have lr : col p l ≠ col p r := by
    intro eq
    have := Wedge.close h.ord eq
    omega
  apply Classical.byContradiction
  intro no
  have near : ∀ j : Fin 52, i.val+1=j.val ∨ j.val+1=i.val →
      (col p j = x ∧ x ∈ ports) ∨ (adjacent x (col p j) = true ∧ col p j ∉ ns) := by
    intro j ij
    rcases (h.ord.2 i j).mpr ij with ⟨sl,adj⟩|⟨dif,eq⟩
    · right
      refine ⟨ci ▸ (adj_pack _ _).mpr adj,?_⟩
      intro mem
      exact no ⟨_,mem,(cell (col_lt p j) bs).mpr ⟨j,rfl,((layer_eq p i j).mpr sl).symm.trans li⟩⟩
    · have same : col p i = col p j := congrArg pack eq
      exact Or.inl ⟨same.symm.trans ci,ci ▸ h.sameCol i j same (by omega)⟩
  have six : ∀ y, adjacent x y → y ∉ ns → ns.length ≤ 5 := by
    intro y ad ny
    have b := sixCap (x:=x) (List.nodup_cons.mpr ⟨ny,n.1⟩) (by
      intro z hz
      rcases List.mem_cons.mp hz with rfl|m
      · exact ad
      exact n.2 _ m)
    simp at b
    omega
  have u := near l (Or.inr le)
  have v := near r (Or.inl re)
  simp only [pin,List.contains_iff_mem] at sz
  rcases u with ⟨u,hp⟩|⟨u,nu⟩ <;> rcases v with ⟨v,hq⟩|⟨v,nv⟩
  · exact lr (u.trans v.symm)
  · rw [if_pos hp] at sz; have := six _ v nv; omega
  · rw [if_pos hq] at sz; have := six _ u nu; omega
  · have nd : (col p l :: col p r :: ns).Nodup :=
      List.nodup_cons.mpr ⟨by simp [lr,nu],List.nodup_cons.mpr ⟨nv,n.1⟩⟩
    have b := sixCap (x:=x) nd (by
      intro z hz
      simp only [List.mem_cons] at hz
      rcases hz with rfl|rfl|m
      · exact u
      · exact v
      exact n.2 _ m)
    simp at b
    split at sz <;> omega
end Q7.OrbitH5
namespace Q7.OrbitH5
open Wedge
open Wedge CertH5
variable {p : Path} {t : List Nat}

set_option maxHeartbeats 1000000 in
theorem Physical.forest (h : Physical t p) (xs : List Nat) (ok : cycleOK xs)
    (all : ∀ x ∈ xs, assign p x = true) : False := by
  have slotEq (x : Nat) (hx : x ∈ xs) : slot (project x) (sheet x) = x := by
    have := ok.2.2 x hx
    unfold slot project sheet
    omega
  have seen (x : Nat) (hx : x ∈ xs) : Seen p (project x) (sheet x) := by
    have := ok.2.2 x hx
    apply (cell (by unfold project; omega) (by unfold sheet; omega)).mp
    rw [slotEq x hx]; exact all x hx
  have earlier (n : Nat) : ∀ i : Fin 52, i.val < n → ∀ x ∈ xs,
      col p i = project x → layer p i = sheet x → False := by
    induction n with
    | zero => intros; omega
    | succ n ih =>
      intro i hi x hx ci li
      let r : Fin 52 := ⟨(i.val+1)%52,by omega⟩
      have sub : xs.filter (near x) ⊆ [slot (col p r) (layer p r)] := by
        intro y hy
        obtain ⟨mem,edge⟩ := List.mem_filter.mp hy
        obtain ⟨j,cj,lj⟩ := seen y mem
        have close : i.val+1=j.val ∨ j.val+1=i.val := by
          apply (h.ord.2 i j).mp
          unfold CertH5.near at edge
          rw [← ci,← cj,← li,← lj] at edge
          split at edge
          · rename_i eq
            exact Or.inl ⟨(layer_eq p i j).mp eq,(adj_pack _ _).mp edge⟩
          · rename_i ne
            exact Or.inr ⟨mt (layer_eq p i j).mpr ne,pack_injective (beq_iff_eq.mp edge)⟩
        rcases close with f|f
        · have jr : j = r := Fin.ext (by simp [r,Nat.mod_eq_of_lt (show i.val+1<52 by omega)];omega)
          subst j
          rw [cj,lj,slotEq y mem]
          exact List.mem_cons_self
        · exact (ih j (by omega) y mem cj lj).elim
      have b := List.Nodup.length_le_of_subset (ok.2.1.sublist List.filter_sublist) sub
      have a := (ok.2.2 x hx).2.2
      simp only [List.length_cons,List.length_nil] at b
      omega
  obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil xs ok.1
  obtain ⟨i,ci,li⟩ := seen x hx
  exact earlier 52 i i.isLt x hx ci li

set_option maxHeartbeats 1000000 in
theorem Physical.failure (h : Physical t p) (x s : Nat) (hx : eligible x s)
    (no : ¬satisfied (assign p) x s) : bad t x := by
  have bx := List.mem_range.mp (List.mem_filter.mp hx.1).1
  have cond := hx.2.2
  unfold satisfied at no
  by_cases z : mult x = 0
  · rw [if_pos z] at no
    have nw := mt (h.present_iff bx).mpr no
    simp [bad,nw,z]
  · rw [if_neg z] at no
    have yes := Classical.byContradiction no
    have hit : present (assign p) x := by
      have := hx.2.1
      rcases (show s=0 ∨ s=1 by omega) with rfl|rfl
      · exact Or.inl yes
      · exact Or.inr yes
    simp [bad,(h.present_iff bx).mp hit,show 2 ≤ mult x by omega]

set_option maxHeartbeats 1000000 in
theorem Physical.model (h : Physical t p) (cut : ∀ b, PoolCut t b) :
    Model (assign p) := by
  refine ⟨?_,?_,h.upper,h.lower,fun _ _ _ => bits,h.conflict,h.forest,?_,?_⟩
  · intro x s hx hs
    have bx : x<64 := by
      simp [ports] at hx;omega
    exact (cell bx hs).mpr (h.both x s hx hs)
  · intro x bx out a b
    obtain ⟨i,ci,li⟩ := (cell bx (by decide)).mp a
    obtain ⟨j,cj,lj⟩ := (cell bx (by decide)).mp b
    apply out
    rw [← ci]
    exact h.sameCol i j (ci.trans cj.symm) (by intro e; subst j;omega)
  · intro x s hx free
    apply Classical.byContradiction
    intro no
    have cap := cut true
    unfold PoolCut at cap
    have b := h.failure x s hx no
    have pay := List.countP_pos_iff.mpr ⟨x,hx.1,b⟩
    have one : allowance ≤ 1 := by decide
    have expensive : 3 ≤ mult x := by omega
    have occ : t.contains x = true := by
      unfold bad at b
      split at b
      · assumption
      simp at b
      omega
    have e : costly t x := by rw [costly,occ]; simp [expensive]
    have more := List.countP_pos_iff.mpr ⟨x,hx.1,e⟩
    omega
  · intro x s y u hx hy ne
    by_cases a : satisfied (assign p) x s
    · exact Or.inl a
    right
    apply Classical.byContradiction
    intro no
    have cap := cut true
    unfold PoolCut at cap
    have one : allowance ≤ 1 := by decide
    have sub : [x,y] ⊆ (columns true).filter (bad t) := by
      intro v hv
      rcases List.mem_cons.mp hv with rfl | hv
      · exact List.mem_filter.mpr ⟨hx.1,h.failure _ _ hx a⟩
      rw [List.mem_singleton.mp hv]
      exact List.mem_filter.mpr ⟨hy.1,h.failure _ _ hy no⟩
    have m := List.Nodup.length_le_of_subset (by simp [ne]) sub
    rw [List.countP_eq_length_filter] at cap
    simp only [List.length_cons,List.length_nil] at m
    omega
end Q7.OrbitH5

namespace CertH5.Sinz
open Wedge Q7.OrbitH5 CertH5
def badCols : List Nat := [3, 5, 6, 9, 10, 17, 18, 20, 24, 33, 34, 36, 39, 40, 43, 45, 46, 51, 53, 54, 57, 58]
def kCap : Nat := 5
def holeVar (i : Nat) : Nat := 281 + i
def sVar (i j : Nat) : Nat := 303 + 5 * i + j
def multE1 (z : Nat) : Nat := (adjacent 31 z).toNat

theorem chargeE1 (w l : List Nat) :
    l.countP (fun z => decide (0 < multE1 z)) +
    l.countP (fun z => !w.contains z && decide (multE1 z = 0)) ≤
      missing w l + (l.filter w.contains).countP (adjacent 31) := by
  unfold missing
  induction l with
  | nil => simp
  | cons z l ih =>
    cases hz : w.contains z <;>
      simp only [List.filter_cons,hz,Bool.not_true,Bool.not_false,if_true,
        Bool.false_eq_true,if_false,List.length_cons,List.countP_cons,multE1,
        Bool.true_and,Bool.false_and] at * <;>
      rcases Bool.eq_false_or_eq_true (adjacent 31 z) with a|a <;>
      simp only [a,decide_eq_true_eq,Bool.toNat_true,Bool.toNat_false,ite_true,
        Bool.false_eq_true,ite_false,
        if_pos (by decide : (0 : Nat) < 1),
        if_neg (by decide : ¬ (0 : Nat) < 0),
        if_pos (by decide : (0 : Nat) = 0),
        if_neg (by decide : ¬ (1 : Nat) = 0)] <;> omega

theorem badCols_bound {p : Path} {w d} (h : Sheet p 5 w d) (hp0 : 31 ∈ d) :
    badCols.countP (fun x => !w.contains x) ≤ kCap := by
  have nine : missing w (columns false) ≤ 9 := by
    have a := (h.capacity.2 false).2
    rw [List.countP_eq_length_filter] at a
    unfold missing columns; rw [List.filter_filter]
    simp only [emptyCols,cube,shade,List.filter_filter] at a
    simpa only [Bool.and_comm,show cap 5 = 9 by decide] using a
  have paid := chargeE1 w (columns false)
  have cov : (columns false).countP (fun z => decide (0 < multE1 z)) = 6 := by decide +kernel
  have deg : ((columns false).filter w.contains).countP (adjacent 31) ≤ 2 :=
    Nat.le_trans (Wedge.subsetCount _ _ _ (by decide)) (h.degree 31 hp0)
  have sub : badCols.filter (fun x => !w.contains x) ⊆
      (columns false).filter (fun z => !w.contains z && decide (multE1 z = 0)) := by
    intro x hx
    simp only [List.mem_filter, Bool.and_eq_true] at hx ⊢
    have hm : x ∈ columns false ∧ multE1 x = 0 := by
      have : ∀ y ∈ badCols, y ∈ columns false ∧ multE1 y = 0 := by decide
      exact this x hx.1
    exact ⟨hm.1, hx.2, decide_eq_true hm.2⟩
  have nd : (badCols.filter (fun x => !w.contains x)).Nodup :=
    (show badCols.Nodup by decide).sublist List.filter_sublist
  have le1 := List.Nodup.length_le_of_subset nd sub
  rw [← List.countP_eq_length_filter, ← List.countP_eq_length_filter] at le1
  unfold kCap; omega

def prefCount (w : List Nat) (i : Nat) : Nat :=
  (badCols.take (i + 1)).countP (fun x => !w.contains x)

theorem prefCount_succ (w : List Nat) (i : Nat) (hi : i + 1 < badCols.length) :
    prefCount w (i + 1) = prefCount w i + (if !w.contains (badCols.getD (i + 1) 0) then 1 else 0) := by
  unfold prefCount
  rw [List.take_succ_eq_append_getElem hi, List.countP_append, List.countP_singleton]
  have hg : badCols.getD (i + 1) 0 = badCols[i + 1] := by simp [List.getD_eq_getElem?_getD, hi]
  rw [hg]

theorem prefCount_le_total (w : List Nat) (i : Nat) :
    prefCount w i ≤ badCols.countP (fun x => !w.contains x) := by
  unfold prefCount
  have hsub := (List.take_sublist (i + 1) badCols).filter (fun x => !w.contains x)
  simpa only [List.countP_eq_length_filter] using hsub.length_le

noncomputable def extAssign (p : Path) (w : List Nat) (n : Nat) : Bool :=
  if n ≤ 280 then assign p n
  else if n < 303 then !w.contains (badCols.getD (n - 281) 0)
  else decide (((n - 303) % 5) + 1 ≤ prefCount w ((n - 303) / 5))

theorem ext_hole (p : Path) (w : List Nat) (i : Nat) (hi : i < 22) :
    extAssign p w (holeVar i) = !w.contains (badCols.getD i 0) := by
  unfold extAssign holeVar; rw [if_neg (by omega), if_pos (by omega), show 281 + i - 281 = i by omega]

theorem ext_s (p : Path) (w : List Nat) (i j : Nat) (hj : j < 5) :
    extAssign p w (sVar i j) = decide (j + 1 ≤ prefCount w i) := by
  unfold extAssign sVar
  rw [if_neg (by omega), if_neg (by omega)]
  have h1 : (303 + 5 * i + j - 303) % 5 = j := by omega
  have h2 : (303 + 5 * i + j - 303) / 5 = i := by omega
  rw [h1, h2]

structure SinzModel (p : Path) (w : List Nat) : Prop where
  ph : Physical w p
  bound : badCols.countP (fun x => !w.contains x) ≤ kCap

namespace SinzModel
variable {p : Path} {w : List Nat} (sz : SinzModel p w)
include sz

set_option maxRecDepth 32768 in
theorem lift {c : Nat} (hlt : c < 2 ^ 562) (hc : Valid (assign p) c) :
    Valid (extAssign p w) c := by
  obtain ⟨k, tk, ek⟩ := hc
  have hk : k < 562 := by
    by_contra hge
    have h1 : 2 ^ 562 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) (by omega)
    have h2 : c.testBit k = false := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hlt h1)
    exact Bool.noConfusion (h2.symm.trans tk)
  refine ⟨k, tk, ?_⟩
  unfold extAssign; rw [if_pos (by omega)]; exact ek

theorem holeEC (i : Nat) (hi : i < 22) :
    Valid (extAssign p w) (pos (slot (badCols.getD i 0) 0) ||| pos (slot (badCols.getD i 0) 1) ||| pos (holeVar i)) := by
  by_cases hw : w.contains (badCols.getD i 0) = true
  · have hlt : badCols.getD i 0 < 64 := by
      have : ∀ idx < 22, badCols.getD idx 0 < 64 := by decide
      exact this i hi
    have hpr : present (assign p) (badCols.getD i 0) :=
      (sz.ph.present_iff hlt).mpr (List.contains_iff_mem.mp hw)
    rcases hpr with h0 | h1
    · apply left; apply left; apply posOk; unfold extAssign slot; rw [if_pos (by omega)]; exact h0
    · apply left; apply right; apply posOk; unfold extAssign slot; rw [if_pos (by omega)]; exact h1
  · apply right; apply posOk; rw [ext_hole p w i hi]
    rcases Bool.eq_false_or_eq_true (w.contains (badCols.getD i 0)) with ht | hf
    · exact (hw ht).elim
    · simp only [hf, Bool.not_false]

theorem scInitC : Valid (extAssign p w) (neg (holeVar 0) ||| pos (sVar 0 0)) := by
  by_cases h0 : (!w.contains (badCols.getD 0 0)) = true
  · apply right; apply posOk; rw [ext_s p w 0 0 (by decide)]
    have hp : prefCount w 0 = 1 := by
      unfold prefCount
      rw [show badCols.take (0 + 1) = [badCols.getD 0 0] by decide, List.countP_singleton]
      simp only [h0, if_true]
    simp [hp]
  · apply left; apply negOk; rw [ext_hole p w 0 (by decide)]; exact h0

theorem scZeroC (j : Nat) (hj : 1 ≤ j ∧ j < 5) : Valid (extAssign p w) (neg (sVar 0 j)) := by
  apply negOk; rw [ext_s p w 0 j hj.2]
  have hp : prefCount w 0 ≤ 1 := by
    unfold prefCount
    rw [show badCols.take (0 + 1) = [badCols.getD 0 0] by decide, List.countP_singleton]
    split <;> omega
  simp; omega

theorem scStep1C (i : Nat) (hi : 1 ≤ i ∧ i < 21) :
    Valid (extAssign p w) (neg (holeVar i) ||| pos (sVar i 0)) := by
  by_cases hb : (!w.contains (badCols.getD i 0)) = true
  · apply right; apply posOk; rw [ext_s p w i 0 (by decide)]
    have hs := prefCount_succ w (i - 1) (by simp [badCols]; omega)
    rw [show i - 1 + 1 = i by omega, hb, if_pos rfl] at hs
    simp; omega
  · apply left; apply negOk; rw [ext_hole p w i (by omega)]; exact hb

theorem scPropC (i j : Nat) (h : 1 ≤ i ∧ i < 21 ∧ j < 5) :
    Valid (extAssign p w) (neg (sVar (i - 1) j) ||| pos (sVar i j)) := by
  by_cases hs : j + 1 ≤ prefCount w (i - 1)
  · apply right; apply posOk; rw [ext_s p w i j h.2.2]
    have hsucc := prefCount_succ w (i - 1) (by simp [badCols]; omega)
    rw [show i - 1 + 1 = i by omega] at hsucc
    simp; omega
  · apply left; apply negOk; rw [ext_s p w (i - 1) j h.2.2]; simp [hs]

theorem scIncC (i j : Nat) (h : 1 ≤ i ∧ i < 21 ∧ 1 ≤ j ∧ j < 5) :
    Valid (extAssign p w) (neg (holeVar i) ||| neg (sVar (i - 1) (j - 1)) ||| pos (sVar i j)) := by
  by_cases hb : (!w.contains (badCols.getD i 0)) = true
  · by_cases hs : j ≤ prefCount w (i - 1)
    · apply right; apply posOk; rw [ext_s p w i j h.2.2.2]
      have hsucc := prefCount_succ w (i - 1) (by simp [badCols]; omega)
      rw [show i - 1 + 1 = i by omega, hb, if_pos rfl] at hsucc
      simp; omega
    · apply left; apply right; apply negOk; rw [ext_s p w (i - 1) (j - 1) (by omega)]
      rw [show j - 1 + 1 = j by omega]; simp [hs]
  · apply left; apply left; apply negOk; rw [ext_hole p w i (by omega)]; exact hb

theorem scCapC (i : Nat) (hi : 1 ≤ i ∧ i < 22) :
    Valid (extAssign p w) (neg (holeVar i) ||| neg (sVar (i - 1) 4)) := by
  by_cases hb : (!w.contains (badCols.getD i 0)) = true
  · apply right; apply negOk; rw [ext_s p w (i - 1) 4 (by decide)]
    have hsucc := prefCount_succ w (i - 1) (by simp [badCols]; omega)
    rw [show i - 1 + 1 = i by omega, hb, if_pos rfl] at hsucc
    have hle := (prefCount_le_total w i).trans sz.bound
    unfold kCap at hle; simp; omega
  · apply left; apply negOk; rw [ext_hole p w i (by omega)]; exact hb
end SinzModel
end CertH5.Sinz


namespace C5Format
theorem layer0_iff (s : Fin 52 → Bool) (q : Fin 52 → Fin 6 → Bool) (i : Fin 52) :
    Q7.OrbitH5.layer (fun t => (s t, q t)) i = 0 ↔ (s i == s 0) = true := by
  cases hi : s i <;> cases h0 : s 0 <;> simp [Q7.OrbitH5.layer, hi, h0]
theorem layer1_iff (s : Fin 52 → Bool) (q : Fin 52 → Fin 6 → Bool) (i : Fin 52) :
    Q7.OrbitH5.layer (fun t => (s t, q t)) i = 1 ↔ (s i == s 0) = false := by
  cases hi : s i <;> cases h0 : s 0 <;> simp [Q7.OrbitH5.layer, hi, h0]
end C5Format

namespace C5SharedInput
def rootMap (g : Nat → Nat) : Replay.Store → Replay.Store
  | .tip i => .tip (g i)
  | .fork l r => .fork (rootMap g l) (rootMap g r)

theorem rootMap_claims {f : Nat → Bool} {bank : Replay.Store}
    (h : Replay.Good f bank) (s : Replay.Store) :
    Replay.Claims f (rootMap (Replay.get bank) s) := by
  induction s with
  | tip i => exact h i
  | fork a b ha hb => exact ⟨ha, hb⟩

def unpackIndex : Nat → Nat → Replay.Store × Nat
  | 0, _ => (.tip 0, 0)
  | d+1, x =>
    if x % 2 = 0 then (.tip ((x >>> 1) &&& 32767), x >>> 16)
    else
      let a := unpackIndex d (x >>> 1)
      let b := unpackIndex d a.2
      (.fork a.1 b.1, b.2)
end C5SharedInput


namespace Packed33Bank.R0

def H1 : Prop :=
let edge := fun x y : Fin 6 → Bool =>
    ∃ i : Fin 6, x i ≠ y i ∧ ∀ j, j ≠ i → x j = y j
  ∀ (s : Fin 52 → Bool) (q : Fin 52 → Fin 6 → Bool),
    (∀ i j, s i = s j → q i = q j → i = j) →
    (∀ i j, ((s i = s j ∧ edge (q i) (q j)) ∨ (s i ≠ s j ∧ q i = q j)) ↔
       i.val+1=j.val ∨ j.val+1=i.val) →
    ∀ a b c d e f : Nat, a+b+c+d+e+f = 46 → 2 ≤ b → 2 ≤ c → 2 ≤ d → 2 ≤ e →
    List.ofFn s = List.replicate (a+1) false ++ List.replicate (b+1) true ++ List.replicate (c+1) false ++ List.replicate (d+1) true ++ List.replicate (e+1) false ++ List.replicate (f+1) true →
  (∀ n ∈ ([0,12,48,60,31]:List Nat), ∃ i j, s i ≠ s j ∧
     q i = (fun h => n.testBit h.val) ∧ q j = (fun h => n.testBit h.val)) → ((∃ i, q i = (fun h : Fin 6 => (55 : Nat).testBit h.val) ∧ s i = s 0) ↔ True) →
((∃ i, q i = (fun h : Fin 6 => (47 : Nat).testBit h.val) ∧ s i = s 0) ↔ False) →
  (∀ z ∈ ([(59,false,true),(59,true,false),(25,true,true),(0,false,true),(60,true,true),(12,false,true),(41,false,true),(54,true,false),(31,true,true),(31,false,true),(55,true,true),(7,false,true),(41,true,false),(25,false,false),(38,true,true),(44,true,false),(21,true,false),(19,false,true),(38,false,false)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

def H2 : Prop :=
let edge := fun x y : Fin 6 → Bool =>
    ∃ i : Fin 6, x i ≠ y i ∧ ∀ j, j ≠ i → x j = y j
  ∀ (s : Fin 52 → Bool) (q : Fin 52 → Fin 6 → Bool),
    (∀ i j, s i = s j → q i = q j → i = j) →
    (∀ i j, ((s i = s j ∧ edge (q i) (q j)) ∨ (s i ≠ s j ∧ q i = q j)) ↔
       i.val+1=j.val ∨ j.val+1=i.val) →
    ∀ a b c d e f : Nat, a+b+c+d+e+f = 46 → 2 ≤ b → 2 ≤ c → 2 ≤ d → 2 ≤ e →
    List.ofFn s = List.replicate (a+1) false ++ List.replicate (b+1) true ++ List.replicate (c+1) false ++ List.replicate (d+1) true ++ List.replicate (e+1) false ++ List.replicate (f+1) true →
  (∀ n ∈ ([0,12,48,60,31]:List Nat), ∃ i j, s i ≠ s j ∧
     q i = (fun h => n.testBit h.val) ∧ q j = (fun h => n.testBit h.val)) → ((∃ i, q i = (fun h : Fin 6 => (55 : Nat).testBit h.val) ∧ s i = s 0) ↔ True) →
((∃ i, q i = (fun h : Fin 6 => (47 : Nat).testBit h.val) ∧ s i = s 0) ↔ False) →
  (∀ z ∈ ([(59,false,false),(59,true,false),(25,true,true),(0,false,true),(60,true,true),(12,false,true),(41,false,true),(54,true,false),(31,true,true),(31,false,true),(55,true,true),(7,false,true),(41,true,false),(25,false,false),(38,true,true),(44,true,false),(21,true,false),(19,false,true),(38,false,false)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

theorem main : H1 → H2 → OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
  intro A B s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 jall
  by_cases en : ∃ i, q i = (fun h : Fin 6 => (59 : Nat).testBit h.val) ∧ (s i == s 0) = false
  · exact A s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 (fun z hz => by
      rcases List.mem_cons.mp hz with rfl | hmem
      · exact ⟨fun _ => rfl, fun _ => en⟩
      · exact jall z hmem)
  · exact B s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 (fun z hz => by
      rcases List.mem_cons.mp hz with rfl | hmem
      · exact ⟨fun h => False.elim (en h), fun h => by cases h⟩
      · exact jall z hmem)

end Packed33Bank.R0

namespace Packed33Bank.Shared0
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def bank : Replay.Store :=
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 469803011)) (.fork (leaf 1275109379) (.fork (leaf 2348851203) (leaf 738254851)))) (.fork (.fork (leaf 1275125763) (leaf 2348867587)) (.fork (leaf 1275158531) (.fork (leaf 2348900355) (leaf 4496384003))))) (.fork (.fork (.fork (leaf 2348965891) (leaf 4496449539)) (.fork (leaf 4496580611) (.fork (leaf 638797008801739530532833755139) (leaf 9060786307)))) (.fork (.fork (leaf 9329221763) (.fork (leaf 9866092675) (leaf 10939834499))) (.fork (leaf 13087318147) (.fork (leaf 9329238147) (leaf 9866109059)))))) (.fork (.fork (.fork (.fork (leaf 10939850883) (leaf 13087334531)) (.fork (leaf 9866141827) (.fork (leaf 10939883651) (leaf 13087367299)))) (.fork (.fork (leaf 10939949187) (.fork (leaf 13087432835) (leaf 13087563907))) (.fork (leaf 955748349207967563039883952259) (.fork (leaf 1089541) (leaf 7147429601283))))) (.fork (.fork (.fork (leaf 11545476112387) (leaf 20341569134595)) (.fork (leaf 37933755179011) (.fork (leaf 11545744547843) (leaf 20341837570051)))) (.fork (.fork (leaf 20342374440963) (.fork (leaf 37934560485379) (leaf 37935634227203))) (.fork (leaf 78582687194285503361908741) (.fork (leaf 81923079708803) (leaf 90719172731011))))))) (.fork (.fork (.fork (.fork (.fork (leaf 90719709601923) (leaf 108311895646339)) (.fork (leaf 108312969388163) (.fork (leaf 117273036364967636236304517) (leaf 1105927)))) (.fork (.fork (leaf 8246941245443) (leaf 12644987756547)) (.fork (leaf 21441080778755) (.fork (leaf 39033266823171) (leaf 12645390409731))))) (.fork (.fork (.fork (leaf 21441483431939) (leaf 39033669476355)) (.fork (leaf 21442020302851) (.fork (leaf 39034206347267) (leaf 39035280089091)))) (.fork (.fork (leaf 79187223900077411688054791) (.fork (leaf 78624276406403) (leaf 83022322917507))) (.fork (leaf 83022725570691) (.fork (leaf 91818818592899) (leaf 91819355463811)))))) (.fork (.fork (.fork (.fork (leaf 109411541508227) (leaf 109412615250051)) (.fork (leaf 117877573070759544562450567) (.fork (leaf 1122313) (leaf 13745036271623)))) (.fork (.fork (leaf 40133315338247) (.fork (leaf 22541666164743) (leaf 40133852209159))) (.fork (leaf 40134925950983) (.fork (leaf 13745036271621) (leaf 40133315338245))))) (.fork (.fork (.fork (leaf 22541666164741) (leaf 40133852209157)) (.fork (leaf 40134925950981) (.fork (leaf 40133852274697) (leaf 40134926016521)))) (.fork (.fork (leaf 40134926082057) (.fork (leaf 79790579942186610048679940) (leaf 79791760605864921497911300))) (.fork (leaf 84122371432583) (.fork (leaf 92918464454791) (leaf 110510650499207)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 92919001325703) (leaf 110512261111943)) (.fork (leaf 84122371432581) (.fork (leaf 92918464454789) (leaf 110510650499205)))) (.fork (.fork (leaf 92919001325701) (leaf 110512261111941)) (.fork (leaf 92919001391241) (.fork (leaf 110511187435657) (leaf 110512261177481))))) (.fork (.fork (.fork (leaf 110512261243017) (leaf 1138699)) (.fork (leaf 14844279480323) (.fork (leaf 14844413698051) (leaf 23641312026627)))) (.fork (.fork (leaf 41233498071043) (.fork (leaf 85221614641283) (leaf 85221748859011))) (.fork (leaf 94018647187587) (.fork (leaf 111610833232003) (leaf 1155085)))))) (.fork (.fork (.fork (.fork (leaf 15944059559941) (leaf 42332338626565)) (.fork (leaf 42333143965709) (.fork (leaf 42333143932933) (leaf 80999653353768227677749252)))) (.fork (.fork (leaf 86321394720901) (.fork (leaf 95117487743109) (leaf 112709673787525))) (.fork (leaf 95118293082253) (.fork (leaf 112710479126669) (leaf 112711552868493))))) (.fork (.fork (.fork (leaf 112710479093893) (leaf 112711552966797)) (.fork (leaf 119691183188135269071143044) (.fork (leaf 1171471) (leaf 17043571204103)))) (.fork (.fork (leaf 43431850270727) (.fork (leaf 43432789811215) (leaf 43433863553039))) (.fork (leaf 43432789794823) (.fork (leaf 43433863536647) (leaf 43433863667727))))))) (.fork (.fork (.fork (.fork (.fork (leaf 81604190059559036492267526) (leaf 87420906365063)) (.fork (leaf 96216999387271) (.fork (leaf 96217938927759) (leaf 120295719893927177397289094)))) (.fork (.fork (leaf 1187857) (leaf 82209907429036952849072136)) (.fork (leaf 82209907429036952849055752) (.fork (leaf 79724190736521) (leaf 114908697059469))))) (.fork (.fork (.fork (leaf 114908697059465) (leaf 114908697043081)) (.fork (leaf 120899075936032527735685256) (.fork (leaf 120900256527653245146988680) (leaf 120900256599710839184916616)))) (.fork (.fork (leaf 120900256599719085723467916) (.fork (leaf 120900256599719085723467912) (leaf 120900256599719085723451528))) (.fork (leaf 1204243) (.fork (leaf 14844816416771) (leaf 14844950634499)))))) (.fork (.fork (.fork (.fork (leaf 28039358603267) (leaf 45631544647683)) (.fork (leaf 85222151577731) (.fork (leaf 85222285795459) (leaf 116008879808643)))) (.fork (.fork (leaf 1220629) (.fork (leaf 15944596496389) (leaf 29139004497941))) (.fork (leaf 29138736029701) (.fork (leaf 29139004465157) (leaf 86321931657349))))) (.fork (.fork (.fork (leaf 117108525703317) (leaf 117108257235077)) (.fork (leaf 117108525670533) (.fork (leaf 122108149311589196837830788) (leaf 1237015)))) (.fork (.fork (leaf 17044108140551) (.fork (leaf 30238650343447) (leaf 47830836387863))) (.fork (leaf 30238247673863) (.fork (leaf 47830433718279) (leaf 47832447000599))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 84023517546408279781031942) (leaf 87421443301511)) (.fork (leaf 100615985504407) (.fork (leaf 118208171548823) (leaf 100615582834823)))) (.fork (.fork (leaf 118207768879239) (leaf 118209782161559)) (.fork (leaf 118208171532423) (.fork (leaf 118209782210711) (leaf 118209782145159))))) (.fork (.fork (.fork (leaf 122712686017380005652349062) (leaf 122713866609000723063652486)) (.fork (leaf 122713866717087114120544390) (.fork (leaf 122713866717090412655427718) (leaf 1253401)))) (.fork (.fork (leaf 18143619751945) (.fork (leaf 48929945329673) (leaf 48930482233353))) (.fork (leaf 84626873552489231146975240) (.fork (leaf 84628054144109948558278664) (leaf 84628054252200188107210772)))))) (.fork (.fork (.fork (.fork (leaf 84628054252196339615170568) (leaf 84628054252200188107210760)) (.fork (leaf 84628054252200188107194376) (.fork (leaf 123317222723171364021371016) (leaf 123318403422882320981606548)))) (.fork (.fork (leaf 123318403422882320981606536) (.fork (leaf 123318403422882320981590152) (leaf 26))) (.fork (leaf 1946378259) (.fork (leaf 1946378251) (leaf 2080595987))))) (.fork (.fork (.fork (leaf 2080595979) (leaf 3959676955)) (.fork (leaf 1812094987) (.fork (leaf 3959644179) (leaf 3959644171)))) (.fork (.fork (leaf 698225385127853240133640929290) (.fork (leaf 10671595675) (leaf 12550660251))) (.fork (leaf 10403078283) (.fork (leaf 12550627475) (leaf 14698111123))))))) (.fork (.fork (.fork (.fork (.fork (leaf 12550627467) (leaf 14698111115)) (.fork (leaf 14698373275) (.fork (leaf 1015176725534081272640691126410) (leaf 1286173)))) (.fork (.fork (leaf 18143888236557) (leaf 51129505521691)) (.fork (leaf 15944730714125) (.fork (leaf 33537051025429) (leaf 51129237069845))))) (.fork (.fork (.fork (leaf 33537051025421) (leaf 51129237069837)) (.fork (leaf 51131384569883) (.fork (leaf 85837127663781805736230924) (leaf 86322065875085)))) (.fork (.fork (leaf 103914386186389) (.fork (leaf 121506572230805) (leaf 103914386186381))) (.fork (leaf 121506572230797) (.fork (leaf 121508719730843) (leaf 124527476834463938610626700)))))) (.fork (.fork (.fork (.fork (leaf 1302559) (leaf 52229017165851)) (.fork (leaf 17044242358287) (.fork (leaf 34636696870935) (leaf 52228882915343)))) (.fork (.fork (leaf 52231030431771) (.fork (leaf 86441664369572614550765582) (leaf 87421577519247))) (.fork (leaf 105014032031895) (.fork (leaf 122606218076311) (leaf 105014032031887))))) (.fork (.fork (.fork (leaf 122606218076303) (leaf 122608365592731)) (.fork (leaf 125132013540254747425161358) (.fork (leaf 35736342749209) (leaf 35736342749201)))) (.fork (.fork (leaf 35736342732825) (.fork (leaf 35736342732817) (leaf 35736342700049))) (.fork (leaf 106113677910169) (.fork (leaf 106113677910161) (leaf 123708011454623)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 106113677893785) (leaf 106113677893777)) (.fork (leaf 123708011454621) (.fork (leaf 106113677861009) (leaf 123708011454617)))) (.fork (.fork (leaf 123708011454609) (leaf 1335331)) (.fork (leaf 54428308889603) (.fork (leaf 54428443107331) (leaf 54428711542787))))) (.fork (.fork (.fork (leaf 54429248413699) (leaf 124805644050563)) (.fork (leaf 124805778268291) (.fork (leaf 124806046703747) (leaf 124806583574659)))) (.fork (.fork (leaf 1351717) (.fork (leaf 29139809902597) (leaf 55528894308389))) (.fork (leaf 55528088969221) (.fork (leaf 55528894275589) (leaf 88255274378863047984037892)))))) (.fork (.fork (.fork (.fork (leaf 95119098552453) (leaf 125905692598437)) (.fork (leaf 125905424130181) (.fork (leaf 126945623585576176900653188) (leaf 1368103)))) (.fork (.fork (leaf 25841275035655) (.fork (leaf 56628003282983) (leaf 30239321546759))) (.fork (leaf 56628540153895) (.fork (leaf 56627600613383) (leaf 30239724199943))))) (.fork (.fork (.fork (leaf 56628540203047) (leaf 56628003266567)) (.fork (leaf 56628540137479) (.fork (leaf 88859811084653856798556166) (leaf 88859811120682653817520134)))) (.fork (.fork (leaf 88859811120685952352403462) (.fork (leaf 100617059377319) (leaf 96218610196615))) (.fork (leaf 127005338443943) (.fork (leaf 100616656707719) (leaf 127005875314855))))))) (.fork (.fork (.fork (.fork (.fork (leaf 127004935774343) (leaf 127005875298439)) (.fork (leaf 127550160291368085226799238) (.fork (leaf 1384489) (leaf 89462576903014139050622984)))) (.fork (.fork (leaf 89464347826477860678582280) (.fork (leaf 89464347826477860678565896) (leaf 101716168335525))) (.fork (leaf 92919941079177) (.fork (leaf 128104447402149) (leaf 101716168319113))))) (.fork (.fork (.fork (leaf 128152926073696271925018760) (leaf 128154696997159993552978084)) (.fork (leaf 128154696961127348041973896) (.fork (leaf 128154696997156145060937864) (leaf 128154696997159993552978056)))) (.fork (.fork (leaf 128154696997159993552961672) (.fork (leaf 90068884532266470469812234) (leaf 128759233702948603344208010))) (.fork (leaf 128759233702949702855835786) (.fork (leaf 103915460059301) (leaf 95119232770189)))))) (.fork (.fork (.fork (.fork (leaf 103915460059277) (leaf 103915460010125)) (.fork (leaf 129361999467265690067828876) (.fork (leaf 129363770408741611182047396) (leaf 129363770354696766184784012)))) (.fork (.fork (leaf 129363770408741611182047372) (.fork (leaf 129363770408741611181998220) (leaf 1433647))) (.fork (leaf 91276186993368266130636814) (.fork (leaf 91277957943850287122169894) (leaf 91277957880799342247591950))))) (.fork (.fork (.fork (leaf 91277957943850287122169870) (leaf 91277957943850287122137102)) (.fork (leaf 105015105904783) (.fork (leaf 105015105872015) (leaf 131404458745999)))) (.fork (.fork (leaf 129966536164050399005032590) (.fork (leaf 129968307114532419996565670) (leaf 129968307051481475121987726))) (.fork (leaf 129968307114532419996565646) (.fork (leaf 129968307114532419996532878) (leaf 1450033)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 62126769446959) (leaf 62126769446953)) (.fork (leaf 62126769446929) (.fork (leaf 106114751783081) (leaf 106114751783057)))) (.fork (.fork (leaf 106114751766697) (leaf 106114751766673)) (.fork (leaf 106114751733905) (.fork (leaf 92487031319406406267060242) (leaf 131177380490087439629828242))))) (.fork (.fork (.fork (leaf 64325524299827) (leaf 29140480991253)) (.fork (leaf 64324987412501) (.fork (leaf 93089501971846011145191444) (leaf 93091568025198314593337380)))) (.fork (.fork (leaf 93091568025198314593337364) (.fork (leaf 93091568007182266614972436) (leaf 93091568025196665124454420))) (.fork (leaf 93091568025198314593222676) (.fork (leaf 1499191) (leaf 34638307680279)))))) (.fork (.fork (.fork (.fork (leaf 65424633258007) (leaf 34638307581975)) (.fork (leaf 93694038668630720082395158) (.fork (leaf 93696104730989123407855654) (leaf 93696104730989123407855638)))) (.fork (.fork (leaf 93696104730989123407757334) (.fork (leaf 135802505322663) (leaf 135801968320663))) (.fork (leaf 132384387839312852956790934) (.fork (leaf 132386453901671256282251430) (leaf 132386453901671256282251414))))) (.fork (.fork (.fork (leaf 132386453874649108426571926) (leaf 132386453901671256282153110)) (.fork (leaf 1515577) (.fork (leaf 35737953558581) (leaf 35737953558553)))) (.fork (.fork (leaf 35737953542185) (.fork (leaf 35737953542169) (leaf 35737953443865))) (.fork (leaf 106115288604825) (.fork (leaf 136902151184553) (leaf 136902151184537))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1531963) (leaf 67624059232283)) (.fork (leaf 67624193450011) (.fork (leaf 67623924949019) (leaf 67623924883483)))) (.fork (.fork (leaf 138001394393243) (leaf 138001528610971)) (.fork (leaf 138001260044443) (.fork (leaf 1548349) (leaf 35738221977629))))) (.fork (.fork (.fork (leaf 68723839311925) (leaf 68723839311901)) (.fork (leaf 106115557073053) (.fork (leaf 139101174472877) (leaf 139101174472861)))) (.fork (.fork (leaf 134200063987519584241811612) (.fork (leaf 1564735) (leaf 35738356211759))) (.fork (leaf 35738356211743) (.fork (leaf 69823350956087) (leaf 35738356146207)))))) (.fork (.fork (.fork (.fork (leaf 69823350956079) (leaf 69823350956063)) (.fork (leaf 96114251522628260181950494) (.fork (leaf 106115691372719) (leaf 106115691372703)))) (.fork (.fork (leaf 140200686117047) (.fork (leaf 106115691307167) (leaf 140200686117039))) (.fork (leaf 140200686117023) (.fork (leaf 134804600693310393056346270) (leaf 4362592317))))) (.fork (.fork (.fork (leaf 4362592313) (leaf 4362592305)) (.fork (leaf 4362592289) (.fork (leaf 8657575999) (leaf 4362575929)))) (.fork (.fork (leaf 4362575921) (.fork (leaf 4362575905) (leaf 8657575997))) (.fork (leaf 4362543153) (.fork (leaf 4362543137) (leaf 8657575993)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4362477601) (leaf 8657575985)) (.fork (leaf 8657575969) (.fork (leaf 792320313167227029817276104736) (leaf 12953575613)))) (.fork (.fork (leaf 12953575609) (leaf 12953575585)) (.fork (leaf 17248559295) (.fork (leaf 12953559225) (leaf 12953559201))))) (.fork (.fork (.fork (leaf 17248559293) (leaf 12953526449)) (.fork (leaf 12953526433) (.fork (leaf 17248559289) (leaf 12953460897)))) (.fork (.fork (leaf 17248559281) (.fork (leaf 17248559265) (leaf 1109271653573455062324326301856))) (.fork (leaf 1597507) (.fork (leaf 54430456635395) (leaf 54430590853123)))))) (.fork (.fork (.fork (.fork (leaf 54430859288579) (leaf 124807791796355)) (.fork (leaf 124807926014083) (.fork (leaf 124808194449539) (leaf 124808731320451)))) (.fork (.fork (leaf 1613893) (.fork (leaf 55530505183301) (leaf 42336097181701))) (.fork (leaf 55530236715013) (.fork (leaf 55530505150469) (leaf 97926681115943859833552900))))) (.fork (.fork (.fork (leaf 117111747322053) (leaf 125907840344261)) (.fork (leaf 112713432342661) (.fork (leaf 125908377215173) (leaf 117111478853765)))) (.fork (.fork (leaf 125907571875973) (.fork (leaf 125908377247941) (leaf 117111747289221))) (.fork (leaf 136617030250594996665729156) (.fork (leaf 47834058006599) (leaf 56630151028807))))))) (.fork (.fork (.fork (.fork (.fork (leaf 43435608825863) (leaf 56630687899719)) (.fork (leaf 47833655336967) (.fork (leaf 56629748359175) (leaf 56630687948871)))) (.fork (.fork (leaf 47834057990151) (leaf 98531217821732469624815622)) (.fork (leaf 127008023060679) (.fork (leaf 118210990497927) (leaf 127007083520135))))) (.fork (.fork (.fork (leaf 137221566992417901101244610) (leaf 137221566956385805480247430)) (.fork (leaf 137221566992417901034094726) (.fork (leaf 1646665) (leaf 48933166964805)))) (.fork (.fork (leaf 40136939708425) (.fork (leaf 57730333745223) (leaf 48933166964745))) (.fork (leaf 57730333745221) (.fork (leaf 48933166948361) (leaf 57729259970569)))))) (.fork (.fork (.fork (.fork (leaf 48933703852041) (leaf 57729796874249)) (.fork (leaf 99135754527527676485877828) (.fork (leaf 99135164195684672269221896) (leaf 99135754491495030974873608)))) (.fork (.fork (leaf 99135754527523827993837576) (.fork (leaf 99135754527527676485877768) (leaf 99135754527527676485861384))) (.fork (leaf 137826103698209809360273604) (.fork (leaf 137825513366366805143617672) (leaf 137826103662177163849269384))))) (.fork (.fork (.fork (leaf 137826103698209809360273544) (leaf 137826103698209809360257160)) (.fork (leaf 99740291233316286277107722) (.fork (leaf 138430640403999518663131274) (leaf 1679437)))) (.fork (.fork (leaf 51132458688581) (.fork (leaf 59928551710789) (leaf 59929625469003))) (.fork (leaf 59928551710733) (.fork (leaf 59928551661581) (leaf 100344827939109294114947140))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 100344237589254090412032012) (leaf 100344827885064449117683724)) (.fork (leaf 100344827939109294114947084) (.fork (leaf 100344827939109294114897932) (leaf 130306155323589)))) (.fork (.fork (leaf 130306155323533) (leaf 130306960629957)) (.fork (leaf 139035177109791426989342916) (.fork (leaf 139034586759936223286427788) (leaf 139035177109791426989342860))))) (.fork (.fork (.fork (leaf 139035177109789777520525452) (leaf 52232104534087)) (.fork (leaf 43435743043599) (.fork (leaf 100949364644900102929465414) (leaf 100949364581849158054887438)))) (.fork (.fork (leaf 100949364644900102929465358) (.fork (leaf 100949364644900102929432590) (leaf 1712209))) (.fork (leaf 62127843434573) (.fork (leaf 62127843434569) (leaf 62127843434513)))))) (.fork (.fork (.fork (.fork (leaf 62127843418185) (leaf 62127843385361)) (.fork (leaf 123709085556937) (.fork (leaf 114912724066449) (leaf 123709085556881)))) (.fork (.fork (leaf 123709085524113) (.fork (leaf 140244250521373594172883144) (leaf 102158438020455122562727954))) (.fork (leaf 140848787191138354948751506) (.fork (leaf 134705007206611) (leaf 121510330785941))))) (.fork (.fork (.fork (leaf 119311307415701) (leaf 134705007206549)) (.fork (leaf 134704470204565) (.fork (leaf 141453323896930263275028676) (leaf 141452438435198677238186132)))) (.fork (.fork (leaf 141453323896930263275028628) (.fork (leaf 141453323878914215296663700) (leaf 141453323896930263274913940))) (.fork (leaf 1761367) (.fork (leaf 65427317923927) (leaf 103367511432038939215151174))))))) (.fork (.fork (.fork (.fork (.fork (leaf 103366625961301253300994070) (leaf 103367511405016791359471638)) (.fork (leaf 103367511432038389123694614) (.fork (leaf 135804653068499) (leaf 122609976631447)))) (.fork (.fork (leaf 135804116164807) (leaf 135804116164759)) (.fork (leaf 142057860602721072089546950) (.fork (leaf 142056975131983386175389846) (leaf 142057860602721072089546902))))) (.fork (.fork (.fork (leaf 142057860575698924233867414) (leaf 142057860602721072089448598)) (.fork (leaf 1777753) (.fork (leaf 48934106505241) (leaf 103972048137830297584173128)))) (.fork (.fork (leaf 103972048137830297584173080) (.fork (leaf 123709622509781) (leaf 136903762043093))) (.fork (leaf 136904298930391) (.fork (leaf 136903762043081) (leaf 136903762043033)))))) (.fork (.fork (.fork (.fork (leaf 123709622493385) (leaf 136904298930389)) (.fork (leaf 123709622493337) (.fork (leaf 136903762026697) (leaf 119311307448473)))) (.fork (.fork (leaf 136903762026649) (.fork (leaf 136904298930377) (leaf 123709622395033))) (.fork (leaf 136904298930329) (.fork (leaf 136903761928345) (leaf 138003542139035))))) (.fork (.fork (.fork (leaf 138003676356763) (leaf 138003407855771)) (.fork (leaf 138003407790235) (.fork (leaf 1810525) (leaf 68725718491165)))) (.fork (.fork (leaf 105181121531399715726983196) (.fork (leaf 123709890928845) (leaf 139103322218709))) (.fork (leaf 123709890928797) (.fork (leaf 139103322218701) (leaf 123709890863261)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 139103322218653) (leaf 139103053717709)) (.fork (leaf 121510330736797) (.fork (leaf 139103053717661) (leaf 139103053652125)))) (.fork (.fork (leaf 1826911) (leaf 69825364418639)) (.fork (leaf 52232641437727) (.fork (leaf 69825364418591) (leaf 69825364353055))))) (.fork (.fork (.fork (leaf 105785658228184424664186910) (leaf 140202833862871)) (.fork (leaf 123710025162911) (.fork (leaf 140202833862815) (leaf 140202699579551)))) (.fork (.fork (leaf 144476007394360208863641758) (.fork (leaf 123710025212113) (leaf 145080544100153216969933008))) (.fork (leaf 145079400388508748315492512) (.fork (leaf 145080544100153216969932960) (leaf 145080544100153216969867424)))))) (.fork (.fork (.fork (.fork (leaf 145080544100153216701431968) (leaf 145080544100152117189804192)) (.fork (leaf 98) (.fork (leaf 226) (leaf 6913040483)))) (.fork (.fork (leaf 7181475939) (.fork (leaf 7718346851) (leaf 6778806307))) (.fork (leaf 7181492323) (.fork (leaf 7718363235) (leaf 7181459523))))) (.fork (.fork (.fork (leaf 7181459491) (leaf 7718330435)) (.fork (leaf 7718330403) (.fork (leaf 876496006111077417330701516834) (leaf 15504023779)))) (.fork (.fork (leaf 15772459235) (.fork (leaf 16309330147) (leaf 15369789635))) (.fork (leaf 15369789603) (.fork (leaf 15772475619) (leaf 15504007363))))))) (.fork (.fork (.fork (.fork (.fork (leaf 15504007331) (leaf 16309379299)) (.fork (leaf 15772442819) (.fork (leaf 15772442787) (leaf 16309313731)))) (.fork (.fork (leaf 16309313699) (.fork (leaf 15235309731) (leaf 1193447346517305449837751713954))) (.fork (leaf 1876069) (.fork (leaf 59930430972003) (leaf 64328477483107))))) (.fork (.fork (.fork (leaf 57731139264549) (leaf 59930162520133)) (.fork (leaf 64328209031237) (.fork (leaf 64328209031205) (leaf 55531981545509)))) (.fork (.fork (leaf 107598678076773038304034852) (.fork (leaf 130307766132963) (leaf 134705812644067))) (.fork (leaf 128108474425541) (.fork (leaf 134706081079523) (leaf 130307497681093)))))) (.fork (.fork (.fork (.fork (leaf 130307497681061) (leaf 134705544192197)) (.fork (leaf 134705544192165) (.fork (leaf 125909316706469) (leaf 1892455)))) (.fork (.fork (leaf 65427989127267) (.fork (leaf 57731273482279) (leaf 65427854876743))) (.fork (leaf 65427854876711) (.fork (leaf 56631493189671) (leaf 108203214782563847118569510))))) (.fork (.fork (.fork (leaf 131407277777123) (leaf 135805324288227)) (.fork (leaf 128108608643271) (.fork (leaf 128108608643239) (leaf 135805726941411)))) (.fork (.fork (leaf 131407143526599) (.fork (leaf 131407143526567) (leaf 135805190037703))) (.fork (leaf 135805190037671) (.fork (leaf 127008828350631) (leaf 1908841))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 62129454243913) (leaf 62129454243881)) (.fork (leaf 62129454227529) (.fork (leaf 62129454227497) (leaf 62129453998121)))) (.fork (.fork (leaf 108807751456828358694338600) (leaf 136904835915977)) (.fork (leaf 136904835915945) (.fork (leaf 128108608430249) (leaf 136904835899593))))) (.fork (.fork (.fork (leaf 136904835899561) (leaf 128108474212521)) (.fork (leaf 136904835670185) (.fork (leaf 1925227) (leaf 67627280851043)))) (.fork (.fork (leaf 67627146567755) (.fork (leaf 67627146567723) (leaf 138004616012003))) (.fork (leaf 138004750229731) (.fork (leaf 138004481728715) (leaf 138004481728683)))))) (.fork (.fork (.fork (.fork (leaf 1941613) (leaf 62129722662989)) (.fork (leaf 68727060930637) (.fork (leaf 130307497500845) (leaf 139104127393965)))) (.fork (.fork (leaf 148707174052606756505026764) (.fork (leaf 148707174052606756505026732) (leaf 148706731317236538923385004))) (.fork (leaf 140203773452463) (.fork (leaf 149311710749391465442230478) (leaf 149311194236051052899713198))))) (.fork (.fork (.fork (leaf 1974385) (leaf 70926084186217)) (.fork (leaf 62129722695729) (.fork (leaf 62129454063665) (leaf 111225898279995991999184976)))) (.fork (.fork (leaf 111225898279995991999184944) (.fork (leaf 111225344864161882050265136) (leaf 111225898279995991998988336))) (.fork (leaf 111225898279995991730552880) (.fork (leaf 111225898279994892218925104) (leaf 1990771))))))) (.fork (.fork (.fork (.fork (.fork (leaf 67627817787491) (leaf 67627952005219)) (.fork (leaf 67627683438675) (.fork (leaf 67627683438643) (leaf 138005152948451)))) (.fork (.fork (leaf 138005287166179) (leaf 138005018599635)) (.fork (leaf 138005018599603) (.fork (leaf 2007157) (leaf 68727329300533))))) (.fork (.fork (.fork (leaf 112434676557187077582389332) (leaf 139104933028069)) (.fork (leaf 139104933028053) (.fork (leaf 136905641205973) (leaf 2023543)))) (.fork (.fork (leaf 69826975162455) (.fork (leaf 69826975162423) (leaf 69826975031351))) (.fork (leaf 65427854778423) (.fork (leaf 113039213253971786519593014) (leaf 113039213253971786519461942)))))) (.fork (.fork (.fork (.fork (leaf 113038991888536552793096246) (leaf 140204444672231)) (.fork (leaf 140204444672215) (.fork (leaf 140204444672183) (leaf 136905775440087)))) (.fork (.fork (leaf 136905775440055) (.fork (leaf 136905775308983) (leaf 151729562420147570182111414))) (.fork (leaf 136905775554793) (.fork (leaf 152334099125940578825339064) (leaf 152334099125940578825207992))))) (.fork (.fork (.fork (leaf 152334099125940578019901624) (leaf 152334099125939478508273848)) (.fork (leaf 250) (.fork (leaf 8523849851) (leaf 8389615723)))) (.fork (.fork (leaf 8389615675) (.fork (leaf 8523833403) (leaf 8255332459))) (.fork (leaf 8255332411) (.fork (leaf 8255266875) (leaf 935920755438411884356153589818)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 17114833147) (leaf 16980599019)) (.fork (leaf 16980599003) (.fork (leaf 16980598971) (leaf 17114816755)))) (.fork (.fork (leaf 17114816747) (leaf 17114816699)) (.fork (leaf 16846315755) (.fork (leaf 16846315739) (leaf 16846315707))))) (.fork (.fork (.fork (leaf 16846250203) (leaf 16846250171)) (.fork (leaf 1252872095844639916863203786938) (.fork (leaf 2072701) (leaf 68727732084829)))) (.fork (.fork (leaf 114852675792886373586534460) (.fork (leaf 141304224768237) (leaf 139105067245805))) (.fork (leaf 139105067245789) (.fork (leaf 139105067245757) (leaf 139105067180253)))))) (.fork (.fork (.fork (.fork (leaf 139105067180221) (leaf 139105067049149)) (.fork (leaf 153543024963568506460930236) (.fork (leaf 2089087) (leaf 69827243728991)))) (.fork (.fork (leaf 69827243728959) (.fork (leaf 69827243532351) (leaf 115457138711701987074490430))) (.fork (leaf 140204578889967) (.fork (leaf 140204578889951) (leaf 140204578889919))))) (.fork (.fork (.fork (leaf 140204578824415) (leaf 140204578693311)) (.fork (leaf 154147487882384119948886206) (.fork (leaf 2105473) (leaf 70927023743041)))) (.fork (.fork (leaf 70926889525313) (.fork (leaf 141304358969537) (leaf 141304358772929))) (.fork (leaf 141304224751809) (.fork (leaf 141304224555201) (leaf 141303956119745))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4210947) (leaf 4235779)) (.fork (leaf 4243715) (.fork (leaf 4268551) (leaf 4276483)))) (.fork (.fork (leaf 4301323) (leaf 4334095)) (.fork (leaf 4342019) (.fork (leaf 4366867) (leaf 4243717))))) (.fork (.fork (.fork (leaf 4210951) (leaf 4227337)) (.fork (leaf 4276489) (.fork (leaf 4227341) (leaf 4243725)))) (.fork (.fork (leaf 4210959) (.fork (leaf 4260111) (leaf 4227345))) (.fork (leaf 4342033) (.fork (leaf 4210967) (leaf 4227353)))))) (.fork (.fork (.fork (.fork (leaf 4260121) (leaf 4276505)) (.fork (leaf 4325657) (.fork (leaf 4210971) (leaf 4243739)))) (.fork (.fork (leaf 4292891) (.fork (leaf 4325659) (leaf 4342043))) (.fork (leaf 4227357) (.fork (leaf 4243741) (leaf 4210975))))) (.fork (.fork (.fork (leaf 4260127) (leaf 4342047)) (.fork (leaf 4227365) (.fork (leaf 4243749) (leaf 4210983)))) (.fork (.fork (leaf 4260135) (.fork (leaf 4227369) (leaf 4276521))) (.fork (leaf 4210987) (.fork (leaf 4292907) (leaf 4309291))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4210991) (leaf 4260143)) (.fork (leaf 4292911) (.fork (leaf 4210995) (leaf 4276531)))) (.fork (.fork (leaf 4325683) (leaf 4227381)) (.fork (leaf 4243765) (.fork (leaf 4325685) (leaf 4210999))))) (.fork (.fork (.fork (leaf 4260151) (leaf 4276535)) (.fork (leaf 4211007) (.fork (leaf 4260159) (leaf 4227393)))) (.fork (.fork (leaf 4292929) (.fork (leaf 4325697) (leaf 4243781))) (.fork (leaf 4211015) (.fork (leaf 4227401) (leaf 4276553)))))) (.fork (.fork (.fork (.fork (leaf 4309321) (leaf 4211019)) (.fork (leaf 4227405) (.fork (leaf 4243789) (leaf 4211023)))) (.fork (.fork (leaf 4260175) (.fork (leaf 4292943) (leaf 4211027))) (.fork (leaf 4325715) (.fork (leaf 4211031) (leaf 4260183))))) (.fork (.fork (.fork (leaf 4227417) (leaf 4276569)) (.fork (leaf 4227421) (.fork (leaf 4243805) (leaf 4211039)))) (.fork (.fork (leaf 4260191) (.fork (leaf 4211043) (leaf 4243811))) (.fork (leaf 4276579) (.fork (leaf 4309347) (leaf 4358499))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4243813) (leaf 4309349)) (.fork (leaf 4211047) (.fork (leaf 4260199) (leaf 4276583)))) (.fork (.fork (leaf 4227433) (leaf 4227441)) (.fork (leaf 4260209) (.fork (leaf 4292977) (leaf 4309361))))) (.fork (.fork (.fork (leaf 4358513) (leaf 4227445)) (.fork (leaf 4243829) (.fork (leaf 4211063) (leaf 4260215)))) (.fork (.fork (leaf 4211067) (.fork (leaf 4243835) (leaf 4292987))) (.fork (leaf 4325755) (.fork (leaf 4358523) (leaf 4227453)))))) (.fork (.fork (.fork (.fork (leaf 4243837) (leaf 4211071)) (.fork (leaf 4260223) (.fork (leaf 4292991) (leaf 4358527)))) (.fork (.fork (leaf 4407683) (.fork (leaf 4432411) (leaf 4440451))) (.fork (leaf 4465183) (.fork (leaf 4473219) (leaf 4497955))))) (.fork (.fork (.fork (leaf 4505987) (leaf 4530727)) (.fork (leaf 4538755) (.fork (leaf 4563499) (leaf 4440453)))) (.fork (.fork (leaf 4407687) (.fork (leaf 4440461) (leaf 4407695))) (.fork (leaf 4456847) (.fork (leaf 4489615) (leaf 4424081)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4456849) (leaf 4489617)) (.fork (leaf 4506001) (.fork (leaf 4424085) (leaf 4473237)))) (.fork (.fork (leaf 4407703) (leaf 4456855)) (.fork (leaf 4473239) (.fork (leaf 4424089) (leaf 4456857))))) (.fork (.fork (.fork (leaf 4473241) (leaf 4522393)) (.fork (leaf 4538777) (.fork (leaf 4407707) (leaf 4440475)))) (.fork (.fork (leaf 4489627) (.fork (leaf 4538779) (leaf 4424093))) (.fork (leaf 4440477) (.fork (leaf 4489629) (leaf 4522397)))))) (.fork (.fork (.fork (.fork (leaf 4407711) (leaf 4456863)) (.fork (leaf 4489631) (.fork (leaf 4424101) (leaf 4440485)))) (.fork (.fork (leaf 4407719) (.fork (leaf 4456871) (leaf 4473255))) (.fork (leaf 4424105) (.fork (leaf 4456873) (leaf 4473257))))) (.fork (.fork (.fork (leaf 4506025) (leaf 4555177)) (.fork (leaf 4407723) (.fork (leaf 4440491) (leaf 4489643)))) (.fork (.fork (leaf 4424109) (.fork (leaf 4440493) (leaf 4489645))) (.fork (leaf 4506029) (.fork (leaf 4555181) (leaf 4407727))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4456879) (leaf 4489647)) (.fork (leaf 4407731) (.fork (leaf 4473267) (leaf 4522419)))) (.fork (.fork (leaf 4407735) (.fork (leaf 4456887) (leaf 4473271))) (.fork (leaf 4424125) (.fork (leaf 4440509) (leaf 4489661))))) (.fork (.fork (.fork (leaf 4407743) (leaf 4456895)) (.fork (leaf 4489663) (.fork (leaf 4424129) (leaf 4456897)))) (.fork (.fork (leaf 4489665) (.fork (leaf 4522433) (leaf 4555201))) (.fork (leaf 4424133) (.fork (leaf 4440517) (leaf 4473285)))))) (.fork (.fork (.fork (.fork (leaf 4407751) (leaf 4456903)) (.fork (leaf 4473287) (.fork (leaf 4424137) (leaf 4456905)))) (.fork (.fork (leaf 4473289) (.fork (leaf 4506057) (leaf 4538825))) (.fork (leaf 4407755) (.fork (leaf 4489675) (leaf 4424141))))) (.fork (.fork (.fork (leaf 4440525) (leaf 4489677)) (.fork (leaf 4538829) (.fork (leaf 4424145) (leaf 4489681)))) (.fork (.fork (leaf 4407763) (.fork (leaf 4473299) (leaf 4424149))) (.fork (leaf 4440533) (.fork (leaf 4473301) (leaf 4407767)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4456919) (leaf 4473303)) (.fork (leaf 4407775) (.fork (leaf 4456927) (leaf 4489695)))) (.fork (.fork (leaf 4522463) (leaf 4424161)) (.fork (leaf 4456929) (.fork (leaf 4489697) (leaf 4522465))))) (.fork (.fork (.fork (leaf 4538849) (leaf 4407779)) (.fork (leaf 4440547) (.fork (leaf 4473315) (leaf 4555235)))) (.fork (.fork (leaf 4424173) (.fork (leaf 4440557) (leaf 4489709))) (.fork (leaf 4407791) (.fork (leaf 4456943) (leaf 4489711)))))) (.fork (.fork (.fork (.fork (leaf 4407799) (leaf 4456951)) (.fork (leaf 4473335) (.fork (leaf 4424185) (leaf 4456953)))) (.fork (.fork (leaf 4473337) (.fork (leaf 4522489) (leaf 4555257))) (.fork (leaf 4407803) (.fork (leaf 4440571) (leaf 4489723))))) (.fork (.fork (.fork (leaf 4555259) (leaf 4424189)) (.fork (leaf 4440573) (.fork (leaf 4489725) (leaf 4407807)))) (.fork (.fork (leaf 4489727) (.fork (leaf 1204235) (leaf 1138707))) (.fork (leaf 10200743947) (.fork (leaf 10201686040) (leaf 286731))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1335307) (leaf 1138723)) (.fork (leaf 1335435) (.fork (leaf 11543085067) (leaf 11543863340)))) (.fork (.fork (leaf 11677319179) (leaf 11678081070)) (.fork (leaf 12214255627) (.fork (leaf 12214951990) (leaf 483339))))) (.fork (.fork (.fork (leaf 1531915) (leaf 1138747)) (.fork (leaf 1532043) (.fork (leaf 548875) (leaf 1597451)))) (.fork (.fork (leaf 1138755) (.fork (leaf 1597579) (leaf 13422362635))) (.fork (leaf 13422911560) (.fork (leaf 13690830859) (leaf 13691347020)))))) (.fork (.fork (.fork (.fork (leaf 14362435670) (leaf 1794059)) (.fork (leaf 1794187) (.fork (leaf 15033171979) (leaf 15033524320)))) (.fork (.fork (leaf 876555) (.fork (leaf 1925131) (leaf 1138795))) (.fork (leaf 1925259) (.fork (leaf 942091) (leaf 1990667))))) (.fork (.fork (.fork (leaf 1138803) (leaf 1990795)) (.fork (leaf 10200743955) (.fork (leaf 10201751576) (leaf 286739)))) (.fork (.fork (leaf 1335315) (.fork (leaf 1204259) (leaf 1335443))) (.fork (leaf 11543085075) (.fork (leaf 11543928876) (leaf 11677319187)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 11678146606) (leaf 12214255635)) (.fork (leaf 483347) (.fork (leaf 1531923) (leaf 1204283)))) (.fork (.fork (leaf 1532051) (leaf 548883)) (.fork (leaf 1597459) (.fork (leaf 1204291) (leaf 1597587))))) (.fork (.fork (.fork (leaf 13422362643) (leaf 13422977096)) (.fork (leaf 13690830867) (.fork (leaf 13691412556) (leaf 14362001427)))) (.fork (.fork (leaf 14362501206) (.fork (leaf 1794067) (leaf 1794195))) (.fork (leaf 15033171987) (.fork (leaf 15033589856) (leaf 876563)))))) (.fork (.fork (.fork (.fork (leaf 1925139) (leaf 1204331)) (.fork (leaf 1925267) (.fork (leaf 942099) (leaf 1990675)))) (.fork (.fork (leaf 1204339) (.fork (leaf 1990803) (leaf 10200834072))) (.fork (leaf 10939990040) (.fork (leaf 94568200896536) (leaf 95667712540696))))) (.fork (.fork (.fork (leaf 100065759117336) (leaf 10201030680)) (.fork (leaf 12550602776) (.fork (leaf 10201096216) (leaf 13087473688)))) (.fork (.fork (leaf 109961363914776) (.fork (leaf 112160387203096) (leaf 117657945423896))) (.fork (leaf 14698086424) (.fork (leaf 123155503644696) (leaf 10201423896))))))) (.fork (.fork (.fork (.fork (.fork (leaf 15771828248) (leaf 10201489432)) (.fork (leaf 16308699160) (.fork (leaf 11543085091) (leaf 11544059948)))) (.fork (.fork (leaf 11677319203) (.fork (leaf 11678277678) (leaf 12214255651))) (.fork (leaf 12215148598) (.fork (leaf 483363) (leaf 1531939))))) (.fork (.fork (.fork (leaf 1335355) (leaf 1532067)) (.fork (leaf 1597475) (.fork (leaf 1335363) (leaf 13422362659)))) (.fork (.fork (leaf 13423108168) (.fork (leaf 13690830883) (leaf 13691543628))) (.fork (leaf 14362001443) (.fork (leaf 14362632278) (leaf 1794083)))))) (.fork (.fork (.fork (.fork (leaf 1794211) (leaf 15033172003)) (.fork (leaf 15033720928) (.fork (leaf 876579) (leaf 1925155)))) (.fork (.fork (leaf 1335403) (.fork (leaf 1925283) (leaf 942115))) (.fork (leaf 1990691) (.fork (leaf 1335411) (leaf 1990819))))) (.fork (.fork (.fork (leaf 95669054717996) (leaf 100067101294636)) (.fork (leaf 11543207980) (.fork (leaf 12550766636) (leaf 11543273516)))) (.fork (.fork (leaf 13087637548) (.fork (leaf 109962706092076) (leaf 112161729380396))) (.fork (leaf 117659287601196) (.fork (leaf 14698250284) (leaf 123156845821996))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 11543601196) (leaf 15771992108)) (.fork (leaf 11543666732) (.fork (leaf 16308863020) (leaf 11677425710)))) (.fork (.fork (leaf 12550783022) (leaf 11677491246)) (.fork (leaf 13087653934) (.fork (leaf 109962840309806) (leaf 112161863598126))))) (.fork (.fork (.fork (leaf 117659421818926) (leaf 123156980039726)) (.fork (leaf 11677818926) (.fork (leaf 15772008494) (leaf 11677884462)))) (.fork (.fork (leaf 16308879406) (.fork (leaf 12550848566) (leaf 13087719478))) (.fork (leaf 109963377180726) (.fork (leaf 117659958689846) (leaf 123157516910646)))))) (.fork (.fork (.fork (.fork (leaf 12214689846) (leaf 15772074038)) (.fork (leaf 12214755382) (.fork (leaf 16308944950) (leaf 548923)))) (.fork (.fork (leaf 1597499) (.fork (leaf 1531971) (leaf 1597627))) (.fork (leaf 13422362683) (.fork (leaf 13423304776) (leaf 13690830907))))) (.fork (.fork (.fork (leaf 13691740236) (leaf 14362001467)) (.fork (leaf 1794107) (.fork (leaf 15033172027) (leaf 15033917536)))) (.fork (.fork (leaf 876603) (.fork (leaf 1925179) (leaf 1532011))) (.fork (leaf 1925307) (.fork (leaf 942139) (leaf 1990715))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1532019) (leaf 1990843)) (.fork (leaf 13422362691) (.fork (leaf 13423370312) (leaf 13690830915)))) (.fork (.fork (leaf 13691805772) (leaf 14362001475)) (.fork (leaf 14362894422) (.fork (leaf 1794115) (leaf 1794243))))) (.fork (.fork (.fork (leaf 15033172035) (leaf 15033983072)) (.fork (leaf 876611) (.fork (leaf 1925187) (leaf 1597547)))) (.fork (.fork (leaf 1925315) (.fork (leaf 942147) (leaf 1990723))) (.fork (leaf 1597555) (.fork (leaf 1990851) (leaf 112163608428616)))))) (.fork (.fork (.fork (.fork (leaf 117661166649416) (leaf 14698479688)) (.fork (leaf 123158724870216) (.fork (leaf 13422649416) (leaf 15772221512)))) (.fork (.fork (leaf 13422714952) (.fork (leaf 16309092424) (leaf 117661435084876))) (.fork (leaf 14698512460) (.fork (leaf 123158993305676) (leaf 13691084876))))) (.fork (.fork (.fork (leaf 15772254284) (leaf 13691150412)) (.fork (leaf 16309125196) (.fork (leaf 14698594390) (leaf 123159664394326)))) (.fork (.fork (leaf 14362173526) (.fork (leaf 15772336214) (leaf 14362239062))) (.fork (leaf 16309207126) (.fork (leaf 15034179680) (leaf 1794155)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1925339) (leaf 1794163)) (.fork (leaf 1990875) (.fork (leaf 15033262176) (leaf 15772418144)))) (.fork (.fork (leaf 15033327712) (leaf 16309289056)) (.fork (leaf 1990763) (.fork (leaf 1925235) (leaf 97))))) (.fork (.fork (.fork (leaf 108311358775427) (leaf 109411004637315)) (.fork (leaf 96217938911367) (.fork (leaf 83418980732527781374738436) (leaf 48929945346069)))) (.fork (.fork (leaf 48929945346057) (.fork (leaf 2080612379) (leaf 18143888236565))) (.fork (leaf 18144022454295) (.fork (leaf 52228882915351) (leaf 125905692565637)))))) (.fork (.fork (.fork (.fork (leaf 101716168335497) (leaf 96218744414351)) (.fork (leaf 129968307114531869905174670) (.fork (leaf 64325255864341) (leaf 106115288719529)))) (.fork (.fork (leaf 12953575601) (.fork (leaf 125908377182341) (leaf 1630279))) (.fork (leaf 127008023044231) (.fork (leaf 57730333745161) (leaf 42336231399437))))) (.fork (.fork (.fork (leaf 114912724033677) (leaf 121509793800333)) (.fork (leaf 121510330671253) (.fork (leaf 123709622509721) (leaf 144476007398866557538517150)))) (.fork (.fork (leaf 141302345490641) (.fork (leaf 141302345474257) (leaf 64328745918563))) (.fork (leaf 128108474425509) (.fork (leaf 147498100659037338362216648) (leaf 68727060930661))))))) (.fork (.fork (.fork (.fork (.fork (leaf 139104664461525) (leaf 151125025727869210456785076)) (.fork (leaf 113039213253971786519593046) (.fork (leaf 140204310323415) (leaf 135805189939383)))) (.fork (.fork (leaf 151729562424653919393988790) (.fork (leaf 4227333) (leaf 4243733))) (.fork (leaf 4227397) (.fork (leaf 4424069) (leaf 4473221))))) (.fork (.fork (.fork (leaf 4473223) (leaf 4505991)) (.fork (leaf 4506027) (.fork (leaf 4522455) (leaf 4424169)))) (.fork (.fork (leaf 4473321) (.fork (leaf 4424181) (leaf 4440565))) (.fork (leaf 4522491) (.fork (leaf 4522493) (leaf 16643981323)))))) (.fork (.fork (.fork (.fork (leaf 16644137080) (leaf 16643981331)) (.fork (leaf 16644202616) (.fork (leaf 136349643374616) (leaf 16643981347)))) (.fork (.fork (leaf 16644333688) (.fork (leaf 136350985551916) (leaf 136351119769646))) (.fork (leaf 136351656640566) (.fork (leaf 16643981371) (leaf 16644530296))))) (.fork (.fork (.fork (leaf 16643981379) (leaf 16644595832)) (.fork (leaf 136352864600136) (.fork (leaf 136353133035596) (leaf 136353804124246)))) (.fork (.fork (leaf 16644792440) (.fork (leaf 136354475212896) (leaf 16643981419))) (.fork (leaf 16644923512) (.fork (leaf 16643981427) (leaf 16644989048))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem bankLink {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) bank :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 4] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [2, 8] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [4, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [8, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [16, 32] (by decide))), ⟨(sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [1, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 8] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [1, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [2, 4] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 8] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [2, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [4, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [4, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [4, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [8, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [8, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [16, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))), ⟨(sz.lift (by decide) (m.sepC 1 (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 5] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 9] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 9] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 9] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 17] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 9, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 17, 33] (by decide))), ⟨(sz.lift (by decide) (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))), (sz.lift (by decide) (m.sepC 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 6] (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 34] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 6] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 18] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 18, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))), ⟨(sz.lift (by decide) (m.sepC 3 (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 7, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 11, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [2, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 11] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 7, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 3 0 [1, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 11, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [1, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [7, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [7, 19, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 0 [11, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))), (sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [2, 7, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [2, 7, 19] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 7, 35] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 3 1 [2, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 19, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [1, 7, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [1, 7, 19] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 7, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 1 [1, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 19, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [7, 11, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [7, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [7, 19, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 3 1 [11, 19, 35] (by decide))), (sz.lift (by decide) (m.sepC 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 36] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 20] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 36] (by decide))), (sz.lift (by decide) (m.sepC 5 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 13] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 1, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [7, 13, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [1, 13, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 21] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 1, 37] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [7, 13, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 13, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 21, 37] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 5 1 [1, 13, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [13, 21, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.sepC 6 (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 2, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 14, 38] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 22, 38] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [2, 14, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [2, 22, 38] (by decide))), (sz.lift (by decide) (m.upC 6 0 [14, 22, 38] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 2, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [7, 14, 22] (by decide))), (sz.lift (by decide) (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 7 (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 7 1 [6, 5, 3] (by decide))), (sz.lift (by decide) (m.upC 7 1 [6, 5, 39] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 7 1 [6, 3, 39] (by decide))), (sz.lift (by decide) (m.upC 7 1 [5, 3, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 8 (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 24] (by decide))), (sz.lift (by decide) (m.upC 8 0 [12, 0, 40] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 1 [12, 0, 40] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 9 (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 1] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [13, 1, 25] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 13, 1] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 1, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [13, 1, 41] (by decide))), ⟨(sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))), (sz.lift (by decide) (m.sepC 10 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 26] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 26, 42] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 2, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 26, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [14, 2, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [14, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [2, 26, 42] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))), (sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))), (sz.lift (by decide) (m.sepC 11 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 11 0 [9, 15, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 11 0 [9, 3, 43] (by decide))), (sz.lift (by decide) (m.upC 11 0 [15, 3, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.pinC 12 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [13, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [13, 4] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 8] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [14, 4] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [8, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide))), (sz.lift (by decide) (m.upC 12 1 [14, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [8, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [8, 44] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 12 1 [4, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [4, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [28, 44] (by decide))), ⟨(sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide))), (sz.lift (by decide) (m.sepC 13 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 15, 5] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 15, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 29] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 45] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 29] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 5, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 29, 45] (by decide))), ⟨(sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 5, 29] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 5, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 29, 45] (by decide))), (sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 14 (by decide))), (sz.lift (by decide) (m.upC 14 0 [15, 12, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 30] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 6, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 6, 30] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 14 1 [12, 6, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 30, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 0 [14, 11, 31] (by decide))), (sz.lift (by decide) (m.upC 15 0 [14, 7, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 15 0 [13, 11, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 0 [13, 7, 31] (by decide))), (sz.lift (by decide) (m.upC 15 0 [11, 7, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [14, 11, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [14, 7, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [14, 31, 47] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 15 1 [13, 11, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [13, 7, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [13, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [11, 7, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [11, 31, 47] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 15 1 [7, 31, 47] (by decide))), (sz.lift (by decide) (m.sepC 16 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 16 0 [24, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 17 (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 1] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 25, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [19, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [25, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 1] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 21, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [19, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.sepC 18 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 26, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [22, 26, 2] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 18 0 [22, 26, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [22, 2, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [26, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 26] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 22, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 26, 50] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 18 1 [19, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [26, 2, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.sepC 19 (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.upC 19 1 [18, 17, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 19 1 [18, 17, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 19 1 [18, 17, 51] (by decide))), (sz.lift (by decide) (m.upC 19 1 [17, 27, 3] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 1 [20, 17, 29] (by decide))), (sz.lift (by decide) (m.upC 21 1 [20, 17, 5] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 21 1 [20, 29, 5] (by decide))), (sz.lift (by decide) (m.upC 21 1 [17, 29, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.sepC 22 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 22 1 [20, 30, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 1 [18, 30, 6] (by decide))), (sz.lift (by decide) (m.upC 22 1 [30, 6, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.sepC 23 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 23 0 [22, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 0 [19, 31, 55] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 0 [31, 7, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [22, 19, 31] (by decide))), (sz.lift (by decide) (m.upC 23 1 [22, 31, 7] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 23 1 [21, 19, 31] (by decide))), (sz.lift (by decide) (m.upC 23 1 [21, 31, 7] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 1 [19, 31, 7] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 25 0 [24, 29, 57] (by decide))), (sz.lift (by decide) (m.upC 25 0 [24, 17, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 25 0 [24, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.sepC 26 (by decide))), (sz.lift (by decide) (m.upC 26 0 [24, 30, 10] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 26 0 [24, 10, 58] (by decide))), (sz.lift (by decide) (m.upC 26 0 [30, 18, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 1 [30, 18, 58] (by decide))), (sz.lift (by decide) (m.upC 26 1 [18, 10, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 27 (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [26, 25, 31] (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 31, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 0 [31, 19, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [31, 19, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [31, 19, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [31, 11, 59] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 28 (by decide))), (sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [24, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [20, 12, 60] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 28 1 [20, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.sepC 29 (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 13, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 13, 61] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))), ⟨(sz.lift (by decide) (m.sepC 30 (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 14, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide))), ⟨(sz.lift (by decide) (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [30, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [29, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [29, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 63] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [23, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [23, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [15, 63] (by decide))), ⟨(sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [30, 27] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [29, 27] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 15] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [27, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide))), (sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 32 (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 32 0 [36, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 1 [36, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [40, 48, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 33 (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 49] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 37, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [35, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [37, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 41] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 37, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 41, 49] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 41, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 1 [35, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [37, 41, 49] (by decide))), (sz.lift (by decide) (m.upC 33 1 [37, 41, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 42] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 38, 50] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 2] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 42, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [35, 42, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 50, 2] (by decide))), (sz.lift (by decide) (m.upC 34 0 [38, 42, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 0 [38, 42, 2] (by decide))), (sz.lift (by decide) (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 50, 2] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))), (sz.lift (by decide) (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.sepC 35 (by decide))), (sz.lift (by decide) (m.upC 35 0 [34, 33, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 35 0 [34, 33, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 0 [34, 43, 51] (by decide))), (sz.lift (by decide) (m.upC 35 0 [34, 43, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 35 0 [33, 43, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 0 [33, 43, 3] (by decide))), (sz.lift (by decide) (m.upC 35 0 [33, 51, 3] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 35 0 [39, 43, 3] (by decide))), (sz.lift (by decide) (m.upC 35 0 [39, 51, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))), ⟨(sz.lift (by decide) (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.sepC 37 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 37 0 [36, 33, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 0 [36, 33, 53] (by decide))), (sz.lift (by decide) (m.upC 37 0 [36, 45, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 37 0 [36, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 0 [33, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.upC 37 1 [39, 33, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 37 1 [39, 53, 5] (by decide))), (sz.lift (by decide) (m.upC 37 1 [33, 45, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.upC 38 0 [36, 34, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 38 0 [36, 34, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.sepC 39 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 39 0 [38, 37, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 0 [38, 35, 55] (by decide))), (sz.lift (by decide) (m.upC 39 0 [38, 55, 7] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 39 0 [37, 35, 55] (by decide))), (sz.lift (by decide) (m.upC 39 0 [35, 55, 7] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 1 [37, 35, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [37, 35, 7] (by decide))), (sz.lift (by decide) (m.upC 39 1 [37, 47, 7] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 39 1 [35, 47, 7] (by decide))), ⟨(sz.lift (by decide) (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))), (sz.lift (by decide) (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 1 [40, 45, 57] (by decide))), (sz.lift (by decide) (m.upC 41 1 [40, 45, 9] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 41 1 [43, 33, 9] (by decide))), (sz.lift (by decide) (m.upC 41 1 [45, 57, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 41 1 [33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 42 (by decide))), ⟨(sz.lift (by decide) (m.upC 42 0 [43, 46, 58] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 1 [40, 46, 58] (by decide))), (sz.lift (by decide) (m.upC 42 1 [40, 46, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 42 1 [40, 34, 58] (by decide))), (sz.lift (by decide) (m.upC 42 1 [40, 58, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 43 (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [42, 35, 11] (by decide))), (sz.lift (by decide) (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 41, 47] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 41, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [42, 47, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 35, 59] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 59, 11] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 43 1 [41, 47, 35] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 47, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [41, 47, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [41, 35, 59] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 35, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 1 [41, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [47, 35, 59] (by decide))), (sz.lift (by decide) (m.upC 43 1 [47, 35, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [47, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [35, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [40, 60, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 44 1 [36, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.sepC 45 (by decide))), (sz.lift (by decide) (m.upC 45 0 [37, 61, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [47, 41, 37] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 41, 61] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 45 1 [47, 41, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [47, 37, 61] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 37, 13] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 45 1 [47, 61, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [41, 37, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 1 [41, 37, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [41, 61, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [37, 61, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 46 (by decide))), (sz.lift (by decide) (m.upC 46 0 [42, 38, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 46 0 [42, 38, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 0 [42, 62, 14] (by decide))), (sz.lift (by decide) (m.upC 46 0 [38, 62, 14] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 42, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 46 1 [47, 42, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [47, 62, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [42, 62, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 47 1 [46, 45, 39] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.pinC 48 0 (by decide))), ⟨(sz.lift (by decide) (m.pinC 48 1 (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [49, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 56] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [50, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [50, 56] (by decide))), (sz.lift (by decide) (m.upC 48 0 [52, 32] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [52, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [56, 16] (by decide))), ⟨(sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [49, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 56] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [49, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [50, 52] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 32] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [50, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [52, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [52, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [52, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [56, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [56, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [32, 16] (by decide))), (sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 49 (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 53] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 57] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 17] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 53] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 57] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 33] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 57, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 33, 17] (by decide))), (sz.lift (by decide) (m.sepC 50 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 58, 34] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide))), (sz.lift (by decide) (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 54] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 54, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 58, 34] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 34, 18] (by decide))), (sz.lift (by decide) (m.sepC 51 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 35] (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 55, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 19] (by decide))), (sz.lift (by decide) (m.upC 51 0 [55, 35, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 59, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [50, 59, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [50, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 59, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 51 1 [49, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 35, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [59, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.sepC 52 (by decide))), (sz.lift (by decide) (m.upC 52 0 [53, 48, 60] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 52 0 [48, 60, 36] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 0 [48, 60, 20] (by decide))), (sz.lift (by decide) (m.upC 52 1 [53, 48, 60] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 36] (by decide))), (sz.lift (by decide) (m.upC 52 1 [48, 60, 20] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 53 (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 49, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 0 [55, 61, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [49, 37, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [61, 37, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))), ⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))), (sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 54 1 [50, 62, 22] (by decide))), ⟨(sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))), (sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 55 (by decide))), (sz.lift (by decide) (m.upC 55 0 [53, 51, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 55 0 [53, 51, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 0 [51, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.sepC 56 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 40] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 24] (by decide))), (sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 1 [60, 48, 40] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 24] (by decide))), ⟨(sz.lift (by decide) (m.sepC 57 (by decide))), (sz.lift (by decide) (m.upC 57 0 [61, 49, 25] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 41] (by decide))), (sz.lift (by decide) (m.sepC 58 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 0 [62, 50, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [62, 50, 26] (by decide))), (sz.lift (by decide) (m.upC 58 0 [62, 42, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [50, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 50, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 42, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 59 1 [58, 57, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.pinC 60 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [61, 62] (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 52] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 0 [61, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [62, 28] (by decide))), (sz.lift (by decide) (m.upC 60 0 [56, 52] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [56, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [52, 28] (by decide))), (sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 60 1 [61, 62] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [61, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [61, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [62, 56] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 1 [62, 52] (by decide))), (sz.lift (by decide) (m.upC 60 1 [62, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [56, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [56, 44] (by decide))), (sz.lift (by decide) (m.upC 60 1 [56, 28] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 60 1 [52, 44] (by decide))), (sz.lift (by decide) (m.upC 60 1 [52, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide))), ⟨(sz.lift (by decide) (m.sepC 61 (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 57, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 63, 53] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 57, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 29] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 53, 45] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 61 1 [60, 53, 29] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 45, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))), ⟨(sz.lift (by decide) (m.sepC 62 (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 46, 30] (by decide))), (sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 46] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 58, 30] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 62 1 [60, 54, 46] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 46, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))), ⟨(sz.lift (by decide) (m.sepC 63 (by decide))), (sz.lift (by decide) (m.upC 63 0 [62, 55, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 63 0 [61, 55, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [62, 59, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [62, 47, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 63 1 [61, 59, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [61, 47, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [59, 47, 31] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 0 0 0 (by decide))), (sz.lift (by decide) (m.conC 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 0 1 (by decide))), ⟨(sz.lift (by decide) (m.conC 1 (by decide))), (sz.lift (by decide) (m.bitC 0 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 2 (by decide))), (sz.lift (by decide) (m.conC 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 0 4 (by decide))), ⟨(sz.lift (by decide) (m.conC 4 (by decide))), (sz.lift (by decide) (m.bitC 1 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 2 0 0 (by decide))), (sz.lift (by decide) (m.bitC 3 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 3 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 0 0 (by decide))), (sz.lift (by decide) (m.bitC 5 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 6 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 6 0 1 (by decide))), (sz.lift (by decide) (m.bitC 7 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 7 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 0 0 (by decide))), (sz.lift (by decide) (m.bitC 11 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 11 0 1 (by decide))), (sz.lift (by decide) (m.bitC 11 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 0 (by decide))), (sz.lift (by decide) (m.bitC 12 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 12 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 3 (by decide))), (sz.lift (by decide) (m.bitC 12 0 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 13 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 0 1 (by decide))), (sz.lift (by decide) (m.bitC 14 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 14 0 1 (by decide))), (sz.lift (by decide) (m.bitC 14 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 17 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 0 1 (by decide))), (sz.lift (by decide) (m.bitC 18 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 18 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 0 (by decide))), (sz.lift (by decide) (m.bitC 19 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 20 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 0 2 (by decide))), (sz.lift (by decide) (m.bitC 20 0 3 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 22 0 0 (by decide))), (sz.lift (by decide) (m.bitC 22 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 22 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 0 0 (by decide))), (sz.lift (by decide) (m.bitC 24 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 24 0 3 (by decide))), (sz.lift (by decide) (m.bitC 25 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 25 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 0 3 (by decide))), (sz.lift (by decide) (m.bitC 26 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 26 0 1 (by decide))), (sz.lift (by decide) (m.bitC 26 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 30 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 30 0 1 (by decide))), (sz.lift (by decide) (m.bitC 31 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 31 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 3 (by decide))), (sz.lift (by decide) (m.bitC 33 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 34 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 0 (by decide))), (sz.lift (by decide) (m.bitC 35 0 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 35 0 3 (by decide))), (sz.lift (by decide) (m.bitC 36 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 37 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 0 1 (by decide))), (sz.lift (by decide) (m.bitC 38 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 38 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 0 2 (by decide))), (sz.lift (by decide) (m.bitC 40 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 40 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 0 0 (by decide))), (sz.lift (by decide) (m.bitC 42 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 43 0 0 (by decide))), (sz.lift (by decide) (m.bitC 43 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 45 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 0 1 (by decide))), (sz.lift (by decide) (m.bitC 46 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 46 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 0 (by decide))), (sz.lift (by decide) (m.bitC 48 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 3 (by decide))), (sz.lift (by decide) (m.bitC 48 0 4 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 49 0 1 (by decide))), (sz.lift (by decide) (m.bitC 49 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 50 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 50 0 1 (by decide))), (sz.lift (by decide) (m.bitC 50 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 51 0 0 (by decide))), (sz.lift (by decide) (m.bitC 55 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 55 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 0 2 (by decide))), (sz.lift (by decide) (m.bitC 55 0 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 55 0 4 (by decide))), (sz.lift (by decide) (m.bitC 57 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 57 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 58 0 0 (by decide))), (sz.lift (by decide) (m.bitC 58 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 60 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 1 (by decide))), (sz.lift (by decide) (m.bitC 60 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 60 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 4 (by decide))), (sz.lift (by decide) (m.bitC 61 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 61 0 1 (by decide))), (sz.lift (by decide) (m.bitC 62 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 62 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 0 2 (by decide))), (sz.lift (by decide) (m.bitC 62 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 0 1 0 (by decide))), ⟨(sz.lift (by decide) (m.conC 6 (by decide))), (sz.lift (by decide) (m.bitC 0 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.conC 7 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 2 (by decide))), (sz.lift (by decide) (m.conC 8 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 0 1 3 (by decide))), (sz.lift (by decide) (m.conC 9 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 4 (by decide))), ⟨(sz.lift (by decide) (m.conC 10 (by decide))), (sz.lift (by decide) (m.bitC 1 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 2 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 1 1 (by decide))), (sz.lift (by decide) (m.bitC 6 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 6 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 6 1 2 (by decide))), (sz.lift (by decide) (m.bitC 7 1 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 7 1 1 (by decide))), (sz.lift (by decide) (m.bitC 7 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 7 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 1 0 (by decide))), (sz.lift (by decide) (m.bitC 9 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 10 1 0 (by decide))), (sz.lift (by decide) (m.bitC 10 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 10 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 0 (by decide))), (sz.lift (by decide) (m.bitC 11 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 11 1 2 (by decide))), (sz.lift (by decide) (m.bitC 11 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 0 (by decide))), (sz.lift (by decide) (m.bitC 12 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 12 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 4 (by decide))), (sz.lift (by decide) (m.bitC 13 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 13 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 1 2 (by decide))), (sz.lift (by decide) (m.bitC 13 1 3 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 14 1 0 (by decide))), (sz.lift (by decide) (m.bitC 14 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 14 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 1 0 (by decide))), (sz.lift (by decide) (m.bitC 17 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 18 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 1 1 (by decide))), (sz.lift (by decide) (m.bitC 18 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 19 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 1 (by decide))), (sz.lift (by decide) (m.bitC 19 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 19 1 3 (by decide))), (sz.lift (by decide) (m.bitC 19 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 20 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 1 1 (by decide))), (sz.lift (by decide) (m.bitC 20 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 21 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 1 1 (by decide))), (sz.lift (by decide) (m.bitC 21 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 21 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 1 4 (by decide))), (sz.lift (by decide) (m.bitC 22 1 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 22 1 1 (by decide))), (sz.lift (by decide) (m.bitC 22 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 24 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 1 2 (by decide))), (sz.lift (by decide) (m.bitC 24 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 26 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 1 1 (by decide))), (sz.lift (by decide) (m.bitC 26 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 29 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 29 1 1 (by decide))), (sz.lift (by decide) (m.bitC 29 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 30 1 0 (by decide))), (sz.lift (by decide) (m.bitC 30 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 30 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 0 (by decide))), (sz.lift (by decide) (m.bitC 31 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 31 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 3 (by decide))), (sz.lift (by decide) (m.bitC 31 1 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 33 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 1 1 (by decide))), (sz.lift (by decide) (m.bitC 33 1 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 34 1 0 (by decide))), (sz.lift (by decide) (m.bitC 34 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 34 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 0 (by decide))), (sz.lift (by decide) (m.bitC 35 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 35 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 3 (by decide))), (sz.lift (by decide) (m.bitC 35 1 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 36 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 1 2 (by decide))), (sz.lift (by decide) (m.bitC 37 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 37 1 1 (by decide))), (sz.lift (by decide) (m.bitC 37 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 37 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 39 1 0 (by decide))), (sz.lift (by decide) (m.bitC 39 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 40 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 1 2 (by decide))), (sz.lift (by decide) (m.bitC 41 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 41 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 1 2 (by decide))), (sz.lift (by decide) (m.bitC 42 1 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 42 1 1 (by decide))), (sz.lift (by decide) (m.bitC 42 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 46 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 46 1 1 (by decide))), (sz.lift (by decide) (m.bitC 46 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 46 1 3 (by decide))), (sz.lift (by decide) (m.bitC 47 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 47 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 1 2 (by decide))), (sz.lift (by decide) (m.bitC 47 1 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 47 1 4 (by decide))), (sz.lift (by decide) (m.bitC 48 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 2 (by decide))), (sz.lift (by decide) (m.bitC 48 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 53 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 1 1 (by decide))), (sz.lift (by decide) (m.bitC 53 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 54 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 54 1 1 (by decide))), (sz.lift (by decide) (m.bitC 54 1 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 58 1 0 (by decide))), (sz.lift (by decide) (m.bitC 58 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 58 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 0 (by decide))), (sz.lift (by decide) (m.bitC 59 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 59 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 3 (by decide))), (sz.lift (by decide) (m.bitC 59 1 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 1 (by decide))), (sz.lift (by decide) (m.bitC 60 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 60 1 4 (by decide))), (sz.lift (by decide) (m.bitC 61 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 61 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 1 2 (by decide))), (sz.lift (by decide) (m.bitC 62 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 62 1 2 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 8 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 8 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 11 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 11 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 16 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 16 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 21 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 22 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 26 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 28 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 37 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 47 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 56 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 11 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 11 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 16 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 16 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 16 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 21 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 22 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 28 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 32 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 42 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 52 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 16 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 22 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 42 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 52 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 21 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 26 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 28 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 37 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 44 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 56 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 37 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 47 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 28 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 37 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 32 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 47 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 32 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 37 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 42 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 47 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 56 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 42 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 44 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 37 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 35 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 35 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 37 0 42 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 52 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 37 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 37 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 42 0 47 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 42 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 42 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 42 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 52 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 44 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 44 1 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 47 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 47 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 47 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 47 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 52 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 1 56 0 (by decide))), extraU1⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 33] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 1 [2, 14, 22] (by decide))), ⟨(sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))), (sz.lift (by decide) (m.upC 11 0 [10, 9, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 11 0 [10, 3, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 15, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [15, 12, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 46] (by decide))), (sz.lift (by decide) (m.upC 17 1 [21, 1, 49] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 19 1 [18, 27, 3] (by decide))), (sz.lift (by decide) (m.upC 22 1 [20, 18, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 0 [27, 9, 57] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 31, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [30, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [41, 49, 1] (by decide))), (sz.lift (by decide) (m.sepC 34 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [42, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 0 [43, 51, 3] (by decide))), (sz.lift (by decide) (m.upC 37 0 [36, 33, 5] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 37 1 [39, 33, 5] (by decide))), (sz.lift (by decide) (m.upC 37 1 [33, 45, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 41 1 [45, 33, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 47, 11] (by decide))), (sz.lift (by decide) (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 47 1 [46, 39, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 47 1 [45, 39, 63] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 17] (by decide))), ⟨(sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 49, 61] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 57 1 [61, 49, 41] (by decide))), (sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [62, 50, 42] (by decide))), (sz.lift (by decide) (m.upC 58 1 [50, 42, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))), ⟨(sz.lift (by decide) (m.bitC 1 0 0 (by decide))), (sz.lift (by decide) (m.bitC 9 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 33 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 1 1 0 (by decide))), (sz.lift (by decide) (m.bitC 1 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 2 1 2 (by decide))), (sz.lift (by decide) (m.bitC 2 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 20 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 1 3 (by decide))), (sz.lift (by decide) (m.bitC 51 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 51 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 1 0 (by decide))), (sz.lift (by decide) (m.bitC 57 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 1 3 (by decide))), (sz.lift (by decide) (m.pairC 4 0 59 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 59 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 42 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 44 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 47 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 52 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 52 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 56 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 56 1 59 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
end Packed33Bank.Shared0


namespace Packed33Bank.L0Data
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def s0 : Replay.Store :=
  C5SharedInput.rootMap (Replay.get Packed33Bank.Shared0.bank) (C5SharedInput.unpackIndex 32 0x78f038f40c7a0a3c023d0e1ec1878087a083d001e0feee0fdc07dd0dee82f700f761ddc0ddd02ee82770077787b703b740dba1adc0add80b70737419ba04dc08ddc01b83eba0f5d03ae0daec16b806ba1d5d06ae02aef8257005743cba0e5c065d052ec04b838ba0c5d022e042ee005c1f9d07ce81e706e760b9c039d0ece8367016778267006743d3a0e9c069d86a702a74053a1c9c0c9dc0938113a009d0f8e078ec0e38363a0b1d018e0e8efc1a380a3a091d008e0f0e83876061c0a1d010e870703077020e040e800743fd81fdb03f60df682fb407d83bdbc1bd80bda09ed00f60f76c1dd80dda1aed05760176e1cec0ced0276823b003b61f6c0f6d03b686db02db7c06d83ada0d6d02b604b6c02d83cda0e6d03360d36e0a6c026d0e36831b011b6086c006d0fd683eb01eb786eb02eb4075a1dac0dad816b026b4035a1eac0eadc0d58355a0aad01560e56c1958095a08ad00560f96fe0f2c072d0d9682cb00cb43a5b06960296824b402583c5b838b018b4145a022c1c2d830b010b4105a002c1fcde0fcc07cd0de682f300f361dcc0dcd02e68273007370f66076681b343598159b01660e66833340998119be00cc1f4d07a681d306d34169b01a60ea6835340a98129b8053079341c9a064c0a4d809307134189a044c084de004c1f8d07c681e306e360b8c038d0ec683630163704c600c687a341d180d1b0d46054680a343918191bf02460446802343e181e1a070d86c302c34061a1d0c0d0dc0a18121a010d0f060706c0c18141a020d0e060606f02060406800343fe81feb03fa0dfa82fd407e83beb837d017d413ea01f41ef583bd01bd435ea0af402f5f0e7a067a813d411e801eb0fba07ba81dd436e816eb80dd075d41aea05740975805d079d41cea06741a75e0a7402750e3a831d011d6087400750fda83ed01ed70dda05da80ed43b681b6b02da04da806d43d681d6bfc0d68356a0ab5015a0e5a832d604b408b5005a87cd03cd7039a0d9a82cd406683a6b069a029a824d402683c6bc1c680c6a0a35011a0e1ac1868086a0835001a0feae0fd407d50dea82f500f561dd40dd502ea827500757c3da81daa06d50d6a056a80b561cd40cd5026a8235003570faa07aa81d5436a816ab01aa0eaa835540aa812abc02a83caa0e55032a052ac04a838aa0c55022a042ae00541f9507ca81e506e560b9403950eca836501657e099401950f4a83a501a54352b054a014a872541928092b8225002543e2a0f14071586c502c54062a1d140d15e05140915008a87850385606140a15010a870503057020a040a800543fc81fcb03f20df282f9407c83bcbe0de405e504f2807907b960ee406e50d7282b900b970e7206728139411c801cb0fb207b281d9436c816cbc06c83aca0d6502b204b2c02c83cca0e6503320532e02641c65063281190219600641fa507d281e906e97f05d201d2876941b480b4a09a5806907a941d4a06a41aa5c1548054a1ca506520252c1148014a1f2507920392f0d92059280c943a481a4b02920492804943c481c4b818902894044a1c240c25810902094004a1fc40fc5f03e20de282f1407883b8a0dc5817102714038a1ec40ec5c0d88358a0ac501620e62c1988098a08c500620fa2f07a203a286d141688068b0ea206a2815141288028b8791039140c8a0a440245871103114088a08440045f87e103e140f0a1b840b8501c2c3b081b0a058504c200c2e1e840e85034286a102a1602841c850642812102217802107c141e0a07041b0582c100c143a0a0d040505c1208020a1e0507020302c1408040a1c0506020202f8201000143ff20ff807f986fe02fe407f21df80df9c0bf013f201f90f7c077cc0df035f20af9017c0e7cf067c027c823e401f03ef307bc03bc86de416f006f3875e035e40af209780179879e039e40cf21a780a79ff013c0e3c831e408f010f2007987ee03ee40f721bb80bb9c07703b720db902dc04dcc03703d720eb9035c0d5cf055c015c872e419700973045c005c87ce41e700e7386ce02ce406721d380d39814e024e402721e380e39f031c051c808e4387018720439820e000e43fb20fd807d9c37b017b203d90eec06ecc0bb013b201d90f6c076cf036c0d6c82b6405b039b3066c026c8236401b03eb383d601d6436b20b5803598756035640ab209580159f8796039640cb20a5802590e2cc18b008b20859002c0fcce0f9807990dcc82e600e661d980d9902cc82660066787a603a640d321a980a9980a607264193204980899c01303e320f19038c0d8cc163006321d19068c028cf8246004643c320e18061982860086438320c180419c103000321fe907f403f4c37d017d203e90ef406f4f02f404f4807a43dd01dd303740d7482ba405d039d3833a013a411d200e81f6983da01da436d20b680369fc3ad01ad2056904b400b4879a60e6806690534809a071a706340234821a400d03f5307d403d486ea417500753c3b501b5205a904d400d4c3d501d5206a90d540554e02a81ca90654812a022a600a81f29079481ca06ca7c165006521d2906940294824a601281e290714818a028a701140e14830a40850105300140fe483f240f903793c179007921dc906e402e4c139003921ec907640364e1ac80ac9016487320332604c808c9006487d203d27e07481b4905a480d2075241a9302a404a4805243c901c9381920292404921c480c4981120212400921f880f89e07881b8905c480e2076260d88058904c4806207a270744034486a24151005130e4406448122411100113e1f080f09038486c202c2603081d09068481420242700840f04838240c10141301040e048302408101013c00103fe20ff103f80df8c17e007e21df106f802f8e09f001f10f7883bc01bc61af00af10178873c033c7f813c023c401e21f700f7103b8c36e016e203710eb806b8e0570097100b8879c039c606701a710538809c071c7831c011c410e200701fb183ec01ec437620bb003b1c3b601b6205b104d800d8c3d601d6206b10d580558f80ac072c4196204b008b10058c3e601e6207310d980598e03301d310698814c024c601301e310718818c028c7808c070c4186204300831800c07f441fa207d01bd1c17a007a21dd106e802e8c13a003a21ed107680368fc35a015a202d10e6806688134608d000d10fa883d401d470da805a880d443aa01aa302a804a8805443ca01ca3c0ca014a202510e280628c08a010a200510fc807c8e07901b9105c880e4076460d90059104c8806407a47c1d200d221a9105480148c39201922049104480048e1f100f11038886c402c4603101d1106888144024478044078441c2206100a11808407044182204100811c00203fc20fe103f00df0c17c007c21de106f002f0fe09e001e10f7083b801b8435c3057001708738419c009c38238003843ec20f60076186d802d8406c21d600d61e0560096100b087980398606600a61013087180318702300430801843f401f4303d00dd082e8407403b43e0da005a104d0806807a841d4303500d5082a8405403943832801284114200a01f2183c801c8436420b200321e1d200d2102908248004861e200e2103108288008870e10061081084104000430fe007e081f0437801783f01e00ee0837040b80138201c187b003b040d821ac00ac1c058039820cc102600460c01803e820f4103a00da0f05a001a0875041a800a8304a000a0879041c800c8382900090438820c4004418210001043f020f800781f0dc005c080e043b001b0302c004c0806043d001d0381a006a04150202801c81832001204110200801f01e0f0007010d8082c000c061d000d0102808240004070f00070081804140004030e0006008100410000003ff).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xd289724c79d412120a8d15c883322549309a904bd82f6c2e760cb09624c7bc42d1a2b9105644e1261a3209090bf48272c1b96090b05858792c1a16205106644ce261972168491c4c2e7453113d8986ba85a025b1317630f424d626135208b10b384e62613a20dcc94c4caa04131a21898fed8209a7d131e3d10044ba26168e08c706638576c1876163b0f3d85aec16ce27009a44c58f43d6524898f6985b4c15a608731044c2bcc3d653f0984b4834a25e130dc91c488aa024e13163b06734ec2613b61e7b1984c7d0419a209a89e84c20d4162a1eb29a84c5b743d6525098644826a272133ab10bf14a42617921f19058c834a27c131fa510b04b8263f7615db0bc349826681208009d04c2004137a0b2b0f0d82df43d463409971885c12481309bd05518278a50130ad9053c4c0263e16162a9004c237413513ff19a8885f8a5fe30af91ac887c8c18053bf1861d8359a57e30add15484cfc62be2168091f8c245c162e15db0fed822ec2fb61e7118f8c5b443e8121f184008268415422a009b78c7af451421eb29d78c348c18052af18b5e8cbc63c7a09a89178c7b4c1a2a0b151a78c26a43d6638f185bd858ec2e2d30f18aed8245a41e3080104de829642cb2179712288f2843e953371848582cac7ae32fd105824b5c6154216809ab8c2f242e960b2b06948305446a121718595834127ce309730f594b9c617921e5b0bad8242c15160c6b0565834a4182a0b549a38c21a416a9247184f882b2270e309b50bae8b6c260e30801119085a027f63174504524bec617b61e3a9bd8c276c2fb615db0fed8599c162e2b409ed8cd74418652db185b68ccc42d4e2d811fa04a6c63ffe15d70f56828da7d63168d128885f8a6d630b0b067549ac61a2a09189d58c242c13352ab1848585d2c48a122b1922882b22796317e50f8483322696333610fed85f6c3e8216d10f38822ec2d7615db061d8245c1ace3d609998ccd8416da3d318fed8269a5a63080104de87dd41b420b7d06648786c7c63090b0f254b8c62d420d049b18c26f416fa094306824a8c6142a09e304cd85e6c1216088b0ba5859ac48a20b549818c26a4106a2f610f3d4bf463c5616f89be8c2134139927d192288cf443e952bd18fed85f6a67a30b0b06cd8d1427ba309f106944b74648a20cc89ae8c242c3cb525d185e4826f415461ea30f1b8203c2f7a17ef04f18266c1b360b9b048582c2c3e161e0b0ba582cac3cd60d4b05b58814448a20cc90564899441a5215e911a8c27a42e093d518b40824246aa31ef10694495461516175a9ca8c2c2c12b529518ae8822ec3ce1215184e8826a27ca31e5b1728c242c58a136518be085a024ca308010f7885a043d6a0da106464f1462f8230509628c266c68a30b2d05f14914617921719068c834a260a30b2d0b464814610020ce10af085a026f2308010bb085b842d012b9185a58ce461116176a91c8c2de42d0a15f90f7c4d6461b7a0af9046182de253230a1506194c64611320be1045685ac25d23090b06d54da463da608e310504ea462cc609729548c5aec5bc20c3b066e8b2461ace1ebc9a48c7f6c1af609a89c48c7f6c18f528918430859c261231ed30f3d82dec2bb6163b05a38599c2e2e08350f5e85af419ba3f609a88c2a344a230b9b0f8582daa52230b7d043185f8a42232d8104d44f8463dbe15d106374d8463da60d7b0fa38259c162e336104d485af43c32093d041a8a0463ce61eb29808c5dbc2ba2087e9ff0cef042e0d2fe19d70879c4117616bb0aed830ec3cf60d671db04b7863da608bb0b5d8576c18761e7b048b8359c13521eb3049e85af275c31fa11d504ab8612161e2b05958bf0279c31fdb055d4b3861b7a0935059a87b7c15ba1ebd1150837327ec309f30f594bd862bb60b469bb0c7f6c12cd2761849e87aca76c309a90b0c85af266c30967058b8f58650021ebc96b0c36f411ce0a1706018334c2e8616d290b0c36f412b20c5705db8273c125e1f0f06a282a4455020b790fed8301a48c30bc905aa857a416913061840082f242d020d290f5082c642d613ba185e4829a42cd20bb291d0c36f4102e16170aed830ec13b6176705038300c468209b9067c89a862c223aa18b8887d02554308b50fa64ca8652820c329150cef041a4d3ca1858585cac1a0934a1868d87c2c1ab538a185d282d22514309171850c576c2ccd20a18fd98258a7e430bdb0f534bc863db20ac49b90c599c6c8215db0488822445781232184de8782c524225c09a90c26f42e962ec11490c242c154635009090c36f419061e830b694d886142a0d049310ca50417c633c106ca8256c16b60b0b044585cac1a5633809410c225412313021840087d8440813fc18b2687e325f8316f90b824df063fb20c7893e0c32f477830bdb0f334af0613b61f4099e0c26f42bc60be305518d7062fe60c3292e0c782c2e16090b0f858266c1ab622c09760c5d2c1596090b05458266c2eb622c194a0830cc598317f305f14d30617921e5f06944e30617921fff062f834a2418309f905024fd062d320d9904d44dd066a820bc893a0c7c641aa21eb095a0ca0042d7933418b498300a46830dbd0b918248c180535418fe9834a24a830bc90f14830ca52830bf305f14c50613920dc90f448b9063fe21f409b20c36f42cce09670aed87f6c13b61767063d8301c18060dc904918c60419f120418f7085a027f03099b0485877aa6f0308010bba833b43e420a8c99c0c5be41a092381849885a027b0308bb16c0c576c3cf5358185be85a042e360a8b06454c6061b7a0db9046187d042c420af89340c348c19f13a8184318578a55030b1714008fc0245030c7b06038e2041b92162105bc4e2062fb60c7b0fa085a2413913f01855d835ec12ce27018f38859c4560316bd0f5e8586411d209a89680c576c13b5350184cd8578a4a030ae50f5282d5252031ffb05038576c18761e7b053d826a4191209c89500c7e1412093201850a87c1244031eb90fa04f006135217310fa04d0062fca169505a282b1250031ed304058282c3d65) (ReplayFast.packedGroup 6 0x9a89fd2c5c7416a6081c9bd2c35a465f127a58f69822ec2d7615db061d879ec122e08c7115c826a2734b0a610fa04a6962bb608bb1d2c486965e1209c905b48e9644d4b1ed30b5d8b78418761e7316484f29613b61e7b1e004d2961b7a08bb055d8576c3fb609db0bb38301c19f20af90aec8276418060db90fa04f4962fb60c071a92c33e415f20ab9196c4a49610022051122887c34196a0dad0b4082c2415da0cc904d287e4a784b39d9041a88ca4118e1f31061d8abe2604b166716808a4127f8b086713e28df1617b61dda93e2c7e9c10ce15db05ed822ec12f63e5896e2c7af447d216bc92e2c7b4c11c617550f3987af42cce15db05438279c5b113ac58f6987acc3e2a083517a28799c1ace0bdb061d8291c2d761de50fb4879c25e8b1ebd0b5e833a4127a284495a2c33743d7a166706b38576c18761e7b0b5d859c43ce208b110a84f9161b7a08e3066a8202c50020d171a4282f6c1ab20b5904fe85a1c2bce2d889422cea14135130458fed8301c77913f85848b85c5c2bb6163b045d8599c16f6270091c2c7b4c3e2a0cf3057987a142d7a30a105434c6163da609150f298eae25d0b170904924da163d8a0bc10f6c4ea163cf61de50aed8311a450b0c9d066f4f2162d821ed89642cb9e4156d3485848b82c5c2e2e15db0fed858ec117617db05bd8f9624e0b080105e485e443f2217049182c7fec77913d0586de824d41a6a20049282c5d74179939058af888522520b166706b38576c18761e7b0b5d8f9624c0b09b50bae82732540b16670f5e4c81652a20dae9102c2f24152a08150b0a8d7e2480b15e516dc4e01615762d5904e8879c2400b0adf064e8a6225ff30b2b0f2d830cc142a170495fcc2f2448a20b550bf2830546bf30b450694827c43d8929f98aec8300a63f3098b04cd8d14418212ef9840082f241ae217710f624abe62d761670997cc5da450b21e709e7cc599c76712cf98fe887c1269f30af9067c82884440128f98400826f43c161e2b05958786c16fa16d90b4085be44c11237985e48259416892d7986d682bb26af30b310f16495e65a720cbb154882f6c15ba09d1186c4b9e610020bc906b882dc43e912a798fca8792415892279840082f241ae217710562491e6677208009c3cc7b4c122e0a971f6c481e67e022bd116ec4bee62d762de1061d87d7459212bb98be082b2267731ef104b48330415912db98b6e825ca6b730bc90ba5836ac4dd20d2898dcc2d1c5a0226a09f5cc7f6c55712eb98f6987d1c162e3ab9976c820d255730d8704238c2e245731eb3044a820d2597316e91a5cc33941a5124b986c285a142d861762985cc5d143e4920b992288fce648b2174a979cc35cc3d6537398b3582d524e730acb06944ece63eba1ebc959cc59ac1116179a919cc2cac3cb62c58969cc59c43ce21f3118f84e4e648b21e5a949ccf1643cb53139848582c2c18d6086b0f0a82d524c730dbd0f3d825ec1af615db05ed87f6c3ff616870fc38361c11ce0b790ba2857642bf21f2506018330c3d0933d986de8301c11ce2ff096ecc59c4623225d98f9887d0273b317150458820d4453216709f6cc57cc3d652ed984f287aca6db30891048887d0275b30b171a848cd8265b309d90fa048b6613b617db0aed87f6c168e3361146cc33a4106930d98fbd82ba241b31ee506a74fd6618660c630f714dd663da60ce90af28d2241979335984588246246b30bf10fa04f56613b20b7896acc2aec1af6358892acc22c4135139598fa08a5663fe20dc898acc7c2c17360be29f2cc59c43ce21f3104588cc2274b316710f388318418421f409e2cc242c2d552c599b10830ca68b315d10f38491661216099b05f14a1662d763bf10f5e4816613923f9986e4822245c8137998f5987d7419793b999a5082df257331ed905e24ce6615720cf891ccc2c843e813d998b5c8300a5b330a090ff4824942fb20b8494cccd8443fb60c7b04e483064103216bd041a8aa6616ce163b066348a66118e0c3b0b5d4b266103208349a4cc36f42f1a209906418300a61330c190b5e482661b7a098d0fa185e326e3309db0bed8576c3fb61fbb0b33835ec1b9232690f5e494663ff20a05148cc360c3cc531198568879c242330dc91c488cd825c331ed30f3d825ec2bb60bdb05a38599c128e08350b5e827cc1929381984ed85f6c2bb61fdb045d835ec3ce21ed104d44efa610021de113344cfa6765224a891f4c8d0449113de9951485a025bd317c704138309c2bb61fdb061d85d9c122e09670b0b896a24dd31e090ff28289255d31f0b1974c356c6a9122e98fe78228c1b7a095906ac87f3c11f20b9d1074c7fec180e0a070aed87f6c1876091704b38cd842c2e226896b4c26f41486173892b4c36f414763c690b1d82c8c3c460ce706014d9a616160baa9334c2b842d013a698f058242c131532698bb4826a244d324890b5e4f1a613b617db1bd88576c3fb60817058b8922466c13fa98b22825141b5d37a98f0585c2c12161f0b0f258232c5ba13da98485831aa5b5316450bf74d6a66d52080092d4c36f4173a1ebd0b5e892247d531e2305918300a6d531e0b1d0485a0275530c790400826f4107237c105be8a0242d0124a984de87f0c719128a985e48786c1a36090b0f858792c119631289d94c2a2c2e352b2984de82a8c3bc52329841a82d1c118e15db061d8ec242d761e709894c34a448a2090906644b8a63c8a0d4e9b14c26f4104617c305be4a8a610620d289914c2f243c360d1b0b8d8242c3e160a8b0f258232c19160d29122888144121217489de4c36f412b20d5905bc48f26146216b09ee4ceac42e952dc986de87b4c3ca60d5314e4c7acc18060b170fed8239a5d930b3d065e4db263da609db0bed8576c3fb61f17058b8f9c259931787106482d4c3e4938c9861182df251931e310bd04c3263fb60b169064c36ec2f0e08490b924dd263da609a90b0c824f410e21eb3066e85f425a930cb50b404d52617e635c092a4c242c19b53949867c8576c3ff53149987887aca429316090b404f9261212)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x333d06678b2f4557b09c9053d830ec140e3bc8965eced542f26162f05448ef243ff60a070aed830ec3cf60a7b04d485fc41b91333d8f698d0f41312162f1daa8264c186609b31d1e87c94162a1eb3048b8576c46093a3d8bc38211c2bb61fdb0fdd89f741b91343d84e48b8241949383d8fed87d1c162e3d08901ecc2842d793fdd864485a24493937dd8eec87d024fbb1ed306bd87d1c162e29dd0f594f7763bb2220096eec588417e2349119ec4e77664d20cbc94eec3224162a09a905b4820d25dbb1fdb0bed8e9624dbb16610444826a42ed20b69146e87f6c180e08e71c6ec8d0419f128dd8f6987d1c12ce0b17041a8fd841979275d8400826f42c863fd50b8687b0415192d5d845d8d2944abb15db0bb388d0252bb0dc91a4e8272242bb092305694f97613520a4905f882eec6f8a1f40952eced541086352d0fed82aec1af6259d1dce83724139239591fcec3184111209a906b487ec2773b0dbd0fdd859ec2bb6163b0bb38785c5259259d86de8276c147615db0b1d8205c19ce292c9b4ec32244839269d84de88c742f260c3305be8318c72121e1a9a4ec7a245839249d920e87d02713b09f3059e4a27610a62459052d482761b7a09db051d8576c2c76081706738faa415a5231d86c98ed527a3b1ead15404b476155a34589a8ec285c6a5a1e2305694a4762fca1f04988ec245c162e17170aed87f6c2c761fbb0bed82dec1b9209c9160ec7d041512241d85f8826a2703b08170b0b8785c2bb60c3b0b1d8276c2ece0a070b3d87d045d2a162106e44b7b613b617db0aed87f6c3f760d7b10f6c3724139217f11b76c2a24135126ed840082f243ffe0d7105b885dc43ee2162904db877dc2fee0c0f048782804120208291216833dc193a08650b05826f417c6099b05cd8242c3e160dab0575877ac14361e1b052d8796c1a960b7d04218f6b4575a0ab719ba8c1b4675a09f69836c2e943c4a0a7705a98d4b44f5b1ead0fed8fc02575b1ead10ea4ceb611ea0aec91d6c7a243e813dad84de87ffc3d2616430f218b2b43d5a272d1056830cc147a09b30f1687f442ce22f091bd28b782595b0ab719ba897d43d5a272d0429882b619da0bdd1a968dcb66ec216bc9396c7b4c1ae6352d0fed82c5c66c235091b084d4b61b7a08e7050b8a4b618060ad305418334a7c5b15db0bb34b8b62eba09b50f5e8599c3cce15db05ed8589c1a4e37d09a16c79843e81242d84de8582c679a2b549816c36f4180e08e7050b8bfd446820c0306a982b4a679b086518fa85f8c13360d9b05cd8242c16161f0b0fc5878ac16560dab0575877ac14360c9b052d8796c3f961eab062d8236c1b160d4b1ffa859243f3a09751ff88de3413ee0ced1b3a82bb44c1a0bdd061987a4c14ee0ae519268334c2e26169305d9825746e420cbc9926c205c142e1e170aed87f6c2c761e7b04b3859ec197a09c9046e894226f1b176d1146820441b4a358d06a18b1d414720a769ac6c26f43ffe1e430bdb85be4751a0a2506c985f94147a35789d46c29dc10a60d7315da48a362fc23b0d1c468b1d43d4a0a769c46c7a9414ee085305b9878b43fa216311d06821da761b09bd14868c4343c860a2504298274c11261ed904e24a436152a2f209886cb1d43c4a0a769f06c27241b4e360d8aed87eea4c1b179305764e836122a0cb9114087f6c1a0e1e870fa385a14106a1ef90f728a40447213ff595fa82ada5feb0dbd174a88d042f0616d295fac25d47fe21fe105d28b2143db22a7892fac2694144939f5850b8a7d66ec20cbc98facfad47faa0be304cd8366c12160b0b06d587dac15d61deb064d8796c3f961eab062d830cc6cea09f70b8e8a5d456ea0ab69dbac593418592b7584ba8f5d266eb169504ca8b2127aeb0a8d0ff08224c3db20ba504e24a5d674ea0a77040a8364c3d4a1e249b3ac2dd413260aec9d3ac25d42e1a2c7505b98ff0418592c7586a182bb42fb209f705a98262413921fbb0aed8261c2f0e174506524aed6137a1e4304c985dcc1a0a09f7043b82624122a09c91c488bae27d6b0c631fea82f8c1b360b0b0f3587ad4796922b584a887ec2796b09750b864b2d62fc63eb105cd820443e160d8a985ac318c186520b58400826f47faa25c105f185a34151a099b06ba8242c2d021e1b055a82df2726b08010b8687b0446a921358400825d47faa0be30b868266c3d82090b11aa87dac7f812c35848587c2c133632e90bf14a0d613ca0972981ac25d416f92035855a8f6227fab0d6b05b58df5612161f0b0f2d82e6c458133d58400825d42e1a1ec10b4085c8411421e2d05b98350a43ab3f01178487f6c2fe217db063d8bee46dc932d585e485be4160a1e1505f4878b249ab0bc90fff82d543c5a1ee9051e4fd5617920ba904684dd567e02389104e44ed56137a2b5585be891643c352355840082f8c1336090b0f0582bac2d02172105164855644aa0c329f2ac292c15161f9b05f1499561b7a1ed306d185e8c1309225584de8796c1ab6090b0f858266c1a362910982ac36f411c6093d0b0c8bae43df224b89dcac28e416f92b95867c827642cc21f409ecac27ac3bd62d789acac7d743d65259586de886543da529958bed831ec40b121958f098244c19a52e9591a082be26d2b1753066949a56593209c89d4ac2194552b0dbd0f698bc54642a1e1304898253c2c161f9d1f808334c7e2b1fdb050b4bc561b7a1dfd05fe8593c2c161f9d1f8087f6c2fb60c7b04e48372474b237a5045d85aec2bb60c3b0f3d8359c613209a8990ac7b4c48ca2ee506c78582c153a2a811fc28bc243fb617f1063d8285c5f7209c90b3887fa413521e7b0aed8599c3d7a16bd0fae831b43d660af306694bb962c1626e49b72ce964139126e5854e8aa043fb617db063d8301c41ca088f1784827242fe22fb91d2c483967aca1ee51352859c43ce231190bfc87d0414c20b789eb2c85943da237a50f38832ec17b608dd186c48596153a2fb91744881e42ce20835050c826a43cf62e190aed8f3e445e1246586de835643e1e169d10b0481963fd2) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x23cb86aa8d5243cb63e3116424972e2d7a0add19784a72e3fb631cb84738285c66953ecb86018bb2e3da6176704738576c3fb6166706bd82c5c66c216bd1265c2b7419ba28cb93b0826a261970c390b404832e4ad23f4b8f0887c443e81374b846c833642d02163905be4cd2e1b7a314b1a8e85b4c171a178d0f6182e0c1805314b9f54836f2429708010470827842d01364b86de87b4c1aa61e531925c300c19261eb29e25c2f24133e0cf70aeb834a270970dbd04dc87ae4409737dd06014fe2e103209a914d2879ea4f17093911bc8da2a571716850f7c82fe43f613d8b85e48266c1b36090b058585d2c3d963f0890c5c25d43c593e8b9d05820d25d170bf9041a4da2e561608009345c7c84114209249545c5ab46c22375517848aa445db9348b8f568f4745e1237550fed85f6c18f63a5910d2822ec533221109585cda142d89330b86de8301c11ce33d915b98a7e24a170b3906a14e42e1912091518184c42e19120cb9131c826a25c170c6305d94d82e183229f514ca4e82e713a1ed29505c916415d5320b97998300a44170dbd06418360c15f1340b8b16828b43cea0a3c9405c2004137a0c590f2c82b3c67e616c493f9cc08447913bf38fee879d4185933f3949c830ca47e7080f177c8a4e44a8135f38f69833a42bca2089065e4c7ce3ffe0d6e90f9c2ab43ce13ef38b4185b4a5de716ad0fd8859d43d020cb09579cc84c1726179310aa4f3ce3d6609b319094d3ce3ba20ae89279ce4e4186538f38bf18ab84133530f3848b8c4742bb61e891bb9c7eec1391277384ba830b276e717b506014adce2d72268099b9c5bd4180523738400826f42c6a1e350616495ce2ece08e706738576c3fb6163b0fdd835ec1476295c9d39ce5242ecd2a7384928d9a412b522738f2d8336c11e60c329a39cfacc566524738fa08e07466a5287384ed8f10c3bb5207385f8837242cf6163b0f0b82fc41b921fbb053d8576c1876176705038ca4a73670c931090825ca636717dd1711486ce614209da9f59cdc8412462f33065e830ec14ce0b3c9959c276c147615db0b1d87fec102e25529c59cd8341b9128b38400826f419b208d91ac04bcce10760a070fa0836e419f12b3386de8300c50a617670fb38239c19ce16dd0aed82f6c3fb6163b0fdd8599c10ce0d7b051d83724624609c89e19c36f42efa21d314298324c2dba3fd31f918334a7fa72e531090825cc6d921f17044b8325c2bb60bdb0fed879ec17ce087b11fe8854c1b9121d38f69828cc654616f30579820d43e8e0cc70fed858ec18f60b6706e485da4197928d38fed8c34e180e08e718a94fd4e106a2f5385a387d1c2bb61fdb0bb38a54a66a709db051d8576c2c761ffb12a9c339c652539538bf88e64a52a70c0718a9c285c6525215384e48d2742ea52e53840b8785c2bb6163b04ed82f9c2cf61f4104e487a242d1217529c29c31843f6128538f6987acc122e0d17058b8576c17b61fdb0fdd85f9c2fb638811a9682724475a17529cc9c372453271fbb053d859ec2bb60c3b0b1d85d9c140e1e171949c36f446822ff50569833e413860c029c49c324c164616d29849c36f43da608e3050287fe414e629189d89c5f8c3e9a36b106cd48c4e3da20ae89e89c7ffc3f0a3e5905f74944e3fb63913855d87c1c3e8e1fb10ffc8221410693613844182f141136088b04d54c84e17920be304cd8242c2e961e5b066d834a449460c329009c7d1c12ce28dd041a832f413660be519f1c2f7417c62e231ed88266a6bc71f231d784978e3da60967058b89d84197921e38fdd8599c102e0dc9065e831b419a52ae385b4833a4423122e38b1e832f279c71ed310718868c7f460cd304398c114734520e38baa8aaf43da61fe9060c8f58c18e61e731cfa8334a7ac708e3113187f6c18f60a1706e48334c18da0cbd0b338576c150e09e71531ce1e42d0a1f629131c7b4c11c61e870ef382c5c2d2e16850f598818e3ec615f29fd1cf68c3fb60c7b04e48206418320835154c832f27b471f4704b3820d43c320cbc9cd1c7b4c3e8e0b17115c4868e142e1e170fed858ec3e8e167b134a4aa8e103209c89951cd4b4773a1fdb06e485da451b924a38b0a8848a71471ed30f598245c78860d169f91c205c142e1e170aed87f6c2c7609db0f3d87e9c12ce167b06e4827242ed231239a4e8bb2242470c3d04794f88e2cc20a489711c2f8c11e6254904cd4e88e1b7a1ed30fff87a4c3f4a393915fe857f417fa0ab3049b82ccc13fe25c11b8185c7c463a0c330fce8582c5086384316a187f6c1af609671ba1826a44e8609c90fdd859ec2bb6163b06d38785c19a620c306bf89a7410fe175d1861c5ab43d7920c38f1e87fb45e8717ad065e4dd0e3dca176e93a1c2a2418320d7f065e89a742eba087e96a1c5f6c18f60a1706e48272419a61ff105b487d04532a0c6d0f44826a43cf6097b1e21c576c17b6166704338bb2270873583041a4a10e168e1f471021c576c3fb609db0f3d831ec77070dc904e48ce0e3fe21f4104448b60e2fe209a89ac1c2f9476aa09bd0b2185e4c17c63fd504cd85e6c1216088b05758286c2cd60801057287a945e2a1ead0b5f89d74151a16810b90893526e0709bd0fce8582c76aa1e4305f18266c1216174b05958c00c3fb60d7b0fa38d00c106a0be5068a8245413521fef06d487c141a6234c09a01c5d545dfa098906448fff260070c7b14ac8e2027ffb0d7b06338259c13520ce917644aff66afa3d7d16fe48ff61b92277d04e44b7f63ffe39fd0b0587dfa73fb1fff10fe8582c165d21fd86ce8582c65f92efd84e487eec2bb609870bc38fec265fb1ed3060587fcc3d660917058b8576c3fb61fbb0ffd85f6c11ce3b7d04e449df66d3a38809dbec7ffc1ade2e9511a08ae527afb1fff0b05877fa6afb0dbd0f6987ffc5f7a1ffd0459877fc3f3a3b5512ca8205c3c2e15db0b1d8276c3cf6167b06e482724693a177f0bc98ff74113d2fbd86ce87b4c3ffe31bd062e82974125e1f7f065e8259c3fb63b5504218d4b2637b0dbd152e835642eb2) (ReplayFast.packedGroup 6 0xa6e98ebc7b4c17ca17550f8a85bcc13de2b5705e182b4c102e0a170b0b8576c3fb60c3b059d82aec51ba0a07047487ec419620a61067c4ad5e1792352105f1834a413360d3115704955e51a62a809cabc7ab45bd231cb0fed87d1c18ce096719b085af419d2163d1f454895e5ea61f150f72820d268af2de704968a6c43d5a099f055f833dc3d7e349705e18ae5a772f30b50ef14ae5e3da63ce717a98cacc61a632170baa87f6c15a616d3055d87c1c1a8e0c67058b8f2ec3d660b3d0fd982d4c6d8e0c949a4bc7b4c61a61fdb058b87acc13662f169f8bc7ab415bd2f178f698f39c5ea632b3186985d543fb60abb068387c1c162e24170f598c84c3d263217066987ecc14de21c70f6888302642f08170b0b8576c1876176716d34905e3f0a09ef1293829ba602f0bc9048d8346c16161f0b0b958232c12560d2911f3c5be41a62170496f3cb11c3fb617db06c38211c11ce0a1718b38bb9e1b7a0935069a88e2415bd2ae791938d8a265cf1e950bb98c84a79cf1ed317a9820d42bca1eb3048b8bdec162d20e795b3820d43da615e506748dbc276cf28a10f5e4ad9e3da60b4706638576c2c76091705b387acc2dba1ebc98b3c36f43da637a51fc28a51c3d6616dd0af287af42cce1e6706b38576c17b60c3b0fbd8225c2d760ae91cd9859c476120c03063082ee42e8a0d5306524b69e140e35a791a08cb1c5d2a29a79c25833e2634f09bd04cd8366c12160b0b05758786c19d632a78516825d4794f0b7d04318aa82694f08450ff082f8c4b8225469853c7b44140920a78f2a882e27e4f0bc31b1482b4c12361e93058582b6c11e523278b8d8a2a45a4f0a8b1a93c322c40a125278f688e71a724f1fa30f714a49e3caa24510ba58232c5c4f090b0f858266c1a36362905f14c89e11e62c271f188336a584f080105e4823cc15b616db0f6d82c2c3e160a8b068587d2c2f560bcb0694878242fd2092505a485a8467e139c79c8987ec413b225d890e3c7b4c19a61fb31b63c7ab414de1ed1157d82812658f081712ae836f43da608170b0b8576c18761e470bb38245c140e1eb3067c82be42bca0835064a8f51e157216b910254d51e3c120cc892a3c2e6c688e357a94a3c7b4c5d123f850f5985b742bca1ebd041a8599c520a15db0f2383252588f3ad90f694d11e601232fa9223cde945e1138478fc287d3c169e3bc90f7287b444a260c0693c3c238c1af61e870ef3826a42ec617150f424d61e3da609a905bd858ec2e2e21878f598fa1e15261f5d0b364da1e1af61e8704d485c5411620d849143c205c3c2e15db0b1d8276c3cf6167b14ae4c21e4e0e0bc89043c36f4180e08e714fc82de24e0f0ce50694830f44246277b06c98c41a5a0f2d5d056887ec24a0f3cbb0b8a8bae2520f0c3b05034c41e100224510f0482d542fd21e310b408f76c2db215f10fa282d242bc21ec1057a8220c185a08630fc64ffee5aba1fb097fdcb2e4179137fb863c8cbec77293bfb8f6987ffc3cfe257318798a64c46821eb304e487a245df6381d064985b4a5df70dbd12b9893ec12a60c02957dc22143f6132fb8400831e4501230ca967dca9ec1b9134fb85c98c6ca49f725730f4488d04703a0ad2907dc79ec1af62f7b8aed87f6c46f5277b84de8786c16fa0d93113948dee3ff6081704738ca4a6af709bd04cd82e6c12161f0b0f058786c2c563be905be828e418f12a7b94ca8b60a64f717730fb982f8c7f0216ec9a3dc24547216083504e48e2443e8d207b8400826f414b21659119c49eee5326333b04e44aeee2fba0801047a8350c3c5a35bb8b5082cc24b7717dd04c98b88a53771ed3057d85bec2bb60bdb05a38599c1a2e08351408832f2457709150b924f2ee3da60d7b04b382c5c13523509065e4c2ee3f76087b0aed82f6c194e1ea705d6835b2567715db040b4ccee1912349118164f4ee137a275b0bc287e14108a0c450f2a87a542f2a0c55043b85edc59b616490b058e54c69162a8b14c9833dc2dee09c914ed82ef4116a25db053b8f76c1216098b06b5820442d193ddb8415836ac2e720a2492edc24546216390a94edc26f442b6090b0f0d82df41086097506d5877ac1936310d0f498a2aa59b72c8504a582c2c3f961eab1790826f444f217030f624dd6e6cb63d5a93adc7ee42c16365b16ad859547ab7366b13764b56e6cd626ed042a8d5243cb6090b10adc5f2c2d561ed9113c4d96e14061fb91cd58edac6dd62e1b1875826f460b60b951ab582e947635305b9b8d82adc57560be10b56835142dee0863045a85f8c1b360b9b058587c2c2f160ceb060d8352c16d62c850b86879d413ee28d304b382c5c6936095d178d4d26e3da61fff065e858f43d6609b305ae8bc6e7eaa0ccc9b8dc59247a363b1b918d8218c15622cb4918dc5ab42ded3d1b84de87c0c1a060b030bf18366c16161eab04e24f86e7e42087a970dc2d8417c60b9b0f858352c16d62dab055b826446db20cf704ed85f6c2d1a0a8d0aed87f6c3e6a08b50fdd85a9c2cce0d7b0b7b85d74197a1e7504fb878f4135217f10f36827b43d9136eb85f985fcc10aa16551aa488f2c3cb6164904858262c1ad620eb1875c7ab419ed20eb9bb585a34156208109bb5c26f4160623f29db5cfeac40561fdb06038239c142e2e6a9ab5c7c0c1a060b030bf18366c16161eab06e24b9ae6526366b8f2285eda4cd70dbd0bed8301c104e08e70601882641a460b8d04fa8370c3e820921047c4feae16c22bab1b6c85f6c3fb6202a95d5c2adc5b5625ab1ed5c595447952dab8ba482954119125ab98ac8352a7357092d1f5587a44165a0cf69f55c2cb419ee0dbd125587f6c2fb6082704738300c1a46382b104c492ae1a8a3d1c9c55c932c3da528ab9a9689674773a1fdb04e4837241af609671a4e827dc11ea260d0676829dc17ba0c891cee4a4ae4b3a352d1dce87f6c13920dc906bd8ce0a745709a9044487d0264570dbd18a58d0ac76e6178c9a15c82646296382b8fda82e34605709f50fa0480ae3da60d7b04b382c5c66c216bd0fae823745195)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8170f0b8576c2c7609db0f3d859ec4d423b8336408253adb031ed32b4082d942eca0cd706bb8273c3d3e0aef0fd7820d4168e1f470aed87f6c13b61767060389a846edd5681a2408790412820c51052882a74c5020a91364082e5ac5031fb11e708c34af9030cb9115d5720612a20968b640c332415927481840082f2413e27100a240c200417920dbd220085d0412b20d5905ac82edc17020c41057e827f4169e1f4f054e9a8043e1e0cc90564828242de2275f0b1788ffc3fb61ec705e38269c2f4e16750efa9d804dc02510104d4836a4e20339050694544063da60b7b0b1d85c5cbc033eff0f595b8063eba0a9305b65d8062e2a08b10f1e82464183a165314dd5a8063da60a911de48e11c3ff60c070aed87f6c3cf627871b43826a419e63ce2a200cedfc168208f1067887edc153a2eff0b5b833241592275f0afb88ffc77ff1fdb15ffc239c4682363691ffc7b4c162e0c971f7f87acc13ca1f5d05498e49c12e53eff86b98fd625dff0a9114c987b224dff09a91d7fc5c5460a92aff859487b947d1522ff85e487b4c2fda081d0f1e858f43d2609a90f59836a413660d291091830ca76ff0dbd06d6894fc126a0d350b9a831bc3dde0a9d16df8332415920a090b7889d7c2bbe27bf101587f6c134e17a7050b835b43cda17ed040e87d4c11ba1e3d12448e3c4135127bf9e9f87f6c134e17a711dfc79b42e7a17ec96dfc363c15223a951c5f8577c3cea34bf0504827243f76087b063d8576c17b61fdb048b8225c6a7d34bf8676892fe2fba3f589c5fcf4fc3fb60c7b04d385e9c13920dc9054485fc46b0e333f8b29858f417d93d3f858b8325c6a7f3b9f0f71494fe6c7e0cc9054e8bd7c4d4220fb114f8f47a6c7f0a09161f82a745ebe26a114c9827247a3d2c3f856485bc44ebe0a9d040082f243da61fff17af89a8441f630d30fed823ec12ce0b17106f8f37c1a520da90f78826a42d021e3d06ba82a84197a1f5d0f59835cc147a1e2c9e6fc2f242dd209e904d48d9bc3dca08dd11894837e3bde3cef0f374bd7e2fb630c9164f49d7e10020bc905848f54266bf35510b4048d7e196a0b7d0fba85a026abf17db13504957e10020c4512e08c08464be3fd51f8f85a34151a0cb50f5085a0264bf0d551aa48796c2eb6090b05458312c1ad60acb0f5882a342ea20b51183049e7e7faa2fee9dcfc7b4c3f460c630619835cc5d7225070f5985d542e7a0a9304b94867e10021fff065a827043de21f4d0ba68318c16b9229f9b6c8c87c73dd2c9f84ed828ec2bb6163b040b8339c469d209f9493887ba7e3f3b1f178fcfce45211371f840b8339c5a9d3b1f9f2a85ac2563f1f4b06944cc7e1522169d1e9d4f47e191e3cef04474d47e523e09bc928fc970440a2261e948fc342c19160b0b054585bac2e36224e930fc20042d1a203505464c87e3f3a2992910fc26f43c160d0b06458242c16160a8b047585bac2e3632a697f7c2004137a168d0546822d4196a32ee91f7c2a443f3a2def907d8a64c656639ef9ca9827247f3209a890f7c200440a2168d0546822d4196a2d310b404cbbe1aea22ef84ba8d60279df2f2f16ae8b8bc116217150fd889dbc3fb60c0704738ddbe705e392e93b7c7bec1a0e1e870fa38779c162e378f041a8276c147617f90aed858ec3ff60ce7174a4d9be153a2daf05b089a845c9209db0bed828ec3cde15db0fed858ec2cce081706bd82c5c19ce09a911a0823746eb216d305498a3725b5f20fb17a98c34c13521fdb04b387b9c162e0c97054e8cacc11c608dd065e82f7470921e6f1bac858f451ba321705498e6cc1ac624049797cb5745c5e09a90f7287b443f621f311c9787f6c4a4e0a9d19594e4be2fb60c07047387d0413b22e949717c36f43cf60d7b0aed87f6c3ff608e711a08ba5419f215d91ecc4e0be468233989417ce54c6dda09c89017c978c13513fcf840082f243ffe17010f8083644172217910428824a43d2e1f970fab85b5c106e0a37049b87cdc1852220f0bc287e1412aa1e57052b87e64789e26a104ed85f6c147615db0fed858ec102e0b1706738a00410ca234f91a082a744e6d2d4f91a08bcda6a9f15d10538822c4109a09a90f7282b7415d21ebd043683732749f09bd05758786c449f303505164f13e2c16086516ae8813c5bb2167104588e062409f29b10b568c63c17ad378f94c787c54106a1ee504d4822c460aa2d07048c87d042cc22b8a94c7c863c3da5318f9e4788a3a431f1eb3175c827942e2a268f9293826a2751f163d0f8a8594c2be5228f98d387b8a791f1fa304318318c153a09bd186987f6c162e0c97148782df412360d1b058587c2c2dd60d5b0b16830cc17ba0d7312834a43e3da627b71087c5bac1616095b0619835cc3d660a931907c7d745069220f84de87e6471ee21f70ef982fcc6a92095b06ad8219416161f0b0b758586c1a360d451cfb85ab44f6e0bd71abb82df273ef1fff135b8d02c2bad21f7854e8bbda7def2d5d1a2c4bbde10ca26f69b7bc91641b5526f78b058351461a61fdb10db8aa0279ef0dbd133587c8c3f06178c9c7bc2a744aee26a10bed87f6c162e2801043289a841476163b067388d04436e3c689abbc218c676d257784de877cc6a921e5b04ad8356c10ca090b058587c2c11d616eb068d89a843d220a3b0aeb858ec19ce23411e3485ab44f6e3ca705eb49ede53623bb784ba828b2576f095d0ba64cede2d5a29b105eb8aa84116a08eb1d898a6de12161e5b1aa4486de2d5a29b105eb8c69c17c526b785ce8eade41962de914e58fc02456f0ad10fa04f2de715616bc965bc284416221f40925bc2a342d1a0ac9066485f041b421680979bc2b4c566e16d2939bc2b4c766f25370b694acde1b7a1ed30b298254c64952d378bed8db6461a5253786de87b4c2d260a9306018294c3d652e3785498ea426c6f0dbd04738285c15a616d304a98cd02786f0a930f594b0de78d226a112ab490de3da6345705198e55c133e0abf0be7833dc2bae1ebf16eb87e1413de225705374b75e4aae092d18eb8fd4c3dca) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x172b0b8d82f8c2caa44f12a7885c3475023630aa78c22d4c9e308931b45513c6166270f1045a8d47c91e3164d0af15c3c6137a170d04ba903c675020b7cbfb8c7e1419de57710bd753dc62c1608651e7755dc610ca7b70b3b8c2a84147a218abdb8c582cb6e33cef35b8cbd7c4d414b71840082f24e8e2097106b882dc42ee21f7104cb826dc3cee17770efb8303c121e0a01048085f24b8e216491ed587e641a8a66710f2a85e5418aa2cdab338caeac7faa0b611376822d42e1a160b04328dd6c2e3a1e7504fb571c6156e17990fd28cc7ae8e3255f35e082d84b8420d450fcc94ec41a820b410478833c41952160f058799ec440a225c104aa9a342cf6316b70fd285b243f7615db048b8a004643d53b1a358825546a9225c10f2d8256c1ab62051048582c2c3e160d6b04cd85bac1a36080104de8ea0416fa09750b868578c196a164d301085c84776d46b18432836f43da667310bfe87ff43c2609130459832dc2c160a9d06698205c3c2e15db0b1d8276c3cf6167b1dc19a344129d50b1845d8810c157540b18b5387a9c2bb60bdb04ed879ec10f63b82b398de4c43c8209410628829442d520b370fd8822ec157615db0fed85d9c122e0a17140088d3aca6315d9110583012f2636131049782f7c19fe68d128908213ac26365513f18504c6153a2556bf18da3441b1e1f0f0b278582cd4615631855c87cc4410e0cf905a182e12d463080104de9e34413360d9b05cd8242c16161f0b0f05878ac15d61e1b064d8796c19d61f1b05b599b442e1a08b5065a82df4c042084319ea85c8411421e2d06a1830cc17ba1e9304d99cf463da608e3054e8bd7c5ea620fb186987f6c15761efb068387a1c2c8e09670ef382c5c2d2e0cbd0f5982374135239a3044a857cc3ec656d19bc787792cda3080104de8203419420975301082df4198216c104318aa8411060ccd0416836ccb1a23d1f0b7c8bfe2f1a30be32c68c7e147a3d68d19028833843c160d0b0b858322c4b82090b058587c2c15161f8506b58266c109616eb06ad85c6cb442080d0f718318c1a9a164d06198887c185a0c3d0598595461b7a1ed30b2485a74e9221dfd05fe8268c1b4617a30b7e82ccc2c16685105f187e143fde176f2d2087f6c2fb617bb063d8a6541b9209c918a08a9ec3fe2097b1c4087d0417b63e230f9885a1c4ca968518400826f43ffe099b06cd82e6c12160b0b0f8582bac13d61deb0f0d8326c19d60c1b0f8d82dac1b5a72410fed835ec12ce4e910406832843cea09753010835fc16fa0cc10b608218c11060ccd04ae836cc16ba0cbd06d48cbc29d23080104de85c34116a0cb505be980842e4208a10f168350c17ba3a23065e87e1411ba36870ff75d2462c160dbd2a50824d41a6a17353d3087e143d2a1795062a87bbc18de321530709ef842bbe7d110b86835ac16d6090b0f85827ac3bd61e5b05cd836b45b7d7d118400826f4116a0cb5301085c843e4208a13e088242c115609eb0ef58786c3cb63d9506d682df43d260ced30088983417ba0d9b0b0f88de41616324d0fe587aac19a617131b455f046137a0d6b04cd91f84c0220b7d048d82c6c1616088b05f5857ac1b5a24bf1bc0580463dc60c630b26830cc776e09930f758350c3e16169aa3f0d578413797be18400826f4f1c2170d045a832d4c04217210450987841216099b1c5f9578612b60d5b058587c2c2dd60d1b05be8eedc2c9a1ee2b0f0c26f43c160aeb0f0d8326c3cb63a4f05be8e2fc2c9a0a4d19ea8862c1b360d43061982f7416161e93046d82fb417660da70b89993862bb6081706695e3861ad60b6b048587c2c3cb60b9b1c5f58386100209bd0406832843cea097530108577c198216c121b08242c133638bf06ad87c2c1a367220a1b0c26f43c361e5b066d82df4717e086306cd82c2c19d61f1b15508333411061fcd04ae85c4c1b66166d061987a9c11e60bdb0f498305c19a57a618400826f43ffe25c11fea82f8c13360d9b048582c2c15d61e1b064d8796c19d60c1b0f8d8236cf342080d0650825d4c0420b7d066085b0410c60ccd0441825742e260db30b36830cc16ba16a70f538269c1ae60da90aed82f6c3fb60c6f0f3d821ec5d722aa304d45e686100209bd0b86822d4196a0b7d3010884d467aa17210450828b418661e2d06a18293417ba1e93057282ecc2e260cd3040b8c9342bb6161f06d389a7417da15deaa50c36f4a242095906ac82d6413fa3bc93c9087fec140e0be30aed830ec13361e7b053d8242c1b9209c904f5877ac2fe20a0906d6826a415123ce30b1787a4c3cea0aeca690c5d2c3cb60cdb117f5948613b20ad10b025e4863f0a6a010fa75a4863d260cd2a490c2b042d820bc4a890c582c3f3a20fb195999b04453d6e218f208314414a20b37065b8582c3f3a6280ad10c5c34d44309bd04ba9c88616fa08630f71588862e3a167f106f5f0867a8e0dbcae10c7b4c16ca176504e787a7c1abe08df0fcc835142c160865041a82a745ea5602184008204474d21680afe0c2ae43e816fc184718882c3cc577c1847185a141b0a16b90bb15ef0613b20ad10ffc5af064f3e17850fc28795412aa1e95062a87e642c1655c0a6e0c5a7459f575c19878822eaab830865316059706199237a905a58ce4443dd69c18bb38245c142e234ea8e0c205c142e15db0fed8276c4d423f00a760c7b4c16ca1765041a59b063da60c5d052e830dc125e0bdf067f85bfcb68162c18f698bfbc1ad60b6b0bb58242c3e16088b0f0585d2c15d609eb0ef58286c3cb60b9b05a59f50418ba0a5d061b82fdc125e0bdf067f85bfc153a5b41865e8599c12ce15db0fed8276c4d4230d2bea0c36f43da6504136c0877f417fa09a306d185e8c2d660b370b0785bf416661fef0bb7969043fb617db135082a74cc81564192ec87ec2cc836c8106d69c9042c9d5a418f838da1c3dca30a6b920c5f6c18f61fe704e48372462820a090ff88a9ec1afe38810f3d879d419da17530aed82f7443c5504186de87b4c2ffa1ffd0f098244c19660cb7058782a7419a6) (ReplayFast.packedGroup 6 0x25590b4257d6614e208b104d487b943ff20b070b838221c190e15db05ed830ec2c7616270f33833ec2e4e354eb6acc22c4de514d598f698317414ba092f13508582c13b630a1055e525664ebe0cc8b8acc2cb47f9d515986ad85d6c12161f0b05458792c2e160acb3640559663d220d9eb32cc7a443f9d46598f7c85a12f4b30d2d0bdf5696694b20dbcb52cc34b417ad4a5986ac8f822e4b31ed306bd8259c7e820c5d052e87cf2d8b3645914828b4e49b3226a4b22ccb4e44af237a51548561663fd22a48b42cd42c474b1485984e885b44780150598f699ee6418ba0a5d2bcc98264117a1dd522cc55e663faa15d522cc87cf2f7334b990aea9a2647e814b9986de9c264d5321dd5069187c8c7d955d998bcc87e9413914d99856e87af2eb3316bd060c8dc62cb33175d0f5e51666d9520966bcccc209cda315999858b96262d3330dbd0be38309c144e15db061d858ec13b61767053d8581c3e8209c90b308d78c19f15a999384828ead533481936f48a004122e0b170aed87f6c2f8e08e728f453266131a17c704138576c3fb609172c4cca004f5d168998f3d9f0641af57099b6f494c62a1330961067c582663da60c5d052e824bc19fe16ff05df832f4195a166704b38576c3fb609db0bb397462a63372193d748bb2c3fb65d1984139a7a2da3308e734f453466104e7519845187a32aa333fe10ffc5946610020bc9068d85c6c3e160a8b04658322c1a5227410b405f8663c360d1b0b8d8242c3e160a8b0f258232c19166c80ad0cc7ffcd4331e4506b7528663c8a0b4eb90cc5f5450020917058b9f0662bb61fdb0be3992a298330dbd0f6985a4c152629c8a20cc35ec12ce25cb0f5e5a066104e31caa40cc32b45d967ae936f487f6c104e51e8aff4c7b4c2da60ad3054988222afd31ed30b1e878f43d6609a905498901297d30c750b365cfa62eba3b6711a758fa63da60c0b0ff987acabbd358a936f4c5f6c6f621fdb06bd82c5c71563360bcf4c26d469322e2cb4f4c36f4b15235e328f4c36f42f1a0b8d06da82ed4ddd3302b060153ba62f1a0b8d0bda8cdcacdd372e90b6f51ba61af6202ebd74c35ec12ce0b171e5b8cd82e5d34ce93a7454ba611d60ceb048582c2c3cb60d9b1950533a63c8a086eba74dbda447de098eb274cb4dc643e20fb0fed827241b920abb14ac8fe7448e540e98f568911c69155f6984ae832f2ded35aa9066f969a417e635490f2d8256c2eb6090b058582a2c1ad608eb0b758586c15967e69050e8587480526b71186987f6c12ce0c2d24b4c7ffc17ba0a3d065e85ba440117e6985e485c3419c61f4d05a6859a41a520c2d3d34c77a414595a69b5b89e1a498d209df3a348242c153a08eb04cd916a461a54c698b8e95ea2e8d30aeb0f2d830cc2fba2372bc34c318c153a1de304cd8366c12160b0b0575833ac145a1f4d0fe882544c50157a9b5b89b6a412160aeb0f2d88dcc18660bdd06b98a34c87531ed304b382c5c6f316da984758266c68a20bc31b1b916a63fb60967058b8325cc352086eb8d4c7d342cd20b5cb0d4c7b4c3bc61fa310879baa6145a0c2d0fe882f747ff60cbd04a88aedab55317f50f5688a1440561fdb0bed8209c7e9664a8ae54caa04d9531fdb2654c209cc95174a985aa8b9c4532164a99e7b8cf6289530a5306015e2a61aba0bb2ac54c344419221f40a454c242c3d3570a98b338259c2bb61fdb34e05fca65ebe36d8af94c7f6c6c6d6f298f72826a29e532c471b085dca62cce09670aed87f6c3cf65b29863d93702d65330a1065e52ca610020bc90b5887ac416a217511ef4574a64b2a27ad050b534a63d5a3ab6ba94c2004137a1fff3514830d4146a1ed70fbb82f3c193e169f0eef85f7c187e093f0b468ff542f0a1f850b77821bc3f325770b514c2004137a1fff3a648216414b21659042b87adc1b6e0acf0b678373c3c5e0d2f0f9785abc1a02087d17149ef22c0532e910f25500a63cf60d7b05bd8576c3fb6163b040b8239c2e2e234ebde4c7e6410ca45c925e4c2fcc2fe608550b2a8d5243cb6090b042d8224c501575c986de99484ac621f40a2e4c582cd6e271c90fc2933242e9d71c9a66485d3c5ca2164b0595881ec18c60be31ff882e6c3e160d4b054e8bd7c41f629930f3a8ee0c1a0a170f0b4a82654182a3cb0a664d3dc41a9d74c98fff9042413fe1dff0b1b85fdc3fee0b2f062f8297c3fbe1f7f25a48218c116a168d06b582dac12161f0b0f2d82e6c6a921ee2a5a4c7ffce612464933248219413320a9905cc826a4189e1e7b06bd8576c3fb61ffb0bed8239c4d422341174a833e4f8420bef05d287e144b823fd5104f5992610ca6a48a324c2fcc2fe6095526845a926137a1ed30fff8bfbc1ad60b6b0bb58ff5412161f0b044587e143caa0c550f0585d2c3c360c9b0f2d82e6c16960bef06b782df412ea08430f718318c18660d7330c489a84152209db0bed828ec189e15db0fed858eccb820ac913af8205c162e0ce70f3f87acc46820a93058e8302c2da56189840087b4c11c62d5d244487acc181644890b408230485120ab90f988821c2ce21fdb0453826b2851308e31c9787d043fb608a7175c826b42e2a3818a244c7ffc16427d093f848e4ba911308e3048b8d2142bb61f2704d65fc261a3e1fdb048a8bae29e130801065a85a041b3a0b2114c98a56448e56b098bed89a84725d73098fff825141add63098fdd82dec9b817d0986c98942aba1309bd04ba8ad529a13080104de830cc4b821e5b06ad8242c3e160d6b068d85a3446be0a8ca084c2f243f724b710532859943cca096506b28235c2cee09770f6782a7c10be1e5f0baf828a43ba60ab13604c7e641a8a7f7124f88582c10ca6b7130f88bfbc16d61f0b05cd82f8c2caa0d553ef8833bc153a2f5f17a9883ec61a61fdb055d87bec1a0e1e870ef382c5c6f1e17aebef8c20041ad6176b04858222c3c160b2b05a583324159221f119f8527c616c2086520f8987c6a242168ea0f8c814419c21e0b06858322c12160b0b054585f2c2d560d6b04cd8216c1096))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x179f043f82efc173e17d70b0599992accb6fc13ae45999610ca5865293285e143f0a15ef3db8859baa4cb3fd538328947cf0ca080104de82a342d1a68f904ba85f04cc71786592e088142b0cb0d4511f782e94c8f170658bc78351447dd6065aad293694a4f253b90f6f829fc185e179f043f82efc2fae086506a28582ce74b6b71209854e962fb60c0704738e37470962e94b6d2c245467114da58f4b94ee43ded55a5862691a92cb4b1f9d177f516964b2a3f151f805669615222a94b4d2c264c1a8549a58f208250418a20a512452829c2fd4b0dbd04718794c2be60aa50b6187d8acd4b0c61144851a96e2b257252a1283504168208a906548583c161e160b054e93292d94b0c650f645329610ca65990b338259c2bb61fdb0bb38285ce7d148a5845d82aec2d7615db0fed830ec2ece0917050b8359c5b8957258f208250418a20a510b2887944155216a904cb8235c166e0cb706a2829c411760cbb0aed82f6c150e1767048b85c1c1a4e165706de87b4cb84a1eb326128300c10860b2d2d128255c3e2a16b90b42568963f0a3fd51190947e440a20b6105cb87e94dc415c25866e8598c17994c258531857641809542586de98c142f0a1f8531e2824d4166a1e9f05ef87bbc7c22160b33e2829c419760bdb069394f12cf8b08b139e28576c3cf609a9054e93ce2e78b092729e2c5d741b9963c586de91b1412b20d5905ac8273c125e0caf05c087d3c169e15d1336282a442c1666d9326c822c43cf615db0f5d82c1c89f256c58604990e2cd8b43f91c0251b161b7a1ed32d829231413460da305d185e8c2d661fef180885dbcb4821fdb0bed89a843ce20cbb05ed8349c4a0948c58f699c514d68a0b650fb287ebc4d4215d104ed8576c160e0b470ffc835e42c164ec0b5a2c9a8413b617db0aed87f6c1176177b04938599c1af61e27058b965145002086517af56516183e08ef0b058d53ae28b0dbd0f699e914c48a1e1304898307c700a1fdb050b8582c10ca7444bd22c7b4c16ca17650fb285cccdf0a0aeeb122d0b649ef22801262294e141b5d4c458ae891112e88b0a9d0669551161216099b0f7151116f1f21e71045d832ec2bb60bdb0f3d8589c3ef60d2704269c212df0b1faf0ae8879c411760cbb0aed82f6c13b60a8704f385c1c8e09538598128d2147f8a38050fed85f6c11ce2d39362c822ec197615db05ed879ec2c4e1f7b069385b9c109a48850bae82af4950a16d104e887d0413523ca5055c85c54eb714a8586de87b4c11c60dcd05e68260c180609630b5c828cc14ea1f410f9883474eb721715059e522162ba270858bae87b4c1b9a0abd05e68598c3d66093d04d487b9410da0ae8a382ddf04f78225d8ad82c33fc2dfe096f0432935647ded6305b6828582c153a0d4539ec5b416940a0a650f6782a7c3cbe175f348282a74e9b16905a88285f54e40a2800a882c2a74dbd25999176587f6c180e0d4536ec9e3e415ba16d1154887d04fb721670a502c582c88097205848b85c5c47e215db0b1d822ec16f669d8a602c238c1b9a5dd904e6590162cc217b8a202c7b4cebf20b61054e9bfe416ca176504e787a7c1abe08df277c5bfe6b7f2163f059f93ce455220d451f08879c2b7f30dbd39fc82ff49bf173f9a6fc826bcb33243f98fed8301c1a8a08651de4537e61a8a6f78bafcd1be4136e1e770bbb8303c121e0a9d06a29f2e2e3f30a91178a547e6137a2321105a8987c77323548b77cc7e749df30d450432820d4637254b8a37cc26f484f235490f2d8356c12161f0b06b585c2c1a360b2d05468987c606974f9a91c9a3e2a9f321211b488b58289f31ee50ffc5e3e63ce22bf136ec5a3e6100209bd05968ff54cb72251f117782a32bef30c090f365bde6cb324f798b338359c2bb60c3b0b5d9dee2f6f3175d0f5e8599c3cce096706b38576c17b61fdb061d8276c3cf60d27063d85aec596e09cd05e69370414ea09d104ea8f2942ce14179a73c9c9e4596e1fa526e0539e61b7a0935059a85cd419fa09cd06e6859b42ba23690b93cc26bcb4b152799fe787cb417ad427985968ff54151a0975105a531e63f3a0d96ba3cc7e74156d5479844a826a2c8f353b90bc7511e62e120a24bc3cce5446a91587985968575ad0f31ed304ed879ec15f609171e5287d0413521eb306c48a082ef7316710f3899ee62da209d11e525eee6189a7dd8addcc790c3e716bb986aa891447b9262b8a9dcc7cb4821163b9aedc8814287730cb936dc5f6e614c24db8aedcc2cb44b816db9848a87c929b7308651c6e5d6e63c0e0a87232c596e6165a3fd5366c5e6e61b7a177d05ec5a6e61a8a0865161b88d0411ce0ce70fed858ec55020a3b13505dae611460865056959ae62faa28013ae0829c2b573096105c65aae62ece0c02a55cc7b4c19661e912e9458ae61a5a0be2a15ccc52ca3d17cb9accc9b7a43fb626a104328c34aa97308651fa9592e62eba1ebd0b338259c2bb61fdb04ed85d9c104e3f4b3cf45fce6103209a8af9cd996410ca22e8a79cc274459c17739ae9c8276c2fb60a3b0aed87f6c2c7617c704938789c19ce3499042689812ba7308e30fa08b4e43e6208bb055d8576c3fb60a8704f38209c1b0a20990bb1584e611e20af1058785d74193a09b50f368f4c466c1663985be918e63c360d1b048587c2c3c9608cb1158548e610024bd906aa8d5243cb6090b0f25835ac78a20ac8b21cc5d74153a1ebd0b338799c1ace15db05ed830ec13b61e7b0fbd85aec135209d10538879c415d21fa10f7282d3c3e814bd9a1ec94762e7b30865336054f665d962341161b50f66165a20a6beecc7cb4ea515dd98ae88258adbb31ebd1a588599c1ace15db061d879ec2d7669d98b38879c42e622150a8ecc2004165a25ab1fea8aee42d196ed9858b87f6c6abd76d98bbf85c744b2966d98ae8993647b020a70ad6cc5f6c180e08e7396ccba5446827c21067c50b66122e34850aed8c812d9b30b2d06ba82a32e9b36de9135055366165a1ee2b26cd7d6411760cbb0aed82f6c150e17070ffc85d543dca) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1e4b0b65823ac1336172b0b758346c1a560acb23a696332c99b09ef0b9f85914b7e958cd86a2934a413de2f5318698cacc41f61fdb055d87bec1a0e1e870ef382c5cc319474d840082f24c61a69b906a2982d461a6092d0b5682e3c3fb6173f04b38578c10c60a6f0b7c8d8c44c1217051838834c41a522471123c87b043c9a6ea8b726dcc34157d4e4d86a2934a4133e0abf3a26519365bda31410fdd8576c3cf60afb04d485c5411621e3d24ca57136100217210650878b2e89b0bc934dc982d45ea630d31959883ec125a16ad05c787f6c2e7e0abb0f7d8341c3d0e1de7058b8325cc5726bb912e08a82c13360d9b05cd8242c16161f0b0ba5878ac16561fab0f0d833ac1a96688d0b74834a448e2418d28c6c27bcc31b378f053750636137a1ed3394687e8c18c608631279829bc16fa7a8d86b98210c3d664c1919075ca3617926c8d3846835743cd22a3112795b2361002168104988228419422fc119008a47465a9688d84d4836a4486d708d840087b0419820ccca046c5f6c3fb64f291b0887c5445b1770d84cd82e6c12161f0b0f058786c2c56214b1d545cc363d5a790ca986df434c61b1ead06a28eadafa1b60b505d282e3ada1b0d3f0f5f87ab4f21a1f55056a93be2f21b0d450f48972a2d21b09bd0fff85fd4daea1fe304098584c2fa61fd30b9b822dc3c1e0d0f0f5787d7c1a7e0aff0bff87ef42bfe1f9906a297032f81b16ad2ccc57036bfea16a505d29ffd2e81b09db0bed828ec2bb61fdb0b1d8205c162e0ce711a085b4c6c960ad2bffad82d43c9d5ff5a1ba8582c9be94ff5841a8dd6413521e3d048c51fd6199260290f1256fd62d5a6de9362c52fd615760d7b0fa38da1c135208b10b8a8ba2c3f614df58fdc82194946a1e4f2f7a8814419c215e10f058242c2f9616ab18fc821546d155ef5b5b89edd4103e4131049685ab418fe40f51a288365410aa0d55367a8782c121617cb0b558da2ad9eb08012dba8242c2e961e2b059585be44c1217050b40834c4196a2c491ba0503d61002099b05cd8242c3e161e0b05b585a34d9b22d48bdbacf3bc3edd5b7584008792c1ad60ac90b469b3646ca143758fc28207caee21f6eb6bac26f43ffe7235065182a8c2d461ea30419878dc1a6e080f0507822bc12be0a3f047f82ffc2f7a0c7d0f7f87e64a0ea17850f2a8255418aa0b2d213a961d4f8e94275bd1a8293af8eb08010f718266c1736090b0f858782c1a960b6b125b561d640a21e0b04858266ca9b15075acda8b6a48f6a7a350527881443c16090b04cd82cb42bc547b5a5da85a94c16a0ba5052752ed610024335052782cb42bc6099b05cd8242c3e161e0b0ba58352c16d62451125b566d63c0a40b50ef9836542caa0d55325a82194c16a0a4f054e91ad41a8a6b7112ab51ad6125a16ad0af187efc13360d9b05cd8242c16161f0b1ad4833ac18360d4b10cf82b22c96b0b61219a8293c40a2232106a282194125a4130b05ac3514946940b592048266c1b360b9b048582c2c3e161e0b0ba5820ac16560ceb06a5914d440a20a4f219ac3514f4697d3594008245c162e17170aed87f6c2c766308a29ac2f2416de09453d1a8293c48a25635066482b244ba23571063487ea43e5a08ccab1ac5a542f4a09a52d1a5e8d618ca4a34ad1ac34144c121f38a51ac2a44a24172358fff9d59413fe1dff051b858dc2fee1ff705978317c14be1fdf0fbf9d2541a8a6d9534aa82194ffa9603584e48e54cfe717fd58fff93754cfca1e7b06bd8576c3fb61ffb047396f565d2a38dd3e6a835bae7ab0c6b05358242c3e161e0b0ba58352cd9014dd5ad6a83134165a59d512e0881448df159d58fff8313cd8aa1df331f48ff548df2345104cd8242c3ed61f8d1c9a879d43cfe089d187956b563ffe17bf3eec87cb44b8220513a6a8313af9ab0dbd3584857641b720c02ba6ac7ffc11c63fd53eaa877cc19aa63e9315c96a54122e0b1724448266c2bb61fdb05f78242c3ff61f27047394e9416564db904d68347c2fb216710bf28b3e2faab1fff278485c343cea1e7f044e93be441f639532a3c8efead2ab1fff056a85b543daa52550bdf9f7643e5a25c110288313c9e123fd50b86879d43cfe089d107d8a64c505d5255ae2a87ffc174a6c55062757156872a6c5586ce95e5298ab08e3055d8789c164e1ee70fd882134116209a906748579416d217cd04b18882c3bb2080717d883482af2b32b3107d8a64c72a609c904d4822243fd21f410b6898a02872b1fff062798ee4e9f16d9585b09f2529b2b0dbd0f6982b4c2da60c731b2587acced2a44a8a4cac2a2412317195848b85c5c2bb6163b05a382deccfca0834a74ac7c4c1105769586de85df42f0617b90bbc5ea5616ea69a4ad4ac22ec2d7615db061d8245c118e4295b1f4820d2f92b1fff05488313c174a74f8ba4ac7ffc2f0a1f850f2a8255418aa0bef06b782194f7ca0b61054889a84f7720c4f04ed8776c2fb60a3b0bdf8576c17b61fdb0b1d8574411761ffb05a385a1c1af60b17067399f94c7d21ed32f0a822c413521ee5041a87c54150a08850f598598cb4815e158f69829c4125a2341310a85d542e2a1f1504d487acc2cc61ddd05498db22c42b09bd06de820d43dca09a93f0c85ba4efca17790b5c8300c14060b7d04ba82a341ad6176b04858222c2e960b4b12388e302efcb1e790afc85a12cfcb0999054c826a2f7cb73e504cc82a645c5e09a8b9f2dd3942ba275e51ffd87cc4d6126de58fed82c5cc7d175e5af728ffec11621f310fa082764d6121fdb06bd9bca4722561e58f98832147ab21f40af72c7b4c13b617db0aed87f6c11760b0705a3835ec162e1fb10458826a43dca08350f8a822143d66166305025d3963ffe17bf3eec87cb416c260e4ac72c5a143bf20b78a472c2aec1af60b1714c7583963ffe08e334688313c3f4a636504d687c9c114e15db0fed8276c2ece0c07396c5cd9619f27c21057c58d96faca2d5d16ec5f5962fb638190fed82ca45ab175658fcc98194125a16ad1fe7904249b4a1edf053f85bdc185e) (ReplayFast.packedGroup 6 0x9db14398576c6c163772a07ecff543cea0d45205891ef4111a737d0aed87eec13923b831b0594cf412f5737d840082f2412761e7b04e387e9cb65215f5059e87f6c2dd20b291b058fe8c2c323687047287ec43fde09511a90834a4d8fa0d551aa48796c12b6090b058585b2c133616eb0af1830b4b89a1e4d0b4082b0412d16c7d840098ae45416099b06cd9713412160b0b0b40878ac165608ab0f55823042d820ac10fa0835842fb216f91a00834128f7b08010f9a832d42d020b210fa087fc41b921e6d0fdd82eb42bb60ca6a6dec5d74947975bd8bb682a44c0ba1fbb043d831ec14f6167b0aed82f6c3fb60c3b0b1d879ec3bf60da70b6387a9c12ce0a070f0b98af492ba1fff043f96cf4821162bd85e182b4c2da60b53239e835147e020cf9057c9ccf4be7a08dd0bd685cf48c9a09a90bdc82a2412c217ecaf9ec32f43c7a1eed04d485fc43cd9673d981097ab28e7b175d372e85dbab67b091d0bf58df543fd5733d8490859d2a67b0bdb043382cf2867b0a9106a298a02ba7b513d1b145b4f64dfe0cbca69ec7fec180e0a070aed87f6c1876091704b38585cbfd20cbca89ec786c1a36171b048587c2c15160c4b04658322c521230210b5889fcc18626518a51ec7b4ccfba0a5d0b2e87974186e092f05ef833fc2dfe1e33065e8799c12ce0bdb0fed8349c3d4e16e7063d85ab4f2ba0c6532ae837242d260a6d260259f7683ba1e4104a08314414a21e51055482cdc196e16ad0f5e8cd843cce0d670fed82f6c18760a1706328349c2dce16bb05e6829c4128a54f8a0eec7b4ce1ba09cf0f4f8357c11be09330b5687af42cce1e6704b38576c17b61fdb0b138329c1a4e1ea70b73831ec175a795d0632995741b921693053682134980970dd86de9037417fa495ca06ed8d742d5a7c0d0f5e9b7a43fb616670f33831ec134e15db05ed879ec1a4e16e720bc58d7618ca2595050b87f6c12ce30c2a6aed53b4f1d9755d8f1b85cdc7f9d655da5f48b5828abb0bdb04bd5e5762d5a2cb710d987af292bb0dbd0f69877f413460ba30b569ede2bcbb16ad282e5b9763f76087b063d8576c17b61fdb0f3d87dec12ce525d1978832f2a4bb17f128b65897640120cbca12ed317419a61e3d1b968285a98bb0cd3040b8285c2bb61fdb0f3d8259c135208dd0f5e5c176c9c21e7aa82ec351480b9605d96f68c50280bb160b043291692bf3b0d2d15ab5be763dea0b3ca7cec5e34171a0cf9057c8258412421f40adcec276c2fb615db0fed822ec1af616713e76879c2bb3b09db18509d6629b3b0dbd04ed828ec413a15db0b1d85f1c19ce314b0bc682e341b6a1ec306015fa7613b61e7b1d155ba7613920a07061d829eaad3b1fbb0aed8261c2e897a9d8bc487d02b53b0dbd0471933b2953b54ed3eb65ca765f820bc90fff83054142a0d290619828f41aba0c630f1687fd41999789d84008efcc3cea35bb05165c276137a62b904cd82e6c12161f0b04158786c2c564a2d063c829e4cc3a08b905be835d4116a088ca98edb73468a1631d8b5e8337469117d1d8b568f912ba3b62b905cd87c2c2c560a79063c99874100209bd1a5382f8c7faa099b3b868242c10561e1b045c82df417421f03044659876100209bd04a1858e44b823fd5044687f042d01621d8eea8a0046192330aae0ec30cc92d2095b05858586aa83b1ead340e87f6c162e280110155a0761b7a17db04138239c9f9a0b8d0bc685ed43f6a6ee8a7f6cf9544b823791247659fb610020bc904de85f9416aa16f9130485c141a0a16810698824e41a520b7d0f34829a410c616b506665e7b617920a95060a828541a5278a90619587b6137a26092ddc83412bddb29a7057c5bbb6180e08e719ec93f34534d66ed8bf28ce028ddb17e314a08318c49e56aed863c829e41002374b04de58bb63baa7d34a176c582ce1597ced86b488192b9db09d90aec8c82a99db0b430bb15d3b6608a45acaa76c9704604164ed86569326289db1ea50b0f5e3b6deda3e55178f923b62d620c3105188916410021e0b0ba590db2dedb080106aa8d5244b821e5b0bad8242c15160c4b056585ac418620a3121b6daab42d017d6d92e09a5b41aaa35490f2d85d6c12160a8b062582b2c9651696d978f921b292db17cb0b558ae62a2db0bd1056e87b9415d17e6d860a85c12bcdb2501315682e4c1865766d85228c34c5ea65bad0fed9dae41a0e0b173a365c9b617920b550ff2820541a520c3306ae8b82a98db268b04005d1b61972091518c28794c1aa61ef91e7389e1a90db25c13fd68242c18963f3925945feb62e9652acafd6c2f2441f6688d2a5c85ba417ca347106945eeb6148a5bad840b8585c2bb60c3b0bb38281ce6c943ad866482b2410021eb10b58827045ae155ad8fed85f6cfd5945ad8fa38259c66c216bd0f6993ca46c2209f3146c506b63c8a1f6ebf56d62a499515ead948492ca2dd5b17db06038209c11ce3cf70fa093f34b57208f8b556c2f241a52172d13a054ab67caa4b28b156c2f2416aa25010672830cc1a52083d1913552b61b7a0935069a8263415bd58ada8ac8796ad15b20e90bbc522b6148a6da4b856c2ac4d21a572d2056c7f3c3d5a5f38af96c322413922e090b925dcb64d4a1670ab96dacb42eee0cf73d96c7ab410ca790cb596c36f4da1a6a2d049a834d4865b3f17056f835143d222988a696c5a44131a29890be387f1c104e0c2704ea825142bb60bdb0fed830ec3cf60917069d82aec12ce3361053d85af41b9217691ba45a8b610ca6bcca516cdfec1379722d86de8f4743fb617db06038209c11ce4fcd3a16c5e34171a582d049087e0cddd1582db81687de412c21f40b816c36f49f9a178d05c687de410ea6fcd86e18300a9f9b35e306de5df362d7a1f5d1a4459f362bc6086305be824e44c416bcda986977342f0a1f8531e6dcc3413de5b71053757736d6e279ccb6e6c266c1736090b0f858786c2c563aa8bce6d393417e617f306ca821541aaa7ecd39868267afd9b6e4d06198796c12b60d5b05ad85d6c12160b0b0f858222c1516))))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8351bac826a411627b52bfa9c7b4c13660c630f5999d4c176557538b7c987b2cea7095d117151d4e182a23e6bda9c78f417125352b5a9c26a4794a1e3d135854d4eaa860cbcb1a9c25d44ee648f104465754e2dd21e3129a182f74431555538400826f43ffe7a5305f98d5243cb6095b06ad8242c16161f0b0f2585bac2c360d1b05a482df42c126770bd29c2004137a62b915058266c1736090b0f858786c19360d4b05be82d24154209a10684878b41a860b73144e5214e137a0b7d2e848aba41a3540539aa48796c12163500b7c9df30c156d4f93bcc99364c2ece1f6704738576c17b61fdb056385a9c102e1f1706e382e9c1af60b1732f15364e46826b2306a29064c77fe0b16bcc9c599c12ce69938aed87f6c2ece0917050b8b53a8327512316a78205c182e0a170b0b8576c17b61fdb061d8791c148e0a072d895ca4e57fe1fdb0f9d82aec1af61efb068387a1c1a8e1f4704b387b9c3bce0b17064b85a5cdbc60817060b8585c2bb60bdb061d8276c3bf60da70bb387a9c140e4112ad89c9a84cc462e952f769188cea260cbd29a187d7411ba1de51cd15d44e3c7a163d25b15944e137a0b7d0b11922a43c356913b3b182d8c751d71138f049444e15d216f105a45044e3da6761305b285d941aee4ef8bb09d484ca825561385e48266c1736090b0f8585d2c1a9667e306945484e3da608f1067882bc49826163d21a15304e875216530ff65504e902643a90f1e826a41a8a26a11ad35204e3da60a330b29858f4197a5343046e82254d0f215f30f4091f8acfc709f105a451f8e1b7a0d4513508e37446825eed331185b0c2f7143e38f0d8b0d41a355de3a98e9c272dbc77fa323715378e15a67a630b695578e188a3190b2f1c7b4cadc61eb321d482a4c3eba5fe92bf48334c2e461eed0b36825b4159a1e210b3a55b8e2ca6215d38b151b8eacc623410b918248c2ece1f6706738576c17b6163b056385a9c1b8e0ba7051d85ab41a8a26a127609cd8ad1c709691ec585b2c52823db0b071c2bac14b61e5b066d8862c18a60c331aa4823cacec716530b1e82fb43fda1e610efa52d8edf8609a8b9b1c7b4c11c671630f599306487521f5d0669878f4afd21eed04d48358c2cda48e50f688bbcae2c716530b1e8334c197a53430bd68830c17da0d890efa5598e15a616d30b299e98e16a61ed306a293b04a2462d4f0f5989a842ece0c730649821cc2bb608351ed1827ec3ff60c95067c82be46f1e0c8505ec828843f617fa38478833c415e208a906c0821045a9e17670fb38576c17b60ac70b538371c174e6d432ad19768e15a616d304a98594c983155a3849185ab42cea1df511df5668ea546171ab4d1c224c92d949a38bd69aca2e3471ed3047187acc122e4ea30aed82b9c3cc54ea3848b8345c2bb60bdb058385a1c2bce16052d4e85d54170952a385458d49c8c7142a386ca8a9cc6a915ca39b1b9b50c1806095327615528e6db25ac2b251c9a841a8a3292bc51c5ab4cdd158a385158242c3cb6354918ac858aac14709450b025028e1b7a09530fa182fb2de477cc3055f53c8e122e17170aed858ec2cce0b7b157856c8e3f32730cb591c79ec1af60b7b0aed87f6c2c760817047385c5c5e6d4d23901587f6c2fb6082704738fd2c645559238f0d8c4e4123549238bed9c48e6192512384ed828ec2bb6163b1b8f5788e10020dc10f6c5388e2bb61ffb0bbc5588e5b021ffab311c8d04b7594623ae76836f2f44736211dcb5688e18c61de2b511c582c19a608170f0b8576c2c7609db0f3d859ec77054c2386de824d41a6a0bdf0b1f87b7cc9da0adeb411c276c147615db0b1d87fec19ce63c2bfe1d570c16f95fc3a7e182f22df870c951e7353f0e2e961e2b05959230c1a5147c3864c87a6413515bc38fff833e4bdda17d933768347ac7870dbd15b98a7e415f15dc3865c83224be5a569d04e45570e137a09030f0182f12f387178d05c687884685949c385139a6642c7616210b0382be2fd8776c31c6e8c604c8094ec38fa182072ed870a452d6c55b0eba7a4d5cb361c7ffc3dfe15ff292156b0ea586257311a052b0e3ffe15ff119054b0e61e6257311438bcdaf98764c30fab824dc10ca160b3f9497d0ac9871ed3286182d942eca0d5f38615230e2df27e6cb861c582c9df150c3aca182a44c5da0c652fa1cbd7c80525b290fed82c5c77061fbb0b3d8576c2c7617670f0b88d3aa6870d7b04b39897286871eb30b9e82a4c12d96d4386de85a4c7de60d6caaa1c7d742e7a39a30baa82462b2870dbd0f698328c1b4617a3060787cbc3cbe17ff0fbe85bf42c660b330b0583194eb7a0d7f26de821fc15227842a921d2a746c521e1b068d85c6c12161f0b05458312c11960c8b339e5e10ea1627729314182f0c1a8a6b8304ed8776cff0715db05ed87eec3ff608170bf38272419f20ad3059285d4ad7076d830aed87eec3ff609c906e4833e42cc22e40b6c1c2cec3cf60be72d9487f6c2c8e1f471dc1829ec2cf60c3b0b1d8281c3c2e0af9067c82b4c2ea60cb91a7c87ae41a4a1fb10fa0832c4106a09d9059487792c50725c13c7e82374b5fa71fd0aed824ec3cf60afb04e396ca413521fdb0b2387d1cabfa09c9053d830ec140e0d4504008bc546d0e173d1fea879d42bea1fef1a909740c196a68030b4087fc447315d03840082234f4060be314a08578c678217f3042a8595410c61e5b13108242c2fb208a10b558216c16f21681044987d6415820bc4bd01c20041336090b0f1582cac88061681046087d04794a0d61048c85be42fb20be506825100e1002093104508f5c2d00708010f9a832d4617616810b89824c4a7fa62b915058266c1b360a2d048582c2c2c9a1e5b046d9e7b471e553fd86ca8d52412b60b5b2efec2c2c1116172b06958bf02abfb7e9d040c87fa41a8a1fb1041a82b443bc971fd8fdd8205c13920dc90ff8831b43e820cd30b44822242ea609a922ae85f9ab5fb09db0eed85f6c2bb60bdb0fed87eec102e17e706bd827241b9209a90636832246d2978fd865e82f7481fa) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5deb8400931b492421680baf5c5a74f98555eb8f4982fb2cbd70b7b10f6517ae2cce09670aed87f6c3cf60c7b10f6547ae1b7a08e306418358afdd70b470fa38576c3fb609db0bb38301c4d425eecbd75d8aaca9d64baab575c200417921fff04f8857c4e9021e1d069485a043fba1e310bf4553ae100209bd0fff835bc5a3a17bf2f358242c2d560c6b04cd8216c9ad60d951aa48256c1ab60b5b058587c2c1116172b0b858346c1a5616f91304834142d020a432835535ae137a0b550ef1828542c060c6306198356c2eb61f0b0545832ac1596089315fc579ae1792174b0f1582cac11561e5b1aa4921ac182a17e5050a834a446f20c3304f88318c1aba1de306cd8f62c16161f510fe587aac158a55c30f6c521ae16aa2b392d55541ae2be27fc2b035c2004137a0b550ef18580c18c674a90619827c41ab61f0b06558f21468014bab8fff82fbced861fdb396550eae3ffe0d5504ca891442e961f4b04658332c12160b0b0f858222c1336172b068d834ac6c520cbf215587f6c15760d7b315596aac17de62cb06b756aae137a1de30b019944c14863380b155c24b4f95542ab8f4e8c34af9571fff26558b474f4b14cab8b38879c481561e7b06bd8576c3fb61ffb0bed8cf6419f20a211cd2502ae3ffe16710f3887da41a5a09a90bdf85cc4bce641730b68939cc2bb61ddb0f8e827ec3ff617c705ed82be4f3720dc705ec82fd41b6a0d8cbc95c7ffcb5960bef25618d48448a20d6f16ae968ac15f20cf90bfc87ec414c26b090fed835ecc4555a2b8ffd8301c2bb61fdb0f3d988ae179209bd0fff835bc3dca2eb9168e826a41ae617bf0b7482e941a5209f121e585fcc6a921e5b06ad8242c3e1616ab04cd8216c19560d1b0af18988410c60b7d049c88de411261ec4a1e5d1bb449e6099b06cd85e6c18c60d5d048582c2c111643e31ec5878ac165608ab0fe587aac19d608db0b3599fb477421f5111bc82b143e261ed8ad65ddb0c3fb60abb3965c35ec63e662cb8f6987b9413ca2eb93411826a497ea0cf30f7982d8c11621fb1168382fe43e820ab911315832e3ffe6955050e8587441f630d30f3f87f6c3df60d6f05e487ffc3dca2eb90b7c826a42dd20d3d0694827c416920a09048c87f441162170505f75e52e15226955050e8b7ba929708e304588ffec2ce2414b8ae8826b2fc972d99048c5792e1af61f47058b91f0c8529564b969b9c48ca945464b8fff82ac4d21a0a1d230585efc10ca704b2e2598fa4d0955c4b848b82c5c2e2e15db0fed858ec3f7617db05bd9102ad0971fff2ff99602ae0970b2d0fff9e42c189e161d0f3f91e2c17aa67e50f3d9f02c1af5478bb9058351492461fff364582fbc9586352110288914463e615d11350883ec83166281277c87f44143209a91a28836a41336090b2fe15062e17921ee504d485ba41a5209f1135082004c5021fd10b9887d044b563451046082d241336168104d08cdc2d9172bff13508bd4c41f61fdb047d8341c3d0e0b17064b8e014a6161ef93b85952e4ea16171510a898a02ee1717552d85836c42da25fc10b4256c2ec5021f310fa0829d498a9530b8ae89f42cdab26280be85c7b4c106a17150f8a973caea171f31045887d0489e609a8bc85c2e64a21663e906a282a44af29510b848b82c5c2e2e15db0fed858ec3f7617db05bd8b2dc59f5460b862687cb47e72086524059c82e2faa520bb1f48245c162e7c0b8aed87f6c3ff617db047387ffc4d425bd4a205c7ffcd016580b85d28313ad0172cb735395202e3ffe7bf32d79879fc2c3a67f3062757fce1a8a0a9114c98cacc41f66a72b3f9c351415222deebdf9c5db4e7e667e51dff835eae7e70d45315c8a82c13360d9b048582c2c3c560b2b050d8796c19d61fff04718affc3fb60abb06bd8229c162e09ad289189a847cb21e710b3882fbc12a21fd1394e56bce3ffe0cbf0f3f87cb4cd860b99348685874189d5cf384d487acc13ba2e36ba79c7ffc2f7e43732c79513ce13ba08091a79563ceb43260f326549c3ce3fb60d7b33f2583ce99521fdb055d945ccbce60a3b0aed858ec3ff617c70673836f49f9a178d05c6833e41b6a6fcca1b9c27542baa497304ed828ec2bb6163b0be38339c9f9a09b50bc65a5ce3dba0972a4b9de6643fb65173855d835ec82e71671242c887cabce7167133dc887ca9ce7427331f4821949b3a1fff04519a86483656a738fff91f0c13920dc90f529c6ca84e70917058b8576c3fb617c70bed8239c85716473925487f0c3c36091b068d85c6c12160b0b0f8582a2c3c960a2b063582eac11960d5b0645891446a92214b26d982d241a121e0914598e30410f20ce5061282d529b67080105e4857c413e216810694830e44dd208c5043c5c6ce7fba0d1ea8d9dcacc3d524f32a0d9d72cc2f8e0c2705138576c1876163b0bb38585c2c0e3292ad59c5e34171a0db519b95cacec5660bd5282c58acef966609925cc5f2ce2faa5058ae59d30cc2f1a0b8d0aed82ed43ff650990fa05e2ce17b21f78ac59c276c6c1a09c906e4976742faa5b9ca059c22f43faa1f3caf99c576c13b658a8a799d2ccc11ee1e9f0f489308ca95a1fd510c49c96296671ed32a1985d943eca0d7704e785ca42e661f992b2c83514c9721dd5265487f6c3e760abb06338259c43e616710b689a8cc2bb617c70bae826d4117a098d3b9c9be7419616a3384ed85d9c98661f4127e68289c14c2163b0b03833e2986709db0bb39a7a2a8670dbd24e9825641ab20bb705c082bf42eba09b50f489df4c3faa15d505ea8c114e4b177d3accc87f6c13760c070f698351416f21dd50fd287af42cce1e670aed82f6c2c4e0d270b7382134980a2e2d1cc487ecc18123870a4e9d874c83a61f9925cc5874efda641d38fcc984e2fda75de90fea9c9643fb617db2c5455b4e3da60967058b98c7466c15ad3844c85cb49fd94ad38f698e0f42fb658a9377650b4e1ad678d2be69c36243e815cd38b2682232d9a720510af0825243c16090b042d9a68af1a76a2104465634e2fb626a11e925234e122a) (ReplayFast.packedGroup 6 0x8153936833941a521e09061e90b1a9c4f62b912e0896ac5416099b06cd85e6c12160b0b04458272c12d61f6b066d87b2c3f961eab0f8d8236c2cd668c705e482d54e4da1fe5040a834a4ac260c3304f8835743f8a1f1304b49788c158967c78400826f43da60d730f5987d74197a0bdd04798364c16fa08b50446835d42d0215f10b6c82d24104a0ac4ace3dc6a4169969c78400826f43dc6086305be825d4111a0cb50b2685a044ee67d0924b459b1e17920da9046e87b44d58f7113069452b1e3f62095d2e4054b1e3cb62e2706ad50b1e2fd21e3119f882d22d98f0bc929a185ba411620d292263c246413e20a0905a45a31e152a0ae51843830caa18f0a092b095831e50026ed92ff55fd1ed21a36290b8d8b49cfc317747b2a395d1ee1e664dab3a3c2874d68e161d2ea3825fad68f6f23052752d1e2c3a5d4705bf54d1e143a6f930b0e827dcba8f729336a3caffc3fb645acbaa3c285cc945554785ee97da2ca8f1fff05589936c3fb60abb06bd823ec3df60d070f438591c1a8e1f4704538319c12ce1ee70ef382c5c192e63e9360387bfc2bfe0a370bfb9cc1c189e6b8705b089a8413b60a3b0aed858ec102e0ce711a096e1cd21a36290f0d8346c2e36090b0f8582a2c3c9608cb064589144d30d5b87850e89cdad70f668724c382874d21a36290f0d8346c2e36090b0f8582a2c3c9608cb06459e61e48a2205134c3c2e94d90149878fff8238c65663e593b43826a411621fb120a5835baed0f1fff0f72835bacd0f1ed30fff820d4122a1f150b8a8347c3d6609a904d2836a4c10e0a1d19598f9644a4e32170549857742da6097328f585b34ea161fb0b043da4346c521e1b068d85c6c12161f0b05458792c11960c8b1c608914440a23546b983c7b4c3ffe0a913103820d417ca09150f8a85c541a3e1eb304d4826cc1b527a07050e82274d21a1e7f1b148246c1a360b0b0f8582b6c11960d5b213d8e302f40f29932b258372413923e5d06b48e14ac40f1fff2e03835baf80f0c2112395701e92966f28b603dc3ec2eaa4dfb3bfd87e742e3a43fb04478f3bc3dca26a10b08826a43bb64ffb05ed82eec18914ffb9d7f8cd62eff71ed322d69f36c3d666efb11a0982d419ce163b051d89a847a3d43fb850e85c74d21a0bc33e7d537ee3da60a9d22d69f36c3d666efb05e188d04d21a0ce70b0e858ece5260a3b13508837addf71ed3316d87b9419d235f30f7c832f415a61ef3040b836142bb60bb104ed9eeb2f9f70cb92ded833e43ff615db04ed8261c6f1e75b90ba287cc411622cc8b87dc7b4c106a0be5048a87c542e2a1eb304d4826cc2dba0da929bd82f0cd21a0a1d22d69c6ec1979537ba63d828743f3a171d3486905ec90f609a506ab82c7c3e3e0a77048f8d8a4645216f1057487b44175d417b85e4951ec98f21f8f05478293c3c9e3629048d8346c16161f0b056d8232c1ab60d29213dc30cc6a920b93041e823ca98f77dbb13509e6eaa8f70ab73a3c9592c152220731e198d1ca90f7080105e4976ec16e2177104078783c12020a7735dd9b5d4143a161d161b93e4c13ed6bbb9b148246c16160c2b05d58b5a44be97dbba8918a1cabb774dbb2db88295a9b776b7117979edd416de51bb3cddc32f465663a0b2dd69378ae37772931d05546ee143a622115739a432fd77080104de87ffc10b20a590b2c879642f2e08570f5b836dc2d9e0dcf0f17834bc2e5e1f2f055785abc2c020d01043e8582cf5360bc30432902ec2f0a1f850ba790a6c1a9d40bb971487e64165a613b339d9066cae771f9d35cd59ceec9b61fdb055d835ec3df60d070f438591c3e8e09670ef382c5cd2760ba50b8787e74bd360ad33e6d8d7ccc5b5693b841a9a66c122a549b0b87584eedab664db0fed82aec1af61efb068387a1c2c8e1f4704b38779c162e523b3af585c3aa4771ed30b249876c132a24510fa582c2c17564cc913508276c2bb6081727ed820d4122a1f15046787acc2c4a0a930f498234a9fb71755396d85c74145e5bdb223c8233ab7b70cb913508584413b61ddb041d8576c17b60c3b0ffd82eec3f0e0b870bbc9c76c135208b136d29df943df171db859482124fd3561db8f699ab6c119e0915041a82a74f9b6740d0f5989a84b75a1e5305695ab6e99b60a9d396ddf36c41b262db97af9adc4ada17cdb8f69857943ce66d3ca66dc20d43e2a17153c6d5936e2fb626a13b615e36e3da60d7b0fa38319c12ce0b1704d487acc1b5216dd1adc8242c3c960a9339ad832f42da63a0b289189a84642d735b850e85c74145e1709066482d8499916d5b8ba782a74cab5755b8bed89a84a749655bb5cd85c3cb0b608cf3a069fbac4d4220fb186987f6c15761efb068387a1c1a8e0c670ef382c5c98b66c5b0f2982b4c102e16170aed830ec2ece0a072f765b16e5d720d4ea62dc2c541a2a09a91e5d8c85c9bc63a0aac2dc2f242fca21710682883c41216172b0f95831ac16161f0b0fa58256c2f563549137496e6e69720b54b5cdc7b4c5a6e0a910fed8c87c41f632b306a38372413922959334d87d044dba0889051992d8ad3371f9d169b87f6cbc960915320d5066e174a170ebf4dc5d14f9015e9b840b8576c13b636d92dd655a6e16162b1eb34dc9eec2d122358bd4ddaa6c97927c9ab54dc5e143f0a174f06a78219485371f992db85f26e88361fb9043282cb4153a649aaa4dc2694119d649b85e49506c15620d45360d820bcf2367bb905b0933242e9e27d11a288c7e41b363e51048582c2c2e960b2b103d8236c160a0d05063187f441a620a953cf698a041a520db304a8827c47b15791b8b0e828bc80522bff17af9adc4f3264c1b0fed87bec162e4cc90ba78d1441a9e099b048582cac160a0d050fe882f942fca4ff516839ea74119d6c1b8b5694f6298370b4734c987d1aa8377cc30b875906e3d4a08cea20dc5754f03740291fa05606e122e17170aed858ec3f7665eab00dc7b4c3eba08dd1a7857fae19aa1ed505058a004122e0d17058b9f4742bb60bdb0fed87fec160e0ae70b4385f6cacc9))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb47063d8301c2bb60dc904e482a1c18da0a092c7285b4c19a617d905e187a4c124a69f705d59b43cad35578f86de87b4c2ffa1ffd0f098244cd4454b8fbec7824b4c31e638f861a82f3cc9d17d8fa2d68ab8c6eaa26a5335287f6c2ce217bb0458829248bd61ebd0b5e858f4f64d618fad5b9ccdcbd1d7e8f867982b4abd1f0bc906de87ee4f6ee17f53ba3824d41a6a17350b6b85ddc14827057293b96ddcd6ae15df0f2a87a542dd208b10f3a831bcd54e09e50b5687b7cf5ee69f73687834a42e961f4b05658242c16160a8b04cd8212c2dd60a9b0bad87b8c137a0863063182df41866179315dd5b43e137a1ed332078218c18c60b7d0bc99d83c18660d730bee87acc11e60917066d8576c121616cb301b5d83e3cb6095b06ad8242c16161f0b0b55835ac10b6084b05d585bac1536170b04498350cbbd65cd33c4e5903ef01e54450f2d5e03e100209bd0f6987b8c13360d9b048582c2c3c160dab064d87b2c11b660370aed82bec122e1eb306b9824f41866091906ae82ecc14121f1305be85e4c1a861e25059c833142d021f511ec55a7de17921ed30f0d8346c12161f0b0b658266c11960d5b0694980dc2bb609172f005ebde17921ed305e18d8a415c61e1b068d8242c3e1616cb0fad8232c1ab60d29301b8576c122e1eb306b9830cc1aba0bb30b8985b4c142e16170fed830ec15760a070fd885fe415f17b77b7ab982d2b6ef0dbd2fa1824d41a6a17350bbb9c15c9b7a15df0f6f9bd5c3cea52c72e3b8786c1a365327048587c2c10460c6b04cd8216c3eb608cb293b999dce4da5a230449599de132a1de30631830cc1ae617dd24d38fc9aa4ef17f1046e837247c361e6cae3bc2f246c522ec105f1897047faa099b06cd85e6c12160b0b04458326c19d608db0b35996dc132a34fb06198318c876e73b7069485ba4bfae1ee506375cede17920ba90bd483332876f080104de822d4196a0b7d134e8942c2d0165b7840082f24137a726d05aa87f94102a0d2906198318c1aba1f1305be89a741a860b390b40832d4e11a088cad5bc36f412aa0d551aa48796c1ab6175b048587c2c151616cb04cd8346c15964e37399b944dcbe860935069a85cd4e0ae4dbd0f6f836f4946e17f1046e8372410f6299305ed824d42e6a1ea70f365ccde1b7a0d5905ac8310477921ffb05038576c18760dbb0f3d82a1c14f616852ecc887b411620a48a89bc2f242eee17c90414903a4a1863c4aa71bc2f243f2e16d70fe4830a4eaba40e91b148f12a946f0bc906de97f5c2dd208b10694980dc2bb609db054385d9c122e683706ac82d642d096837bfeb831bc46825bad11a7580de117622b527ab5ff5e13ca47d6afebc26a4d6ae0d7b0620829043fb676c2a3ebc2f243da616e90458834a4cdae1fb1045d82aec2d7615db0fed830ec3c0e0a87048b831ec180e0a1706b387acc1b925d991de4824f414122391065e85f6418da6921215159b5e137a0dbd0f698254417f24f570aed82bec150e09e70b429df041b0a0d590bec85ae4127a0cf31495824642bbe0a09215185e4c16fa08630af18208cdeaf3f171e8253d5e3f76166706e4976642de20c192fb4825a2d6af09a90f3d825ec2bb60bdb0fdd82eec14925d98b6abc2f243da66657051987c544f4a08352f2582d1c3fb615db063d879ec1b9209a90b7885ba411623fa32563834a2ccaf525704d49806c3cf638a30aed85a9c7d0d52578f6985c547f4671951aca5715e722660a30fed85c1c180e0bdb05bc832ec2e8e1fb10642820d2e0af1ed32c0d99e5c7d0e1eb30b29858f4667e0da70aed8878acf2f16a70f538576c17b61e7b043d887b2e72f20510f0589704121609550bca8266c3dc6086306319b34acb2f4c970f8a858f4667e0ba70bd382f6c3fb609070f7d87a1c3bce534327fd85ba414125613314b9b31c3c9646670485825543cb63efeb14bc2b2c5d820a8b04aa85d6c7dfd4c978f699a79cde2e2ec123339ef9cc03609a90f3d82dec2bb6163b0b5385c5c786e166cb78bc25543d2a0c6f2c0b9045c3c960d4b05a58242c3e16088b0f05836ac15d60a1b0f0d8326c1736176b21f38576c168e16a70b339485c2e2a083504f294404d38d4117aa0b85d2c3e96090b05858266c17563d3f3fd387f6c137609a70bd39705ca42f601b04d4859b415265100ae0bc78f417da1f530604835b2a82f77e70aed879ecf7ce09a8ac0bc796c12b6175b048582c2c15161e4b05d582b2c87ce15db3bf3c7aec2d4e7be7300d97de2f7cf0bc90b7485c5411621e3d06948a6ec898d43e78471879ec150e0da704f3826a42ec617153b00878f4abd62d98b4f3c2ca41b5208dd37b385a9c3d4e09a72d338576c17b61fdb06dd879ec1b4e09170ba38799c11f61ee7064b90ea43f12081d1af995fa4106a51eb05f287b4415d216f13733825549a42090b0f258266ccd8e3d3f12a882b2adecf1ed30471879b42cda16f106b482da42e260a930f598245ce32a15db05f282c1c15ce1e633733825542f2a0c6f305187d64178a16ab0f558242c1616174b0f2d8336c12966466b733c2f245d820d290f0482d248ccf1e4b14db896aab4cf16a70f538269c2bb60bdb0fed8245c182e5fe921d45b19e2ca6333f05698acec1b4d6467859487b94cd8e177b0aed836ec3cf60da7048b87e2445fd7fa78f698238c934e0ad30b6987a4c15261eb3048b8345c2e2e15db05ed858ec3d7616a70b7d85a1c2bce0b7b0604879b42ec609a90b9e85c5411627e4aa4d3c205c142e15db0fed879ec3c0e0a8704f389bfc875176a7840082f24b3460cc90f048342466bd6aa7a9539fd1ce54f59a506c754a9e143a45ad0fed85eec134e17a720538363c1522375517848de94a14e0a491cec822c4ee5950a7999f82a246b0d40a78f69858742bbe6f27999f9ec9c3d7a166d0b3382a4c62917b278f6987d7411ba4f230f595cc9e1ad20c08a993c786c1a36090b0f858266c1ab63549315c5d49ee4da0ae52c935949e188a56c2a293c3114a485792784329dd1ab24f080105e4830cc1126) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xad30b6993654106a16f3064a87acc10e63da2a2ffc2f24137a1fff2e779adc4a6fe0aa30b5187a8c3c6e080f0ae98293ce6fe0bc318699e47cce8e1fdb058b82e94bc7e0cf90bec9e3fc40a2090d0f059b06c12161fbf04758206cb38d78ffb7bf8aca413360b9b048587c2c3c16174b06a589144d9016f7f86ca835541a0a0b2b0b958242c16161e4b068587d2cd901737fb3a390bb2a6ff6c9f3f6f82adc8e7e080105e487ee461a6402917a987f6c157608fb0f7d8341c3d0e164706a38319c12ce1de7058b916b4d23e72932a5f90bb44b821e0d05068c084d836178f176094c9ce97e63bf0bf98365410aa0d551aa494ba43cb6095b05ad8242c1616088b04cd85cac2dd60d2b0af185be4111e26090b829baa4c0420d310f2682534158268e3069458efe100209bd296398ae413360d9b048582c2c16560ceb0f8d9100cc04216c1235f82df4cd7e0c3304d98318ce11a088f04ae99dbc8dd166bf850a896ea8d7f1ed304318220ce11a0db304ae830cc197a0d730f5982cf4111e09e51ed15d2fed80e0c8eaa5fc5f0c6c521e1b048d8346cd836090b058587c2c2f1e099b061585cac15b6092b06ad8d524a6de3d1ea39fcc34c3fb60b1722d69a47c8c7e0bc31b148786c12360d1b360d8242c16161f0b0bc78266c2e56092b06ad8d524bc7e0cf90bec85be4f4463d1eaf1fc7fec140e15db061d85d9c2c2e234ea31fc2004137a42ed12e09b06c2f1e3fd50f3a8bb04a64e088d045a832d416fa1681042199f7c6a921e5b04ad8242c1616099b0b7582a6cc6a615e30fb6859341a8616a1051659f7e10020bc9150594b1cc5725d5304cd834a412160da904f58326c1b5a43b705479a77c186625bb3d4a8268464f569df8f69826cc8dd21eb30b9e8794ce7a17edf8fdc8c34c80522f530fed82aec11f61efb068387a1c2c8e0d4706338259c3bce0b1722d69ca4c15626c1b2eaf833842bc2435f0be18d8a43c36091b068d85c6c12160b0b0f8582a2c13360c2b0b9582b6c12560d5b06458d52440a209f70b7b94dbcd80e0876a1afd0bb4a68e3070aeafd767c85da161d29a3836fcd772532712e08ff545d82515f05d29697aa2bf09bd05f985fcc6a925c1d0f2d8256c12160b0b04cd85bacc6a640f0ad2fc2004179209bd315c8a82ca58e099b06cd8242c1616082b0f1582cac2d161f1b3fcf9742416fa088d065a85a04aaa65d531ee85fe7e10020863045a822341aea16810b6c857c4110608210f8987d44186632e719099b99caea620deaecfc2004179236290f0d8346c2e36090b0f8582a2c3c9616ab06358266c10b608cb06ad8322c6a92469f06b882dc4a68e2daaa34fc9144853e0dbf05d294a7cd80e1deea94fd35ac152a696ea14fc5874174a591eae4fc5be4ac696c9f840082f242f221f910f009d5741b2e0a230be18d8a461a6402917a98786c12361fdb048582c2c157608fb0f7d8341c3d0e164706a38319c12ce1de7058b8312c1856172b2af19147cea3f0b050f9c85f944e09451fb6038795af23f7b6f0bf75647e92b24638b48fdca4c3f1d491f8f6985db42c3a1e75149282eb43e1a0d730f9a8861aec3f0bc90b328799412ca0d650bab859dc3d9e0a9f0b2f828a43ba60bd326948267cc5de6fef05b09607c161a0d0d21765607eb9de168f10288322c4aae0a8b2c7785c6c2c3a576eb7f7c2cb410025cef0b4787ee45ebe6c1b35b882e7c826258ef0b0e879d4d8120bc30be18d8a4174a1e1b048d82c6c2e36090b05858222c15160d6b05d582fac2cb615eb064587c341b5a0cb50b4082c2415da1e930fc982b4c144a7bad0f1c833bac5df08ad27b79b3bcb9df16493af55b3be2d1e089905d29a3bc2c3a1f9f36a3963bee5261f9eb477d0bb46c521e1b0b8d8242c15160c4b0f258322c87594f6f85f09d7ac2d1d576f9b1490bb2cedf0b29157f94d0af6df1fb93c9356dbe3bc60c633cb7830cae6df526f05c754dbe10021de3063185be418663621050a85f74114208f305c987ce2f2df0a1505aa9a5be19ca3016a4b7c7d2cbbfa0ccaa8b7d05bc1b1d616f8626946ca82df09bd2937859f43cfa08af051f82ffc81d252af055f5e9be1a860be31d588326a94df08010540951baa4df08010558991bc1502085906e785abc81d2546fbf5d85f3ac8df578f31c796ebc125a45ad20468ba246eaa2f091bd287f6c18f60c0704139eebc779221a51fc5820d2f75f0b2d2a5656ebe875e1f970b6b903a43f7277470aeb50ebe1b7a7eaf06ac82d6413fa3bc906038281c3fb60c3b053d837242fe2290113c387c54e66d41afa27c82d3afd5f62af255787b7c2d5a2b451fc28ba249e722de10f388574475894aafa07499334a55f1fb932a358abe189a60cf305a836f4126a0d350b9a85ddc2f020a413867949dce0ae632f052a85954172a732f176098ae41b360b0b0f659b55c2eaa44ed065c9770c1352454f06375ccbe1786512f227658cbec45e0bc31b148786c1a36090b0f8587d6c11960d5b1aa4904bc11ca17553f27944be52020cb9067c504be1792347b332b9ad5c1ae616e910d18fe8c18660d290b698257418c616e50b8982ecac45f0bc90f698bb04a39e347b332b8587cd6ae0a330f8a85ba4116221a31fd18e68c4f4a08350694825743fb61fb105a385d1c18f60c0704a88576c17b60dc904e482a1c1a7616f10636828242fa20cd32c72833943d260cf30bec90a8c6dee62b916cc826547b1551cf847285d54fc9e17c51480832e416f21f5931678d524c572099b06cd8242c161608ab0f559d33ac59f1e5b06ad8242c3e1616ab06559d33e46f25dc30562826a42de238b30f3d5a33e13123e0d25a75c33e15be3f1726965833e1b7a1e5504aa87a542f2a0c55305a824d41a6a17350bbb82904e69e0c6ea5a7c26247f49734fa93b9bd5ce0ae15df0f3a9793c2eaa7e4f065c9770c1352454f8f3d835ec16f615db0fed858ec168e2ab90b8b8c612fc9f4b8f0b0f5793e17921ed31a3d9995c2c3e6b57051987c542dd208b110d18fe8c734627a5041a87ec43fb6) (ReplayFast.packedGroup 6 0x708ce9b0c7b7c2d5a7c0d279c87f6c55220c7b0548ab584139258590b386b5863c0a516ee6b0c2f0d22c245ad0fed8209c134e17a70f4682b7c6c521e1b068d85c6c12161f0b05458792c11960c8b39539029cf30d91618b568fc5c3dbe17c304118d8a43c36091b068d82c6c2e36090b058587c2c11160a8b0f25831ac1ad6099b042d87d6c1b9616eb05f58596c11960d5b0af58322c6a92d46106c782a4598c2fc6106b98ee5bf8c31ed32d338fa1c3d6609173fc18345b98c31ed336339606ccf2e2186ea30c7b4c40a2245170308577cd8ce5a671f4387acc122e15db040b82b4c2da60b530b898587c174a7526f030c79d42c3a29250f8685f7476ea1de2efd0c36f43da608e36220825641ab20b590bac87e5c136e08af05c08310415fa09fd7ea0824b54142162f48d082f0c2ef21ffb04038301c140e4d3d0aed82f6c3fb60c3b0bae87d7411ba0dbb0f3d82bec2f0e09170b838291c2dce0a7b0b0b87acc13521e630b69b910473460c6d0ef2830142f620db106e483124aa8591a1a17685ab43d5a0c2f0fe794c9c5d8225c10f3a858743e1e0bc90f6982a4581423bc90ffd8201c180e0a070aed82f6c3fb60c3b0f3d8329c122e16c70f5382aec14f60bad0b3a83724a4ee3e870b78826a48dd229010f5985ba43fd239a304ae8333c1ae60d290fd88239412a290a106aa94b1cc57224f304cd8366c18c6090b05858326c19d643b7066664286d1c63d8b1660682862edaff20e050c2a44dd3a0b78ff90c7b4d06421f0f7d9082f0d2e4298c10b6982a4c3d664e23048b65c863da60a330b1e8594db6420ad2fd90c7ffcb67a42eced90c205c142e1e170aed87f6c2c760da729a18978c2cf60a890ff687eb4d94983218b2487ab43da61fcf6d10828cc2c7a16530b56a38852a42912106676548611c6e441058a85e1c3f0e08470aed82f6c3fb60b470b338345c3df61de70b4b9234c40c59121847185f153c4215db0ffd82c1c15ce1e636f60678861b760a8704e38369d44818e218f3d825ec2bb60bdb0b338205c1b8e0ba7065e8334c2f5a6762ed10c7b4d09820ccf04d2b6b053d821e9362e087acc13661f5d054985b4c178616ad061794c9c4b823fd535dc8814548421e7b0aed82b1c2d4e1675701069087cf821f4f0bf2abf05c0421f350b3a822343d8e0975242987f6c10c643a920298cf8bc043166d370087bb42de243a9373387f6c1b5209bb06046bf063d4e09a705ed87f6c3cce43a928af8cf8bcf8308e345e0b77042d4e1ea70aed82f6c150e09e7040385d8dfd818bc18f9a859d4111a1ec704ba9214c3fb6086313c39014c1b523212eee0c59b4dc021eed0af6877b42de243a9373387f6c1b5217a73b00826a38b8309170aed87aec3ff60b07056385a9c15ce1ed3047185ab42ceadec10f318358cdc021673399387fe3fd83098505d88ef23bd83fac11de467b063da608e3066982a4c3d6609170b568576c3ff60b0705738798c16f2fac18bd883014169ddac18f698238c102e0c17050b8576c17b61fdb0f3d82a1c3c8e09e7048b85c1c2dce08970fa390ea43d6657e90f1e85d8c2ce60835064a85ab4130a0d6306d887fe309830b53546082f0c15a698c18b0b8a41c2ef1a8c18f6985ab4185e25c135dc9199c40a20ba57da08334c15261eb3048b8345c2bb60bdb0bbd87fec3f0e0ca50f9282de4141217551178823742f625112fda0c7b4c102e0c17050b8576c17b61fdb0bc38245c2d8e1ea721d4832943d66167504f68fa1bfa8345ad0fed826ec2f7608470f6382f1c134e17a710b08592528821fcf0f699d3b4d15a0bc32176858742c5eec4175209ec9c3d661ebd05498599c3cce425d0aed82f6c16a61e7b05438791c13ce1707044b96a754c821e850b8a82614135209b120d769907e8820b2905a7827947522167506049b803d4831ed30519858f5c88216530b5e8599c2bb60a875120c279c11c61df5060e87e243fd2081915317b106122e4f230aed823745409f44184d48325441cdd44185a990ee3288308a33456791063ca60b150f92711079002b84104969a6e370834d290aeb833dc157ed0410b2482a44ae761e0539b774106171e1fb904de9a6e4d83672930b9f87cfd8d02532735dc94c344b822ec117af900a4d6e230d317a987f6c15761efb068387a1c3bce0b170b4bbd6042fe608551aa48796c1ab6090b0f8585f2c2d56099b042d832aca31a15e3043182df41126278b13107d606d11a62b904cd8366c2f36090b05858222c3c560b2b0f2d833ac11b6166b28c6836f43da608e30f0299fb43c3e0d15041a8239416aa0a150619826cc18c61eb33cf68794c127a17130669857cc4742177d0fb171a06137a0bc317af900a4d6e230d317a987f6c15761efb068387a1c1a8e0c670ef382c5c192e0ba52f1f833e415f217d94080827bd4a021e1f0b8485f95e602688d0b74abc05a102f0810ef18218d7602651304ad8310c16160bab17427c20613362ab12b09742061792ce0106a4aec043bc6099b0bcd8242c1116174b0b3596e6b5e0309bd6a80b380576021de349008266c3c06090b3289836ac18862e84dd80c7b4c3f46086306319944c14de7a8d06197cc06100208551aa490a8c3cb6095b06ad85e4c12160b0b0f859944c2d56172b0b859570c3e0a15f111c0754078a020d552c568d5234a033ddd6a00714062e1217e51bd4a24041216174b0f2d89144e7aa5e6cc480c20043c962dab0664857c448a216810498925bb02035bad055c97fa43e8253430510822c4c501ce018f2d8256c16b6175b048582c2c11160a8b0be585aac18d6099b0b95834ac159624510b7c834146c420a950b4a981ab24031de304cd8366c1736179b048582c2c3e16088b0ba58796c11b60d4b0b35891457001d4018f699316c47420835056985b4c18e62dc8dc00c26942e12726d0fa482394bf59c8018bfa82cb48bfdf00186a19e9bcf0f20a9ac800c7814ee8de0018f6989a842c2209db0eed85f6c1476740d0aed82f6c3fb6163b0ffd82d1c102e0bfb04a382c5c19ce)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x766d05f791d4c71820da904d483454106a08e53115626c63ffe17bf05569d3cba3630d2d12e094c9cb1466aece0d8c7eec18f615db0fed8245c3e8e4294f758c2dec41f6163b0b8b98fa3ed63755b755887f6c1b9209c9055d835ec162e3f9d064498fa45bba2472f558c7eec14f615db061d8276c2ece0a0727e697bb3c5631fff2325832fb856309bd4a18825f41afa0c1305098584c2fa617370f07829f5fe61b4b186de87b4c13b60a3b104e8576c2c760d530f298205c19ce0c031c4987acb916309db0bed828ec413a15db0fed858ec102e0b1706738ecdbfe634d290f5fb5cc418fe16ad3e068bb2cdbd21fdb5b98c301cea8dd7318f9687ee410029001040f95cec3c9e4b47217682f0c586ee00139498c34c65662f53107d82dfc3fb61e75055d87bec1a0e1f070f438591c1a8e0c6704b38779c162e09f95898891442e961f4b04658242c16161f0b06b582fac2e160aed102882c245a921f0cd898e78c4121a5e3f057c833e4174aa5010f8f85f942e1247f4cf18c2f25c4622051068585c2c16161f0b05f58232c11da0aed05ee87f742e120cbd069487c7c1b52d401262d87d74bc7e08350ef28d3e4ca61e2318f86835ac2ed6090b04458782c2e96082b0f1582cac3bd60b4b057689d7cb93e0ac8ca18c2004137abfd157e8830d4146a16350f1a82b5c16ee0bcf064f820fdc0621f850b779edc410dde031a6949b06c19be16df0f969cba37fa3085905678373c9a524a6ed7e8eac443f0a084506228795412aa0c556f48aef443d9e0cef3db885ebb77a395d152e885fd517a26c1b3db7857bb17a30dbd04ac8356416b20b81061787d3c169eb6d10b569f034cdb215d10b2487f6c116264d904dd8c2443dca56c4cae8c31358ba2a5d1a05698f338ba317f50f96ba3452da2e1d10fa7821dd95a2d1d1217685875232273a4e8e8c2f0ddda22c36f0e8c36f5200209b70620827f56da216495768aa343dda3e59153c86bb474da245ad0fed82f1c3be9b6d18f8782a4482dd96d18fcb94abc3cada6d186debcb4595a2900104ac8356416b209fd350087c3b95a31f4f2b9d8323be5a316494168821dd2322e5910b0ea9e4485d982d186dea40052722095905ac826dc18820afd04fe82d3c1786a8d12176877d42c3a0bc70b1787f6dc0a2a8510bd88ef23d1a308af3c8f6a3461b7abd5172c8a9e4485da161d48c8a40052722095906ac82d642eb20b81062082bf413fa0b4f0b17b814477920bb10bd8aa1443fb608470f638285da88216756b28b8d4415261f5d04f28334c3ff21eed13e085c1bc6a371a30b1e8594d3c4249a306696f5461b7a1ed322d687f6c2fb609bb06038211c3d8e0aa704d38239c142e64a304ac8356416b2175905c08310415fa09fd0fa782d3c2cead65105d6bb105a8829e510f5988e142c7a203d4f10679463da60a333700897143eba1ebd399395463aca3a25122d687f6c2fb60c0704d385e9c11ce0a1706de87b4cc946095906ac85de4178642ed0b0e9bc9c2c5da25186deb96454f2242ed0b0ea46452002939104ac8356416b20afd05a7858bdc0a20b7905d885ec550a21fdb04d385e9c7d0e333f38d16a1463da608e30f8387b9c180a1ff90b398798bc0a31ffb04038301c140e15db05ed87f6c18761e7b04e38369c122e16c70f538225c12ce161732f169e46178636290f0d8346c2e36090b0f8582a2c3c9608cb0645a4e452322d3918b0e9647b27230dbd0f69a400412b20d5905ac827f42ef20c070503934f43fb60c3b046e8da1c2c2e7e8f13c37964616c220510f0585c2c1916090b0f8582a2c13360d5b0b8d8d8a485da161d50c8a46463e9e72930ef76864720023bc905a78301c3fb63d3eef48c36f4126a0d350b9a8200c2dae1777054f828fc2f020a41067e87bf43dde0c6f2196b9c44189a1f2d6b8885925d622d4912176858742bbe73976d08b88443c960d4b0b0f8242c3e160915065c82d4c3cb60b9b1f5c88ffba9230bc90f6982f0c6c521e1b068d85c6c12161f0b05458792c11960c8b10289fd1c2c3a15df36339505cb4ce0da9046e87b947d0e0d290f3687acc2de2719505a4824543c12161eeb88c363c1522516ef388c7b7c7c2216ad16708aa443ce20a9106c7bac470fc27f46d588c36f4ec3edfa1049a834d42e6a08030b6b85ddc147e17810520833f43dfad5110496916b43fb6082705969d46415bdd511e6b090bb597c21649548887b7c2d5a45ad43f087f6c9a320aded488c31345d8225c11228a6f842c3a20510aef8ff548cce532743f0b68443ddec2116708a08442c3dce11847182d4d9fc21fdb0f9d8779c2d2e0cb10fb1834542c3215f321d476847c422161f05a9b3f843fb60d7b0f7d87d1c12ce0b172469788462f8a09a532cb7084748228211c3b08269413360d9b0bcd8242c1616088b0f1582cac3cb60ceb0b358d524cfd9a41185e48587c16a6cfe10fed835ec3df60967058b9ed4c1352515f29a1836a411ba37591a2882f741a5228dd04cd830541a6209b304859838b9fc309a70bd382074667e0a0905c49806c3cda16f11c5061f868b5a1fdb04d385e9c814d9be1856f8fc5c3d222ee6e5f0c363ce19ed3611760897041522ad610f7787ee47faa53275b7085f950ec2099b06cd82e6c12160b0b0f85836ac19361e5b0f5587c6c3fd6354950f087ffc123a1e751a7d90edc111a24f30f5282b94bbd60db37db0687863ffe091d5f70822d44d39bee18fff8247469f61793134e893cc51f20863274a6db8610020bc90b0f9a33c2bbe1e7544708d1445416099b06cd8242c1616082b0f1582cac11561eab067588de5a9c21f6d0f16834c412620d290b4083394196a1df1044685b0468025752ea70c2005eec28f610446893cc88060c63057285a04e11a0ac10b60836cc1b8988e18bf9821542caa35490f2d8356c12161f0b0be585aac1336085b06558578c46f20863327863d86142a31b2fbb0c2004137a08b5065a82df42d020d39780061d86cf9a09bcfdb0c20046dee34511279931b41b360c630b4082c2c19d6) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xeb890bd28852d0b92e87112548308c3f861e1b048d8346c1636090b058587c2c11161e4b0b55831ac2fd6099b042d8372c17d6165b04658356c155615eb122887ffcc8e669872db78787410020bc906d6b5724152af5c904e987e4cb24615e9123087f742dda15f1067a85a03eb930c33044988813ab930bc905aa9abac19ca3e4905a4617266a921e5b06ad8242c3e160a2b068d892a4d5d989c98fff939cc2f7db1c9df64a8b24117d91c9a7e6b9d242f1a09d53756821d44cd5bec9f764aab241b3d9ec98fcc93be3dd93b6c90f56b3b263f32160b0432b2fc36d931f990b059a6e32d930dbd0fff824d41a6a1e9f05ef87f7c3f32432ccd64c582d0891eac98b05b1e235593a2c90432bcb231593095f4a647cb26b6461ed36964c2d942eca1f99386168b263da60c5d052e87e643d5abf495a64822f3d99315d505ea956b5c9918cc98faf82bfd2991b4c98b338f8b49f9994c98fcca5d23c9931fd5392c69327e19209db0eed9a08c2bb60bdb0eea8599c10ce16bd686482cf3e1932dd91e70b9d23a1930dbd04ed828ec2bb6163b0be38339c9dd1bf498f4887ab41a8a40b30b338259c2bb61fdb04edb9d23ae9309a53b5365d263d22541cf3a4ef5241b79a749d1a4836f38e931df305f98d5243cb6095b06ad8242c16161f0b06b58266c2dd6161b0b858346dda91a3498f488aa043fb617db5ea4c301c104e08e73a167b5261b7aa6490afe877f410ca1f9906a2a65242d7e362948a48593c15222f150496973bb329308a30f5687a447e021fdb0bed8301c104e4f9cc8a4c5fd440a275650b0e835fdac92ee49043f87cb564e1ee49a20c85d743fb61ebd0bed89a849ef1d649849685ab564e2087ed324c36f43da684490bfe8784c12260ab10fccbd124129e086506a2896549572081704df8576c6c52205104ed9a4344d42161d282e97974125ab271053f7d12618ca2595040b8576c13b62cb73511711267f52e788c224c21953f11f84986de87ffc12b20d59062b82edc139e092f0597832bc135eef8905e18582c10ca0a9d250c85de4ac46d870cfc4c7e659de1ef89dbc48582c10ca1f9906a2abf436f130a1d05ce9d5943f9de7898fcca50c34f13226919b071e263f320d4524d2a50c3771308f106788bbfc2d6deb8986458cfa44b81cb89869b9949b171341ad61587ce26137aa4090bc287e14108a1e5504aa87a542f2a0c550fccad02494de958904be822dc1a1e1ebf3db78207b2b13b6090b20836442ca209970f6b834dc3bae09570b2b85ab410ca62810beb82d8415220b9777849a4342c3a1fd715ff9e64c3fb61e87058b922b416aec0894344ada263c16170b048587c2c13360d5b11ff61a26100209bd7244825d43fea0d750b40857c56912090b0f0d8796c19b60b7d11ff8218c2db2361306cd82e6c3e260b0b0f85830cc3d560d4b33e36d226133623ff1a5090b4bc913080105e482234116a0cb50b4083425a112090b0f258266c169223ff04f8ab023a1131e8b0f0d8796d241223fee044c35ac16d6090b0f858796c173623fef784c20043ffe0bc31b1485f0c15c616d30f0d8246c1a360b1b0b8d8205c182e0a17048582c2c3e16088b05458576c17b61fdb05c58792c2d960d6b04758206c3eb6084b0b7582fac2cb608cb0af58322c150e0ca7048b87a9c12ce48ad05ab9247ced4e1fd70b068303582120c01068482d2413e208d1066682d741b667f52e084c2004179216810af882d243c120d29059887d4412d255470f166d8272c121f777204658270c121e970aeb9edbc3cad860984329ca4d77a209710478833c4141e0af70afb996942d6ed2098b0e9fd1b2413080104de82234116a0cb505be85a041a120b3914649584b5813175b23f082a2c3c622738da04c235c12ee0b5f7204c21952861a409e4048235c12ee0acf064f82d7c3f32086506a29d87b901308012537b00243e020d910f4b85cdd08e215d6e004c2004137a8df10b52b9fc4146a16350f1a87b5c16ee1f77041f878fc3f3278a2f3f8f8fc537e21f9906a298a0415220ba505cb66fc63f32cbf105d2a2fc397e30af772f862fc7f0e20d450478833c4cb4a16b6f1f8c26f418260a130b0985f4c116e1e0f0687829f43f320d457f98637c74be208b7068787e6410cae5f186a2b0ac34be3080104dea47c4146a16350f1a87b5c16ee1f77041f87e642d5ab1f18b6f82194e5d191f1c0f8834dc141e8471055f607c63f72e4710fcca3bc415ee1dd70432b3bc61a8a9430c778f05c42ca216ad06a2821942fae628105b082a44172ea37136ba94c9cd77225c11fea8bb042c3a1fd715ff87f6c3d0e1de7058b8325c2d2e94f105f9a73c66a921e5b04ad8242c1616099b0b758586d64e194f18f6994b1cc572099b06cd85e6c12160b0b0445820ac3c560b2b0675859ada6e21e0533f691d4c16ae0b5306698205c2bb617875bb887e8c18c6165706198c83c5e71b7718f69aedc4186609b30f59858f4162a50c73f526edc63da60d731518828543d6608e50fae85be4c3da2012e9b8c255cdb4aec7105ab68dc617863629041185b4c3c36091b068d85c6c102e090b058587c2c151615db0f2585aac18d6099b042d87d6c1b9608cb06ad8322c150e24511aa494a7c12ae6da505ab8778c18c65926e0b8fe1c411e20cf10b568351410ca1ef732d29ca4cc50216b70afb82d842c3a7bb91b148786c1a36171b11938242c3e160a8b0b8c8792c11960c8b2c8f6c9c6179209bd0fff8578c10c60b7d04ba98d4c111a0a3d0b269e9a3d8e352c7315c9389c2f3617e52fce8222c19ca3738f238c25c4132e0cf74238c7e65f0e3086506a2b2003b0e33f414a18661c6567609daf438e26c4d7720d2d315c89704a64e3f3904cd8366c2f36090b05858222c3c560b2b0f2d833ac11b6166b06a282195cf621fd5107d99f93cf631ed30fffb46c41146eeb166d88347ccfda0bef3b6187f6c162e63e9195996eb42da60ad30b8987a4ce4da08e517fd952e413521f1506d48f3cb9b631fff3aad9fbac3fb60abb058b98fa56962) (ReplayFast.packedGroup 6 0xa159d4cc8775b82b316ad620c60566189a25c1442c85fd4821245270b0587e6558b220510b0e87f5c3da6c41904329e64c57fef3890fed94c9c7faa1713054982c5c3d660d730b1e832f412ba9cf1315c94b1c1b360c3305858318c15ca08db05d96b166172e0c65219e6316615226280fa2cc7b4da5929ac8ea2cc275c11ee1e9f05efb1166167e9ac8c22cc32752d91f85986078243c19ee0c9d0b0587ab43f324d22c42ce41641952160f682cf0e6415ed90598f69abe64156616b3059b85afd7f330b9d0fcc821941a8ade98d7ccfde642d52c3990eeb7de67cf3216ff6bccc22fd2f330b9d58e479e66153a9e197764b44643d2209beddccc213c2f3ab1c8cdcce7865a732164f0bcc85a443d5a0865470c74e67dd92a2190b488253b47331e91660c70e66173aa998c1ccc2e753b3216a9059baa6633b339e195f0cb1d235b331e910f4eb84631b331fff065f9b5d440a2161d59387966615220d4514c98bd4ddd6260353ca5820d3333317f5042eaa6663d22a218e4ccc36f43da69919704c857f41b4617a3055985acc2dfa9e990b5fb7a662c169948cf4cc5fd48212160b7b4c82e952131f699c84c8914440a2161d06bf98ae4a64e5de304cd8366c2f36090b05858222c3c560b2b045587aac19d6166b564c87fbdf932ec710b8f7f26616a60915065c87a147d721e86d64cc2f24cfda171f23a982d4c1a520da9624c85c4d1ad1c499b82e8334c1352081705c4878f42bb60afb04e38369cd6a60c1d0f40877d321335cef0b27782678132a0998b0599b0381330dbd0f69b44642fea4109428c8582dbf421e13048982c4c4b2a6a23040b8253c2bb624511028858743cf617870bbf98ae4a64e099b06cd85e6c12160b0b0445878ac16560ceb0b3582e94ba3acd19060fb5105d8e2089ee68cc2f24cfda089f23a9834a41b5209a9068a82e24114985198f69be46616ca1765046f9c30b32331fff04ff877fc14be1f7f715885fd5c231d119d8e4a8864137de1198fff827fc3bfe1f7f660c832fb7c330cff0b7fac7233c331fff052f8357c11beb1c8c70cc593cb1660d450bb7aa8643f760c7b0aed87f6c15761e710b388c4643da23ca4d50cc3724d0b209c8c50cc205c2c2e15db061d8276c140e3524d10cc7b4c3ffecc190659832dc161e1dff0f5687e64a0b9cc198fffbc9a508320a65046b825dc18beecc94ba47106610caeac8c20cc7ffdd03208b70687a33242bfde8198fffac0641a6e0a0f456487bfb60331fff06a2beba43f0ab7e90b1b87fdc14be0d6f05f7b99a43fb60abb06bd99f94faca3d12dbf4ed7a418a20a510b2882aa412ae16570638988743f3208bb065d82aec2d7615db05ed87f6c18760a870bb38279c2e0e082719858359c9f9a0b8d0bc687d5415aaa1e9473485af36bd39ee90fcc9c8b418ee1fb7310e8219466161fdb04b382c5c1146a78910748205c7c5a63c2d8f4c7b4c12ce0b173be68cd8343d30dbd0f42859e42d72080504c18300b3dd31ed306bb85ca42e660aef0fd7b99a43f321fdb526482aec9f9a5a9916ec7eba63ffecf690628829442ca20aa90b1b826043f029f690aea8775415aab0e90638836f411760cbb055d85aec2bb60bdb0fed830ec138e17670afd85c1c180e082706b393f343d7a178d05c6b75a41b6a1ecd05fa828141b8678b2d874c31c4197616bb05ed830ec2e0e16e706b387af461261656cfb4c31c415761fdb60b473da63ffea6697eb485fdc3fee0d2f052f85f7dccd21fdb06bd82c5c10ca63e944e48228c532632b30626b8da4189e0d2d4ad478da68f860dc904e49270cf385fd69d8e4822a5ead1dd6986de95b4c3fb60827047396acb1ad30ce515fc7d5a63f32160b0432836f4d0322de90fed8259c162e33610b5e8228c49120b8d0bc6883a4102e0cf9057c8576c1b861f83355c705a61b7a0c0704138239c9f9a0b8d0bc6833e42f6a6fccc734c36f43da608e30f7982b0c2ec5e6698bedb29a34cd31fff0f4b87d5c146e616f76649a964eaba0bc353a4729a6104e08e748e47c9a63ffe092d663487ab43fede269855c88adb44d31ed3047187b9538d225270bd98798b38d31ee50f6899484ac81cc698fffad1a43d5a1636da34c7ffdc8d21ead052f791a63d5a1fff0f7f857fc146e17f706978317c2fbe08650fff82ab42f7e8ba94ad48313c17320d457758bdac5cf520cd50f6ab06c4bc960dc904e487f6def5317db0bfd8301c11ce7ec2f3d4ccacc532630d306e4827243fb61ff1055d87d041112cba9bd03826a317531ed30fff85e143f0a0bef06b79db0cae8e2e2f16ae8228c3fb66823058b96eb4c7d20ad314c785bccc5964ef8cad4f20a411460d45775899f9533520ba55914a5aa333531fff06aa8265448a26bb960d498fa4162e8e290fed9936c17ddc1a98f6987ffc656630d30feda38a417de5bad0569b5aa42de643ab277c75aa63ffea8a8cb54e7ca43be60d95042a8d5245ea632b318698796c12b60b5b0bad87f6c12160b0b044582a2c15760d070f838351c3dce16ab04cd85cac1a560acb5894952e509524ad3058a8345413523217054985b4b09531fff068fb22a50ec20bef0f8aaa2a691ca0d6ee454c2f243ffe0d6f0b7cbe8a42dd21715069482fbc13e20d052ae1824e4ca259f29a9058bd4c656630d30fed82aec1a0e1f0706a387b9c162eb1292a5c82f95a6520b15068a826a4642e16d305698d92c1a4a3a72e994c7ffc1a3e89291760897048cce62b915058266c1b36179b048582c2c111609cb0f1582cac12d61f6b0f2d8336c19d61f1b0b3599fb416aa250106728abccd18d89298fffb84a41addb129847285d54f5d6792af094c2f243ffefa290b7485c5417de8e2906948339416aa3da92f35638a62e961f4b06658242c1616088b04cd85cac1a565aaafd14c36f43da608e304d48949c3da20c9504fc828cc4a31b2298fff8786c1a36090b0f85831ac13361f5b04658356c48a235492db782fbced861fdb055d82c5cc7d232b32dd69d9b42da60d1f0b899c9b41ade08e517fd89a3b9053))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x89050aeb82195287189058bfa85f0c6c520a23048d82c2c10ca0c2b0b9587e641a8a751f4b68678175c0a095f525c6b8163da6a4b905b285d943cee169f0f4fb50141786cc0556028d8a43c360d1b0b8d821942c16090b0f8582a2c3c9608cb06458914440a21f99386183514143a08356ba49fbac143dac05d26c8367b980b1e8f0bcc8582cddf1b405ac54a8863a80ba4057202650162feaa998f202c2ac5f009a4058b2085aa410ae84d8fc02c7ffdaaf21df305f9836542caa0d551aa48796c12b60d5b05ad85d6c12160b0b0f858222c15161e4b06b58266c2e5616eb0b0d85c2c1a360d2b0565ab7e4168208a90654836dc3fee160f058787e6567f20a1d05ce9a43559b1b3f9c9fca8e6415ed93f98bfa9a4341a8a08655dc4858757bf315f715ff87f6ce526b1e8d6fcfdde42fea7ebb348682875edf21f996cfca97e63da60ab30b59824dc181ec748ecfcfa7e4b0f2755cf4fcc7b4da3f2a1f90459832cc121ec748e8fcc5ddc3d3e0bdf76a4687e7fdf21e770efbb91c3fdf31ed3577cbb52418ba0a5d47dc6bbe63da60b650bb29c30bedf31fff04ff877fc146e17f7052f87f7c3efebcf9046a85b542baa0bd533f282e64e32a1e7b06bd8313c2bb61fdb0b0e8205c11ce2d4f0f3f6f3e63ffeacf9062783195cb31acf98fff8587440a21e7f043282f243da61fff06a282cb457fe8d990fed85efc1af608fb058b8325ca24626a10af187e8d1ef2175567bc87acc73460b1504d48347c1b5209d104ee9ab1b9ef30a9334b963de6c1964ef8fbbcc7ffdcef21fdf56cc832fbcef31f995dbc8373c3c5e1f2f771c6ede766f21f570b6b820dc126e1f370aeb82e74f659b37986deb0de43bfa0c0f41cc85afb86f39d795ebc8327559b1bd79cecc82cfdd9b19d798f3b85ddc3bee090f067b82e743d5a4d22eabcc20043ffeb1790440825c43cee17770efb85fdc181e090f44bca51e419ed89798bfab78e4d219b1798fffb49e4168208f1067882bc411520ca906db87fdc2c1e0b0f0fccb41642fea7565050e8582d8cf216b70632a2fc38cf3161d0afbb69e410ca7292ed3cc36f563d21fdb04d385e9c11ce0a1704329728ba4f30dbd0f6987ffde0f215fd0efe8368c2f460ab30b59824dc3e5e16fd04ff87e65c8f216bf4a3cc7ab5a771e4798bfa9d594143a086506a2b4ee4125a16ad043f8ff545d8225c14f4c7c1e63da61fff6b5c8317414ba1e2f05ef87dfc2dfe1f9959dc85fd4eaca0a1d0b05a3ee6197a166704b38576c3fb609db0bb38301c142e086532516eee61b7a161d0b3f8d8dc81460c030b4985a0c2cd9b3b9fd6c822fba77383b94edc87adc2d9e1f2f495c60ee610020b010fab824dd25719db9c6dc85ddc3d3e163f495c636e78972d5b90607a12e3ab731ed30fffb5ae5107216b304ff87e642c16b6b906a282195ed72161d06bfbb92410fe1f2d1fea8bb044b82c99913508276c2fb615db0fed8599c1af61ebd1f4485af3ed7371f90b276dae723b216beeb5cec2e50972ef390f6987ffd25720b650bb285b3c2d3e1e9f052f8237d10721f990b05828749df192b98fffa0ae43bfe0a376d9c60ae63f32ecb9061a8373c167ec8b8f65ce92e42d5e093f441c8582c143a505d4a5cc2195b7b226a0d25cc2a753591c4b9850ea20e3097308010fff8220419021e770bfb8243d917388390b05828750891b0b9840087ffc125a755d4f9c82204136e1e770bfb87ab542719f39d79cbbce610b29c38d79cc7ffd8e7216cf0b4f87a7c14be08df441c82875e8b1c739fd9c87e65e671fb398fff877fdb6730d2f0bef87f7dc56288390bfaad0e3e673080104de87ab42d5a4a6f569ca20e4186a0a350b1a878d4127e160b58f86b4e6143af539049fa6b23ea73160b6a2cae4e5c2720dbd0f698784c1226f44904a76e4e7c27209bf053f858744b822ec106a282195813276d94c3889a83c273f8716764684e610020c810bbb8243d7eb2de398b0582875c8e1ee39e1cc85f3b5c731ed30fffa98e5b4720ab30f2f827fc2f3a9b98d31cc7b4c3ffe1f330bafaa8e43bfdda39f51c8217d9871ea3984cea88635473d2390bcea08e5c472dc39510c748e6109e0d8f726c788e62d520b970bcea8863047309d7047b82cfdd871dc398b7fb30e338730bcf7c247b0e72d92179d06c7730e63ffe0bf75dcc87dfb68730a1d54cc750e62fea7ebaca1cc7a75983258a90bed9b7959161f83986de8582c173a9cd90bfea97644b29c83984c885adb10731fff6bec85fd5efb2a0393ab287fdb40731fff7fec9d5942fedffd98fffbe124eaca09ff0eff8297c3fbe1f7f71587df663ffe7565051b75f663ffe9bd90fcb85b5c106e0a37049bb0e642baddbd9cc388965337b31fff49ec825c4136e1e770bbb877ddf0b217f6c9ecc36f43da61fff7c24ab3650bb217fd0f098244c3e6608b30587877fc114608650b0582e7411a6a5d9d10c97ccc102d85d98fffa0765f1b2c9d905a087fdc2c1ec398e4ecc7ffda3b21fdf0b1fa9b63a3b3c2d948ecc7b4c3ffe16b35fcc827fb03b30dbd0f6987ffd6db21dfd05598583c13fe0b9d2d69a6e636db31fff656cb1b643fbea6d985cea5b238db35ad36d6cbeb663ffe97990fbf76b663ffea9994ccc82e74189dcad98fff82d0419521ff705cea886413225ad30b5b70b663ffe9cd90fef87dfc3d3aa998ce6cc3275d9b396c958e46b3663ffe0cbf056f85afc117e0af704dfa0363c9b30c9d510c6936708b20c9d5f6461366166edf58fc6cc7ffc17ee0bdf0fbf833fc2dfef0d93486a5e63e1b375650b5f8367c117e15d70fcc82a7485d980d9854eafb23feb31f9d04276fd66d21a0cf6efacc7ffc3c82094106c88314414a2165105548265c11ae1637069b822dc196e0a9d64ac85e143f0a1e5504aa87a542f2a0c5504ab8595c3f32e959049685ab43d5a17d70eeb9d5942c160865314082d8415220b970b0e87f5c57fe70a90fed87a1c162eb6896044a1a24db4a0b56f4acd9ae410ca49a4e4ace4564125a0b2d0eeb87a45d0319159c0acb05642fad) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xc4f05cc8319415220d457758a6b9419aa1ed560d89792c1b9209c90fed89df5ef519ae598698cacc53261fdb06e4827241576669b65d487fa411127c07314060b963f3294e504a08314414a208b7065bb53941a8a08650b05a3163a9cb9d6505cb653963f720d457c7287a7c1a7ec458fc72e501521ca169f0f1f824fde90a1f850b77821bc10ca60c74224643963da6f9190432836f43da6f7650ff18784c1226160b4a5c9a88d3aca094efbb2fd2143f0a1e5504aa83155f6ca081f3ba387afbf6cb160b5de86ed9610021fff0f80836443d2e1f970fab85b5c106e0a37049b87cdde90a17850fc28795d280a7b6f0aeb675963ffec965061a87b5c3eee0bcf0b4f8777c2fbe0c3f049fa78142f0a1f850b77821bc3f3208653063b112392cb08650fffbf4942f0a1f850422831143caa0c5547328315c176e09cf049782cbc195e09af6452639961b7a1ed30fffb56943bfa0ca304d18368c2f460ab30b5982cdc2c1e09ff0ff785dbcb4821f990fed85f6c180e58d3135082f0d50ca16bf0f568c0945bb208bb065d8576c17b61e7b054385c1df0ca0cd50f6a87a1412f20804fc32e7e94784a0d850f728ac045fc1a8658bfa9c8d42c3a160b06bfa7e95274abba50aed8c0942d7a3c250f3d878f4de519fa58baa85c54c3caeda50aed822ec160e9c690402826a412f2097b132a82f6c2d0dbba5c9d28576c3cf60a8706c287a141b6208b104bc9bca4b8ad93a5845d82c1c168e08356ed283015c4d20b78eed2c27642ff25640f6d2c79ec150e09a9132a87b4412f25c56ead2c7ffd0b4a0bf70fbf87e65413185a58fffb2c95434a1dff0b1b87fdc14be1fdf05f7b46942fea7746e8d2c7ffdc2321e91065f686971d4a0b410f94822a4161e1f9970a285fd42c16d2095efc63a963da698a504a08314414a216510554832ddbeb2165704ab82f0c2dc61f9974ac87ab42d5a1dd71b148786c1a36171b0b0598a05e712090b0f8582a2c16c21e4b04658322da7221fd71b1b85a4c15261fdb542887a1c162e1e790f5987c542d0998a5c45287a7c167ec8a58b05a7e23114b1ed30b05a829416ca1765046fa7b23414b0dbd0f6987e65889208fd0699a52e4183e08ef12ca97974102e0c17050ba28642bb60bdb0fed8276c13ce17070b7382aecb53aa26925fa72c963ffe0d3705078257c147e0bff0f7f85fbcb6467747055f7f4963ffef2255a92a349419460d370507b50931a4bd40505e1b54936a4b0cff6ac2754963ffed92505a087ca411521ff70b0782c3d2289d9258fffb249413fe160b5912724963da61fff591285f542c160c0b0ff9877fc2c6e0a5f0fef87acc122e0b170aed87f6c3ff617db0473aa8942fea362905118246c1a360b0b0f85a40042e56092b6a2282fbb544b1fff708c962a4197df2258457be123644b1fff4de2824b5584a0b410f94822a419521ff705078583c161eb144d612c7ffd4f8ad5857212834dda84b095f05ffae613c84b1fff6a0282f0d304a0aa90b1b832dd883198258fffa5f143bfe0a5f0fefa51142fea3629051182c343c36091b068d85c6c12160b0b0f8582a2c3c96172b0465824ac19162451792265f17e90a0b2d42c269f161b7a1ed30efe82acc166e0b2d5b5c66f161b7a1ed30fffad3142bfa1dfd06518268c1b4617a3055985acc166e160f04ffa97e5a80a0bc34ae28914411961f0b068d8d8a56d7195c5c8ec85afc6c5208230be18786c12360d1b058d85c6c12160b0b0f858222c15161e4b0635835ac1336085b0fad8372c2dd60beb0b2d8232c1ab615eb064588145c58a0d450b56821fdc0c20d7f05d2a2b142da60a170fed85dbcb4825b6f0ff762b162e265b6f0ff7bf264ea4e171ef162c7e641a8a51c10b6982b4c2e260ba569c8835fc16a6171f77249d49c10fdb4c586de87b4c3ffed5856ca285ff43c2609130689832cc196e0b0f05ff823f43bfe259563a4b5014102e0c170b0b82f0c2bb60bdb061d8276c3cf60da70b6387a9c140e3f414ba285fd56809974584df8d8a42f861e1b048d8346c1636171b048582c2c3e16088b0545835144d421e4b06b58266c2dd60beb0b2d8232c2bd60c8b22d29797415f22051053f9ccf5c0c2177f0b36835b411ba173d0b10826a4f9a61fececa2c7ffd428a0b410f94822a43fee0a0f58a2f501417869145e8c2b851753320af6d0a2c7ffdc88a1eff0b1b8297c3fbed40505e1a51142fea362905118786c12360d1b0b8d8242c16161f0b05458792c2e5608cb04958322c48a220517922c7ffc1a8a900105f782e95a7221e7f1b1b9768c3fb608170b0b82c5c2bb60c3b289185d9c140ed445935096f0b288b1fff6cc279117e90a094106288294415520d376fac82f0d42b217f51b1485f0c3c36091b068d82c6c2e36f985620c8242c16161f0b044582a2de71216ad0f25831ac1ad6099b0b7582fac2cb608cb06ad857ac19161f990beb891446a922051703087f5cf326998505d287b4c6c6e5da3054987f6c102e0b170b4b8576cb6de1eb304e38255c2c7a2f433489756163ffe0c3705fb87dfc2dfef484c2c2fe0e4137df985e5c4bd413730ba4b90f7f7661753320cbeccc2c369c174e15db05ed8205c3ece0d1716a7746162fea17c31b148786c12360d1b058d85c6c2c160865048582c2c3e16088b05458792c1ad6099b0b7582fac2cb608cb06ad857ac1916354956428814448a20a9d4942824b43f32bc84c942c7e65790a72930b56857ddc0c21ef6de42c2e95a72215f72f94ac7a3590b16b70bcc87e7517e1f4858f69b8c1418ba0a5d0b2e820dc3bee1e2f0eef82f7c11fe0aff6a02b5e646c521e1b068d85c6c2c160865048587c2c15161e4b04658322d4e0a084f0bcc87e74197a166704b38576c3fb609db0bb3adcc34e0b2051122882a75260a16670f338259c2bb60bdb0fed8369c2ece1ea75ddc9a61b260b1f99065e78c161002bd0505408373dfa0bd439771c6f417ea0a1f5f069f8582c10ca781b054ea2e23ea0b080105e4a78143e0217910fc887d5c2dae1e370f00b50141786) (ReplayFast.packedGroup 4 0x40087ffd112a0a81042c82b3c1b9e1e2f069787cbdfa098895840082f243ffea7150640825c43c52099704db879dc2eee1df70bfb8303c121ef4850bc287e14108a08774e0ab0e6419eda7158fffa2c5414ca08d704bb8217c18be1e5f05af85d7d49718b158fffb3054143ae315054e82cbbc62b1fff418a82a742c6d83158fffb7454153a1ff6ee8ac7ffd722a08370eef87dfc11fe0cff057fb5614188a1e55062abe454193a08befc8adfd1dfeb1b9158fffba454153a1fdef48ac26f43ffeec154f0a825f43fc61f5f0affbd2142f0a1f8504228207d382a0b9d0f5f678563ffe0a9d0f7f877fc146e0a5f0bef87ffc3f72c6150f4e832fb8c2b1fff0bfa821941a8a900105f787e15a80a36290f0d8346c2e36090b0f8582a2c3c9608cb064587ffc1b3a79870627670562fea7926f60ac7ffc153a09fee60ac36f43da61fff5db2bcf942bfa1dfd05fe8268c1b4617a3055985acc166e160f061f85ffc13fec9650b2785e651fca16bf0f5685a443f4a0d452c59ab8e43f0a1fef0bb7942c45bb18fe58bfa821941522160b06a2bdae4125a5cef0fc287fbc2ede5a410fed85f6c180e58d34fd2aee93e7cb1fff56f282fdc125e1ddf0fbf82bfdab0ac9650bc28213c3f321fa5504c6b797ebca0bcf0f57bc893ebcb1fff48f282d043e5208a90fbb87fdc1a1e0b0f64b285adc2f3289e5057bb20e5443189e584328582d590a17855dc4647963ffe82e50aff877fc2c6e0a5f0bef87f7d92ca))))))

private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check : (ReplayFast.runProg 8 (ReplayFast.evenMask 8) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = pos 22 ||| neg 26 ||| neg 32 ||| neg 39 ||| pos 42 ||| pos 45 ||| pos 55 ||| neg 56 ||| pos 60 ||| neg 61 ||| neg 65 ||| neg 72 ||| neg 77 ||| neg 84 ||| pos 90 ||| neg 96 ||| pos 103 ||| neg 106 ||| neg 124 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (pos 22 ||| neg 26 ||| neg 32 ||| neg 39 ||| pos 42 ||| pos 45 ||| pos 55 ||| neg 56 ||| pos 60 ||| neg 61 ||| neg 65 ||| neg 72 ||| neg 77 ||| neg 84 ||| pos 90 ||| neg 96 ||| pos 103 ||| neg 106 ||| neg 124) :=
  ReplayFast.finish_target 8 8 (ReplayFast.good4_fromStore2 (Replay.init h0)) pr check

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  C5SharedInput.rootMap_claims (Replay.init (Packed33Bank.Shared0.bankLink m sz extraU0 extraU1)) _

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (pos 22 ||| neg 26 ||| neg 32 ||| neg 39 ||| pos 42 ||| pos 45 ||| pos 55 ||| neg 56 ||| pos 60 ||| neg 61 ||| neg 65 ||| neg 72 ||| neg 77 ||| neg 84 ||| pos 90 ||| neg 96 ||| pos 103 ||| neg 106 ||| neg 124)) (b22 : f 22 = false) (b26 : f 26 = true) (b32 : f 32 = true) (b39 : f 39 = true) (b42 : f 42 = false) (b45 : f 45 = false) (b55 : f 55 = false) (b56 : f 56 = true) (b60 : f 60 = false) (b61 : f 61 = true) (b65 : f 65 = true) (b72 : f 72 = true) (b77 : f 77 = true) (b84 : f 84 = true) (b90 : f 90 = false) (b96 : f 96 = true) (b103 : f 103 = false) (b106 : f 106 = true) (b124 : f 124 = true) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [44, 53, 65, 79, 84, 90, 110, 113, 120, 123, 131, 145, 155, 169, 180, 193, 206, 213, 249] := by
    by_contra hno
    have : (pos 22 ||| neg 26 ||| neg 32 ||| neg 39 ||| pos 42 ||| pos 45 ||| pos 55 ||| neg 56 ||| pos 60 ||| neg 61 ||| neg 65 ||| neg 72 ||| neg 77 ||| neg 84 ||| pos 90 ||| neg 96 ||| pos 103 ||| neg 106 ||| neg 124).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 44 : Nat) ||| 2 ^ 53 ||| 2 ^ 65 ||| 2 ^ 79 ||| 2 ^ 84 ||| 2 ^ 90 ||| 2 ^ 110 ||| 2 ^ 113 ||| 2 ^ 120 ||| 2 ^ 123 ||| 2 ^ 131 ||| 2 ^ 145 ||| 2 ^ 155 ||| 2 ^ 169 ||| 2 ^ 180 ||| 2 ^ 193 ||| 2 ^ 206 ||| 2 ^ 213 ||| 2 ^ 249).testBit k = false
      have h44 : (2 ^ 44 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h53 : (2 ^ 53 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h65 : (2 ^ 65 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h79 : (2 ^ 79 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h84 : (2 ^ 84 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h90 : (2 ^ 90 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h110 : (2 ^ 110 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h113 : (2 ^ 113 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h120 : (2 ^ 120 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h123 : (2 ^ 123 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h131 : (2 ^ 131 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h145 : (2 ^ 145 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h155 : (2 ^ 155 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h169 : (2 ^ 169 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h180 : (2 ^ 180 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h193 : (2 ^ 193 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h206 : (2 ^ 206 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h213 : (2 ^ 213 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h249 : (2 ^ 249 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h44, h53, h65, h79, h84, h90, h110, h113, h120, h123, h131, h145, h155, h169, h180, h193, h206, h213, h249]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 44/2=22 by decide, show 44%2=0 by decide] at ek; simp [b22] at ek
  · rw [show 53/2=26 by decide, show 53%2=1 by decide] at ek; simp [b26] at ek
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 79/2=39 by decide, show 79%2=1 by decide] at ek; simp [b39] at ek
  · rw [show 84/2=42 by decide, show 84%2=0 by decide] at ek; simp [b42] at ek
  · rw [show 90/2=45 by decide, show 90%2=0 by decide] at ek; simp [b45] at ek
  · rw [show 110/2=55 by decide, show 110%2=0 by decide] at ek; simp [b55] at ek
  · rw [show 113/2=56 by decide, show 113%2=1 by decide] at ek; simp [b56] at ek
  · rw [show 120/2=60 by decide, show 120%2=0 by decide] at ek; simp [b60] at ek
  · rw [show 123/2=61 by decide, show 123%2=1 by decide] at ek; simp [b61] at ek
  · rw [show 131/2=65 by decide, show 131%2=1 by decide] at ek; simp [b65] at ek
  · rw [show 145/2=72 by decide, show 145%2=1 by decide] at ek; simp [b72] at ek
  · rw [show 155/2=77 by decide, show 155%2=1 by decide] at ek; simp [b77] at ek
  · rw [show 169/2=84 by decide, show 169%2=1 by decide] at ek; simp [b84] at ek
  · rw [show 180/2=90 by decide, show 180%2=0 by decide] at ek; simp [b90] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
  · rw [show 206/2=103 by decide, show 206%2=0 by decide] at ek; simp [b103] at ek
  · rw [show 213/2=106 by decide, show 213%2=1 by decide] at ek; simp [b106] at ek
  · rw [show 249/2=124 by decide, show 249%2=1 by decide] at ek; simp [b124] at ek

end Packed33Bank.L0Data

open Wedge in
theorem coord (q : Word 6) (x : Nat) (b : x < 64) :
    pack q = x ↔ q = (fun i : Fin 6 => x.testBit i.val) := by
  constructor
  · intro e; funext i; rw [← e,pack_bit]
  intro e
  obtain ⟨v,h⟩ := recover x b
  rw [← h] at e ⊢
  simp only [pack_bit] at e
  rw [e]

set_option maxHeartbeats 1500000 in
open Wedge Q7.OrbitH5 CertH5 in
theorem Packed33Bank.L0Proof : Packed33Bank.R0.H1 := by
  intro s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 jall
  let p : Path := fun i => (s i, q i)
  have g : Good p := by
    refine ⟨?_, adj⟩
    intro i j h
    exact inj i j (congrArg Prod.fst h) (congrArg Prod.snd h)
  obtain ⟨w, d, h⟩ := projection p g
  have cnt : jumps (List.ofFn s) = 5 := by
    rw [sh]
    simp only [List.append_assoc,jumpsRun,stepRun,lastRun]
    decide
  have eq : jumps (List.ofFn s) = changes (p 0).1 (tailSides p 0 51 rfl) := by
    rw [List.ofFn_succ,jumps]
    apply congrArg (changes (s 0))
    unfold tailSides
    apply congrArg List.ofFn
    funext i
    apply congrArg s
    exact Fin.ext (by simp)
  rw [←eq,cnt] at h
  have ne : (p 0).1 ≠ (p 51).1 := by
    have i := congrArg List.head? sh
    have j := congrArg List.getLast? sh
    rw [List.ofFn_succ] at i
    rw [List.ofFn_succ_last, List.replicate_succ' (n:=f)] at j
    simp [List.replicate_succ] at i
    simp [List.getLast?_append] at j
    simp [p, i, j]
  have dbl : ∀ x ∈ CertH5.ports, Double p x := fun x hx => by
    have lt : x < 64 := by simp [CertH5.ports] at hx; omega
    have hx' : x ∈ ([0,12,48,60,31] : List Nat) := by
      simpa [CertH5.ports, or_assoc, or_left_comm, or_comm] using hx
    exact (h.ports x).mp (Carries.port (has x hx') lt h)
  have sub : CertH5.ports ⊆ d := fun x hx => (h.ports x).mpr (dbl x hx)
  have nd : CertH5.ports.Nodup := by decide
  have r : d ⊆ CertH5.ports := by
    intro x hx
    apply Classical.byContradiction
    intro out
    have a := (List.nodup_cons.mpr ⟨out, nd⟩).length_le_of_subset (List.cons_subset.mpr ⟨hx, sub⟩)
    rw [h.size] at a
    exact (show ¬ (x :: CertH5.ports).length ≤ 5 by simp [CertH5.ports]) a
  have sh5 : Sheet p 5 w CertH5.ports :=
    ⟨g, h.nd, nd, h.seen, fun x => ⟨dbl x, fun z => r ((h.ports x).mpr z)⟩, rfl, h.area, h.balance⟩
  have ph : Physical w p := ⟨g, sh5, ne, dbl⟩
  have m := ph.model (geometry sh5 (by simp [CertH5.ports, List.subset_def]))
  have sz : CertH5.Sinz.SinzModel p w := ⟨ph, CertH5.Sinz.badCols_bound sh5 (by simp [CertH5.ports])⟩
  have extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56) := by
    apply CertH5.posOk
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (56 : Nat) = CertH5.slot 55 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := u0.mpr trivial
    exact ⟨i, (coord (q i) 55 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p, hs]⟩
  have extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48) := by
    apply CertH5.negOk
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (48 : Nat) = CertH5.slot 47 0 by decide]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    exact u1.mp ⟨i, (coord (q i) 47 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
  have result := Packed33Bank.L0Data.last (CertH5.Sinz.extAssign p w) (Packed33Bank.L0Data.link m sz extraU0 extraU1)
  have b22 : CertH5.Sinz.extAssign p w 22 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (22 : Nat) = CertH5.slot 21 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (21, true, false) (by decide)).mp ⟨i, (coord (q i) 21 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b26 : CertH5.Sinz.extAssign p w 26 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (26 : Nat) = CertH5.slot 25 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (25, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 25 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b32 : CertH5.Sinz.extAssign p w 32 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (32 : Nat) = CertH5.slot 31 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b39 : CertH5.Sinz.extAssign p w 39 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (39 : Nat) = CertH5.slot 38 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (38, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 38 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b42 : CertH5.Sinz.extAssign p w 42 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (42 : Nat) = CertH5.slot 41 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (41, true, false) (by decide)).mp ⟨i, (coord (q i) 41 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b45 : CertH5.Sinz.extAssign p w 45 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (45 : Nat) = CertH5.slot 44 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (44, true, false) (by decide)).mp ⟨i, (coord (q i) 44 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b55 : CertH5.Sinz.extAssign p w 55 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (55 : Nat) = CertH5.slot 54 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (54, true, false) (by decide)).mp ⟨i, (coord (q i) 54 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b56 : CertH5.Sinz.extAssign p w 56 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (56 : Nat) = CertH5.slot 55 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (55, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 55 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b60 : CertH5.Sinz.extAssign p w 60 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (60 : Nat) = CertH5.slot 59 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (59, true, false) (by decide)).mp ⟨i, (coord (q i) 59 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b61 : CertH5.Sinz.extAssign p w 61 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (61 : Nat) = CertH5.slot 60 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (60, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 60 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b65 : CertH5.Sinz.extAssign p w 65 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (65 : Nat) = CertH5.slot 0 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (0, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 0 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b72 : CertH5.Sinz.extAssign p w 72 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (72 : Nat) = CertH5.slot 7 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (7, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 7 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b77 : CertH5.Sinz.extAssign p w 77 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (77 : Nat) = CertH5.slot 12 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (12, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 12 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b84 : CertH5.Sinz.extAssign p w 84 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (84 : Nat) = CertH5.slot 19 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (19, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 19 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b90 : CertH5.Sinz.extAssign p w 90 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (90 : Nat) = CertH5.slot 25 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (25, false, false) (by decide)).mp ⟨i, (coord (q i) 25 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b96 : CertH5.Sinz.extAssign p w 96 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (96 : Nat) = CertH5.slot 31 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b103 : CertH5.Sinz.extAssign p w 103 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (103 : Nat) = CertH5.slot 38 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (38, false, false) (by decide)).mp ⟨i, (coord (q i) 38 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b106 : CertH5.Sinz.extAssign p w 106 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (106 : Nat) = CertH5.slot 41 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (41, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 41 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b124 : CertH5.Sinz.extAssign p w 124 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (124 : Nat) = CertH5.slot 59 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (59, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 59 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  exact Packed33Bank.L0Data.block (CertH5.Sinz.extAssign p w) result b22 b26 b32 b39 b42 b45 b55 b56 b60 b61 b65 b72 b77 b84 b90 b96 b103 b106 b124


namespace Packed33Bank.L1Data
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def s0 : Replay.Store :=
  C5SharedInput.rootMap (Replay.get Packed33Bank.Shared0.bank) (C5SharedInput.unpackIndex 32 0x1e3c1ffd07fe03fec37f817fa023d830f00ff4087a083c003d0efee0dfc01dd036e02fec15b839ba04dd8237027f403fa0f5c035d04aef00ae0f2e809703176045c1efd077ec00b8373a0d9d074e0d4e82a77037e044e86bf03476061c021d057ec10383fda1bed01f606f6827b7c03d805fa1cfc1eed82bb003b412db0f360536871b419f8135a06adc09f811fa0aac02ad812b022b4125b0e16061686f341b980b9a00fde1f7c09cd00e60f66c0d98359a0acd873303334119a1b4c1d4d04a6e014c024d0e260226c0098171a038d876303df40b1a018c077d0f46fc1d180d1a008c1b7d82df07c341e1b0386058680c3406f83afa1d0dc1a180a1a090c010d8783038340c1b05060606810341af8101a000de1ff40ff503fa0dfac07e83bea01f587bd03bd40dea02f40cf5027ae08f400f507ba0dbac06e81aea0975805d079d41cea06740875003af87ed01ed43768176b01da02be876d605b401b50f5a83ad01ad4156b872d032d40968116b005a079a81cd61b340b35019a874d034d4126bc02683c6a0e340635828d010d4106b001a0fea86f5412f802fa03d5c3cf83baa0e7c0dd581750275403ab0f6a076a81b5435a815aa02d5fc39a819aa04d408d5803507d541eab03aa0daa82d5406a83aaa0d55c0aa812aa01541e5583950195414ab062a022a801543f280f2a1b95e0b9403950eca06cac0b28132a019580a507254192a04940895004ae1f140f15038a0d8ac0cf8162a1d15834501454122a01141e15030af8285070541828102b000a0ff283f9607e403e50ef283790179413cb807907b941dc80dcb0d720172873960ce404e50472803907d941ecbc34f80eca1b640b6582590799414fb073203328299404c838ca0c65c08c810ca00640fa586e900e943b4b06d202d2826943d48354a1ca5f83290129411483e4b07920192874960d2405250492804902894004b87f1037140b8804fb0e3e063e803161f44047d03a286d102d143a8bc10f800fa01441e45839103e140f0b0dc205c2876140b08030a1e85c1d08150a02841c858121022143f7b00420f8283c140e08360a1d05f07de0482838107016040400050ffcc1ff00ff20bf901fc06fc817e704fc00fc87be02be61cf80cf9047cc01f03ef207bd03bc0dbc82de780de035e412f0377b073c033c869e60c780479003c87ee03ee40f7386ee00ee41b721cb80cb9025cc117001721f39079c039c86ce7f82ef00ef4167006730ede069c814e6093801390f1c838e018e41473808e030e400703fb307ec03ec86f660bd803d90eec8376007643db3c09b001b20dbc0b5980d6035640ab304ac0dcc80e643b301b3205bdc03300d320a9802998726012640133078c038c86c6416303a320d19f048c0f0c8386026f60a1801bd060cc10301fd21ebd05f401f4877a706f402f4827a007a60ee81ae90574c39d009d20ebd03b405b480da7875a035a40ad012d3035e0f34839a606680a690634811a021a400d387ea03ea435780f53055e0dd480ea61da80da902d4826a07aa41d53f03540d5482aa00aa61ca80ca90254c115036520b2901940e94834a702940494804a038a6062802bd0114c3850185204290414001487f2783f201f24379007930ee406e48272601c81ec9076481b206b2415938732033240990119300640fa483d2607481b4905a480d2075241a93e054801490f240724c0c90149202498312001240f121cbc1b8905c4e1d880d8902c40544c05100912008987c203c240e1203081d090684f065e0284804203826060802090e04c0810101200090ff8025e83fc703f80df882fc00fc605f008bd00f8c3de01de21af105780178813c7f0478007887dc01dc61b700b7101b8c3ae01ae2057104b800b8879c7005e0638811c001c61fb00fb103d8c376017621db106d802d8806c782ac072c419603e7b02580458802c61f300f310198834c014c41263808c010c43fa017a301e80ee88374605d009d100e883b401b4435a3e0ad002d10e68079ec19a009a208d181cf003443ea20f50075105a8e03501d5106a802a8c02a00ca20a5186cf0714418a200501f9105c8f01c8059e86a402a4602900c910248c11200e220b11019e0e9e83447070803088284008461c100c110208c1020002207e105f001f087787e05e009e100f00f70c1a780dc21ae182b800b8419c204e01b6105b0e03601d6102b004b0c02c03cc2066182980098438c2053c0c610230f0430003087e803e8607a00da10f50c1d400d421aa105500150832870250045087c801c861b200b210490c3c400c420a210e10061081087c10403f820fc007c182f00170413830f60036086b040580198204c1c118001821f40093d83d001d041a8302a004a0805043c801c820641e02401c4106200220c02783f020f8181e000e043b020d80058104c0e01801e81074081a0022041e0301800e80834043c0010020001ff).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa2709004469615060b4702638281c1e0e040706db8159c1ef204f9056c81364098609b9074045496160e056707bc813e41e7217d88d12c3cdc210216848e12c2cdc204a05070703440960a6e0b3705038141c168e0e270aac4571615060a53075a83a2c28020ff70a228141c14b20e5902a18105c09ee1d488da2c2fdc1c1e0a0704c382d1c1e6e0b270cc04591617ba09be8d22c389416820f588e22c2f741dbd144585fb8103c1c1e0a0707838261c168e0b07059385562330b0a670f64446161e7a0bec8f42c2bc436911685879b83adc140e0a87051382b1c2ab11085879b83c0a3e0b1b3107f745c16098e1f5907a8829c23a0b0dc90c9882cd4162a0a9504e283f2409e20e248e02c2b640985140582348416414e110058549879423ff30a830529843e237f3048305418294c1fb60b3b02c183a8c149a0da305ec829e41ef20523087cc130c1fc60db70503829da26f30dc907b2827122af30dc907b487cc222f31d3907a386b440a0e09bd07a885b6228f319a9027e847c220f313810a58848e22f730ac70f4882a1c097a18d08adcc15a41b620ff10a1c47ae61b660e970207860e416e91cb985b98395416e918b987c2826140ac60f928b9cc64c436731459079544ce615360b348e9cc11c414e204310c04444e628b20e7a8f1cc2a0c0ace0fb70844448e608e212690a1cc10c41d011839820a82dca2073040f0ec487f822fb304d9074046f66080e0b07050383c1c152e1fe10f6cc39a416e916d98253815a235b30e9302a944b661b660e69050a851241c0510d9851883c623eb304c702938552236b30f9b09acc392c1d7604d28aacc11c414e20431051885e222cb30471053882a8409820e808a2cc2e2c097604d2882cc2b1c3a120f028bccc3b2413920f090c60476661632159986d9828641caa0ec906e383f1c140e0f0705fb82adc21330b73025e8380a2e330f59029246c6609060d8b05a582e2c1e960b9b025d838ec165a0ad306e18160a28330bc107404606615060db305298384c16260b83052182e7c16720d8507f38281c22911ae98784838c41e311ce987d682fb229d31a51078383f1c1d920e19050c82c0c16ea156984db8261c132d1169854183ab408c60dac8d34c3c8c1b2512698728829c238d309c9086887f8230d3040705838281c1e0e0b470293829c416a205288cd4c36cc160e11f1078383df40a4e040f0ff0876240a5110a9820082b842c511729871e813b236530501028482d223a530e4b05bd87d223253048304d1838e23c530b290294458a616c205008d14c362c17160eca8e14c362c14960b8b0725828ac155610b08de4c112c1b5513c982c1875042c6115c9824183b8c15c605828f64c2a0c08b20a59053c44b261b7a14c88e64c5dc41e5514c984fe8380a31931d8902b44432617ea05008fa4c122c2241174985038299a36930a09028044d26089a05008ea4c3e4c1b0915498294828c408e111498533829dc2c930fe307bc4692628820ead07838395a28930f7d05b9461261b520fc88824c272421a214408bc4c3a0414a2052889c4c7dc409d91d8986de82dca2b1317710569466261b920999054c83f222d1304010d588121225130b3d0276472263ba204c28a44c2af40a5118898fa882b4a211304f90ee882f8c09851b0985ee83c341d591d09854383ada2a1309bd0d684642615e205008884c2fdc081e0a07078382d1c160e0a710c04c15441d01100986f18130a3fe3052905b982c9c130e0e0e8ef8c281c17ed15f18200871840a0111f1820382c1c140e0f07079b8103c2d8114f18225829ea31e30aad0ba882b4a3ee3044b02ad45dc6171604ba8db8c64c409911371879e827742ae31fe1078382c1c1d020551053882d1c158e0a07054382fdc1d6e1be08bd8c2c1c1d011bb182008120c0a9a04a102c183d241fb616b185c5828aa35630521058244ac61e8e05070253452c61e0e0b068c58c13c41f9110b18c9883d223e630ee9059a45cc61ee20fc88d98c1344168e0a708e98c3d440a511531878e8134a32630dc9074c812641f91163182008158409c205008e18c2aac1c960a3a8c18c2a0c164617d08fe8c152c08b517d1825182fca37a30d8b028044f4613b20e148ee8c2a0c09f20a63053c447461df20d848f68c160c17160fda8d68c2b1c3d220a87075e863461d6e0f028868c3c1c1f8d1f51825685d461d760e4b07cd44d460b060a930569455462e8205288ca8c377c09a20e1e8f28c3efc09a2049e8d28c36cc0a4e0e97055b8103c3fc20529058182c6415fa0b7506f982dca33230f1f026882efa3d230db305a382b1c140e0a87051382fdc1d6e052905b982bf41605131185c583dac1dd617208c88c2a0c1eea0af506ef826f41e061e6106f6450460a160b728c08c3c1c156d1011857e82dca3fc30ab7020786f8628020f0289f0c2a0c08b2098f0297813bc15de046f076282c4428820a7907838159a21c3040106e4814041f920b21054c83cc22ac30de1050883a0222c30df507b647986364204d68b30c3ffc1dba046505a44718609060d8b0dd08788220c3048307958608437430b8b020987c023b430e95058245686358204d3099082b540af60f7b02258152c13d60aeb0fa04428608020e61086045c8615f204848d90c141c096d1321824182d4c09a604130890c2a2c1f651e2186c58292c34430b8b0725812ec16f61dc08c10c3cac1d560b8b07a5812ec09f61dc18d6083ecc151604d288e0c3664173205288b60c500416051ac182458134a25830ec904e48262431830bf10740443061ec205008fa0c2be41609174185038289a368305830280875061c760f4b05a54650615260b5288a0c281c1e0e040707e383a0413120ec88a20c103c280213808820c2c1c1f8e0e81074483b22270304c7029382adc33030a71023882c0c1e0605190534814a2390309c907408371c21030a07020347c0609760b528b80c2f94174a0b348980c299c16ce0a0705438289c084e0529024483b222403052907e883a0228030db307458262c16e5) (ReplayFast.packedGroup 6 0xf788d35c36cc28960ec906e382f1c084e0a07028382a1c080e0fd7029b82fdc094e0fa706eb8143c16ce0e8105b982a0c32560df105de870ac09860ecd077e83d7232570dbd0b15837c40ad1162b85d482d44245716550e15c60c417a60b5c8c15c3e340839102b87a68130a3f970db307058772a37970a9708a083a5a3b970db30a2583b241b8e0fc7050383c1c080e0fd7026383a5c15ae0ab7074082dd40a160f5d04d0813342c960abd07014592e14a60db1023883d441b39144b84c48612e33260e808825c36dc1f6e0477050383c1c130e0dc7029383a1c2ba51e8b873d827ec14160fb28945c14c41b611c8b824382d9c1d0209b907bc47c2e15060db3052982814080a09f30d344642e1b66054506cf8127c14aa0b510c644702e1e0e140b82638379c1d2e0db1020283a1416e913f38768814023be70dc90269812ec17160f2b073d827ec1f9211b307d9453ce17c610088c79c36cc156e040f08088380a36e70fa90734871a23ae70abd0819455ce1efa0e028cb9c61cc1e0e0fc70764828641c320b750ab48380a30e70e97055b82dd416320e028dd9c76cc1e0e19948ed9c36cc1d2e040f0e5c446ce132a1eb382be8282a2d670da1022446ace140e0f0702038289c1f8e10b384e483b2417e20e810784874ce1be205288a99c3ffc15fd193386f88272222670b7305fb8281c33091a3386d9811cc25911c33876c83a0228670f0705838596220670db3074b82adc081e0b750a088380a2ba709c90c6983b2223a704830da9814cc1f6605830749856241fb518d384c48414a21a7050b04fe47d4e1e661459023d46d4e1466142c89a9c267428811d5385fb8103c1c1e0a0707838261c1b8e0b070593827241d921053874082a2413e205288dc9c120c0b060b330a78810ea3327040705838281c1e0e0dc70293827241d920df10544814a23e270a0706db45c4e140e0dc68d89c60441c0513138736810723a270adf07e782cfc3bc5111382008120c39861e21026982ab4095a04bb022682e2c0a020fdb07fa8160a3bc70eff0cf14578e082a0bf28cf1c120c36861a2305f7827fc17fe1c6309b187d2415a61889025d83e343da113638241839ec16f60b8b072582e6c147604ad0931c3e340b051c63820086a8c3e920e7b05bd82e2c1c960b9b052582ab4095a0df507fa8748c1f7d1aa3820082b4c311218f1025d837d41fea0b8b07df8362c3a470e9d028082f041c9a1371023f4588e1fea13488d11c3c4c3586048304ff86f0c0b060fdb0d10828ea37870a93080287b0c1f7d15c3874983efc3ca21ec3874e83cf43bb91ac38e6183e3409591cc385cd83e6c17160e4b073d83aec3b811b4382008120c325a0bef04ff82ffc36061f49073d815ec16f60b8b02258392c173604bb07ad8292c14761631073783f7425da0e9d07df865040b060f8d05a982cb41cda0a410f7a46c0e08020dc9024183ffc29ba1cbd0569812ec15760ebb04dd82e2c08960e4b02a58362c1bd60b5b07ed82cec1cf6041b02ad8276c1f360a9b0b1883ecc1cde0fdd097683a741f7e13bd02c1837d4165a0a21028082e041f020441027682cf4265a04a9021282cd4092a09c489dec10041f1a0b2d0520814041f820421070e8102c1b451cbd8200860f409a604bb075d82e2c1c960d8b07cd858c41cde0fdd097683a741f7e0f8d0596829042fe9183d824186f741f7e0a930c1646f761d3a1459096e4777614e20b4707a38281c0a0e0557026b873a225bb0d8b0b1887a5229bb048305d987c7426ba049309e4846b226bb0401024182b4c09760abb075d82e2c08960e4b06c583f6c0ab6053b07cd858c40b060e6f07ee84bb41d3a0fbf06fa82cb41442050105c08110409da04f307e147c7609060e830269812ec15760ebb04dd82e2c08960e4b02a58362c1ed60eeb06f582c6c16b60ddb059d83f2c1cd6041b07cd82a6c2c6210a905f286db225db1381082483c1c1be20b0707e385ee434291b6d820083ffc1f1a0b2d0520814041eb20fc10210838741b4617ad0299862b41e2a0b7c8bd6c3724138a16ad021282cd41e520ef088d6c3a4c331a1e948b56c372415f20f0506ca82fa41c3918ad86e483ffc166a0e1d027482df2265b0dc907ff826a41679192d87ea810d41eaa0ed50f4687f32245b1381086883b22285b04830c16c160c28b20fda8fe6c10040906118d05c082904088204d3025d82aec1d760b8b02258392c1fb6047b073d827ec0ab6053b07cd82cb41f1a0b8d02c1876341f861a95074e83efc22c204ed07f6813cc1f660ba502598282a3b1b0a930d4a866361d3a0fbe88c6c6d642d191e8d8986858c22d1b040105f7827fc17fe0e6f07ee87434165a0a21028084c3628b20d8a8e86c1004085a18b50d7a85fd4141a0fbf074d83a741e7a157105c582f0437a117f587368100409a604bb05c58362c16b61ef5828083f0414391af582008120c15a604bb055d82e2c08960d8b079582d6c1fb60b3b023d839ec1b56099b077d814040b060a0d07e0810841b460dc9050e838740ada0a6d020583ecc15e60ba507e283ccc1b520a7d07e4462d6080204830741837d436320fbf028083a741e7a0bc10ab8478d6150609c906e382f1c1f8e0a07028383c1c080e0db705c38145c1d2e0e81026182dd427a20dc08b6ac2f2c1e960dbb02694735609060e7b05bd82e2c1c9604bb051d84d4226ab0a83052982bf40a321eb9077c862e22cab0a830261837643ba11c558541815741cba04a30eca815a41d820aed04c6476561b660ef307e946656160e0fc70bcc47a56352a169582b2839ba352b09ff05ff85794167e12150a00839bc17ee040f07ee8281c1e0e104905a38371c160e1a158b2c83b22242b0e6f024f83f7428821049078385b94160e0fc70e3285d922bcb0a83052c811bc1fba13e08b72c2ea428091ae58271813e4234a0f79026c811c41d420e808bb2c5104209214e90783814a430d20fc7051383b24140e0b470b2c4719620920ec907d4859643f4b0db3056387a44150e0df30c6845696080e)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x16310556812b41bea0bf50dd8814027783044d07c686d02678318f3029448f0609a20fb1051883eb40a520fe504de815a41e060f9d06f64bb061b660b730f5c8105408aa3581029448b06097a15e29e60c2a0c337e0be30551836b271830f8d050e4a3061e0e0b0719a048306081e144507838384417c217b09da0c39441d012b418e9f82c0a668309e1020883a027a830ea107bc4b5061b921061026983f2409760dd1098848506133a09de9f20c372408760a3b02258392c13d60aab027583f2415f20dd10242491061b920f2b05d583f241c120fe89fc0c70c42b912f818faf83de26f030a1d07c68160c1526116099c0c2d4414092381851a85ce27b030f4b16c0c2d2c2c61358185a88b4024b031931079582aac63030b8b0725812ec147615c9026949a06141632810b58827ea6503040106e48282c1bf60bfb07fd8112c1c960f4b07c5812ac0a36046b07e4838241fd20ea505a48148432112d018a05836c409b214389c80c3ce40972135e9880c40e41b65210182a282dbc0ade1ec907f282d44381605669900c294c0ace0e770b244b0060a4e0a1702948115414620f849800c4ffc1b91200185418159c1f6e1c05053c44ffe1bca0fc902be87acc38fe0a330b7fc100432620e09059a83fa41da2050109df82d6415e20dc505a48138414820b4d07e18107415260bac893fc5efc13911c7f824183f6c0b060a330f4547efe1c66047e8bdfc66543a651bbf8a838757a277f056b050d838e4154919bf854182c1c0ace0e5707db8130c22d20de304d682b341ec60e8104e082de2267f13590295474fe25be0db28a9fc14a41e120e80889fc2b341d011e3f86d98149c156e040f0ff082c0c097a0abd0a6f47f7e098617df86d9836dc1f6e0a07078383cdc0a4e040f0ff082c0c25bf09bd075e8537e202205288c6fc2f841c220e808fafc2a0c1d720ab909afc70cc09851d5f8ae38797c0a3a12270d284797e175e04df06ff83bfc1bde0fcf029f826fc3ece047f024186d3c15160dd5021a838d40a6a1f49073d82dec09f60b8b072583d2c13560a6b07f5812ec17760beb051d83aac21de1d9902948289c1c4e052705038141c1e0e0dc7053383b1c13920ec905b882fc4208216b3053c815640a4a0dd304e182d4a21df0dc90c9782da4332a0fc907838131c1b4e04e7050b82c5c1d2e0ab7057b82dd4395e0d9f051884d541b620e030d74836441c7a04bd06d48385416e20e510e40472be09060b53078986f0c1ba605830ad083f64087213790a93464be1506052905138389c0a4e0a07028383c1c168e0dc705d38299c152e0ec70583827241d920b7505f8841041d0216b30550829e41ef2052306d883fe41bb11b4f882b84a3c0a520a2707138149c140e0507078382d1c1b8e0a67054b83b1c160e09c9076482dd417e21041074085acc15420db108d38491a251f0dc905b4866541e0e04c706d38139c142e0b17074b82adc15ee048f05ba8279438ee0545051a8367c093e1355051886ba43d7219270701836c41fe60fbf071e836441ca20e8102038281c1b8e09c905b8855dc0aa60e930d7383eca2aef0dc9025d82aec1716044b0795836ac30911c778c9383efc171a103706cf854c409760abb05c58112c1fb60b3b077d8127c09060a530f5c810541fe60afd0c7987d6c1c7a0e9305798274c0b060ea3022982c2c08660da3021c83e7c26021bf8881bc120c1506135505188380c35d20f1906d8812f409120f9f070a8394417f20e8104c283e141d0e0bd902b18261c09a60477025d8130c17160ac307ed82cec1cf611d306d18160a20af1d9902948289c1c4e052705938281c0a0e0f0704c382d1c1b8e0f37024b82cdc160e0e0f04e483b2417e21041074082f0415421ee70c93836c41f7e1e470f83836440aaa0e0307f9857c42a620e3d0fad82fd415760e9309c447b9e0a8a1e4706cf46b9e1cf604fb05c583d2c13560eab0c2447d9e1b66104b0bb58664c25820dc707e38281c1e0e0a27075383f5c1e1e0ab70d28814a4151204fd0acc8380c1e3204bd0f5382dca234f0ff9053c47a9e294e0fd1055883a0417e217268a53c2a0c15660b0b073183d722e4f0a83026183a343c691d2787c6838722a4f1dc702004649e1d3a1a5109168412435a214328913c4124245a0f07058383f1c2cb21c6505a3853a42aa11dc78d22828922b8f099d0d2883c1c160e0fc7072b82724318e0ec88a63c28e41b4518c785f8866541d02052905d08289c1d5a0a07022e84212228f0e9305794791e1b660a550f8384262248f0db30dc386654350e0f0706f982c5c1c291b8782948289c1c4e0a0702838385c1e6e0b370e4346a1e1c321b130cca4721e1b660e150239812f429911f078869836ca2e0f1bb3025e865ca260f145905ad4741e391604c28a83c10a42ff5190785418108c1e4604f88b03c2724178e0fc7028383c1c094e0ab7096c815a22ff71fbb07d4839a41fca0a1504e48371c178e0fc705038141c1e0e0ed705fb8129c1b2e0dd704fb82adc2cf61e7b096c82e7435751e7b87ff82c7a2cf70fff0e3d84b64163d1c7b87ff82e74163e1e1b0db947eee297615330c998371c1f8e0a070783814dc156e1a330eb946aee1cba055d058683f4a2977104b0bb58466c13120d89096d82dd430960db304f8827241b8e0bc702138281c0a0e0a87078b837dc094e0b670aed815541c16175a8aedc36cc14aa0b730e2d853ac177a0568896dc3a5c37960f0704f883f1c13911f5b889c83eca2eb71c5b052a87f2c13e209c906e383f1c140e0f0702a38131c3bd51c5b8d35827c413920bc702138141c150e04a706eb8143c16ce15ea88cdc3b241b8e0bc707e38109c140e0507078382a1c0a8e04a706eb8143c098e0e9705b38586c16e91e1b86f8871522c370a8306d9837c43fd60e0b05b982ef432d51feb8af5829543f960b010ef5c2944251515eb8541836cc16e61a6b05de815a438560ac10e44453ae15821dd1053c826941365176b85fb8754c140e098906e383b2232d71c2b026183e8c16c6) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xfb70e9c8cf24168e0f4705038141c144e055702538135c16ee0fad1b4c83cf40a06379902a883d441d0205290ad283ce408aa24a89bccc2a0c1b660a5306f682fb4164604c305c9812e408e60a8d0740810c413ba24a9022a827f26d3304d1134cc3cf41b660ded028182fb413260b73057e814a41fca0f9d02b44c26668a230510a1c4fc6616fe04df138c4dc667c321400938ccd0641e160475073a83a2c13162c19053082b7c78322119059f8f862423309ff110c4f86617ee0e0f08848281c130e0b4705938d8a244330bff0a004f0661dde3a48960cc2ebc7cd1341996748298479d20adf15f4828fc1c7e37290d6883b1432a20a7095f4c2a0c7bd20f4319744f7a6150632e9022c8296413de044302a18cd241e0e0567073b8294c1d8a0fe302bc4cba61d8a2d689174c3cf46a513ce99fd48e9a259d30baf02418f9a43e920e7b05bd82e2c1c960b9b0525828ec1e3a04ad1a908498a46d30a710a848d4a25ad33b491ab4c3cdc1d6e0a07054382b1c7b5121698ffc813e27cd30f1d0e61812b41f1a11129d34c298440d23c6907ee828ba78d3346907ee838ba68d30b7f073783b140aca0f1d0e89481a61fba0a6e9fd4c137c1bde0eff15d449ea617160d8b0b184aea61f9e0dff1cd4826fa7b5304710538815441ea215a49cd4c9aa40ac204e105d7814fc08022ca9028049aa613ba2429023f4aaa60a6a19310e648a2a27953049d16784b2a61e3a1e209a54c6f241b5124a987b383f9c605128a9858e8134a61531a25021883c0c776204709b94c3d443221272987ed828ec17160e4b051582aac36e12d29878e88e026a530f030ab883cdc1d6e0a0705438289c158e36298238829c41fa21d309514c103c64530f0714d0488a617ee1445050387c1268530a3116f8490a61e3a0b8d0e61812b260530ef904c2480a6561218de9fe4c36cc0a4e0ab708e0810f4147a040299e4cd7242d0a1d3913a487e926b931d3908bc85b9435a129c98238826841d0121c986d98d324087a0a3d11648f1241406047515a448b260aea0fb515a48100a699328c907da8b924238128c98541899244692047506f182f8c3fbd274984de83c0a76930f3d07814ad2677e20ab699a4c103c7c91234990448ac2428020bf702078281c1e0e0a5707db8c4227c93140115044b926144e3889029349926561223889d24c36cc09de0aef04f7844ca78930db3021e828f415de0a7f02bf836fc1c060a9d079b82adc140e0f070203836dc4b1123899e448a8242fbe0f0712c4c395c4a11398985c282ad41489318987ed828ec1c760b8b072583d2c14560aab05a58de8245130ac5028f4f2261cea140105fb8103c71130a0707838295c67e12089854e85f7c54122b0907838395c62112b098583847c41e0e05270207874fc3fc12509854188fc429e631098541836b4135a0e0d028689826227e04c29d04c149c67812a09829382adc081e2b410ff04b0261c7a0e029a04c3ffc1f7a0b7d070182da42911200986f4828727fe30db3055b8103c213127f18a208efc61e0e2bf1872b8cfc679821e3891f8c3f840a220e8096f8c3f940a5135f19880869424be30f37055b8281c1e0e0a2707e38a6425de30a83196889ac41d013af186e382c9c532132f185198531a45e3048307c6860b259e30bb9026f8fdc249e30e6d05a94e3c61f1a194102c14c3c61c420b7d0e934fdc6175e31a11fc88298415be0ec507cc83ebc6f620e350fa4878841cf6057b05bd858c41716044b072582e6c09760f5b051d810040906194102c183e34165a0b5305fa839b454a20fc11c604dec6576205651b584eec6157a17b895d8c2ffc436133b185a386acc098d3db184eb8375c140e050702038289c178e10b290d8c10bc16fe3a311b58cf2c41cdd26b1879c810c440020f7905d1811127963163102b08362c1f160a4b05a5878841716044b072583d2c0a8a0b9b025d8272c1eb60b7b071d88544085a0553074982db41cda0fb31490810740afa0bd09d18c3f7413fe0a831b688262c28023cd1180882fdc1fee040f070781414140e050707838261c1b8e04670593827241d920df10bdf814a415020f830721812241b7232009b68c2cfc55a126d182a9839b414392ad19e6886efa65a304d907288381279a30a83022c829641cb20aef0777827bc08860543190083c1c0a4e0a170207850043a260545108082dbc0a52045505188261262a30a93093148546165a048307c68160c152605529d28ce40415052a51820083b84345205009e28c294c320e0d929a28c294c130a0f85025c83e4a60a304d90728810127f233321072281514146a0bd507cc8b3841d6a047507458262c15be38e118c84a6461fba127e98c8c36cc69220e7102b8828a41d5e0daf071782dcc16220bf70b8982b2269230b7f073783f7416223311054883a441d9e0bcf06d8850043be20b469988c2a0c1b660bff180882d0c1e860a13070982c4c17060a4304cf83c7c30323a61059283c1c160e09c707e38665464020ec9096085aca60230a830a0082fdc081e0e0f050383c1c130e0b4706e38299c13ae0ef70593827243d920df10bdf814a41eea0ef507c183a7c14620fd3023883ff414b92ce196b0815941cde38e195b0888841736045b05c58152c1b160f2b059589e8256c30f490e1482cac3fa2282096b0c88841736045b05c58152c1b160f2b059582dfc17fe09ff11304e9861bce2c0107f28ce0244c30adf021782cfc17de0faf1bd0839bc1fba3fa09030c36441b513fa1873782c44377d37a187a489e860992040106e4813c43d0a0fc89ed0c3f241b620ad107f44968608aa13549cd0c5cc40a0129a18583855826343040107a28788421422ca10e6188c84155a04ad05fa82c840a012ca1829a87d241cf604fb05c583d2c1b960b9b0755812c4095a0f9105c88438266431cc3111048c865a421b390cc44b4862daa0f309a90c1004155a162302564a48609060d8b07c582d2c1716044b07a58396c1eb60e3b1bc048886080204830556812b41bea0bf51de04a0860802) (ReplayFast.packedGroup 6 0xe7b05c587c024e9b0dc9024186ce451521cd5025d82aec13760b8b02258152c0856047b05658156c1df60a9b1c2683f241612045107a0813b4178609a914224e1361b920db305e4838241f3e04b30759877cc1eba0f730a244ce361b920a83079b812dc156e0eb705038141c1e0e0a8702038111c172e0fd706db82e1c1b2e0dd702b38558446ea1b39145484c1c09760abb075d82e2c08960e4b07b583bac1fb60b3b05658156c0a76052b1cfa8160417ea0e8107968363445e20ac3054989c540986098d02ac8722c14c60fc307698f7d416920f4102048114408c227f587e482be415a204311c228367a7beb040105b8839042e520b5c9cfac100409060a83028082f04089a0e810796827d41bea058307518130c139a0ed9053c82f641b4604331bba82d2416e230b49bbac100408120e2107ae83ef41c39237582008120c1ffe048b054587d241cf6057b05bd82e2c08960e4b05158396c1db604bb07ad82f6c147633b505a489ed40a020a0907108113416fa1d271e1a49ed609060bf51c7883cb2676b0401024183ffc16e236b50280839041ee20bf5059e83cb462a204ec9b5ac120c15060bc1022683a041e5a09f506fa8160c1d4604c3076c8c2d61b820e51024f4fcd615f23135020f4dcd61c122b3502b44ecd6094a2b3585b882d22666b0dc9025d83aec17160e4b0795814ac426a0fc8989ac2c5416092135827882d227c6b13f307f44b8d6546a0e3a9b1ac374c6889263587028d0a41b612a3587a58b6044e51223587cc8cbe2786b3e2502c14b0d60802054107ac490d6080205210c944a0d6448a0a82981ac37241e560f6b07758cf541f9127d5823e8282a77ab0fcf056f88f5267ab0af91c2248f5613fe0b111522837bc1dfe39d58241815941d8a2a9519d8897c409c60ee305718137c1bfe3db102c1810ec1476044b0725827ac09d62f951d2a83b2413920df105f88bc54140e0a6707bc813e41b420e81058383c1c0a4e05290b8381064248e0ff906d84e9561b8e0427050382a1c080e0db705b38f1e41ef23b4506cf82f646c8a0f9e97cac5dac209620950fb382f1c1f8e0427055e837c42c0e12d9028383c1c150e0a5105a8840cc1f4e050f05b3848aa552b0565076286efa452b0527055b8c252592b04bd06fe876cc1e6a0f18944ac2a1c17cd30958a448380a412b199309604fc56163a2d40978ac101c144e153e938ac774442d13b15875a836d408ea0e750a0083a2c13162a4505d782fdc1fee040f05078383c140e0507078382a1c130e0b47053383b9c0aee09a7020b813dc160e0fb7057382c9c474a0bfd07378af961b922225026f82b741bfe0eff074e8f1441f7e1e21155486ce451521631025d82aec1d7609bb05c58112c1c96054b021583dac1dd60fdb02ad814ac15363665133283e7c768a2ba513d2827e41b3e0a9507e482ca40a520f89024f83c6415620a049b32cc9944ccb36c506cf8bbc4093d326586e483e7c768a2ba513d28367c2e4209d106e8857c416120fc907b882d224f4b2ef1059c84742574b0a8305298b112474b15c51f0c811c414e20ad106c88ba941cdd31a58b90837241ffe33249752c37241ffe04df056e837fc1dfe0fbf06cf854c436721307025d82aec1716044b07b583bac1bb60e7b02ad85c84664b0a95074a83f241f660b7d029e83a4c1c3a0fcd027648496260e182a9f12c37d41e592e2586d986d146ad235291512c2c0c1d7a14489112c26fc15ba047e9612c3a742b89342598128367a484b228907df826744391302597bc83efa404b0e6507cf4ff161f66340902bd8112c17b53bc584ce8b7141e0e040f0a00878fa5b8b0a8305838395c1f6e27f904d6836b4161a0f0d13044db1608020dc9024182c54166a0af90b4481214160a050106e8810e41f92058304d483aa41526040d02764ed165f0204f895a2c149c1d2e0ab7020782dd425b209e5029482cd416d204fd06ca83fcc7fe13645858a87d024c8b04c510608a212548b047515bc4c916163a0fbe9122c136415b21d069622c2e8c1f253445853583fac2e313845854a81212508b0dc9059a83c54092a0fc907d9814f4228d3b85878382c1c63093385874b82adc3fc20b0306d98d7c434a2050b0f6c4c61647e22bf090c2cb3e417de0a83164283dd409ea2a8590a08277c1d8a0f110d244b21655f20bb504df826744a09288586d98689461520f03058183a04097a0f0d0d8482dcc22d20f7d06e64b41646d23ef91a94494161e223905854184d4c1e0e0b0702b38395c1f6e27f91d02c36b4135a2c0504e082a8c4c112c059c02815e41f420e809c02c2a0c4ff20dad04d6815e4091a37f987b18130a4ff314f305414efe61e060b03025e8512247f30b5305498160c087215a092fcc2c1c1e0e35f10d288295437b13ef984de827b40aa21ad114e483ab255f309bf197cc26741d8a0f1113f84b3e6179a0dff1dbc493e61d3a33489c7cc3c4c16a528f985ba84b640a5204fd078c4bde61d3a2b0919e449de61d3a17049dbcc3bfc5cf12b798a0082fdc081e0e0f050383c1c130e3af09cbcc3d5414ca0fa5058285a240a712e79983c854ca6cf30b0702b383edc78f12a7982638149c081e2ec09e3cc3de474a204f89a3cc2c1c30d20f07021487d6260f30f9919dc814741d3a0fcf167883efa77733c5117784aee63c42163099dccbae41f9e3ca907df4b6e617b20b0702b38800414f20ea3026c850641c712eb9823683f3c085e0faf1f8c839140a8a0b3f05f782a0c1b660b7f189c8284c1c2605130589815cc133e1991078f8e9841e0e0b070ab0829c41e8e0507026b8461262733fd9056f85584080e0b07050383c1c168e0f2707ab83cdc0a4e0b57020782ffc2802049f11e08367a7fb337d905ff8f7626fb30db3027282b941dca0a73166c82a7a7bb322291ab48500453b23b5907f74a76609a22369053882d1c1e8e0a0702838289c0aae04a7026b83eb44d312cd9850f8134414e20b4707a38281c0a0e040707f383ddc13ce30989dacc6894288a1c250b8283c1c160e)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xf07058383e1c148e0567022b828dc1f6e2d630ab08f8cc5ee60553025d89ea443652f7382008120c1e260e93113983a8c3ba2058302ac813641fb60e3b074082e2c1e960bc107f582eec16960dd3028082bc40a4922738541836cc3ff2200102918388c14460f390740816041ca20dc105b8896cc16e60ff307d9839ec5b670b8b05dd8d8d24b67041511608cb44512a0b0e90d9c100409060a83025d83aec17160e4b06c5815ac16b60fdb059d814ac1f362db902c183a8c1f1a0da30ffc880041e5a043302918388c1e720bf50740827340a020e511bba8acd41b813e33820082a0c15860a9306fa8130c4e2a0553025c8118c09b204bb055d83aec1d020b8b02258392c1782043106c58156c13b6053b0295811842c62050102048fc7253a7052705538369c1d2e0ab71ed183e7c52a60e7b02bd82dec09f60b8b02258392c1e960b9b025d83d6c17b60a4b051d83aac2c62048302a98d64c0b060f8d188983cb46812131294a9c120c70a60f2b055582e2c1c9604bb0525828ec2c620553054983a4c68a70583188983eca70a73d9306c582e2c09760bbb02a982a4c1d26209306e9813840a9234449ec9c58c44126359382008372415260df502a983aec1c96052b07cd83cb4089a0501057882d241c120fc90594811440a521577027e8b022412704831d098160c1f1a311307d983a4c0aa604bb075d82e2c1c960b5b029582b6c4ac5311387f9828cc7fe20fbd027e878a44d013a1386d983f6c08760b8b0225828ac14d60feb025d82eec1bf60553074983ecc1ba60ff305b98ffc43d72041507de813f4141605290c858ecd42a4d31e3825282d2243c704e30ae483f6c08760a3b071d82e2c08960e4b07a5828ac09b60f5b055582d2c5ac60f07055b8103c66c60e6f05888f6c45f2933638b188de84145a256296b1c2c1c2ac2152492b1c37240a4e0aa706d383a5c156e286305ba81154452a052907de82ca432160e1d07e482dc415d20b489431c372425b2041502948e82416d20a31164a83f24081204f10b304f68e172a0b75096c814a41462378294d1caa8c77aa0e6e90d1c36cc1ee60e9305b982bcc1c7a15729551cb6f409c60baf026f83bfc1f9e0dff0ae483f6c08760a3b071d82e2c08960e4b07a58132c1456049b072d83eac13d60f1b07ad82f6c155604eb05bd82d2c32621f490b18810041d3a0ec507df8ee0c0a020bc102268119473860f0705838159c1f6e1561074083de409f23c791da282f6409b23f3506cf4e70e1b92052706d383a5c156e040f1fa183e7c0a120b491e6182da431613cc386e488a540a520fbd059483f241da20f1507f44fd0e1b920b25112182d241e922143114a814a41f7a0b29096c83f2416ea0ed1028a83fa242870dc905b483e546f060fc915a282b44155231a49121c10041b920a09071083f2416520529027e8ffc41fe63409070e4de0e09fa0f891c7e4ee0e0b020bf51d018101c1c0e0b0705038141c1e0e0a67054b83cdc134e0527020782bc44a0604f9073c83ac417b2208307aa83e941f3e0b390fa08367a41070dc9171a82d24145a0409147e8a3e41f920f350594814a4592a18729281c37240ab20f410228811941f922e3505a4828b451f93a038ab083a044bfa0db705db83edc140e050707838299c152e0f3704d38149c081e0f7905ec83a841e720da1147c8367c0a2a1f4092fec2bc47efa0f0702938369c156e046506e4895f416920409147e83f2416520529027e83f4471fb2c9507014a3f61b920ae904f4838727efb0a8302b38d9e41ef204f91da28367c17b209b9026182b647e69257d86e483634145a272907a482dc41ee2040907e482da42af20e0904f283e7c768a0ab905338399c0ace0a07028383c1c088e0a27025388a5408c2052906fe82ac40ad12dbd87e78861409be0baf077f837fc437b040106e48120c1d3a0fbf0f108aaa43986163107628bb7417ee0ff702078281c0a0e0f0706c382d1c14ce0f97021b82c1c1f6e15611f6e86ce451521307025d82aec1d760b8b02258392c1ed60eeb07ed82cec1596055b04ed814ec0a5639dd02c182b0c15260df5138a83cb40ab2044d028081604539a0e8107a08364408a227f506d84e7761f1a0f2d05fa8119473e93edd821a88dd25dbb04651b6ec10040906338d1dce836dc176e0fb7023b8281c0a0e0f0704c382d1c14ce0437029383a1c5e3a1561074182b0c15260df5138a83cb40ab20d8d0226814040b023f4d07408a2a415760ebb02258392c1596055b04ed814ec0a5629cd05a483d0408120d9113a6836c43ff23d409dcec1004090623ed070382c1c0a0e0f07021b8149c5e3a0e830549837d41e5a0d8d022681404559a3f4d145482aec1d76044b07258156c13b6053b02958fc76539a0b48978ec120c743a048b054587d247f8a0e7b02bd82dec1716044b0725812ec1eb60a3b02c18b8761f1a182b127883cb2743b040102418a2a4260e22f1025d83cb417160bf507ed814040b06346d05248ccd416d20ed1114a83ef43a4d23ed820083724090615611f9681404089a0f2d06fa8d1b456da1b39145484c1c097609bb05c58152c1fb60e7b054d8160c09e20fc907688749c0afa0be907d982f9416692b6d824582a2c3e920e7b02bd82dec1716044b07258396c1db604bb07ad828ec676a0d87050382d4c144e0e6d1fe28107268db0401024183ffc535a048b0fa4839ec0af60b7b05c58112c1c960a2b07ad82f6c14760b4902c18282461e129ad82008120c51521307025d83aec17160e4b07ed82cec0a56058305a4838841e420509070e8368c08161f529f96c100415060a0102c082fd41d020f2d06c683e34459a0ac305498130c13723f4d1454812ec15760ebb05c58112c1c960acb02ad8276c0a76052b14e682d24081224cd07eb838dc140e0a8705338391c4e2a046102ac82b4408620f4106cf81144606929cd820083ffc1c820f7105a0813b41f8604f3059e4ab3608120a49126648b36090605831178874a4147524cd854182b0c152604c313a68fd363e92) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xfbd027e8282c0a5204a5059482d241f920af11f1a4995e4c2e0b8b06c582cec58ae34571cf34b15e7f2e3457829582cac1c96054b075d8116c43cd3f9786d98c25c4d2e0fb307f982dcc097a0e0307de813f40a520b2905a889d9c488204a705688141c1e8e0db0934bc36cc1ee60e9305b98154c1efa0e03055e814a416d20a3113c54c25e1b920db307538281c168e0f2713b38df2c0a520e3d025e82da414620b7307e4836c41fe604f106c883ecc2aee1ad8930bc120c15060db305cd812ec1776055307898570c15260fb306e98160c1fe60ea307c682dcc09860f2d025e82f4c13ea0bf505ae82dc4688939e7879b8d39c140e0ea690f3c10040906055307898570c15260fb302c183e341e5a32f108644d39e096e0eb7028382a1c094e0ac713b3814a409fa202a93b3c372416520abd05a88dcd41f913d678795812ac15560eab05c58112c1c960f4b05cd812ec13960f5b079d837ec14960a3b027d858c42b92048302a983c4c2b860a9307d98160c1f1a0a3307968cbc423660bd113684f69e0a6a193105558392c147615c916944c69e098e052705538369c156e040f13bc83efc560e24a7051a864c47f022aa89253c120c7dd604dd056e888945a8e04d504ea8127c638e29870ae48d89c1e560eab05c583d2c097604fb02a983c4c2b860a931a294d89e1b9237c7029488a5416520abd05a883ef41f920db102b48382415a20b7105a485ac4488137c786e482da409fa0a3107e48380c47f60db10278838f41c560d911a544c71e1b9216310724815241b160f8b052582e2c08960e4b04d583eac1556274705b4813f414620fc90701836c41c7a206093a3c37240a522295059482d441f7a3da096a3c9c1c728e052d15dc4e51e1b920db314c3857243c4228a9099f86ce4260e04bb055d826ec47f60b8b02258152c1f7a04fd07be82eac1b360a5b029d82a6c0a520b73059483dcc1f920fb3078a8c44c2dfe1c7e94c3c10041b920fdb021d828ec1c760b8b02258392c1e960a2b07d582aac169623fb07de813f40a520b2907e4838241e2a3bfa9383c39ec63020b7a9583c10041b92048b054582b540a6a1f491f75839ec0af60b7b027d8137415ba222505c58112c1c960f4b1fe2828ac1f560a4b0755858c447f604fd029482ca41f920e091dfdc3fa41da2190905a448fee1b92229505b4828c41f920f19027881024169121fb85308558408f20fb902038381c160e0a07028383c1c1e4e0ee7079b8269c082e052702738103c74762a7b029a87d247dd60e7b05bd81374444a0b8b0725851e409760a3b04d883ac42b920985077c8e3e41c092a7b92c08fbac09ba0add1112893e428f20fbf04d883ac4130a0ef9070283c4c1ea604bb055d83aec13760b8b02258392c0a960d8b079582eac1b360a5b05ad8376c1fb60e7b04fd836ac0a760fbb077d814ac1f360a9b0ae48dcec41770b5505f28c0041f65373b86e48120c1ffe0b351ac98a1141e2a049502c188bc41ba604f307e482df4424a0f2d0278815b41b513a3b851a838d409aa09d5024f8fbac09ba0add1112893e428f20fbf04d883ac41c0a0f13126d8154c09760abb075d82e2c08960e4b06c583cac1cf609fb07358106c1f76052b1ac98b16c1efa2295078c82da408123334926dc3b8c15c615c9051683f6c08760a3b05c58112c1c960a2b053583fac17760b6b070d83d6c17b60dfb05bd8b16c1fe60f7d0dc98d024452a0f19070e81024486a0ea4962dc36cc7fe20b7307de813f41bfa0f730294815a41f660dd305b88282c63c6152691cdc3ffc175e0fcf06ff83bfc15fe0f99078e8ebac146a0e35026a8275417aa049f164d8500454523dca964dcec6c16221561073782c1c1e0e3eeb026e82b74444a368b19c24ec6e4bd60e6f1f258138c2b92367908d2810ec14760f0702258392c0a4e0da702738285c1d2e0af70207837ec15560b7b17f58295465d62a79023f8d1e41bba308a97f5c2dd41fca0529051888cac1b620e5107fc8bc542e9204f892f5cfbac09ba0add11128da2c47953eeb967c857241c763d8118c44ebae4ed63b4b07374cbae1b920db3028a82e5414aa045507cf82dcc0a520f73059483ecc7a560fc893b5cb2ac09ba0add11128c6ac1e160eb506da850041d16098b05fb83fdc081e0a0f07078281c0a0e0f0705438261c168e0a670773815dc134e0417027b82c1c1f6e0ae70593855842ab22c251b3c82ff4574a3c5102718af944f4a0fa507cf4c6ae554625f914658558408e21685051882c0c1e060f7d1a954f2ae3262332a9655cb3e42b920fdb051d838ec17160e4b07a5828ac15560b4b1d95c64c42c62332b82328de82465725a1086c4f4ae1c660e7d05054d4ae1b6604bd055e87fc252570bf707fb8103c1c1e0a07028383c1c130e0b47079383cdc134e0b0705938df2c157a0dfd0294880ae14620f191c45836c26f970e03027e814a416a215b899e5c43241e5923cb9465841e27b970eb506da8262c28020bf707fb8103c584a0a07028383c1c14ce0ee702bb8105c160e3bb89e65c3a7456120ec50ab08dc645c4928cb86d982d1c158e0a07054382fdc1d6e3bf89da5c3f7477a92b4b8a008a9145182040e9ea5c388416912d4b8da28b8941f7e1e210e618aaa42c622edc9f25cfe8409ba30789b25c6d145c4a36dd07df4a92e09060b3507a983a541d860e9307d982dec09f60e4b07a582fac1d560dd30e8249e2e666a0409078c4ae2e1b5a09ad0706840aa7b170dd902bc4b62e1406057502014962e7c32140116824a62e1f32202898c5c36cc156e040f151287f826d170fcf14d1839140a8a0b45051a838d409aa09d505ea8c22a71170e5105c483a0261170a8305d78137c1dfe0dff06cf8127c1d3a0fbf10f1886147f422ef305fb83fdc081e0e0f05038141c1e0e098705a38299c1dce041705838b58c164e1561180587fe4084623f29805c2a0c3ba204b905d1813641d0204311cc4837e41b6123f3854187fe440020523079c8ed044c6929f38b18813840a922db306c54bbce53a6) (ReplayFast.packedGroup 6 0xb5f2ea05fd0615be2234afa0c3ed415be6980a7a0c36cc087a0a3d07cc826749a82434105015ad061f6a0a751dc29b502a6830f5f073f9750286830f370f8989fe2ba830f9934c05b5060aea3fc8a6a0c3c44133a0ec516c583cdc156e0a0707838101c75fd714185ff82cfc13fe7980a0a0c26fc1f3246410fa482dec1c960a3b0ae48c1e28c833b7904f18572415c60ec507ed810ec14760e3b05c58112c1c960f4b0515812ec16d609eb06fd82aac09d60b7b05a5916048702049d07a983a4c15f20fb3074a876842d12053929c0839bc1bba047f0fdf89f52a70319310b189960287030fbf074e9560414c20b111e55839baab033b2b0f4a596061f4a35eea2c0cf97c1b3d798187cc92604d3030f111de252606137e4b01157f82cc4be020a6105dc83b142ac20b110583839bc1e0e040f127c850041f7e3c3f024e83694404a50810ae483f6c14760b8b072583fac093604bb05dd82aac3262323f318054206430a1821155482b74527d5f01876283c748602670106d291402ce035b0107df89c1cd2015b019f0c8500445d14b01872281514168a630191778367a86032aff059883a741f7e27073480836941d8a4501962f8ad2c08ca0e6eb480c2ee41d8a74010f10860847dde218502698ec5409760abb04dd8b17c1716044b02a585a54404a0f6b07758156c153616310c9882b746d8a31ceba00c138c2b920fdb051d82e2c1c960feb024d812ec17760aab12ff811d428020bf702078283c140e0f0705438299c1f6e26ff027c497fe58be04b504da85a54404a1931191f88dbc1b3d26ff941a8127a75ff3a7f05414abfe15060f0b024587d241cf6057b05bd82e2c08960e4b05cd812ec1eb60bdb0525828ec13fe0bff059f8eafc1f32227f027185724137e0ec504ce83c4428820f0705838e9fe0ace0e5707db8e81244ff21851bdf826fc1d8a3c3f0b4a82b74444a16311b9f8f32c1f7d37bf84ce83b14787e0f110a2083c1c160e0e5712c58909428820f0705838115c1cae2025151f899141b3d3abf828e83e641d8a24bf1a5f8a62c648934bf878e826fa497f0f1d04df84d4c1e0e0b07072b8962c6489373f86e48120c1ffe0b5305498160c1f1a2e1d079682df41cda2008949fc9c1c515231cf04dd82c547e2a054b06f284ce2547f23f902414c8fe54960b55168f4f0fe74be0bef026f814fc1bde0fcf05d782cfc1dfe0dff1eef81514168a0d9f078888e6c137d3ddf972f826fc42be051d074e826c41f7e2edf0588839ba5dbf0db31caf857242ac2276b07ed828ec080e0b0705c58392c140e0f07025d82dec1dce04e7020787d2413f20f53078983a4c093e0fb3050283fcc3071395f90c28889415ba2aa290afcc8a467093e5f85dc88bba5cbf099d0c6f852c467093a5f85f7837bc77de0b3f029f8b17e1f9e0baf077f837fc09be09bf078e8d67c0a8a0b45051a838d409aa09d505ea8367c5936049e9acfce67c73aa0e6e9ccfc987c423e0ae30ae489dac1fb6043b051d8367c1716044b07258126c09760b6b04f582aac09d60b7b0c988d47c331a0f53074982be41f663979074a82cd45a3f0de51f204d47e670a0f0705838159c35ca049e908fc861415ba222514d18b52a4c3f0435029a87d241cf60b7b05c58392c17360a4b051d858c42b922185056e888941e3a21bd1b254efbe179a0a83111a83dd409ea21410d244d7be08020dc9171a83d241c1205091cd04fbbe1fb60a3b05c58392c09760b7b0fa48a2a245df0fff11cd836941f6a0475025a826d4404a169505d783f3c1bfe0eff057f82cc41e3a236f824183ffc43f631a7078382c1c1f0e056705eb83edc7b4e3eeb026e82b74444a342517bc88abc09160a8b071a87d241cf6057b05bd82e2c08960e4b051582e6c1cb60edb04e583d6c17b60a4b051d858c42b9233b505a4838240a120b7d05e88749c0b060a931fa648abe7ace3b2f0296858c41b16130d05c5827540976055307898570c152629f29d97c10041b922e4f13838c73c1dc615c9071683f6c08760e3b05c58112c1e960a2b024d8396c17760afb07d582d2c779e0be5074985c04508a0f15027983f2409da04f1022886ca2779f040106e483ecc1ba604951422837941f920e0902be8efea639f28a90f1084cfc260e04bb055d826ec1716044b02a582eac1b360a5b04fd836ac1cd6041b029d83bec153620bb06e482cd4508a0f15024a83f24666a0fb30278814f41e4a09d306d48b0d408492e4f826a82754093e23cb14958e6dc144e0e2705038141c168e0ee7079b815dc082e04f71d7b8100409062a8f073d82dec17160e4b05cd812ec14960a3b02a983c4c152632d102c183a041f1a0bc119e54aa3e0802048311fb8154c09760abb075d82e2c08960e4b06c58286c1fb609fb020d83bec0a560f9b1d0783ecc434609d302c183e341e5a0bf502808142414720b4905e282a92741f04010241836cc1fe60b73025e8380c1f7a0a0b05198160c1bea0f2d02268140415e20b5905a481294084923f787898570c65a20fb3074083fcc1e72043104c2811141b622ba506fc815e275ef0db307ff8138c1dc615c90716828b41ca60fdb021d828ec1716044b0725828ac14d60feb072d83b6c17760afb07ad837ec16f6287706e983ecc2a4e0ff305b9812f41c060fbd050583874094a0ad105a4836c409e20d9109444a1de1b660f7310d1813cc16e604ed07be836441c060db10f85810c4150a0e81026c815e2736f040106e4836cc7c6e15c9051683f6c08760b8b0225828ac13960f5b05ed8e79c7a6e0e03025e82af416e6052907f982da468120fc9070e813c47a960bd09e9bc3ef409fa0e1d029482b4416a227670958836c27c6f39d7073d815ec16f60b8b02258392c14560b9b025d83d6c17b60f3b0525828ec73ce040102418154c1526058307c683cb417ea0e6d0280860ac65e234089cebc10041b920db3132b83f6c08760e3b05c58112c1e960a2b053583fac09760bbb07d5837ec169639e7184b8154c4d2e0a9307d98374c1fe6152705b9812f41c06))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0xf99026e9190297430baf059f976841dbe4cc1026e9ac82bb4367213e5092c829b43042f2ad05d686179a4b20aad0c3ebc1b6659a107399ea82b3430b7f05d782fbc15be153305ff83f3c0a7e76a106f79ec84e28176a185e6837bcc14204dd36505ea861f9e0bef0a99837bcc542053f365058a8609ba053f39905f2861ffe1c4507ef5b286e9420bcd173c5d2861f9e0baf05f79028417fe0faf04ff83ffc15fe0bdd3050d5304b98140a187ff812fc13be0abf079f812bc1d7e4720b390c2f7499814721a6609ec8609ba2cf904df5ac8615be4140a590c3c44a6417321856f9f882a6430bff07ff90b04ca420b65022783cbc0abe6b4134c0594861ffe492106e7826bca68204fea490c3ffcdc420acf0557903041efd7e21821782ebce2816e21876283ffcb3820a910748826441c520f4f078081204cb820fb5023a826d4e7820bb1054182d1c1e8e04c705638281c0a0e0f07054382e5c1b6e0fa704f38159c1cae0eb713fc83c0c1b5a09ad38e0838341dda0dcd050283d8c7b1573c185d883d1c158e050705438279c16ee0eb7078187c2c1b1d65c185d88131c1e0e5ec0ace0c3f3c2a660faf35605c7061506318b07838395c1f6e2b8aaf60c2a0c0ace0e5707db89fe4135a0dad07bc82c346ff16ac1b9609ad04720972c1859783dbc08be5cc0a160c3ffc133a0afeae60d33049e820f3ea660dc504a1820e5eaa60c2a0c1ffe0f75027a8297c17be043f07cc8aa12a1834f412fa09fd028183) (ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xfaf05bf82cfc13fe1533029f82b7c2c8a0bcd05ff92c0488c17161af3082fbc1f5e053f06ff93182bcc3040107ff8380409220a8f074783e3c149e054f05a78133c139e4461072281514171e75a11f2f8393a98c30b7f0a9982b7c1dfe7e20a230c2dfc1bde0dff07e783bfc15be4ba105e682ebc0a7e4da10ae4828ec1c960b7b0fa482cfcfc42) (ReplayFast.packedGroup 0 0x1bde04df38b082fbc085e)))))

private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check : (ReplayFast.runProg 8 (ReplayFast.evenMask 8) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = pos 22 ||| neg 26 ||| neg 32 ||| neg 39 ||| pos 42 ||| pos 45 ||| pos 55 ||| neg 56 ||| pos 60 ||| neg 61 ||| neg 65 ||| neg 72 ||| neg 77 ||| neg 84 ||| pos 90 ||| neg 96 ||| pos 103 ||| neg 106 ||| pos 124 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (pos 22 ||| neg 26 ||| neg 32 ||| neg 39 ||| pos 42 ||| pos 45 ||| pos 55 ||| neg 56 ||| pos 60 ||| neg 61 ||| neg 65 ||| neg 72 ||| neg 77 ||| neg 84 ||| pos 90 ||| neg 96 ||| pos 103 ||| neg 106 ||| pos 124) :=
  ReplayFast.finish_target 8 8 (ReplayFast.good4_fromStore2 (Replay.init h0)) pr check

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  C5SharedInput.rootMap_claims (Replay.init (Packed33Bank.Shared0.bankLink m sz extraU0 extraU1)) _

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (pos 22 ||| neg 26 ||| neg 32 ||| neg 39 ||| pos 42 ||| pos 45 ||| pos 55 ||| neg 56 ||| pos 60 ||| neg 61 ||| neg 65 ||| neg 72 ||| neg 77 ||| neg 84 ||| pos 90 ||| neg 96 ||| pos 103 ||| neg 106 ||| pos 124)) (b22 : f 22 = false) (b26 : f 26 = true) (b32 : f 32 = true) (b39 : f 39 = true) (b42 : f 42 = false) (b45 : f 45 = false) (b55 : f 55 = false) (b56 : f 56 = true) (b60 : f 60 = false) (b61 : f 61 = true) (b65 : f 65 = true) (b72 : f 72 = true) (b77 : f 77 = true) (b84 : f 84 = true) (b90 : f 90 = false) (b96 : f 96 = true) (b103 : f 103 = false) (b106 : f 106 = true) (b124 : f 124 = false) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [44, 53, 65, 79, 84, 90, 110, 113, 120, 123, 131, 145, 155, 169, 180, 193, 206, 213, 248] := by
    by_contra hno
    have : (pos 22 ||| neg 26 ||| neg 32 ||| neg 39 ||| pos 42 ||| pos 45 ||| pos 55 ||| neg 56 ||| pos 60 ||| neg 61 ||| neg 65 ||| neg 72 ||| neg 77 ||| neg 84 ||| pos 90 ||| neg 96 ||| pos 103 ||| neg 106 ||| pos 124).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 44 : Nat) ||| 2 ^ 53 ||| 2 ^ 65 ||| 2 ^ 79 ||| 2 ^ 84 ||| 2 ^ 90 ||| 2 ^ 110 ||| 2 ^ 113 ||| 2 ^ 120 ||| 2 ^ 123 ||| 2 ^ 131 ||| 2 ^ 145 ||| 2 ^ 155 ||| 2 ^ 169 ||| 2 ^ 180 ||| 2 ^ 193 ||| 2 ^ 206 ||| 2 ^ 213 ||| 2 ^ 248).testBit k = false
      have h44 : (2 ^ 44 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h53 : (2 ^ 53 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h65 : (2 ^ 65 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h79 : (2 ^ 79 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h84 : (2 ^ 84 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h90 : (2 ^ 90 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h110 : (2 ^ 110 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h113 : (2 ^ 113 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h120 : (2 ^ 120 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h123 : (2 ^ 123 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h131 : (2 ^ 131 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h145 : (2 ^ 145 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h155 : (2 ^ 155 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h169 : (2 ^ 169 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h180 : (2 ^ 180 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h193 : (2 ^ 193 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h206 : (2 ^ 206 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h213 : (2 ^ 213 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h248 : (2 ^ 248 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h44, h53, h65, h79, h84, h90, h110, h113, h120, h123, h131, h145, h155, h169, h180, h193, h206, h213, h248]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 44/2=22 by decide, show 44%2=0 by decide] at ek; simp [b22] at ek
  · rw [show 53/2=26 by decide, show 53%2=1 by decide] at ek; simp [b26] at ek
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 79/2=39 by decide, show 79%2=1 by decide] at ek; simp [b39] at ek
  · rw [show 84/2=42 by decide, show 84%2=0 by decide] at ek; simp [b42] at ek
  · rw [show 90/2=45 by decide, show 90%2=0 by decide] at ek; simp [b45] at ek
  · rw [show 110/2=55 by decide, show 110%2=0 by decide] at ek; simp [b55] at ek
  · rw [show 113/2=56 by decide, show 113%2=1 by decide] at ek; simp [b56] at ek
  · rw [show 120/2=60 by decide, show 120%2=0 by decide] at ek; simp [b60] at ek
  · rw [show 123/2=61 by decide, show 123%2=1 by decide] at ek; simp [b61] at ek
  · rw [show 131/2=65 by decide, show 131%2=1 by decide] at ek; simp [b65] at ek
  · rw [show 145/2=72 by decide, show 145%2=1 by decide] at ek; simp [b72] at ek
  · rw [show 155/2=77 by decide, show 155%2=1 by decide] at ek; simp [b77] at ek
  · rw [show 169/2=84 by decide, show 169%2=1 by decide] at ek; simp [b84] at ek
  · rw [show 180/2=90 by decide, show 180%2=0 by decide] at ek; simp [b90] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
  · rw [show 206/2=103 by decide, show 206%2=0 by decide] at ek; simp [b103] at ek
  · rw [show 213/2=106 by decide, show 213%2=1 by decide] at ek; simp [b106] at ek
  · rw [show 248/2=124 by decide, show 248%2=0 by decide] at ek; simp [b124] at ek

end Packed33Bank.L1Data

set_option maxHeartbeats 1500000 in
open Wedge Q7.OrbitH5 CertH5 in
theorem Packed33Bank.L1Proof : Packed33Bank.R0.H2 := by
  intro s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 jall
  let p : Path := fun i => (s i, q i)
  have g : Good p := by
    refine ⟨?_, adj⟩
    intro i j h
    exact inj i j (congrArg Prod.fst h) (congrArg Prod.snd h)
  obtain ⟨w, d, h⟩ := projection p g
  have cnt : jumps (List.ofFn s) = 5 := by
    rw [sh]
    simp only [List.append_assoc,jumpsRun,stepRun,lastRun]
    decide
  have eq : jumps (List.ofFn s) = changes (p 0).1 (tailSides p 0 51 rfl) := by
    rw [List.ofFn_succ,jumps]
    apply congrArg (changes (s 0))
    unfold tailSides
    apply congrArg List.ofFn
    funext i
    apply congrArg s
    exact Fin.ext (by simp)
  rw [←eq,cnt] at h
  have ne : (p 0).1 ≠ (p 51).1 := by
    have i := congrArg List.head? sh
    have j := congrArg List.getLast? sh
    rw [List.ofFn_succ] at i
    rw [List.ofFn_succ_last, List.replicate_succ' (n:=f)] at j
    simp [List.replicate_succ] at i
    simp [List.getLast?_append] at j
    simp [p, i, j]
  have dbl : ∀ x ∈ CertH5.ports, Double p x := fun x hx => by
    have lt : x < 64 := by simp [CertH5.ports] at hx; omega
    have hx' : x ∈ ([0,12,48,60,31] : List Nat) := by
      simpa [CertH5.ports, or_assoc, or_left_comm, or_comm] using hx
    exact (h.ports x).mp (Carries.port (has x hx') lt h)
  have sub : CertH5.ports ⊆ d := fun x hx => (h.ports x).mpr (dbl x hx)
  have nd : CertH5.ports.Nodup := by decide
  have r : d ⊆ CertH5.ports := by
    intro x hx
    apply Classical.byContradiction
    intro out
    have a := (List.nodup_cons.mpr ⟨out, nd⟩).length_le_of_subset (List.cons_subset.mpr ⟨hx, sub⟩)
    rw [h.size] at a
    exact (show ¬ (x :: CertH5.ports).length ≤ 5 by simp [CertH5.ports]) a
  have sh5 : Sheet p 5 w CertH5.ports :=
    ⟨g, h.nd, nd, h.seen, fun x => ⟨dbl x, fun z => r ((h.ports x).mpr z)⟩, rfl, h.area, h.balance⟩
  have ph : Physical w p := ⟨g, sh5, ne, dbl⟩
  have m := ph.model (geometry sh5 (by simp [CertH5.ports, List.subset_def]))
  have sz : CertH5.Sinz.SinzModel p w := ⟨ph, CertH5.Sinz.badCols_bound sh5 (by simp [CertH5.ports])⟩
  have extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56) := by
    apply CertH5.posOk
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (56 : Nat) = CertH5.slot 55 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := u0.mpr trivial
    exact ⟨i, (coord (q i) 55 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p, hs]⟩
  have extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48) := by
    apply CertH5.negOk
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (48 : Nat) = CertH5.slot 47 0 by decide]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    exact u1.mp ⟨i, (coord (q i) 47 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
  have result := Packed33Bank.L1Data.last (CertH5.Sinz.extAssign p w) (Packed33Bank.L1Data.link m sz extraU0 extraU1)
  have b22 : CertH5.Sinz.extAssign p w 22 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (22 : Nat) = CertH5.slot 21 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (21, true, false) (by decide)).mp ⟨i, (coord (q i) 21 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b26 : CertH5.Sinz.extAssign p w 26 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (26 : Nat) = CertH5.slot 25 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (25, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 25 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b32 : CertH5.Sinz.extAssign p w 32 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (32 : Nat) = CertH5.slot 31 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b39 : CertH5.Sinz.extAssign p w 39 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (39 : Nat) = CertH5.slot 38 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (38, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 38 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b42 : CertH5.Sinz.extAssign p w 42 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (42 : Nat) = CertH5.slot 41 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (41, true, false) (by decide)).mp ⟨i, (coord (q i) 41 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b45 : CertH5.Sinz.extAssign p w 45 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (45 : Nat) = CertH5.slot 44 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (44, true, false) (by decide)).mp ⟨i, (coord (q i) 44 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b55 : CertH5.Sinz.extAssign p w 55 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (55 : Nat) = CertH5.slot 54 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (54, true, false) (by decide)).mp ⟨i, (coord (q i) 54 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b56 : CertH5.Sinz.extAssign p w 56 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (56 : Nat) = CertH5.slot 55 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (55, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 55 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b60 : CertH5.Sinz.extAssign p w 60 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (60 : Nat) = CertH5.slot 59 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (59, true, false) (by decide)).mp ⟨i, (coord (q i) 59 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b61 : CertH5.Sinz.extAssign p w 61 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (61 : Nat) = CertH5.slot 60 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (60, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 60 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b65 : CertH5.Sinz.extAssign p w 65 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (65 : Nat) = CertH5.slot 0 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (0, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 0 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b72 : CertH5.Sinz.extAssign p w 72 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (72 : Nat) = CertH5.slot 7 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (7, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 7 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b77 : CertH5.Sinz.extAssign p w 77 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (77 : Nat) = CertH5.slot 12 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (12, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 12 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b84 : CertH5.Sinz.extAssign p w 84 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (84 : Nat) = CertH5.slot 19 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (19, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 19 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b90 : CertH5.Sinz.extAssign p w 90 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (90 : Nat) = CertH5.slot 25 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (25, false, false) (by decide)).mp ⟨i, (coord (q i) 25 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b96 : CertH5.Sinz.extAssign p w 96 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (96 : Nat) = CertH5.slot 31 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b103 : CertH5.Sinz.extAssign p w 103 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (103 : Nat) = CertH5.slot 38 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (38, false, false) (by decide)).mp ⟨i, (coord (q i) 38 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b106 : CertH5.Sinz.extAssign p w 106 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (106 : Nat) = CertH5.slot 41 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (41, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 41 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b124 : CertH5.Sinz.extAssign p w 124 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (124 : Nat) = CertH5.slot 59 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (59, false, false) (by decide)).mp ⟨i, (coord (q i) 59 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  exact Packed33Bank.L1Data.block (CertH5.Sinz.extAssign p w) result b22 b26 b32 b39 b42 b45 b55 b56 b60 b61 b65 b72 b77 b84 b90 b96 b103 b106 b124


theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 :=
  (Packed33Bank.R0.main Packed33Bank.L0Proof Packed33Bank.L1Proof)
