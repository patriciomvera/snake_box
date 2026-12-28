import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
  (∀ z ∈ ([(7,true,true),(11,true,true),(3,false,true),(22,false,true),(25,false,true),(38,true,true),(44,true,false),(21,true,false),(19,false,true),(38,false,false)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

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
  (∀ z ∈ ([(7,true,false),(11,true,true),(3,false,true),(22,false,true),(25,false,true),(38,true,true),(44,true,false),(21,true,false),(19,false,true),(38,false,false)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

theorem main : H1 → H2 → OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
  intro A B s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 jall
  by_cases en : ∃ i, q i = (fun h : Fin 6 => (7 : Nat).testBit h.val) ∧ (s i == s 0) = true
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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (.fork (leaf 1275109379) (leaf 2348851203)))) (.fork (.fork (leaf 4496334851) (.fork (leaf 4496351235) (leaf 1275158531))) (.fork (leaf 2348900355) (.fork (leaf 4496384003) (leaf 4496449539))))) (.fork (.fork (.fork (leaf 4496580611) (.fork (leaf 638797008801739530532833755139) (leaf 9329221763))) (.fork (leaf 10939834499) (.fork (leaf 9329238147) (leaf 10939850883)))) (.fork (.fork (leaf 13087334531) (.fork (leaf 9866141827) (leaf 10939883651))) (.fork (leaf 13087367299) (.fork (leaf 13087563907) (leaf 955748349207967563039883952259)))))) (.fork (.fork (.fork (.fork (leaf 1089541) (leaf 7147429601283)) (.fork (leaf 11545476112387) (.fork (leaf 37933755179011) (leaf 11545744547843)))) (.fork (.fork (leaf 20341837570051) (.fork (leaf 37934023614467) (leaf 20342374440963))) (.fork (leaf 37934560485379) (.fork (leaf 37935634227203) (leaf 78582687194285503361908741))))) (.fork (.fork (.fork (leaf 81922811273347) (.fork (leaf 90718904295555) (leaf 108311090339971))) (.fork (leaf 108311895646339) (.fork (leaf 1105927) (leaf 8246941245443)))) (.fork (.fork (leaf 21441080778755) (.fork (leaf 12645390409731) (leaf 21441483431939))) (.fork (leaf 39033669476355) (.fork (leaf 21442020302851) (leaf 39034206347267))))))) (.fork (.fork (.fork (.fork (.fork (leaf 79187223900077411688054791) (leaf 78624276406403)) (.fork (leaf 83022322917507) (.fork (leaf 91818415939715) (leaf 91818818592899)))) (.fork (.fork (leaf 109411541508227) (.fork (leaf 1122313) (leaf 13745036271623))) (.fork (leaf 22541129293831) (.fork (leaf 40133315338247) (leaf 22541666164743))))) (.fork (.fork (.fork (leaf 40133852209159) (.fork (leaf 13745036271621) (leaf 22541129293829))) (.fork (leaf 40133315338245) (.fork (leaf 22541666164741) (leaf 40133852209157)))) (.fork (.fork (leaf 22541666230281) (.fork (leaf 40133852274697) (leaf 92918464454791))) (.fork (leaf 110510650499207) (.fork (leaf 92919001325703) (leaf 110512261111943)))))) (.fork (.fork (.fork (.fork (leaf 92918464454789) (.fork (leaf 110510650499205) (leaf 92919001325701))) (.fork (leaf 110512261111941) (.fork (leaf 110512261177481) (leaf 110512261243017)))) (.fork (.fork (leaf 118482109704489460334379140) (.fork (leaf 1138699) (leaf 14844279480323))) (.fork (leaf 14844413698051) (.fork (leaf 85221614641283) (leaf 85221748859011))))) (.fork (.fork (.fork (leaf 94018647187587) (.fork (leaf 111610833232003) (leaf 1155085))) (.fork (leaf 15944059559941) (.fork (leaf 42332338626565) (leaf 42333143965709)))) (.fork (.fork (leaf 81000834017453136196747268) (.fork (leaf 95118293082253) (leaf 112711552966797))) (.fork (leaf 119691183116071077963448452) (.fork (leaf 1171471) (leaf 17043571204103)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 25839664226311) (leaf 43431850270727)) (.fork (leaf 25840603766799) (.fork (leaf 43432789811215) (leaf 43433863553039)))) (.fork (.fork (leaf 25840603750407) (.fork (leaf 96217938911367) (leaf 120295719821861886777966726))) (.fork (leaf 1187857) (.fork (leaf 82208726765350394861289480) (leaf 82209907429028706310520840))))) (.fork (.fork (.fork (leaf 82209907429036952849072140) (.fork (leaf 82209907429036952849072136) (leaf 82209907429036952849055752))) (.fork (leaf 1204243) (.fork (leaf 14844816416771) (leaf 14844950634499)))) (.fork (.fork (leaf 45631544647683) (.fork (leaf 85222151577731) (leaf 85222285795459))) (.fork (leaf 98416693764227) (.fork (leaf 116008879808643) (leaf 1220629)))))) (.fork (.fork (.fork (.fork (leaf 15944596496389) (.fork (leaf 29139004497941) (leaf 46731190542357))) (.fork (leaf 29138736029701) (.fork (leaf 46730922074117) (leaf 46732801155093)))) (.fork (.fork (leaf 46732801187861) (.fork (leaf 83418980840616371454885892) (leaf 117110136348821))) (.fork (leaf 117110136283269) (.fork (leaf 122109329903209914249134212) (leaf 1237015))))) (.fork (.fork (.fork (leaf 17044108140551) (.fork (leaf 30238650343447) (leaf 47830836387863))) (.fork (leaf 30238247673863) (.fork (leaf 47830433718279) (leaf 47832447000599)))) (.fork (.fork (leaf 118208171532423) (.fork (leaf 118209782210711) (leaf 122712686017380005652349062))) (.fork (leaf 122713866609000723063652486) (.fork (leaf 122713866717087114120544390) (leaf 1253401))))))) (.fork (.fork (.fork (.fork (.fork (leaf 31337759301653) (leaf 48929945346069)) (.fork (leaf 48929945346057) (.fork (leaf 84626873552489231146975240) (leaf 84628054144109948558278664)))) (.fork (.fork (leaf 84628054252200188107210772) (.fork (leaf 84628054252196339615170568) (leaf 84628054252200188107210760))) (.fork (leaf 84628054252200188107194376) (.fork (leaf 26) (leaf 154))))) (.fork (.fork (.fork (leaf 2080612379) (.fork (leaf 3959660571) (leaf 1812094987))) (.fork (leaf 3959644179) (.fork (leaf 3959644171) (leaf 698225385127853240133640929290)))) (.fork (.fork (leaf 10671595675) (.fork (leaf 10537361547) (leaf 10671579275))) (.fork (leaf 12550660251) (.fork (leaf 10403078283) (leaf 12550627475)))))) (.fork (.fork (.fork (.fork (leaf 12550627467) (.fork (leaf 14698111115) (leaf 1015176725534081272640691126410))) (.fork (leaf 1286173) (.fork (leaf 15944730714125) (leaf 33537051025429)))) (.fork (.fork (leaf 51129237069845) (.fork (leaf 33537051025421) (leaf 51129237069837))) (.fork (leaf 51131384569883) (.fork (leaf 85837127663781805736230924) (leaf 121508719730843))))) (.fork (.fork (.fork (leaf 1302559) (.fork (leaf 18144022454295) (leaf 17044242358287))) (.fork (leaf 34636696870935) (.fork (leaf 34636696870927) (leaf 52228882915343)))) (.fork (.fork (leaf 52231030431771) (.fork (leaf 86441664369572614550765582) (leaf 88521357615255))) (.fork (leaf 87421577519247) (.fork (leaf 105014032031895) (leaf 122606218076303))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 122608365592731) (leaf 125132013540254747425161358)) (.fork (leaf 1318945) (.fork (leaf 35736342749209) (leaf 35736342749201)))) (.fork (.fork (leaf 35736342732825) (.fork (leaf 35736342732817) (leaf 35736342700049))) (.fork (leaf 106113677910169) (.fork (leaf 123708011454623) (leaf 106113677893785))))) (.fork (.fork (.fork (leaf 123708011454621) (.fork (leaf 123708011454617) (leaf 123708011454609))) (.fork (leaf 1335331) (.fork (leaf 54428308889603) (leaf 54428443107331)))) (.fork (.fork (leaf 54429248413699) (.fork (leaf 124805644050563) (leaf 124805778268291))) (.fork (leaf 124806046703747) (.fork (leaf 124806583574659) (leaf 29139809902597)))))) (.fork (.fork (.fork (.fork (leaf 55528894308389) (.fork (leaf 55528088969221) (leaf 88255274414894044227608610))) (.fork (leaf 88255274378863047984037892) (.fork (leaf 88255274414894044026257412) (leaf 99517413531813)))) (.fork (.fork (leaf 99517145063557) (.fork (leaf 125906229469349) (leaf 125905424130181))) (.fork (leaf 1368103) (.fork (leaf 25841275035655) (leaf 56628003282983))))) (.fork (.fork (.fork (leaf 30239321546759) (.fork (leaf 56627600613383) (leaf 88859811120685952419553314))) (.fork (leaf 88859811084653856798556166) (.fork (leaf 88859811120685952352403462) (leaf 100617059377319)))) (.fork (.fork (leaf 96218610196615) (.fork (leaf 127005338443943) (leaf 100616656707719))) (.fork (leaf 127005875314855) (.fork (leaf 127005875364007) (leaf 1384489))))))) (.fork (.fork (.fork (.fork (.fork (leaf 89464347826477860678582280) (leaf 89464347826477860678565896)) (.fork (leaf 92919941079177) (.fork (leaf 128154696997159993552978084) (leaf 90068884532266470469812234)))) (.fork (.fork (leaf 128759233702948603344208010) (.fork (leaf 103915460059301) (leaf 129361999467265690067828876))) (.fork (leaf 129363770408741611182047396) (.fork (leaf 129363770408741611181998220) (leaf 1433647))))) (.fork (.fork (.fork (leaf 91277957943850287122169894) (.fork (leaf 91277957880799342247591950) (leaf 91277957943850287122169870))) (.fork (leaf 129966536164050399005032590) (.fork (leaf 129968307114532419996565670) (leaf 129968307051481475121987726)))) (.fork (.fork (leaf 129968307114532419996565646) (.fork (leaf 129968307114532419996532878) (leaf 129968307114531869905174670))) (.fork (leaf 1450033) (.fork (leaf 62126769446959) (leaf 62126769446953)))))) (.fork (.fork (.fork (.fork (leaf 62126769446929) (.fork (leaf 106114751783085) (leaf 106114751783081))) (.fork (leaf 106114751766697) (.fork (leaf 106114751733905) (leaf 92487031319405306755432466)))) (.fork (.fork (leaf 92487031319406406267060242) (.fork (leaf 131177380490088539141456018) (leaf 1482805))) (.fork (leaf 33538661834773) (.fork (leaf 64324987412501) (leaf 64325524299797))))) (.fork (.fork (.fork (leaf 93089501971846011145191444) (.fork (leaf 93091568025198314593337380) (leaf 93091568025198314593337364))) (.fork (leaf 93091568007182266614972436) (.fork (leaf 93091568025198314593222676) (leaf 103915996995749)))) (.fork (.fork (leaf 134702322573477) (.fork (leaf 131779851142528144019587220) (leaf 131781917195880447467733156))) (.fork (leaf 131781917195880447467733140) (.fork (leaf 131781917177864399489368212) (leaf 131781917195880447467618452)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1499191) (leaf 65425170161715)) (.fork (leaf 65425170161687) (.fork (leaf 93694038668630720082395158) (leaf 93696104730989123407855654)))) (.fork (.fork (leaf 93696104730989123407855638) (.fork (leaf 93696104703966975552176150) (leaf 93696104730989123407757334))) (.fork (leaf 93696104730988573316399126) (.fork (leaf 105015642841255) (leaf 135802505322663))))) (.fork (.fork (.fork (leaf 132384387839312852956790934) (.fork (leaf 132386453901671256282251430) (leaf 132386453874649108426571926))) (.fork (leaf 132386453901671256282153110) (.fork (leaf 1515577) (leaf 35737953558581)))) (.fork (.fork (leaf 35737953558553) (.fork (leaf 66524816023607) (leaf 35737953542169))) (.fork (leaf 66524816023605) (.fork (leaf 35737953443865) (leaf 66524816023577)))))) (.fork (.fork (.fork (.fork (leaf 106115288719529) (.fork (leaf 106115288703145) (leaf 106115288604825))) (.fork (leaf 136902151184553) (.fork (leaf 1531963) (leaf 67624059232283)))) (.fork (.fork (leaf 67624193450011) (.fork (leaf 67623924949019) (leaf 138001394393243))) (.fork (leaf 138001528610971) (.fork (leaf 138001260109979) (leaf 138001260044443))))) (.fork (.fork (.fork (leaf 1548349) (.fork (leaf 35738221977629) (leaf 68723839311925))) (.fork (leaf 68723839311901) (.fork (leaf 95509714816837451367415836) (leaf 106115557138605)))) (.fork (.fork (leaf 106115557138589) (.fork (leaf 139101174472885) (leaf 106115557073053))) (.fork (leaf 139101174472877) (.fork (leaf 139101174472861) (leaf 1564735))))))) (.fork (.fork (.fork (.fork (.fork (leaf 35738356211759) (leaf 35738356211743)) (.fork (leaf 69823350956087) (.fork (leaf 35738356146207) (leaf 69823350956079)))) (.fork (.fork (leaf 69823350956063) (.fork (leaf 96114251522628260181950494) (leaf 106115691372719))) (.fork (leaf 106115691372703) (.fork (leaf 140200686117047) (leaf 106115691307167))))) (.fork (.fork (.fork (leaf 140200686117039) (.fork (leaf 64) (leaf 192))) (.fork (leaf 4362592317) (.fork (leaf 4362592313) (leaf 4362592289)))) (.fork (.fork (leaf 8657575999) (.fork (leaf 4362575921) (leaf 4362575905))) (.fork (leaf 8657575997) (.fork (leaf 4362543153) (leaf 4362543137)))))) (.fork (.fork (.fork (.fork (leaf 8657575993) (.fork (leaf 4362477601) (leaf 8657575969))) (.fork (leaf 792320313167227029817276104736) (.fork (leaf 12953575613) (leaf 12953575601)))) (.fork (.fork (leaf 12953575585) (.fork (leaf 17248559295) (leaf 12953559201))) (.fork (leaf 17248559293) (.fork (leaf 12953526433) (leaf 17248559289))))) (.fork (.fork (.fork (leaf 12953460897) (.fork (leaf 17248559281) (leaf 17248559265))) (.fork (leaf 1109271653573455062324326301856) (.fork (leaf 1597507) (leaf 54430456635395)))) (.fork (.fork (leaf 54430590853123) (.fork (leaf 54430859288579) (leaf 54431396159491))) (.fork (leaf 124807791796355) (.fork (leaf 124807926014083) (leaf 124808731320451)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 46734412161093) (leaf 55530505183301)) (.fork (leaf 42336097181701) (.fork (leaf 55531042054213) (leaf 46734143692805)))) (.fork (.fork (leaf 55530236715013) (.fork (leaf 97926681079912863791333380) (leaf 97926681115943859833552900))) (.fork (leaf 117111747322053) (.fork (leaf 117111747289221) (leaf 136617030250594996665729156))))) (.fork (.fork (.fork (leaf 136617030286623793684693124) (.fork (leaf 136617030286625992707948676) (leaf 47834058006599))) (.fork (leaf 56630151028807) (.fork (leaf 43435608825863) (leaf 56630687899719)))) (.fork (.fork (leaf 47833655336967) (.fork (leaf 56629748359175) (leaf 127008023060679))) (.fork (leaf 127008023044231) (.fork (leaf 137221566956385805480247430) (leaf 137221566992417901034094726)))))) (.fork (.fork (.fork (.fork (leaf 1646665) (leaf 57729259987013)) (.fork (leaf 57729259986953) (.fork (leaf 57729259970569) (leaf 57730333810761)))) (.fork (.fork (leaf 99135754527527676485877828) (.fork (leaf 99135164195684672269221896) (leaf 99135754491495030974873608))) (.fork (leaf 99135754527523827993837576) (.fork (leaf 99135754527527676485877768) (leaf 99135754527527676485861384))))) (.fork (.fork (.fork (leaf 128106595147913) (.fork (leaf 128107132035209) (leaf 137826103698209809360273604))) (.fork (leaf 99740291233316286277107722) (.fork (leaf 138430640403999518663131274) (leaf 1679437)))) (.fork (.fork (leaf 51132458639373) (.fork (leaf 59928551661581) (leaf 100344827939109294114947140))) (.fork (leaf 100344237589254090412032012) (.fork (leaf 100344827885064449117683724) (leaf 100344827939109294114897932))))))) (.fork (.fork (.fork (.fork (.fork (leaf 130306155323589) (leaf 139035177109791426989342916)) (.fork (leaf 139034586759936223286427788) (.fork (leaf 139035177055746581992079500) (leaf 139035177109791426989342860)))) (.fork (.fork (leaf 139035177109789777520525452) (.fork (leaf 61028197556295) (leaf 61028197523471))) (.fork (leaf 100949364644900102929465414) (.fork (leaf 100948774286038799349235726) (leaf 100949364581849158054887438))))) (.fork (.fork (.fork (leaf 100949364644900102929465358) (.fork (leaf 1712209) (leaf 62127843434573))) (.fork (leaf 62127843434569) (.fork (leaf 62127843434513) (leaf 62127843418185)))) (.fork (.fork (leaf 62127843418129) (.fork (leaf 62127843385361) (leaf 123709085556937))) (.fork (leaf 123709085556881) (.fork (leaf 123709085524113) (leaf 140244250453817950360633488)))))) (.fork (.fork (.fork (.fork (leaf 102158438020455122562727954) (.fork (leaf 102158438020456222074355730) (leaf 140848787191137255437123730))) (.fork (leaf 140848787191138354948751506) (.fork (leaf 1744981) (leaf 64327135158341)))) (.fork (.fork (leaf 46734814781461) (.fork (leaf 64327135158293) (leaf 64327135043605))) (.fork (leaf 102762974726248130400632900) (.fork (leaf 102762089264516544363790356) (leaf 102762974726248130400632852))))) (.fork (.fork (.fork (leaf 102762974708232082422267924) (.fork (leaf 102762974726246480931749908) (leaf 102762974726248130400518164))) (.fork (leaf 134705007206611) (.fork (leaf 134705007206597) (leaf 141453323896930263275028676)))) (.fork (.fork (leaf 141452438435198677238186132) (.fork (leaf 141453323896930263275028628) (leaf 141453323878914215296663700))) (.fork (leaf 141453323896930263274913940) (.fork (leaf 1761367) (leaf 65427317923927)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 65427317907539) (leaf 65426781003847)) (.fork (leaf 47834326425623) (.fork (leaf 103366625961301253300994070) (leaf 103367511432038939215151126)))) (.fork (.fork (leaf 103367511405016791359471638) (.fork (leaf 103367511432038939215052822) (leaf 135804653068499))) (.fork (leaf 135804653068487) (.fork (leaf 142057860602721072089546950) (leaf 142057860602721072089546902))))) (.fork (.fork (.fork (leaf 142057860575698924233867414) (.fork (leaf 142057860602721072089448598) (leaf 142057860602720521998090390))) (.fork (leaf 1777753) (.fork (leaf 48934106603593) (leaf 66526426882133)))) (.fork (.fork (leaf 48934106603545) (.fork (leaf 48934106505241) (leaf 66526426882073))) (.fork (leaf 48933972287513) (.fork (leaf 66526426865689) (leaf 66526426767385)))))) (.fork (.fork (.fork (.fork (leaf 103972048137830297584173128) (.fork (leaf 123709622509781) (leaf 119311441764553))) (.fork (leaf 123709622509769) (.fork (leaf 136904298930391) (leaf 136903762043081)))) (.fork (.fork (leaf 123709622493385) (.fork (leaf 136904298930389) (leaf 136903762026697))) (.fork (leaf 136904298930377) (.fork (leaf 136904298930329) (leaf 136903761928345))))) (.fork (.fork (.fork (leaf 138003542139035) (.fork (leaf 138003676356763) (leaf 1810525))) (.fork (leaf 68725718556749) (.fork (leaf 68725718556701) (leaf 68725718491165)))) (.fork (.fork (leaf 105181121531399715726917660) (.fork (leaf 123709890928845) (leaf 139103322218709))) (.fork (leaf 123709890928797) (.fork (leaf 139103322218701) (leaf 123709890863261))))))) (.fork (.fork (.fork (.fork (.fork (leaf 139103322218653) (leaf 139103053717709)) (.fork (leaf 121510330736797) (.fork (leaf 143871470688569400049107100) (leaf 1826911)))) (.fork (.fork (leaf 69825364418639) (.fork (leaf 52232641437727) (leaf 69825364418591))) (.fork (leaf 69825364353055) (.fork (leaf 105785658228184424664186910) (leaf 140202833862871))))) (.fork (.fork (.fork (leaf 123710025162911) (.fork (leaf 140202833862815) (leaf 144476007394360208863641758))) (.fork (leaf 123710025212113) (.fork (leaf 123709622460577) (leaf 145080544100153216969933008)))) (.fork (.fork (leaf 145079400388508748315492512) (.fork (leaf 145080544100153216969932960) (leaf 145080544100153216701431968))) (.fork (leaf 145080544100152117189804192) (.fork (leaf 98) (leaf 226)))))) (.fork (.fork (.fork (.fork (leaf 6913040483) (.fork (leaf 7181475939) (leaf 7718346851))) (.fork (leaf 6778806339) (.fork (leaf 6778806307) (leaf 7181492323)))) (.fork (.fork (leaf 7718363235) (.fork (leaf 6913024067) (leaf 6913024035))) (.fork (leaf 7718396003) (.fork (leaf 7181459523) (leaf 7181459491))))) (.fork (.fork (.fork (leaf 7718330435) (.fork (leaf 7718330403) (leaf 6644326435))) (.fork (leaf 876496006111077417330701516834) (.fork (leaf 15504007363) (leaf 15504007331)))) (.fork (.fork (leaf 15772442819) (.fork (leaf 16309313731) (leaf 15235309731))) (.fork (leaf 1193447346517305449837751713954) (.fork (leaf 1876069) (leaf 59930430972003))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 64328477483107) (leaf 57731139264581)) (.fork (leaf 57731139264549) (.fork (leaf 64328745918563) (leaf 59930162520133)))) (.fork (.fork (leaf 59930162520101) (.fork (leaf 64328209031237) (leaf 130307766132963))) (.fork (leaf 134705812644067) (.fork (leaf 128108474425541) (leaf 134706081079523))))) (.fork (.fork (.fork (leaf 134705544192197) (.fork (leaf 134705544192165) (leaf 61029942616163))) (.fork (leaf 65427989127267) (.fork (leaf 57731273482311) (leaf 57731273482279)))) (.fork (.fork (leaf 65428391780451) (.fork (leaf 61029808365639) (leaf 61029808365607))) (.fork (leaf 135805726941411) (.fork (leaf 131407143526567) (leaf 135805190037671)))))) (.fork (.fork (.fork (.fork (leaf 1908841) (.fork (leaf 66528037642343) (leaf 62129454243913))) (.fork (leaf 62129454243881) (.fork (leaf 66528037642341) (leaf 62129454227529)))) (.fork (.fork (leaf 62129454227497) (.fork (leaf 66528037642313) (leaf 66528037642281))) (.fork (leaf 62129453998121) (.fork (leaf 108807751456828358694338600) (leaf 136904835915977))))) (.fork (.fork (.fork (leaf 136904835915945) (.fork (leaf 128108608430249) (leaf 136904835899593))) (.fork (leaf 136904835899561) (.fork (leaf 128108474212521) (leaf 136904835670185)))) (.fork (.fork (leaf 1925227) (.fork (leaf 67627280851043) (leaf 67627415068771))) (.fork (leaf 67627146567755) (.fork (leaf 67627146567723) (leaf 138004616012003))))))) (.fork (.fork (.fork (.fork (.fork (leaf 138004481728715) (leaf 138004481728683)) (.fork (leaf 1941613) (.fork (leaf 68727060930661) (leaf 62129722662989)))) (.fork (.fork (leaf 68727060930637) (.fork (leaf 110016824868412175078228012) (leaf 139104127590605))) (.fork (leaf 139104127393965) (.fork (leaf 148707174052606756505026764) (leaf 1957999))))) (.fork (.fork (.fork (leaf 69826572574823) (.fork (leaf 62129856897103) (leaf 62129856897071))) (.fork (leaf 69826572574799) (.fork (leaf 69826572574767) (leaf 62129856700463)))) (.fork (.fork (leaf 140203773452463) (.fork (leaf 149311710749391465442230478) (leaf 1974385))) (.fork (leaf 62129856946281) (.fork (leaf 62129722695761) (leaf 70926084153425)))))) (.fork (.fork (.fork (.fork (leaf 111225898279995991999184976) (.fork (leaf 111225898279995991999184944) (leaf 111225344864161882050265136))) (.fork (leaf 111225898279995991998988336) (.fork (leaf 111225898279995991730552880) (leaf 111225898279994892218925104)))) (.fork (.fork (leaf 1990771) (.fork (leaf 67627817787491) (leaf 67627952005219))) (.fork (leaf 67627683438675) (.fork (leaf 67627683438643) (leaf 138005152948451))))) (.fork (.fork (.fork (leaf 138005287166179) (.fork (leaf 138005018599635) (leaf 138005018599603))) (.fork (leaf 2007157) (.fork (leaf 68727597867109) (leaf 68727597867093)))) (.fork (.fork (leaf 68727597867061) (.fork (leaf 66528306045013) (leaf 66528306044981))) (.fork (leaf 66528305913909) (.fork (leaf 68727329169461) (leaf 112434676557187077582389300)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 112434676543674628493180980) (leaf 139104933028069)) (.fork (leaf 139104933028053) (.fork (leaf 139104933028021) (leaf 136905641205973)))) (.fork (.fork (leaf 136905641205941) (.fork (leaf 136905641074869) (leaf 139104664461525))) (.fork (leaf 139104664461493) (.fork (leaf 139104664330421) (leaf 151125025727869210456785108))))) (.fork (.fork (.fork (leaf 2023543) (.fork (leaf 69827109511271) (leaf 69827109511255))) (.fork (leaf 69827109511223) (.fork (leaf 66528440279127) (leaf 66528440148023)))) (.fork (.fork (leaf 69826975031351) (.fork (leaf 65427854778423) (leaf 113039213253971786519593046))) (.fork (leaf 113039213253971786519593014) (.fork (leaf 113039213249465437307715638) (leaf 140204444672231)))))) (.fork (.fork (.fork (.fork (leaf 140204444672215) (.fork (leaf 140204444672183) (leaf 136905775440087))) (.fork (leaf 136905775440055) (.fork (leaf 136905775308983) (leaf 140204310192311)))) (.fork (.fork (leaf 135805189939383) (.fork (leaf 151729562424653919393988822) (leaf 151729562420147570182111414))) (.fork (leaf 2039929) (.fork (leaf 66528440393833) (leaf 66528440295513))))) (.fork (.fork (.fork (leaf 66527500640313) (.fork (leaf 113643749955258445950943320) (leaf 113643749955258445950943288))) (.fork (leaf 113643749955258445950812216) (.fork (leaf 113643491687329514818043960) (leaf 113643749955258445145505848)))) (.fork (.fork (leaf 113643749955257345633878072) (.fork (leaf 136905775554777) (leaf 136905775456473))) (.fork (leaf 152334099125940578825339064) (.fork (leaf 152334099125940578825207992) (leaf 152334099125940578019901624))))))) (.fork (.fork (.fork (.fork (.fork (leaf 152334099125939478508273848) (leaf 122)) (.fork (leaf 250) (.fork (leaf 8523849851) (leaf 8389615731)))) (.fork (.fork (leaf 8389615723) (.fork (leaf 8389615675) (leaf 8523833459))) (.fork (leaf 8523833451) (.fork (leaf 8255332459) (leaf 8255332411))))) (.fork (.fork (.fork (leaf 8255266875) (.fork (leaf 935920755438411884356153589818) (leaf 17114833147))) (.fork (leaf 17114816731) (.fork (leaf 17114816699) (leaf 1252872095844639916863203786938)))) (.fork (.fork (leaf 2072701) (.fork (leaf 68727732084845) (leaf 68727732084829))) (.fork (leaf 68727732084797) (.fork (leaf 68727732019293) (leaf 68727732019261)))))) (.fork (.fork (.fork (.fork (leaf 68727731888189) (.fork (leaf 114852675792886373586534460) (leaf 139105067245805))) (.fork (leaf 139105067245789) (.fork (leaf 139105067049149) (leaf 153543024963568506460930236)))) (.fork (.fork (leaf 2089087) (.fork (leaf 69827243729007) (leaf 69827243728991))) (.fork (leaf 69827243728959) (.fork (leaf 69827243663423) (leaf 69827243532351))))) (.fork (.fork (.fork (leaf 115457138711701987074490430) (.fork (leaf 140204578889967) (leaf 140204578889951))) (.fork (leaf 140204578824415) (.fork (leaf 140204578824383) (leaf 140204578693311)))) (.fork (.fork (leaf 154147487882384119948886206) (.fork (leaf 2105473) (leaf 70927023743041))) (.fork (leaf 70926889525313) (.fork (leaf 70926621089857) (leaf 141304358969537))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 141304358772929) (leaf 141304224751809)) (.fork (leaf 141304224555201) (.fork (leaf 141303956119745) (leaf 4210947)))) (.fork (.fork (leaf 4235779) (.fork (leaf 4243715) (leaf 4268551))) (.fork (leaf 4276483) (.fork (leaf 4301323) (leaf 4309251))))) (.fork (.fork (.fork (leaf 4334095) (.fork (leaf 4342019) (leaf 4366867))) (.fork (leaf 4227333) (.fork (leaf 4260103) (leaf 4227341)))) (.fork (.fork (leaf 4243725) (.fork (leaf 4227345) (leaf 4260113))) (.fork (leaf 4292881) (.fork (leaf 4309265) (leaf 4342033)))))) (.fork (.fork (.fork (.fork (leaf 4227349) (leaf 4243733)) (.fork (leaf 4227353) (.fork (leaf 4260121) (leaf 4276505)))) (.fork (.fork (leaf 4325657) (.fork (leaf 4342041) (leaf 4210971))) (.fork (leaf 4243739) (.fork (leaf 4292891) (leaf 4342043))))) (.fork (.fork (.fork (leaf 4227357) (.fork (leaf 4243741) (leaf 4210975))) (.fork (leaf 4260127) (.fork (leaf 4227365) (leaf 4243749)))) (.fork (.fork (leaf 4210983) (.fork (leaf 4260135) (leaf 4309287))) (.fork (leaf 4227369) (.fork (leaf 4276521) (leaf 4210987))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4292907) (leaf 4210991)) (.fork (leaf 4260143) (.fork (leaf 4210995) (leaf 4243763)))) (.fork (.fork (leaf 4276531) (.fork (leaf 4325683) (leaf 4227381))) (.fork (leaf 4243765) (.fork (leaf 4210999) (leaf 4260151))))) (.fork (.fork (.fork (leaf 4276535) (.fork (leaf 4358455) (leaf 4227389))) (.fork (leaf 4243773) (.fork (leaf 4211007) (leaf 4260159)))) (.fork (.fork (leaf 4227393) (.fork (leaf 4260161) (leaf 4292929))) (.fork (leaf 4325697) (.fork (leaf 4227397) (leaf 4243781)))))) (.fork (.fork (.fork (.fork (leaf 4227401) (.fork (leaf 4260169) (leaf 4276553))) (.fork (leaf 4309321) (.fork (leaf 4211019) (leaf 4292939)))) (.fork (.fork (leaf 4227405) (.fork (leaf 4243789) (leaf 4211023))) (.fork (leaf 4260175) (.fork (leaf 4211027) (leaf 4276563))))) (.fork (.fork (.fork (leaf 4325715) (.fork (leaf 4227413) (leaf 4243797))) (.fork (leaf 4211031) (.fork (leaf 4260183) (leaf 4325719)))) (.fork (.fork (leaf 4342103) (.fork (leaf 4227417) (leaf 4227421))) (.fork (leaf 4243805) (.fork (leaf 4211039) (leaf 4260191)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4211043) (leaf 4243811)) (.fork (leaf 4276579) (.fork (leaf 4309347) (leaf 4358499)))) (.fork (.fork (leaf 4227433) (.fork (leaf 4276585) (leaf 4227437))) (.fork (leaf 4243821) (.fork (leaf 4227441) (leaf 4260209))))) (.fork (.fork (.fork (leaf 4292977) (.fork (leaf 4309361) (leaf 4358513))) (.fork (leaf 4227445) (.fork (leaf 4243829) (leaf 4211063)))) (.fork (.fork (leaf 4260215) (.fork (leaf 4227449) (leaf 4260217))) (.fork (leaf 4276601) (.fork (leaf 4325753) (leaf 4358521)))))) (.fork (.fork (.fork (.fork (leaf 4211067) (.fork (leaf 4243835) (leaf 4292987))) (.fork (leaf 4358523) (.fork (leaf 4227453) (leaf 4243837)))) (.fork (.fork (leaf 4292991) (.fork (leaf 4407683) (leaf 4432411))) (.fork (leaf 4440451) (.fork (leaf 4465183) (leaf 4473219))))) (.fork (.fork (.fork (leaf 4497955) (.fork (leaf 4505987) (leaf 4530727))) (.fork (leaf 4538755) (.fork (leaf 4563499) (leaf 4424073)))) (.fork (.fork (leaf 4473225) (.fork (leaf 4505993) (leaf 4424077))) (.fork (leaf 4407695) (.fork (leaf 4456847) (leaf 4489615))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4424085) (leaf 4440469)) (.fork (leaf 4407703) (.fork (leaf 4456855) (leaf 4473239)))) (.fork (.fork (leaf 4407707) (.fork (leaf 4440475) (leaf 4489627))) (.fork (leaf 4522395) (.fork (leaf 4538779) (leaf 4407711))))) (.fork (.fork (.fork (leaf 4424105) (.fork (leaf 4456873) (leaf 4473257))) (.fork (leaf 4506025) (.fork (leaf 4407723) (leaf 4489643)))) (.fork (.fork (leaf 4506027) (.fork (leaf 4424109) (leaf 4489645))) (.fork (leaf 4407727) (.fork (leaf 4456879) (leaf 4489647)))))) (.fork (.fork (.fork (.fork (leaf 4407731) (.fork (leaf 4473267) (leaf 4522419))) (.fork (leaf 4424117) (.fork (leaf 4440501) (leaf 4473269)))) (.fork (.fork (leaf 4407735) (.fork (leaf 4456887) (leaf 4473271))) (.fork (leaf 4424129) (.fork (leaf 4456897) (leaf 4489665))))) (.fork (.fork (.fork (leaf 4555201) (.fork (leaf 4424133) (leaf 4473285))) (.fork (leaf 4407751) (.fork (leaf 4456903) (leaf 4473287)))) (.fork (.fork (leaf 4424137) (.fork (leaf 4473289) (leaf 4506057))) (.fork (leaf 4407755) (.fork (leaf 4489675) (leaf 4506059))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4424141) (leaf 4440525)) (.fork (leaf 4489677) (.fork (leaf 4489681) (leaf 4407763)))) (.fork (.fork (leaf 4473299) (.fork (leaf 4522451) (leaf 4424149))) (.fork (leaf 4440533) (.fork (leaf 4473301) (leaf 4407767))))) (.fork (.fork (.fork (leaf 4456919) (.fork (leaf 4473303) (leaf 4424157))) (.fork (leaf 4440541) (.fork (leaf 4489693) (leaf 4456927)))) (.fork (.fork (leaf 4489695) (.fork (leaf 4424161) (leaf 4456929))) (.fork (leaf 4489697) (.fork (leaf 4538849) (leaf 4407779)))))) (.fork (.fork (.fork (.fork (leaf 4440547) (.fork (leaf 4473315) (leaf 4506083))) (.fork (leaf 4555235) (.fork (leaf 4424173) (leaf 4407791)))) (.fork (.fork (leaf 4456943) (.fork (leaf 4489711) (leaf 4424181))) (.fork (leaf 4407799) (.fork (leaf 4473335) (leaf 4424185))))) (.fork (.fork (.fork (leaf 4456953) (.fork (leaf 4473337) (leaf 4522489))) (.fork (leaf 4407803) (.fork (leaf 4440571) (leaf 4489723)))) (.fork (.fork (leaf 4522491) (.fork (leaf 4555259) (leaf 4424189))) (.fork (leaf 4440573) (.fork (leaf 4489725) (leaf 4407807))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4489727) (leaf 1204235)) (.fork (leaf 1138707) (.fork (leaf 286731) (leaf 1335307)))) (.fork (.fork (leaf 1138723) (.fork (leaf 1335435) (leaf 11543863340))) (.fork (leaf 12214255627) (.fork (leaf 12214951990) (leaf 483339))))) (.fork (.fork (.fork (leaf 1531915) (.fork (leaf 1138747) (leaf 548875))) (.fork (leaf 1597451) (.fork (leaf 1138755) (leaf 1597579)))) (.fork (.fork (leaf 13422362635) (.fork (leaf 13422911560) (leaf 13690830859))) (.fork (leaf 13691347020) (.fork (leaf 14227767307) (leaf 14228217940)))))) (.fork (.fork (.fork (.fork (leaf 14362001419) (.fork (leaf 14362435670) (leaf 1794059))) (.fork (leaf 1794187) (.fork (leaf 15033171979) (leaf 15033524320)))) (.fork (.fork (leaf 876555) (.fork (leaf 1925131) (leaf 1138795))) (.fork (leaf 1925259) (.fork (leaf 942091) (leaf 1990667))))) (.fork (.fork (.fork (leaf 1138803) (.fork (leaf 1990795) (leaf 16643981323))) (.fork (leaf 16644137080) (.fork (leaf 286739) (leaf 1335315)))) (.fork (.fork (leaf 1204259) (.fork (leaf 1335443) (leaf 11543085075))) (.fork (leaf 11543928876) (.fork (leaf 12214255635) (leaf 12215017526)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 483347) (leaf 1531923)) (.fork (leaf 1204283) (.fork (leaf 1532051) (leaf 548883)))) (.fork (.fork (leaf 1597459) (.fork (leaf 1204291) (leaf 1597587))) (.fork (leaf 13422362643) (.fork (leaf 13422977096) (leaf 13690830867))))) (.fork (.fork (.fork (leaf 13691412556) (.fork (leaf 14227767315) (leaf 14228283476))) (.fork (leaf 14362001427) (.fork (leaf 14362501206) (leaf 1794067)))) (.fork (.fork (leaf 1794195) (.fork (leaf 15033171987) (leaf 15033589856))) (.fork (leaf 876563) (.fork (leaf 1925139) (leaf 1204331)))))) (.fork (.fork (.fork (.fork (leaf 1925267) (.fork (leaf 942099) (leaf 1990675))) (.fork (leaf 1204339) (.fork (leaf 1990803) (leaf 16643981331)))) (.fork (.fork (leaf 16644202616) (.fork (leaf 11543085091) (leaf 11544059948))) (.fork (leaf 12214255651) (.fork (leaf 12215148598) (leaf 483363))))) (.fork (.fork (.fork (leaf 1531939) (.fork (leaf 1335355) (leaf 1532067))) (.fork (leaf 1597475) (.fork (leaf 1335363) (leaf 13422362659)))) (.fork (.fork (leaf 13423108168) (.fork (leaf 13690830883) (leaf 13691543628))) (.fork (leaf 14227767331) (.fork (leaf 14228414548) (leaf 14362001443))))))) (.fork (.fork (.fork (.fork (.fork (leaf 14362632278) (leaf 1794083)) (.fork (leaf 1794211) (.fork (leaf 15033172003) (leaf 15033720928)))) (.fork (.fork (leaf 876579) (.fork (leaf 1925155) (leaf 1335403))) (.fork (leaf 1925283) (.fork (leaf 942115) (leaf 1990691))))) (.fork (.fork (.fork (leaf 1335411) (.fork (leaf 1990819) (leaf 16643981347))) (.fork (leaf 16644333688) (.fork (leaf 11543207980) (leaf 12550766636)))) (.fork (.fork (leaf 11543273516) (.fork (leaf 13087637548) (leaf 109962706092076))) (.fork (leaf 112161729380396) (.fork (leaf 14698250284) (leaf 123156845821996)))))) (.fork (.fork (.fork (.fork (leaf 11543601196) (.fork (leaf 15771992108) (leaf 11543666732))) (.fork (leaf 136350985551916) (.fork (leaf 12214296630) (leaf 12550848566)))) (.fork (.fork (leaf 12214362166) (.fork (leaf 13087719478) (leaf 109963377180726))) (.fork (leaf 112162400469046) (.fork (leaf 14698332214) (leaf 123157516910646))))) (.fork (.fork (.fork (leaf 12214689846) (.fork (leaf 12214755382) (leaf 16308944950))) (.fork (leaf 136351656640566) (.fork (leaf 548923) (leaf 1597499)))) (.fork (.fork (leaf 1531971) (.fork (leaf 1597627) (leaf 13422362683))) (.fork (leaf 13423304776) (.fork (leaf 13690830907) (leaf 14227767355)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 14362001467) (leaf 1794107)) (.fork (leaf 15033172027) (.fork (leaf 15033917536) (leaf 876603)))) (.fork (.fork (leaf 1925179) (.fork (leaf 1532011) (leaf 942139))) (.fork (leaf 1990715) (.fork (leaf 1532019) (leaf 1990843))))) (.fork (.fork (.fork (leaf 16643981371) (.fork (leaf 16644530296) (leaf 13422362691))) (.fork (leaf 13423370312) (.fork (leaf 13690830915) (leaf 13691805772)))) (.fork (.fork (leaf 14227767363) (.fork (leaf 14228676692) (leaf 14362001475))) (.fork (leaf 14362894422) (.fork (leaf 1794115) (leaf 1794243)))))) (.fork (.fork (.fork (.fork (leaf 15033172035) (.fork (leaf 15033983072) (leaf 876611))) (.fork (leaf 1925187) (.fork (leaf 1597547) (leaf 1925315)))) (.fork (.fork (leaf 942147) (.fork (leaf 1990723) (leaf 1597555))) (.fork (leaf 1990851) (.fork (leaf 16643981379) (leaf 16644595832))))) (.fork (.fork (.fork (leaf 112163608428616) (.fork (leaf 116561655005256) (leaf 117661166649416))) (.fork (leaf 14698479688) (.fork (leaf 123158724870216) (leaf 13422649416)))) (.fork (.fork (leaf 15772221512) (.fork (leaf 13422714952) (leaf 16309092424))) (.fork (leaf 136352864600136) (.fork (leaf 14698512460) (leaf 123158993305676))))))) (.fork (.fork (.fork (.fork (.fork (leaf 13691084876) (leaf 15772254284)) (.fork (leaf 13691150412) (.fork (leaf 16309125196) (leaf 136353133035596)))) (.fork (.fork (leaf 117661971955796) (.fork (leaf 14698578004) (leaf 123159530176596))) (.fork (leaf 14227955796) (.fork (leaf 15772319828) (leaf 14228021332))))) (.fork (.fork (.fork (leaf 16309190740) (.fork (leaf 136353669906516) (leaf 14698594390))) (.fork (leaf 123159664394326) (.fork (leaf 14362173526) (leaf 14362239062)))) (.fork (.fork (leaf 16309207126) (.fork (leaf 136353804124246) (leaf 15034179680))) (.fork (leaf 1794155) (.fork (leaf 1925339) (leaf 1794163)))))) (.fork (.fork (.fork (.fork (leaf 1990875) (.fork (leaf 16644792440) (leaf 15033262176))) (.fork (leaf 15772418144) (.fork (leaf 15033327712) (leaf 16309289056)))) (.fork (.fork (leaf 136354475212896) (.fork (leaf 1990763) (leaf 1925235))) (.fork (leaf 16643981419) (.fork (leaf 16644923512) (leaf 16643981427))))) (.fork (.fork (.fork (leaf 16644989048) (.fork (leaf 112) (leaf 97))) (.fork (leaf 738254851) (.fork (leaf 1275125763) (leaf 2348965891)))) (.fork (.fork (leaf 9060786307) (.fork (leaf 9866092675) (leaf 9866109059))) (.fork (leaf 10939949187) (.fork (leaf 13087432835) (leaf 20341569134595)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 108311358775427) (leaf 12644987756547)) (.fork (leaf 39033266823171) (.fork (leaf 39035280089091) (leaf 40134925950983)))) (.fork (.fork (leaf 40134925950981) (.fork (leaf 40134926082057) (leaf 79791760605864921497911300))) (.fork (leaf 92919001391241) (.fork (leaf 23641312026627) (leaf 41233498071043))))) (.fork (.fork (.fork (leaf 42333143932933) (.fork (leaf 80999653353768227677749252) (leaf 81000834017446539126980612))) (.fork (leaf 86321394720901) (.fork (leaf 112709673787525) (leaf 112710479126669)))) (.fork (.fork (leaf 112711552868493) (.fork (leaf 112710479093893) (leaf 43432789794823))) (.fork (leaf 43433863667727) (.fork (leaf 81604190059559036492267526) (leaf 87420906365063)))))) (.fork (.fork (.fork (.fork (leaf 96216999387271) (.fork (leaf 96217938927759) (leaf 79724190736521))) (.fork (leaf 114908697059469) (.fork (leaf 114908697059465) (leaf 114908697043081)))) (.fork (.fork (leaf 114910844559497) (.fork (leaf 120900256599719085723467916) (leaf 28039358603267))) (.fork (leaf 99516339626117) (.fork (leaf 30238650327047) (leaf 84023517546408279781031942))))) (.fork (.fork (.fork (leaf 18143619768341) (.fork (leaf 1946378259) (leaf 2080595987))) (.fork (leaf 3959676955) (.fork (leaf 14698143899) (leaf 14698111123)))) (.fork (.fork (leaf 51129505521691) (.fork (leaf 124527476834463938610626700) (leaf 18144022454287))) (.fork (leaf 52229017165851) (.fork (leaf 52228882915351) (leaf 122606218076311))))))) (.fork (.fork (.fork (.fork (.fork (leaf 106113677910161) (leaf 106113677893777)) (.fork (leaf 1351717) (.fork (leaf 55528894275589) (leaf 125905692598437)))) (.fork (.fork (leaf 56628540153895) (.fork (leaf 56628540203047) (leaf 88859811120682653817520134))) (.fork (leaf 100617059360903) (.fork (leaf 129363770354696766184784012) (leaf 129363770408741611182047372))))) (.fork (.fork (.fork (leaf 105015105904807) (.fork (leaf 131404458746023) (leaf 106114751783057))) (.fork (leaf 106114751766673) (.fork (leaf 64325524299827) (leaf 134702859460773)))) (.fork (.fork (leaf 34638307680279) (.fork (leaf 65424633159703) (leaf 132386453901671256282251414))) (.fork (leaf 136902151184565) (.fork (leaf 140200686117023) (leaf 4362592305)))))) (.fork (.fork (.fork (.fork (leaf 8657575985) (.fork (leaf 12953559217) (leaf 124808194449539))) (.fork (leaf 1613893) (.fork (leaf 55530505150469) (leaf 125908377247941)))) (.fork (.fork (leaf 136616439954784637960077444) (.fork (leaf 1630279) (leaf 98531217821732469624815622))) (.fork (leaf 137220976660575446774595718) (.fork (leaf 48933166964805) (leaf 40136939708425))))) (.fork (.fork (.fork (leaf 57730333745223) (.fork (leaf 57729796874249) (leaf 59928551710789))) (.fork (leaf 100344827939109294114947084) (.fork (leaf 100344827939107644646129676) (leaf 100949364644900102929432590)))) (.fork (.fork (leaf 100949364644899552838074382) (.fork (leaf 64327672045589) (leaf 119311307415701))) (.fork (leaf 134705007206549) (.fork (leaf 141453323896928613806145684) (leaf 65426780905495))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 103367511432038939215151174) (leaf 135804250415255)) (.fork (leaf 135804116164807) (.fork (leaf 135804116164759) (leaf 142056975131983386175389846)))) (.fork (.fork (leaf 136903762043093) (.fork (leaf 123709622395033) (leaf 142662397276985583665217688))) (.fork (leaf 138003407855771) (.fork (leaf 138003407790235) (leaf 51132995575837))))) (.fork (.fork (.fork (leaf 105180088500219139439820828) (.fork (leaf 105181121531399715726983196) (leaf 139103053652125))) (.fork (leaf 123710025212121) (.fork (leaf 123710025179345) (leaf 141302345441489)))) (.fork (.fork (leaf 145080544100153216969867424) (.fork (leaf 15504023779) (leaf 15772459235))) (.fork (leaf 15369789635) (.fork (leaf 15369789603) (leaf 15772475619)))))) (.fork (.fork (.fork (.fork (leaf 16309379299) (.fork (leaf 15772442787) (leaf 16309313699))) (.fork (leaf 64328209031205) (.fork (leaf 55531981545509) (leaf 107598678076773038304034852)))) (.fork (.fork (leaf 130307497681093) (.fork (leaf 1892455) (leaf 65427854876743))) (.fork (leaf 65427854876711) (.fork (leaf 56631493189671) (leaf 108203214782563847118569510))))) (.fork (.fork (.fork (leaf 131407277777123) (.fork (leaf 135805324288227) (leaf 128108608643271))) (.fork (leaf 147498100659037338362216648) (.fork (leaf 138004750229731) (leaf 130307497500845)))) (.fork (.fork (leaf 148707174052606756505026732) (.fork (leaf 148706731317236538923385004) (leaf 70926084202605))) (.fork (leaf 62129856946225) (.fork (leaf 70926084202601) (leaf 62129856913489))))))) (.fork (.fork (.fork (.fork (.fork (leaf 62129856913457) (leaf 70926084186217)) (.fork (leaf 62129722499121) (.fork (leaf 62129454063665) (leaf 68727329300565)))) (.fork (.fork (leaf 68727329300533) (.fork (leaf 64328208916533) (leaf 112434528969722038816768052))) (.fork (leaf 66528440279095) (.fork (leaf 69826975162423) (leaf 113039213253971786519461942))))) (.fork (.fork (.fork (leaf 113038991888536552793096246) (.fork (leaf 66528306077785) (leaf 136905775554793))) (.fork (leaf 8523833403) (.fork (leaf 16846315739) (leaf 16846315707)))) (.fork (.fork (leaf 16846250203) (.fork (leaf 16846250171) (leaf 16846119099))) (.fork (leaf 139105067180221) (.fork (leaf 69827243663455) (leaf 4243717)))))) (.fork (.fork (.fork (.fork (leaf 4227337) (.fork (leaf 4210959) (leaf 4260111))) (.fork (leaf 4210967) (.fork (leaf 4342047) (leaf 4276519)))) (.fork (.fork (leaf 4358441) (.fork (leaf 4325685) (leaf 4211015))) (.fork (leaf 4342089) (.fork (leaf 4292941) (leaf 4292943))))) (.fork (.fork (.fork (leaf 4276565) (.fork (leaf 4276567) (leaf 4243813))) (.fork (leaf 4309349) (.fork (leaf 4211047) (leaf 4309353)))) (.fork (.fork (leaf 4211071) (.fork (leaf 4260223) (leaf 4358527))) (.fork (leaf 4424081) (.fork (leaf 4456849) (leaf 4489617)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4506001) (leaf 4424093)) (.fork (leaf 4440477) (.fork (leaf 4489629) (leaf 4522397)))) (.fork (.fork (leaf 4456863) (.fork (leaf 4489631) (leaf 4440493))) (.fork (leaf 4506029) (.fork (leaf 4555181) (leaf 4440517))))) (.fork (.fork (.fork (leaf 4506061) (.fork (leaf 4538829) (leaf 4424145))) (.fork (leaf 4424153) (.fork (leaf 4522465) (leaf 4424169)))) (.fork (.fork (leaf 4440557) (.fork (leaf 4489709) (leaf 4456959))) (.fork (leaf 9663807499) (.fork (leaf 9664815120) (leaf 11543085067)))))) (.fork (.fork (.fork (.fork (leaf 1532043) (.fork (leaf 9663832080) (leaf 9866182672))) (.fork (leaf 9663963152) (.fork (leaf 10939924496) (leaf 94567664025616)))) (.fork (.fork (leaf 100065222246416) (.fork (leaf 9664159760) (leaf 12550537232))) (.fork (leaf 9664225296) (.fork (leaf 13087408144) (leaf 109960827043856))))) (.fork (.fork (.fork (leaf 112159850332176) (.fork (leaf 116557896908816) (leaf 117657408552976))) (.fork (leaf 14698020880) (.fork (leaf 123154966773776) (leaf 9664552976)))) (.fork (.fork (leaf 15771762704) (.fork (leaf 9664618512) (leaf 16308633616))) (.fork (leaf 136349106503696) (.fork (leaf 100067101294636) (leaf 116559775957036))))))) (.fork (.fork (.fork (.fork (.fork (leaf 117659287601196) (leaf 16308863020)) (.fork (leaf 116560447045686) (.fork (leaf 117659958689846) (leaf 15772074038)))) (.fork (.fork (leaf 13691740236) (.fork (leaf 14228611156) (leaf 1925307))) (.fork (leaf 116561923440716) (.fork (leaf 117661435084876) (leaf 15772336214))))) (.fork (.fork (.fork (leaf 37850546188) (.fork (leaf 37984780302) (leaf 38924746820))) (.fork (leaf 39058980934) (.fork (leaf 39193231434) (leaf 39461732434)))) (.fork (.fork (leaf 39595999320) (.fork (leaf 39998783592) (leaf 5046837))) (.fork (leaf 42149421623) (.fork (leaf 5227125) (leaf 5309055)))))) (.fork (.fork (.fork (.fork (leaf 5390985) (.fork (leaf 5472915) (leaf 5554845))) (.fork (leaf 5636775) (.fork (leaf 5718705) (leaf 46981849669)))) (.fork (.fork (leaf 5800635) (.fork (leaf 47653020231) (leaf 5817021))) (.fork (leaf 47787254343) (.fork (leaf 48324190793) (leaf 48458424905))))) (.fork (.fork (.fork (leaf 48592659017) (.fork (leaf 5980881) (leaf 5997267))) (.fork (leaf 6013653) (.fork (leaf 49800766029) (leaf 6079197)))) (.fork (.fork (leaf 6095583) (.fork (leaf 50606170703) (leaf 6177513))) (.fork (leaf 6259443) (.fork (leaf 6341373) (leaf 6349397))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem bankLink {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) bank :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.pinC 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 8] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [2, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 8] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [16, 32] (by decide))), ⟨(sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 4] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [1, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [2, 4] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [2, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [4, 8] (by decide))), (sz.lift (by decide) (m.upC 0 1 [4, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [4, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [16, 32] (by decide))), (sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 1 (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 33] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 33] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide))), (sz.lift (by decide) (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 3, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 33] (by decide))), ⟨(sz.lift (by decide) (m.sepC 2 (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 18] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide))), ⟨(sz.lift (by decide) (m.sepC 3 (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 7, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 11, 19] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 3 0 [2, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 11] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 7, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 11, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 0 [7, 11, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [7, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 7, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [2, 7, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [2, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 19, 35] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 3 1 [1, 7, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [1, 7, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 11, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [1, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [7, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [11, 19, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.sepC 4 (by decide))), (sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 20] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 36] (by decide))), (sz.lift (by decide) (m.sepC 5 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 37] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 13, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 13, 21] (by decide))), (sz.lift (by decide) (m.upC 5 1 [13, 21, 37] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))), ⟨(sz.lift (by decide) (m.sepC 6 (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 2, 14] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 22] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 2, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [7, 14, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 14, 38] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 22, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 0 [2, 14, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [2, 14, 22] (by decide))), (sz.lift (by decide) (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 7 (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 8 (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 40] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 24] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 40] (by decide))), (sz.lift (by decide) (m.sepC 9 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 25] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 41] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 25, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 0 [13, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [13, 25, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [1, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))), (sz.lift (by decide) (m.sepC 10 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 26] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 26, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 1 [14, 2, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [14, 26, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))), (sz.lift (by decide) (m.sepC 11 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 11 0 [10, 9, 27] (by decide))), (sz.lift (by decide) (m.upC 11 0 [10, 9, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 11 0 [10, 3, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.pinC 12 0 (by decide))), (sz.lift (by decide) (m.pinC 12 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [13, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [8, 4] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide))), (sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [13, 4] (by decide))), (sz.lift (by decide) (m.upC 12 1 [14, 4] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [14, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [8, 4] (by decide))), (sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 12 1 [4, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [4, 44] (by decide))), (sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 13 (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 5] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 29] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 5, 45] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 29, 45] (by decide))), ⟨(sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 29, 45] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 14 (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [15, 12, 10] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 30] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 6, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [15, 12, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 30] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 6, 46] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 14 1 [12, 30, 46] (by decide))), (sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 15 (by decide))), ⟨(sz.lift (by decide) (m.upC 15 0 [14, 11, 31] (by decide))), (sz.lift (by decide) (m.upC 15 0 [14, 7, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 15 0 [13, 11, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 0 [13, 7, 31] (by decide))), (sz.lift (by decide) (m.upC 15 0 [11, 7, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [14, 11, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [14, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 1 [13, 11, 31] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 15 1 [13, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [11, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 1 [7, 31, 47] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 16 (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 16 0 [24, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 25, 1] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 21, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 1 [19, 25, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 25, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 1, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 18 (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 2] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 50] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 22, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 26, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [19, 26, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [22, 26, 50] (by decide))), (sz.lift (by decide) (m.sepC 19 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 19 1 [18, 17, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))), (sz.lift (by decide) (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 1 [20, 17, 29] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.sepC 22 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 23 (by decide))), ⟨(sz.lift (by decide) (m.upC 23 0 [22, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 0 [19, 31, 55] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 23 0 [31, 7, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [22, 21, 31] (by decide))), (sz.lift (by decide) (m.upC 23 1 [22, 19, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 23 1 [21, 19, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [19, 31, 7] (by decide))), (sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.sepC 25 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 25 0 [24, 29, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 0 [24, 9, 57] (by decide))), (sz.lift (by decide) (m.upC 25 0 [29, 9, 57] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.upC 25 1 [24, 29, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 25 1 [24, 17, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 26 (by decide))), (sz.lift (by decide) (m.upC 26 0 [24, 30, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 26 0 [30, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 1 [24, 30, 18] (by decide))), (sz.lift (by decide) (m.upC 26 1 [30, 18, 58] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.sepC 27 (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 25, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 0 [25, 31, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 11] (by decide))), (sz.lift (by decide) (m.upC 27 0 [31, 11, 59] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 1 [31, 19, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [31, 19, 59] (by decide))), ⟨(sz.lift (by decide) (m.sepC 28 (by decide))), (sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [24, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 1 [24, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [20, 12, 60] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 29 (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 13, 61] (by decide))), ⟨(sz.lift (by decide) (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 13, 61] (by decide))), (sz.lift (by decide) (m.sepC 30 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 14, 62] (by decide))), ⟨(sz.lift (by decide) (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide))), ⟨(sz.lift (by decide) (m.pinC 31 0 (by decide))), (sz.lift (by decide) (m.pinC 31 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [30, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [29, 23] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 15] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [29, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [27, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [23, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [15, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [30, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 15] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 63] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))), ⟨(sz.lift (by decide) (m.sepC 32 (by decide))), (sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [36, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [40, 48, 0] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [40, 48, 0] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 41] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 37, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 41, 49] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 41, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 0 [35, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [37, 41, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 38, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 2] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 42, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 0 [35, 42, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 50, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 42, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [42, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))), (sz.lift (by decide) (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 35 (by decide))), (sz.lift (by decide) (m.upC 35 0 [34, 33, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 35 0 [34, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 0 [33, 51, 3] (by decide))), (sz.lift (by decide) (m.upC 35 0 [39, 43, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 35 1 [34, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 1 [39, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))), ⟨(sz.lift (by decide) (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.sepC 37 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 37 0 [33, 45, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 0 [33, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 37 1 [39, 33, 53] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 0 [36, 34, 54] (by decide))), (sz.lift (by decide) (m.upC 38 0 [34, 54, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.sepC 39 (by decide))), (sz.lift (by decide) (m.upC 39 0 [38, 37, 55] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 39 0 [38, 35, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 0 [38, 55, 7] (by decide))), (sz.lift (by decide) (m.upC 39 0 [37, 35, 55] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 39 0 [37, 55, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 0 [35, 55, 7] (by decide))), (sz.lift (by decide) (m.upC 39 1 [37, 35, 47] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 39 1 [37, 47, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [35, 47, 7] (by decide))), (sz.lift (by decide) (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))), ⟨(sz.lift (by decide) (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))), (sz.lift (by decide) (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))), ⟨(sz.lift (by decide) (m.sepC 41 (by decide))), (sz.lift (by decide) (m.upC 41 0 [40, 33, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 41 0 [40, 33, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 0 [40, 57, 9] (by decide))), (sz.lift (by decide) (m.upC 41 0 [33, 57, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 41 1 [40, 45, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 1 [45, 33, 57] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.sepC 42 (by decide))), (sz.lift (by decide) (m.upC 42 0 [43, 46, 58] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 42 0 [40, 46, 58] (by decide))), (sz.lift (by decide) (m.upC 42 0 [40, 34, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 42 0 [40, 34, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.upC 42 1 [40, 46, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 42 1 [46, 34, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 43 (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [42, 41, 35] (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 41, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 0 [42, 41, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [42, 35, 11] (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 59, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [41, 35, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [41, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 43 0 [35, 59, 11] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 41, 47] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 41, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [42, 47, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 47, 59] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 35, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 1 [41, 47, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [41, 47, 59] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 35, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [47, 35, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [47, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [35, 59, 11] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide))), (sz.lift (by decide) (m.sepC 45 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 45 0 [41, 37, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 0 [41, 61, 13] (by decide))), (sz.lift (by decide) (m.upC 45 0 [37, 61, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [47, 41, 37] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 41, 61] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 45 1 [47, 41, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [47, 37, 61] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 37, 13] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 45 1 [47, 61, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [41, 37, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 1 [41, 37, 13] (by decide))), ⟨(sz.lift (by decide) (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))), (sz.lift (by decide) (m.sepC 46 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 46 0 [42, 38, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 0 [42, 38, 14] (by decide))), (sz.lift (by decide) (m.upC 46 0 [42, 62, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 46 0 [38, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 42, 62] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 46 1 [47, 42, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [47, 62, 14] (by decide))), (sz.lift (by decide) (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 47 1 [46, 45, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 47 1 [43, 39, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.pinC 48 0 (by decide))), (sz.lift (by decide) (m.pinC 48 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 52] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 56] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [49, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 52] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [50, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [50, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [52, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [52, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [52, 16] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [56, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [32, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [50, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [52, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [56, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [32, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))), ⟨(sz.lift (by decide) (m.sepC 49 (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 53] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 57] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 57] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 33] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 33] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 57] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 17] (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 34] (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 34] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 51 (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 59] (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 55, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 59] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 55, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [55, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 0 [55, 59, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [55, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 59, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 51 1 [50, 59, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [50, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 59, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [49, 59, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [49, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [59, 35, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 52 (by decide))), ⟨(sz.lift (by decide) (m.upC 52 0 [53, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 0 [54, 48, 60] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 52 0 [48, 60, 36] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 0 [48, 60, 20] (by decide))), (sz.lift (by decide) (m.upC 52 1 [53, 48, 60] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 36] (by decide))), (sz.lift (by decide) (m.upC 52 1 [48, 60, 20] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 53 (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 61] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 49, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 53 0 [55, 61, 37] (by decide))), ⟨(sz.lift (by decide) (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [49, 61, 37] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 53 1 [61, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))), (sz.lift (by decide) (m.sepC 54 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 38] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 50, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 54 0 [55, 62, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [55, 62, 22] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 38, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 54 1 [50, 62, 22] (by decide))), ⟨(sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))), (sz.lift (by decide) (m.sepC 55 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 55 0 [54, 53, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 0 [53, 51, 39] (by decide))), (sz.lift (by decide) (m.upC 55 0 [51, 63, 39] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 56 (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 40] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 24] (by decide))), (sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 40] (by decide))), (sz.lift (by decide) (m.upC 56 1 [60, 48, 24] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 57 (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 49] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 61, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 49, 41] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 49, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [59, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [61, 41, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 49, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [61, 49, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [61, 49, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [61, 41, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 58 (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 50] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 62, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 50, 42] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 42, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 0 [62, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [50, 42, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 50, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [62, 42, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 1 [50, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))), (sz.lift (by decide) (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 59 (by decide))), ⟨(sz.lift (by decide) (m.upC 59 0 [58, 57, 51] (by decide))), (sz.lift (by decide) (m.upC 59 0 [58, 51, 43] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 59 0 [51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 59 1 [58, 57, 43] (by decide))), (sz.lift (by decide) (m.upC 59 1 [58, 51, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.pinC 60 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pinC 60 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [61, 62] (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 56] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 0 [61, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [61, 28] (by decide))), (sz.lift (by decide) (m.upC 60 0 [62, 56] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [62, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [56, 52] (by decide))), (sz.lift (by decide) (m.upC 60 0 [56, 28] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 60 0 [52, 28] (by decide))), ⟨(sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 62] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [62, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [62, 28] (by decide))), (sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 61 (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 53] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 57, 45] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 45] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 53, 29] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 61 0 [60, 45, 29] (by decide))), ⟨(sz.lift (by decide) (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 57, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 45, 29] (by decide))), (sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 62 (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 54] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 46] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 54, 30] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 46, 30] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 54] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 58, 46] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [60, 54, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 54, 30] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 46, 30] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))), ⟨(sz.lift (by decide) (m.sepC 63 (by decide))), (sz.lift (by decide) (m.upC 63 0 [62, 55, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 63 0 [61, 55, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 0 [59, 55, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [62, 59, 31] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 63 1 [62, 47, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [61, 59, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 63 1 [61, 47, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [59, 47, 31] (by decide))), (sz.lift (by decide) (m.bitC 0 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 1 (by decide))), (sz.lift (by decide) (m.conC 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 0 0 2 (by decide))), ⟨(sz.lift (by decide) (m.conC 2 (by decide))), (sz.lift (by decide) (m.bitC 0 0 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.conC 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 4 (by decide))), (sz.lift (by decide) (m.conC 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 1 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 2 0 1 (by decide))), (sz.lift (by decide) (m.bitC 5 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 5 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 0 0 (by decide))), (sz.lift (by decide) (m.bitC 7 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 7 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 0 3 (by decide))), (sz.lift (by decide) (m.bitC 7 0 4 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 9 0 0 (by decide))), (sz.lift (by decide) (m.bitC 9 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 1 (by decide))), (sz.lift (by decide) (m.bitC 11 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 11 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 4 (by decide))), (sz.lift (by decide) (m.bitC 12 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 12 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 2 (by decide))), (sz.lift (by decide) (m.bitC 12 0 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 13 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 0 1 (by decide))), (sz.lift (by decide) (m.bitC 14 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 14 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 0 0 (by decide))), (sz.lift (by decide) (m.bitC 17 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 18 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 0 1 (by decide))), (sz.lift (by decide) (m.bitC 18 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 19 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 2 (by decide))), (sz.lift (by decide) (m.bitC 20 0 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 20 0 2 (by decide))), (sz.lift (by decide) (m.bitC 22 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 22 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 0 0 (by decide))), (sz.lift (by decide) (m.bitC 24 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 24 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 0 3 (by decide))), (sz.lift (by decide) (m.bitC 25 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 25 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 0 0 (by decide))), (sz.lift (by decide) (m.bitC 26 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 26 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 0 4 (by decide))), (sz.lift (by decide) (m.bitC 29 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 29 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 30 0 0 (by decide))), (sz.lift (by decide) (m.bitC 30 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 31 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 1 (by decide))), (sz.lift (by decide) (m.bitC 31 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 31 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 0 0 (by decide))), (sz.lift (by decide) (m.bitC 33 0 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 35 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 1 (by decide))), (sz.lift (by decide) (m.bitC 35 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 35 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 0 0 (by decide))), (sz.lift (by decide) (m.bitC 36 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 37 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 0 1 (by decide))), (sz.lift (by decide) (m.bitC 38 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 38 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 0 0 (by decide))), (sz.lift (by decide) (m.bitC 40 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 40 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 0 0 (by decide))), (sz.lift (by decide) (m.bitC 41 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 42 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 0 1 (by decide))), (sz.lift (by decide) (m.bitC 42 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 42 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 43 0 0 (by decide))), (sz.lift (by decide) (m.bitC 45 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 45 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 46 0 0 (by decide))), (sz.lift (by decide) (m.bitC 46 0 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 48 0 0 (by decide))), (sz.lift (by decide) (m.bitC 48 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 3 (by decide))), (sz.lift (by decide) (m.bitC 48 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 51 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 51 0 2 (by decide))), (sz.lift (by decide) (m.bitC 53 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 53 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 0 0 (by decide))), (sz.lift (by decide) (m.bitC 55 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 55 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 0 3 (by decide))), (sz.lift (by decide) (m.bitC 55 0 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 57 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 0 1 (by decide))), (sz.lift (by decide) (m.bitC 58 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 58 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 0 (by decide))), (sz.lift (by decide) (m.bitC 59 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 59 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 3 (by decide))), (sz.lift (by decide) (m.bitC 59 0 4 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 60 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 1 (by decide))), (sz.lift (by decide) (m.bitC 60 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 60 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 0 0 (by decide))), (sz.lift (by decide) (m.bitC 61 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 62 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 0 (by decide))), (sz.lift (by decide) (m.conC 6 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 1 (by decide))), ⟨(sz.lift (by decide) (m.conC 7 (by decide))), (sz.lift (by decide) (m.bitC 0 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.conC 8 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 3 (by decide))), (sz.lift (by decide) (m.conC 9 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 4 (by decide))), ⟨(sz.lift (by decide) (m.conC 10 (by decide))), (sz.lift (by decide) (m.bitC 3 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 3 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 3 1 3 (by decide))), (sz.lift (by decide) (m.bitC 5 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 6 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 6 1 1 (by decide))), (sz.lift (by decide) (m.bitC 6 1 2 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 9 1 0 (by decide))), (sz.lift (by decide) (m.bitC 9 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 10 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 1 1 (by decide))), (sz.lift (by decide) (m.bitC 10 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 12 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 1 (by decide))), (sz.lift (by decide) (m.bitC 12 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 4 (by decide))), (sz.lift (by decide) (m.bitC 14 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 19 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 1 (by decide))), (sz.lift (by decide) (m.bitC 19 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 19 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 1 0 (by decide))), (sz.lift (by decide) (m.bitC 20 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 20 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 1 0 (by decide))), (sz.lift (by decide) (m.bitC 21 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 22 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 1 1 (by decide))), (sz.lift (by decide) (m.bitC 22 1 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 24 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 1 2 (by decide))), (sz.lift (by decide) (m.bitC 24 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 25 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 1 1 (by decide))), (sz.lift (by decide) (m.bitC 25 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 26 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 1 1 (by decide))), (sz.lift (by decide) (m.bitC 26 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 31 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 1 (by decide))), (sz.lift (by decide) (m.bitC 31 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 31 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 1 0 (by decide))), (sz.lift (by decide) (m.bitC 33 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 34 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 34 1 1 (by decide))), (sz.lift (by decide) (m.bitC 34 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 35 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 2 (by decide))), (sz.lift (by decide) (m.bitC 35 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 36 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 1 2 (by decide))), (sz.lift (by decide) (m.bitC 36 1 3 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 37 1 0 (by decide))), (sz.lift (by decide) (m.bitC 37 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 37 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 39 1 2 (by decide))), (sz.lift (by decide) (m.bitC 40 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 40 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 1 3 (by decide))), (sz.lift (by decide) (m.bitC 41 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 41 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 1 2 (by decide))), (sz.lift (by decide) (m.bitC 42 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 42 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 1 2 (by decide))), (sz.lift (by decide) (m.bitC 45 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 45 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 1 2 (by decide))), (sz.lift (by decide) (m.bitC 46 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 46 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 1 0 (by decide))), (sz.lift (by decide) (m.bitC 47 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 47 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 1 4 (by decide))), (sz.lift (by decide) (m.bitC 48 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 48 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 2 (by decide))), (sz.lift (by decide) (m.bitC 48 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 48 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 1 0 (by decide))), (sz.lift (by decide) (m.bitC 54 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 54 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 54 1 2 (by decide))), (sz.lift (by decide) (m.bitC 57 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 58 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 58 1 2 (by decide))), (sz.lift (by decide) (m.bitC 59 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 59 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 2 (by decide))), (sz.lift (by decide) (m.bitC 59 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 1 (by decide))), (sz.lift (by decide) (m.bitC 60 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 60 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 4 (by decide))), (sz.lift (by decide) (m.bitC 61 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 61 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 1 2 (by decide))), (sz.lift (by decide) (m.bitC 62 1 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 62 1 2 (by decide))), (sz.lift (by decide) (m.pairC 4 0 8 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 8 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 16 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 16 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 21 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 26 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 28 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 32 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 37 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 41 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 47 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 56 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 16 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 16 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 21 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 26 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 32 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 37 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 41 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 47 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 52 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 21 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 26 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 28 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 28 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 37 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 41 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 42 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 47 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 56 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 28 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 47 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 28 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 47 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 41 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 56 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 41 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 42 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 44 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 59 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 35 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 42 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 35 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 37 0 47 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 37 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 37 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 41 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 41 0 47 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 41 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 41 0 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 41 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 42 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 42 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 42 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 42 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 47 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 44 1 56 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 44 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 47 0 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 47 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 47 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 47 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 47 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 52 1 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 52 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 56 0 59 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 56 1 59 0 (by decide))), ⟨extraU0, extraU1⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [2, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [2, 8] (by decide))), (sz.lift (by decide) (m.upC 0 0 [8, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 8] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 8] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [8, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [8, 32] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 17] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 33] (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 19, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 0 [1, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [11, 19, 35] (by decide))), (sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [7, 11, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide))), (sz.lift (by decide) (m.upC 4 0 [0, 12, 36] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 5 0 [1, 13, 37] (by decide))), ⟨(sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))), (sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 13, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 1 [7, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [1, 13, 37] (by decide))), (sz.lift (by decide) (m.upC 6 0 [2, 14, 38] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [14, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 2, 14] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [7, 14, 22] (by decide))), (sz.lift (by decide) (m.upC 7 1 [6, 5, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 7 1 [6, 5, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 7 1 [6, 3, 39] (by decide))), (sz.lift (by decide) (m.upC 7 1 [5, 3, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 7 1 [3, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.upC 8 0 [12, 0, 24] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [13, 1, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [14, 2, 26] (by decide))), (sz.lift (by decide) (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 11 0 [10, 9, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [13, 8] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 8] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [14, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [14, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [8, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 15, 45] (by decide))), ⟨(sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))), (sz.lift (by decide) (m.upC 14 0 [15, 12, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [15, 12, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 46] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 15 1 [14, 7, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [13, 7, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 17 (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [25, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 21, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [22, 26, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [22, 26, 2] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 22 1 [20, 18, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 1 [18, 30, 54] (by decide))), (sz.lift (by decide) (m.upC 23 1 [22, 31, 7] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 23 1 [21, 31, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 0 [24, 29, 57] (by decide))), (sz.lift (by decide) (m.upC 25 1 [29, 17, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 26 0 [24, 30, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 23] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [23, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [29, 23] (by decide))), (sz.lift (by decide) (m.upC 32 1 [36, 48, 0] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 33 (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [37, 49, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [37, 41, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))), ⟨(sz.lift (by decide) (m.sepC 34 (by decide))), (sz.lift (by decide) (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 0 [34, 33, 43] (by decide))), (sz.lift (by decide) (m.upC 35 0 [34, 33, 3] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 35 0 [34, 43, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 0 [39, 51, 3] (by decide))), (sz.lift (by decide) (m.upC 37 0 [36, 33, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 0 [45, 57, 9] (by decide))), (sz.lift (by decide) (m.upC 41 1 [43, 33, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 41 1 [45, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.upC 42 0 [34, 58, 10] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))), (sz.lift (by decide) (m.upC 42 1 [43, 58, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 42 1 [40, 34, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 1 [40, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 1 [42, 41, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [47, 35, 11] (by decide))), (sz.lift (by decide) (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 44 1 [40, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 1 [36, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 45 0 [41, 37, 13] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))), ⟨(sz.lift (by decide) (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [37, 61, 13] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 47 1 [46, 45, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 47 1 [46, 43, 39] (by decide))), (sz.lift (by decide) (m.upC 47 1 [43, 39, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 52] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [49, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 52] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [52, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [52, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [56, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide))), (sz.lift (by decide) (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 33] (by decide))), ⟨(sz.lift (by decide) (m.sepC 50 (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 58, 34] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide))), (sz.lift (by decide) (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 58] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 34] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 53 1 [49, 37, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))), ⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))), (sz.lift (by decide) (m.upC 55 0 [54, 53, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 55 0 [54, 53, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 0 [54, 51, 63] (by decide))), (sz.lift (by decide) (m.upC 55 0 [54, 51, 39] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 55 0 [54, 51, 23] (by decide))), (sz.lift (by decide) (m.upC 55 0 [53, 51, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 55 0 [53, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 0 [51, 39, 23] (by decide))), (sz.lift (by decide) (m.upC 57 0 [61, 49, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 0 [61, 49, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [49, 41, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [59, 50, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [62, 50, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 59 0 [57, 51, 43] (by decide))), (sz.lift (by decide) (m.upC 59 1 [58, 57, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [62, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [56, 44] (by decide))), (sz.lift (by decide) (m.upC 60 1 [56, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 1 [52, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [52, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [44, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 53, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 54, 46] (by decide))), (sz.lift (by decide) (m.bitC 1 0 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 3 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 6 0 0 (by decide))), (sz.lift (by decide) (m.bitC 6 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 10 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 0 4 (by decide))), (sz.lift (by decide) (m.bitC 18 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 19 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 0 3 (by decide))), (sz.lift (by decide) (m.bitC 34 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 35 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 0 2 (by decide))), (sz.lift (by decide) (m.bitC 38 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 41 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 0 2 (by decide))), (sz.lift (by decide) (m.bitC 49 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 49 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 50 0 0 (by decide))), (sz.lift (by decide) (m.bitC 51 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 62 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 0 1 (by decide))), (sz.lift (by decide) (m.bitC 62 0 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 7 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 1 1 (by decide))), (sz.lift (by decide) (m.bitC 7 1 2 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 7 1 3 (by decide))), (sz.lift (by decide) (m.bitC 13 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 13 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 1 2 (by decide))), (sz.lift (by decide) (m.bitC 13 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 14 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 1 2 (by decide))), (sz.lift (by decide) (m.bitC 21 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 21 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 1 4 (by decide))), (sz.lift (by decide) (m.bitC 33 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 37 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 1 4 (by decide))), (sz.lift (by decide) (m.bitC 39 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 43 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 1 3 (by decide))), (sz.lift (by decide) (m.bitC 51 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 53 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 1 2 (by decide))), (sz.lift (by decide) (m.bitC 62 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 7 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 7 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 21 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 8 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 8 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 7 0 21 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 7 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 28 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 7 0 35 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 7 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 42 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 7 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 41 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 41 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 42 0 52 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.holeEC 1 (by decide)), ⟨(sz.holeEC 2 (by decide)), (sz.holeEC 9 (by decide))⟩⟩, ⟨(sz.holeEC 10 (by decide)), ⟨(sz.holeEC 11 (by decide)), (sz.holeEC 13 (by decide))⟩⟩⟩, ⟨⟨(sz.holeEC 14 (by decide)), ⟨(sz.holeEC 17 (by decide)), (sz.scStep1C 1 (by decide))⟩⟩, ⟨(sz.scIncC 2 1 (by decide)), ⟨(sz.scPropC 3 1 (by decide)), (sz.scPropC 4 1 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.scPropC 5 1 (by decide)), ⟨(sz.scPropC 6 1 (by decide)), (sz.scPropC 7 1 (by decide))⟩⟩, ⟨(sz.scPropC 8 1 (by decide)), ⟨(sz.scPropC 9 1 (by decide)), (sz.scIncC 9 2 (by decide))⟩⟩⟩, ⟨⟨(sz.scPropC 10 1 (by decide)), ⟨(sz.scIncC 10 2 (by decide)), (sz.scPropC 10 2 (by decide))⟩⟩, ⟨(sz.scIncC 10 3 (by decide)), ⟨(sz.scIncC 11 2 (by decide)), (sz.scIncC 11 3 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(sz.scIncC 11 4 (by decide)), ⟨(sz.scPropC 12 2 (by decide)), (sz.scPropC 12 3 (by decide))⟩⟩, ⟨(sz.scPropC 12 4 (by decide)), ⟨(sz.scIncC 13 3 (by decide)), (sz.scPropC 13 3 (by decide))⟩⟩⟩, ⟨⟨(sz.scPropC 13 4 (by decide)), ⟨(sz.scIncC 14 4 (by decide)), (sz.scPropC 14 4 (by decide))⟩⟩, ⟨(sz.scPropC 15 4 (by decide)), ⟨(sz.scPropC 16 4 (by decide)), (sz.scCapC 17 (by decide))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
end Packed33Bank.Shared0


namespace Packed33Bank.L0Data
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def s0 : Replay.Store :=
  C5SharedInput.rootMap (Replay.get Packed33Bank.Shared0.bank) (C5SharedInput.unpackIndex 32 0x19cc09cd00e687b303b3606cc1acd056680b30733706660266863341198019b0fa607a681d306d3782d300d343a9a0d4c054d865302534029a1e4c0e4dc0c98349a0a4d01260e26c1898089a084c004df0fc607c681e343718171b01c60ec6836340b18331b8263006343d1a0e8c068d86a302a340518391bc1918091a188d04460046c3e181e1a070d0d860586e030c1d0d0686814306436090c010d0f060706fc0c18341a0a0d01060e06c1818081a080d00060ffae0ff407f50dfa82fd00fd61df40df502fa0cfaf04fa00fa87bd41de80deb0d7a057a80bd439e819eb813d063d411ea00f41f7583dd01dd436e816ebe03741d7506ba815d065d6097401750f3a839d019d70d3a053a809d438e818eb023a043a801d07ed783ed01ed4376a0bb403b5876d036d40b6a19b409b5c03683d6a0eb5035a0d5ac1568056a1cb40cb5fc0968316a08b5005a0f9ac1e680e6a1b35059a019ae1d340d35029a864d024d601341e35071a031af0d1a051a808d43868186b021a041a800d43fa81fab81f506f5417aa03d41dd583750175433a813abe01d41ed5076a81b506b560ad402d50e6a8335013570c6a046a803543ea81eab03aa0daa82d500d578755035540aaa195409558055079541caa06541a55c14a804aa1c55062a022ac10a800aa1f940f95f81e506e54172a03941d95836501654332a09940195c3d281d2a06950d4a054ac0528392a0c940495e18940895004a87c503c5607141b15058a80c507457068a028a864541228022b0f0a070a818506857c1428042a1c15060a020ac1028002a1fe507f203f2e1be40be501f287790379605e419e504f200f2f0f72077281b9435c815cb01720e728339013970c720472803943ec81ecb03b20db282d900d97f8759035940aca196409658059079941cca06641a65c14c804ca1c6506320232c10c800ca1fa40fa5e07a41ba505d280e9076960da405a50cd28269006970f52075281a943548154b01520e52832901297c3148114a00a50f920792c0e48364a0b2501920e92e0d2405250c928249004961e240e2503120d12f05120112870941848084b0412001287f141f880f8b86f102f14078a1dc40dc58171067141388038bf0f62076281b143588158b01620e62833140988318b8231003143e8a0f44074586d102d1406883a8bc1a880a8a194504a200a2c3c881c8a06450d220522e02441c45062281110211600441f8507c203c2f86e102e14070a1d840d85816106614130a01841e85c1d080d0a1a8505420142c3908190a04840885e00841f05078281c106c160b0403050e820682e0504190504828041078160e0406050d020502fe02041c05060281010201600041ff907fc81fe06fe705fc01fc877e41bf00bf30cfc04fc807e07be783be01be435f20af802f9873e033e409f218f808f9c01f03ef20f7903bc0dbcc16f006f21d780d79f02bc0cbc825e402f03cf3073c033c869e414f004f3871e031e408f20878007987ee03ee40f703773c177007721db906dc02dcc3370137201b90f5c075ce06b81ab9055c80ae072e60cb804b90c5c045cfc01703e720f39039c0d9cc167006721d39069c029ce19380939009c878e038e606381a39051c011cf0e1c061c810e4107000730fec07ec81f6437b017b380f6077641bb205d819d98276007643db01db3e06d81ad9056c80b6073660cd804d90c6c8236003670fac07ac81d6436b016b301ac0eac83560156786560256402b21e580e5981960696414b004b387160316408b20858005987e603e640f303733fe0b9803990ecc8366016661998099900cc87a603a67034c0d4c82a6405303933064c024c862602267802607c641e3207181b1982c600c643a320d180519c3230123201190f0c070cc0c3034320a180219f0e0c060c81064103000330ff407f481fa437d017d380fa077a41bd205e819e9827a007a43dd01dd3c0dd035d20ae901740e74c19d009d218e904740074e1f680f6903b486da02da603681d6906b402b4fc32d012d201690f340734c0cd034d20a6901340e34e0c6804690434801a07ea60fa807a90dd405d4f01d40ed4836a40b50335304d400d487aa41d500d5386aa02aa405521ca80ca9812a062a411500153e1f280f29039486ca02ca603281d290694814a064a704940094878a41c500c530d140514808a070a7830a010a4105200281fc983f201f2437920bc803c9c3b901b9205c90ce404e4c03903d920ec806c9fc3590159202c90e640664c0990319208c900640fa4e0f4807490da482d200d261d480d4902a40ca4f04a400a4879241c900c930d240524809243890189381120212400921f880f8981e206e2417100713e1d880d8902c486620262601881e89074481a206a270544014487224191009130444004487c203c2781c206c24161203081d09834201424321209080109c3c101c1206090d040504c041038120c080409f8202000243fe20ff007f186fc02fc407e21df00df1c0be033e209f100f80f78c1de00de21af00af1e02f01cf10678813c063c608f000f10fb883dc01dc70db805b880dc43ae01ae302b80cb8825c005c7c3ce01ce206710d380538c04e038e20c7102380438e00701fb107d881ec06ec60bb003b10ed806d8f02d80cd8826c403603d630758035886ac02ac701580e58832c4096031630458005887cc03cc7f81cc06cc4166203301d31834c014c4326209300131c3c601c6206310d180518c046038620c300431e083000310fe883f401f461bd00bd101e887740374702e80ce88274403a03da30768036886b402b47c05a039a20cd102680c68c11a001a21f5107a803a8e1b500b5101a88754035460550195104a800a8f0f2807288194434a014a301280e288314408a010a3801407e441f2207901b9182e400e443b201b23f02c80cc88264403203d230748034886a4415200523872403244092218900891802407c441e200e23c3620162203110e880688c0a203222091100880f08e0e1006110d088284008461c100c1102080408f800407f841fc207e01be182f800f843bc20de005e1c33c013c201e10f700770c0dc035c20ae002e1e1ce00ce1027086380238600e01f6107b003b0e1b600b6101b08758035860560196104b000b0fe1e600e61033086980298602601c61063081180218700300fd083e840f40374305d001d0876803687816806684134201a01ea183a801a8435420aa002a1c3940194204a10c500450c01403e420f200721f0d90059080c843a401a4302900c908248402403c4383880188434420a20022187080308408401043c00403f820fc103e00de0c178007821dc106e002e0e19c009c100e087b003b0606c01ac105600160fc3980198204c10c600460c01803e820f4103a00da0e0b4003410ea08350015061940094100a00f20f0720032086904148004830e200620811041080008387e003e040f021b800b8180e0076041b000b03e1980098100c087a003a0606801a81054080a007207064002408220401003e030780038086c002c0780c0074041a02050019018240004043c001c03818006804140202001c0183000100410000003ff).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x16fd056e4e0a61a3a282985f68362260532c611c3082ee27f930d3b0b734bf26127217929be4c24841d0127c986a985ffc15b616db168487fcc18160d3105ed82dac17a60883068a487261aa61793056d85b6c3fe60c0b05ed828ec11660bd29e64c2cb4162a3e889a64c2894110e0c87069d85cec2ef616e70bc389e044ce1274985d58211276931f4906844ad2614d60e6b06058382c3eb60e4b132449526184a0d530f9985e14101a0cb09f24c5ec47b112e49862585d6c4c930bf10698824c4134532498bf88256c16b60e0b0b858392c2f160bf11824c5e242da1204984008d4841d012f89847d89e026f13093b0f9d834ec11760aa704f38ca027b130d5305e982f8c2fb60c0b066d4a6262da209eb06058262a7d13328913c08b184117617c705138e2226513177b047d834ec117608270be38e2263dea088c9444c8c041d1530898b8582d6a4113359105ad4fc262ffe16d515708270a4e130c0b04f54ec263f160adb1ee885e4a461320a105e94f4263fe60a5a9684c2b6c1bb61ff30b8582d2c1a963a089084c302c16d53e098ff982d2c69a13609986888744741334d105f84a82610021ec1056082fc4642216d09a04c5c742ffe0c3d0fee8c0262f26200993888270a7fe30d6b056d834543fea17929df8c20042fe239910b6a838443ed608eb06758302c1c160d0b05458362c129616d105f885e2455e308c10b484cbc61b2a0871066a87e344a02176a9278c34ec2e7608c70f638844241e308bb05134fdc63f62087105f14ddc61002171d05ca87c841aba0df11eb8c5a6c5ae31ff306254d5c62e620b3104d14e5c610021ec104e0828541a7209a29738c5f542e69367185d8834224ce33c010fb24e9c618e60bd29538c354c2fe60a0b0ff98382c15b62db10fed8f54250e3171d06a982f0c17ee17931ca882b6c77631ff30bf94aec669a20df099d8c23241b4923b18740836c41a112db18b8e85ffc14b60adb06618c6c62d7a0b9290d8c7fcc17b53eb186a98296c12b61ff3070582f6c3db60bd30bb182e4a59630e810bd8892c61c620d089c58c354c2ffe17f3050587fcc1c160a5b056d87f6c1986333185c9836cc17a53d3186a985ffc58621ff305a582f6c69a20bd306f88392c1a960e0b0b858256c1bb60cc306d982e4a58630d530bff8312c14b60adb06f88330c172634d106d98232c77a30bd30b85820ea67a30c0b11e8c5eac10893dd184518328c196135d18bc9897462fba0d5c9ce8c5ffc14860c750f61487461aa617ff06258392c1a961ff3070585c2c17b6095b06ed88d4269a317f10612824a414520d089868c354c2ffe0b4b046587fcc2e160a5b056d820ec46a30cc31ea8c2e4c2f26176312a8c38cc17a5395184008318416c20e8090a8c2c8c17a53e518fa58b9461c16099a9b28c200417420a6107404a946184a17ff0594835d43ec20df10b6a8e14612960d0b06754c146184a17ff0594835d43ec21ec306f88ae467c22095a99c8c3574114617929ec8c2d6c15a235918b8585e2a4b230bad04a44e646632217fe94c8c34c41a11319186ba87d845c2222110b6a4da46163216f89348c39ac75230e0b0f6d4aa461aea22909948c5a6c1ab9229190a08c30475823491874585e2c3fe6170b0b4d82f6c16b624209788c35746e231ff30b4d49c4659c21eda9d88c5c8c2f252b1184008282c1c960e810438827c26a230c25059487d845c22321105f8484462faa1f349f08c382c1c952e11861285ffc16521f6106ba82b4264233c1107254884611d63c1187058362a582338110b6d4d0463fe60ada9208c7fcc2d55381186058286a50230e830f594c046144a0b530bbd82bec1a761ebb05c382a9c17ce1f65058e834741cda316092f0c7fc4144a1fc910b087d941cda0847058e87aec134d3ae1856a8ab8612b60e0b047548b861aba1f0304e14b3861c16095a9a70c5f54116924e19c808362271c31ff1051282d4c11f61f870f538279c58c20d89068e87f242fda1f650b59830ca6ac308bb0fc387d9272c31f650412830ca62c30b730619485863fe20a2505a985fb43f920c330fb285b9c1a760b869e30c5fb418652c618f538279c78020b1c9c30c22ec150d2861845d837ea60c308010bf8830941d020d090590838a415a12ba1861287d141bf20e789ed0c384c14a60c010fb3834ec127631a1847087b8412813ea1840085fc414220e1104684ea862fe20d5305e982f6c10761ff30b858216c11960c831850c2a441a1120a184cd8382c3fb52f21851285d9478020e1d1590c5b9c66430d3b055348c8611ce173b06134b48616d20d389a90c5c741aa617ff0bf98e884618121218b8e8354c2ffe0b4b10a08e8863fe61ffd04018e80244431f1d051e834f412a534218b6282162484327011be04e086100234010bf84c08610021fa11a804ff06190609c297e0c7ba43e3137c18b8e8354c7b8208031f608820417a53dc1861285c741aa617ff056187b0c3ffa21c1867982f4a7d83171d06a985ffc10062f809d60c20042fe20c2512a083a043f221fa105688fa041a520d089860c30942e3a0d530bff85fcc14160b0b0ff98382c2e160a5b0fed82e6c708125418bf8825844d023e81068448506184a171d06a985ffc16961f4b046587fcc1c16170b052d8266c10763841938082f4c19e620810f618be063f060d5c9bc0cf204153127818ff8828943e520ca906c448e062ef608fb069d822ec3ece17a714c0cf20412a531818bf8892041aa53e818612838a418a20ad09340c30941a5208910b684ca0678020d1c9140c7e8c15b93c818f8e827f415fa0adc9240c274c1a1138818bf88354c1c120bd29040c30942ffe0cf30b818270a4e030c250bff823cc18861ec29180c7fcc1bd53d0184b0838542da9350184b083a024a031ff3070d4e4061a76177a9480c357462030e811080c2e6c2e160b0a9700c7fcc15b60b929300c34ec12753a01852d82b0a54030c250bc2827e41b493c0185128900416a53401940083a0248031ef306f9830ca50030a0b070587d2c1a11) (ReplayFast.packedGroup 6 0x2795861282fe415c60b9299cac34743eca09a70f5d8211a6b2b0c4505124965615c60c4c9ccacbf6414492995954885ffa632b173b04fd486563fe20b530f9d8de2411760ded047d8279c58c234a906c44b2562fb20a789a4ac5fc4184a0d530bff85c14143e0af306d24bc5618e20ae306f88f8a417252b15840085e841cc20e809e8acac641d012d158b8e85ffc637208991d0c87b0c3e32083d04de835726c2b0cc505e949856184a0bb10462831e2642b0d75048f4885618021ff10f8e836242ef608fb069d822ec14f608870f9d825042f520c6919b487ae418c61eb09ef2c5e0c1ab92de584ee822ca6bcb171d121282af4468929e5840085fc44d021789074087ec415e126e58fed8d5a275cb1ebb04338f20265cb1efb06fd82fec59cb0d3b045d82aec2dce1ea7163082b9c4c093f658b8e85ffc3dba0a430b614ed962e3a0d530bff8f99418f20a790638822f413c608fd06d9885963dba16c29f32c5c74157a1fe89b32c3a2c17161ff3068582f6c12d6356906d24b196100217f10b8e8354c6f8a0abd121287ec41a420ad107458362c3fe60e0b05a585b2c165616ab046d8392c1a1217d906f887b241cf20bb304c68278a754b08010bf8830942e3a0d531fe282af4484a1fb106908fda415a20e8b04c58362c17161ff306058382c1a160b2b0b558236c17b6084b0bd58392c12d617d91ab4837c415e20da5073c87e24108a0cb10ba987b3413c52425840083a043fd2080b060585f2a7f8b17ff053a8df162fe221c50fd88fbe43fe60e8b062585b4415a20af10bc885e2477f20d0890e2c20042fe20c25074085fcc10160a0b048587fcc18160e0b068583a2c18d61eab0fed822ac2da235690bec8369418f20c49117c4cd1618920da491a2c20042e3a17ff074085fcc10160a0b0ff98302c1c160a5b0be587f6c3fd2356904de87b0a448b171d0bff85fcc14160b0b0ff98382c2e16082b052d87f6c173608991ab483574107a09c291c2c20042d360b9b0ff985c2c1d160b0b0b68832441d013e85840085c742ffe2f050b68832441d0222858bf98282c16161ff3070585c2c14b61fdb05cd8d5a445c12f058b8e85ffc1d163a190ff987c0c65212305874082264198216d09a82c7c742d763a050f5d87bf419fa0867056e4b81616960d089b02c904414f1260590d483472740b093b0f9d8de241a7608bb0fb38279c43522c609c02c2004184a1fb105d883a04704217f304948f5e277f3174b0fa58302c1c161eab0f958dbe26bf317f3050587fcc1c160c4b0fa58aec27df30b2b0b558dbe62fb20c78937cc36241bda34a8957cc20e41a760b06917cc2ec470413cf9858583a0259f308010f4d8366c17360c0b068585c2c3d5608ab058583a042fb21fb1063c4cde62d362eb91ebcc7fcc1a622a289abcc284c6d21257984e682f341a7d2979861983464102636789f3cc33f43dfa0adc9b3cc314c4cf30863056e4e9e618021f1d05a985ea43f520c690f5c833e42f462b68943cca3a43d91307985a587d2c3fe60e0b04158282c3e3208010b8e827a45f820d5d1a9483a024b730df105f885ec448d131b98b8e85ffc14fa38e8975cc5fc42d36099b0ff98382c18961f4b139c4f2e62e160b9b06ae4d2e672a22101178c4e2e62e3a0d530bff87ff4100616c2979cc5cc4142a2c68939cc342469a217b106f84cce61bb20e0e919cc20042fe20c250b8e8339415ca1ee506cb836dc14de091f064f82ca43ec21f550bb5823ac3fe60e0b05a58386c1b160d09056885ec47fb30ac90fc64bf661bb20c2e9becc5fc416960e1b068487d241592084c9eecc312c5bb33711178c4d76673b225d9842883a0273b308010fff83244158208c10fd6834326db30cef106c823ba75b316d704ab82d5c7d420e8b06c587fcc1c16169b04758bc64713120d9840085b5415aa3899050a8365462012b59840083094165226590ff983a2c2ed62e110b6885b5415aa0b21056082944704126598bf885c742ffe17f305a585a6c17b60d091ab48b6641b16178b1d0c8382c2e1608eb05ad85b5415aa1ec311ccc7f743d7a0d5c96ccc20042fe22e110b6885e443e920e810560823042daa38510b784ea66142a0e80954cc5ffc42423521056188224758134999148880645e3138998b8e85b5415aa0c1504ca835725e33171d0bff825f418fa0d5c958cc5e441a1133198bf885a6c13360b9b0ff98382c2e160c4b0fa582c2c1a1234d11ca885ec42de13a198bff83a2c2f161ff30b8582f6c16b63768920cc5dac3fe60b4a940cc294415a1301984ec828924033169b04cd82e6c3fe60e0b0b8583a2c3e960b0b1d604f7a61ada26e896f4cf424169535e98ff983a2a4bd31f1d05a98204c142621e9861982b7413ce08bb0bd349ba63fda091c9d74c34ec110e1eb89974c2dec1b0e08f9067c8384c1ae124e99fd48b18271d30d7d06ae4a3a618161eca9874c29441a1120e994c4834d27ed30a750bff4bda610ea17fe9bb4cd5a413852769845d8279a76d316e706194ada610260c3299b4c30043e3a17a9063485ae26ad30c2506a985ffc11e621c098b4c2bb43d91216985128f9a61b8a1f649734cff241865366986d883a024cd328610fc34e9a6152a17b11934c2b5470a20df09e34c34c417e12c698b6a8e14417e12469843885cc470412869860c8396260d31e950740481a63ed20d989fd4c22ec2e8d2fa99d4885e4a6f530a2505a985dec15f60d3b0f5d82e1c154e0be70fb2834741c8a31a986f6830ca43530b5304a98394c156626a98739830ca75530ce9056e4aaa63d7608669954c34ec110d22a987318f2a615061eb29654c228c1ab934a986b6830ca495317f10612834a41c520d089054c5ffc3ede175f06ba8eb024e53171d06a985ffc3ffa080306614f4a62fea0cf49694c228c1c19352984b4822624a530b6305c94e4a610020df105f88fdc444513e2986ed85c2c1a9536298536836224c5317ff1d708270a54530c4b05f84c8a64a020ada9114cd5c41d013c2984368f32258530b1d1590830ca4853)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xd0f056d8238c17252643861283894410609b316218dc0c5b192c43851282d4c3eca0b870bc3834ec2e760e870b7387f9c18660d6d154187fcc54ea0d0f060c8e60c67a216da9cc1c5e4c17260d2305b187acc2df20b0304d8836847a612a8386a985ffc14b60adb0bc982e4c1a460db30f5982c0c1985208386a982f4c17b637038ff989d224e070c2505128354c2ea60a3305228e40c2e4a3f6912b64e40e2fe20c25051287c7416a63c7d1dbe8343c61fa32fd0ff982d2c3f5634d1068489bf41b4a1745056287d94170e0c19069d85fec1c0e0da70b73830cc63fa1f69067487a6415ba0e4304ac4c7f61b423f9d0bc98348c2e4638fc937ec39ac1c161edb117e4cbf615b622fd8bc98383c1a4617230fb48e3f617720ab10bc74c3f6144a0b5304438d3241a7617c51db44edf674fa1ff3056d8cfb42f2627950fda8383c1a461723042787da42f1e0a6d061682ac460513a7d8bf882d2c2d56261506844f1f6184a16d90bff4d1f6144a1f651c3ec2e1c4c022fbc983ec30942ffe16d91ede4bef663420c009bdec289416a61f8704f38cef669ea1f6491dec36846fb93dbd9ade8daf25b7b0b8506844d6f61c0a0a2492dec7fc4170e0847069d87aec2ef609a71c144daf618021ff1051287e64553a0da11cae8df745fba0d85191e82e4c16c608e30fb18343c109e0dc50716830b43eca0b87069d85dec1d0e0e4705e38389c1b1216f5073882fb42df208cd0b5082c6410a9323d8bf887fc4144a0adb168487fcc3f120b4b16c683424776a1f6497eecfda45db937dd86a982f4c17b617db041d87fcc1816170b062582b6c3d5608cb0bc982e4c69a22f2c976ec30941aa617ff1bae8d3445d9a1ff305ed82f4c4b9a0da50735825ac1c160d0b0f6d8356c5c19375d86a985ffc169608cb0ff985c2c14b60adb041d8ccc43d85395d85128354c2ea63f6912b68cfb43fe60b4b0fd58d3441c1e0c450fb48fe742f261723170e85e3c69920c2d11ba4fe762fe20c25051287b6c1bb62d09070585c2c14620e6b06a5836941be21745046487d94699209c505c385ae42f722af8954ec28941aa6216d0ba98807471c208bb0543894747e3a2f69188e4fc762ffe33ed04e187fcc12b60b4b07058d3443db60da1170e85e4a4a3b0a250bff8220c623b0e0f06c78f876188a250c970ec28941aa617ff0691838cc1386095b07078382c188a1f69072582ee414620bf0900ec7ed44ada0da119f687fcc169634d11ef64cfb61aa624f50bff4f7b62fe20c2506a985ffc16961fab147685e4c17260e3304e18256c1ab60e0b06858392c12d60df106d2821e4119209c49476c5fc4184a1edb06ed8b4241c16170b06c5839ac1a960da506f88232460920d0892b6c354c2ffe173306998c02242db17f10ff883094144a0d530bff884b41b0a1f25199687ed47d5a1ff305a582f6c5b1a0bd30fb282e1c1a76177b06c482d241a121f8906d082fc45a120e4b05c98382c1b66095b0f614fab61aa617ff06258296c15b61ec30bc982e4c1b660bd30bed820ec1816170b0f558232c1b422f2d8bf88b9241be20d09130a8f922665b312d0ff982eac15b6179306d08fa345c9208449896c36844299212d86128e8d4165217f10ff883094144a0d531fa687ed41b422ecd0ff982d2c17b62d8d05e987d94170e0d3b0bbd8362416920d0912e6836941cd62b4917d4497361aa617ff0bd987ecc172627110f614bb362fe20c2506a985ffc18960c6b052d82b6c1be20da50f6182e4c1192087906d98a0327e9b17f106128354c1b42214d0ff98312c18d60adb06f883694172608c9043c85ecc5019214d8bf887fc4144a0d5305a582f6c791a0bd30bc78b6343eca0b870423834ec3d76177b04d3836241a3a0b4905f683424109e0d310fb18b42417252d8d9046828926b1b0b59072c82ef41285298d84b583692631b0c4b1ff882fc27d1b35b516fa85e3c791a1ff3062582b6c5f920bf09e46c28941aa60bdb05e9826cc6e1a1f651046c5d141b8a2a7506874dc3616a60b870423834ec3d7616e704d3830cc18da0b1c9286c7fc4144a301106c487f144bc233949706c2e4c1b661ec29306c354c12560bdb1f1a4c8367a121ec29106c9a441b493c0d8bf882b6c5a121ff304988b812501b0c2506a982f4c17b617db1bfac7fcc18160c6b0435827141b4923f58ff98f7d61d160ad096fac2a8c3e6231b492fac354c169608cb0ff985c2c15b6083b0bc982e4c2e463cf4957ac3694172617b304e24f3d63ec60bd2967ac302c149534f586a2830ca49eb0a5b056d8270c61eb0e330bc9483d63e763f7586008378415c2094093baccce414493b75852d8270a56eb09e71a548b18246eb3fb504274f5d63fe20a25049d87cec1a7608bb05c38b1847ceb0d490fb24b9d61386179305c9836cc4aa12a7586a985aac17b60a79047182f4a68eb1ff1051282d4c1a920b45103acc6a412393fb5851285d141b8a3c3506874eed6170e0b4912704ced6104a23b5862287d927b6b1f650722830ca6b6b1f231c9a8fad42f2529b59c5a8dad2636b17930f9c8fad62db60c0b05554dad6184a0d530bff85e4c69aa1edb04e18b2d61c161733073583692716b17f1061285ffc124a0cc90bc98d3542db61edb04e18302c1c16088305458362c2d220cd09c9ac30943ff21f230bc282ce27c6b0bd3171ac30942ffe0c431a104e8d6144a0c4507074c8d618660c6d048e4f0d64f2a0ae31b0282b6a486b0d5306e985b5c2dee27290f9f8256c43aa0e0b04b08285467ab08eb0b6a48f562d7a0d5c9eeac200415b61edb04ed87fcc1c160d0b1a2a4875610020a5b04ad82d6c3fe60e0b0b8585fcc169608eb0bc58c15269ab0d53052d8256c3fe60e0b05ed87b6c76220bd29baac2f6c3fb61ff3070585dac14162c549eaac348415a12d55852d8256c3fe60e0b0bf9823ac58a9215585b4822e27cab0bd310408f7926cab0c750bff499562d360b9b0ff985c2c2ed60b0b162acc08441b134558bf982d2c1b160ceb182ac3a04604224a9056a82c8415a1) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3fcb158a82fa411320e6906ae4f7ae68a60c0096f5c2cf4127a095292f5c34ec4dc539eb84b1826e253d717ff06a1826443d2208f49775c3714144936eb8b8e8354c178617c30f494cbae1002171d06a985ffc15ca16e5053782e7c18be3ce304da4fdae12ae0acd05ab4ddae2e3a22850bff4edae10022b150740829a411313d6b8bff8350c11e9356b85288a1e24ad71ecb0f644e5ae18261f950ba64c5ae2e3a085d121a85b7a5cd70d530bff8282c5a163f0a9535c368c3dfa09529135c5e542e993c6b91c58270a58d717ff04e1824d44e120e5a9435c309415b61edb0ff98382c16960e6b1254836925757176d0b464ceae1aa639f30bff4f6ae1bfa242896d5c2d4c3d4e09e71e30824725357260b17654c6ae2ffe0d430fdd8381c14ce0b5104a18356255570c250f6287bb418e53cab8b518958a59570bed05a682c34123938ab851287da4188a1eb89055c2d4c2fa63de89795c31143ed216b89395c2ba412813b2b851282d4c3f0e1ea704f387d9462c2091c9295c2bf41ca5392b8f8e824ec2d760d3b0f5d87d9c10ce32ca9315c2dcc3fd93a2b8b5987db254571f1d049d85aec1a761ebb0fb38219c7cf20e529415c339c4d960cfd07294ff2e562a1f1897e5c5fc4184a1785150085a8c3f7208c50b9c822c41a1135cb842882ed24b97080104b082b542daa1eb50560823425d97214b06a94db2e46960c249365c7c742f4e0ce71965c2b741ca60e3d05294b32e10da0b15058e82a9c2d4e0d3b0b9d8231c3d8e2e709ba5c2ca419a1274b86a982ccc1c660a0c99a5c210c7495234b85bc8249412f12d4b861287d84165216f09ca5c318c7b41294b8612837e418f1214b952585d4c6c952e4b863687aca6c97171d150585ffa7497088305e94a92e6fe63c0a9925c7f6c17a5224b8400892a443aa0ac10b684912e118a0d089c25c354c1c660b3306864812e2ffe0bdb0fed87fcc1c16176b052d8266c47172ef30f614f62e2ffe17f3050587fcc1c160a5b13728270a43171fdb05cd8fe4a5d17176b04758942c3fe60e0b0b4d82f6c12b63f929645c92a42da2288b1cec85a42511717f1052485e241a193f0b8bff85fcc56160a0a9385c5a541ab93b0b870a8c1a256171ff307058296c3fb6360a9685c382c3fb63ce29285c5ffc2ed608eb0ff98382c17b6095b1b05cd5a43d85260b8bff8fac47d252a0b86ae8b38c641a169a9e05c5c741aa60bd319f687fcc2d362ea306ae85e4c4e2220809bf9c5c742ffe0bdb0fed87fcc1c160a5b056d8266c6ba209c29cf9c5e0c10863ef298f9c3454421216da9f79cd54c17a52ef38b8e85b5447320ad49d79c357417060bd29979c5e2c61121ec29e79cab4c12c230f30ff982d2c495227729879c5ffc2ed60a5b19f68f4047d2527738b8e8354c2ffe169b1d3985b5411d60ceb07058342c12b609db0f6182e4c2f260db30b5e8ba8a74e708010b8e85ffc68120ac106ae85b441b16178b070585c2c11d60b5b056a87af43d8527b3840085fc4184a171d06a985ffc16521f6114e98875413861ec31599890cc3fe617f30fd585a6c17b626590740820246e661fdd1bb88357415aa0b83047582f4c138a2cb49b99c20047322092115284acce2e3a3e330b6a82b543fba1ebd1bb88af4c7d0a1ff306b5834527c67176b0475833ac3fe60e0b068585fcc4cb20d8b04a58d0ce53ca16d09219c5fc419160e8b062585dac2da20bf10b6a85e24186a169095e9c20042e3a17f30b4d83a041aba1fb10fee8a94253a72a090b6a85dac11d61ff307058996475a70d8b13404ab4e2e3a0d530bff8f75443aa179304e187b0c1c6617dd16714834e180a0c249fa9c5ffc15b61edb0ff98382c2d360bdb04ad8814a7aa70cf91d8982c4a6aa7171d0bff82f6c3fb61ff307058296c133622e09b29c7fc43e3a17ff06a185fb42f9237bd0f4c8d63268a70b5904ac87a8416a1285386ae82e0c3d8520538f618fe4e2e3a0d530bff8210c7ca93b9384828289257271f1d1ec982d4a47270a910b684f64e18460a2305294d64e53260bd292c9c341414493993845d8339a5327088304e14c64e19ca0ae50baa4fa4e59c61ec29749c30942e3a0d530bff82f0c2f860dff06c982bcc401134938bf88d34417e20df10698834242f62266305df836fc6ad13b13851282d4c104a0a730739825641a3a332107034e44e144a0b5306e28204c67793e138ff98382c2d36095b1d09c270c3d861f031ef24884e165a08ad0b5f4b04e197e0b2d04ef4904e18e20d789c09c7c7c165a091e9809c5c747bc617fe9ff1c7cfc165a16de9bf1cd78c11bd27e3847182ec413261ef1071c839e27bc70e7d043e835726bc73f230596834fa73c708011684837c4781a0b311b344bb8e162a086d0b9a49b8e154e0b1c9d71c2894168a2dc29971c7fcc17b63ce3842182f4a59c7171d06a98ed8c17a60bdb0fed87fcc1c160adb04cd88f5417253b638b8e8354c2ffe0b8306d98357442c60b9292b1c36b41165396386a985a6c17b62aa290b1cd0442d353e638bf88354c110a1fd89331c5fc4184a174919d84c98e2e3a0d4b10e885c2c2d7a0ddb05c94e18e2e3a0d530bff8312c1c960d4b0ff98382c2e16169b04ad8376c45460b9296d1c20042fe209d106e887bc253470c2b044c4c68e1a3a0b1d05f689be25d47171d06a985a6c17b621229551cf88c17a532a39d918200245470db30bb189744198534a38b8e8354c2ffe0e33059188f5419853f238616838b43ebd372390ca82fb46f113b2387188252416820bf09191c5c741aa61f4b04658382c2e16099b041d8848e42a20d5c9f11c5c742f260b93065185d8c1ab92a2386128331411c62e01153a4b08e10020a250b8e87aa41b520ba9068b838dc151e0b4f0f4e85e7460fa0b89070289c0c6b852dc386b687aca6b870c25051285ffc18720a450b6c8990c477a17f106128289416a609b31ca187d94170e1787069d85cec1d0e16e70ff3830cc1ada2a830ff982d2c74fa34d106848343c3d8a0c1911068e60a72870a2516c6837143fe6) (ReplayFast.packedGroup 6 0x2cb78b8e85ffc2ed608eb067587fcc1c160d0b0b4d8256c13b60d5d18d887b0a666f171d0bff89e9c2ed63e130475494de632a0c869c9bc20042fe20c250b8e8b25c13a20dd1181b87a94194a1ef106258252c3fe60d0b0b4d833ac1b423326981bc368445752037861285ffc2db21f61115d49f5e3e6e3bd797958289257af1f03178d4cf5e2ffe0d43072c82d641c32094292ebc369c2dce0ce713534c75e2fca16d50bb5833ac3fe60d0b0bf982d2c12962b56916bc7fc4144a0b53064282a143ec938d786f88835c17e130d7860c8c5ea41af08010bf8824c4166223b093abc5e9c7902278695abcea5c1be133578ff88289411f61ffb068387e1c3e4e0ca70f538259c78ae3a5706c48995e3f8a36529d2bc7fc4144a0b0904a28d26a78af0a2505a98e01c123a17d304128961c3ed92057851282d4c722617130412839cc3eca091d04a28f06a7b2f1fe306f6835326b2f2fbd12cbc7cec4ed227e694cbc20042fe2087116584fa5e49620e80974bc22ec6d2f0dc7047a8c8ea752f08010bf882fc41a622f3911d84b25e10020c250bff85b645b4e3021198b8aa9c5bce16d5056a82054562f0b2107404cc5e184a09a51ab482f6c10761ff30b8583a2c2ed608cb0b6882b5415220c9118304e85e2fca16d4950bc28941aa60b530bff82c0c11060bd304d98def4700e0c3305d28207417461eb293f3c24ec2d760d3b0f5d87d9c10ce26a696f3c5ffc55ce24a905a587d2c3fe60e0b0bb58296c13363c6a9373c7d9c10ce2c269573c871c15a132e7851287c74127616bb069d87aec3ece08671e4082b741ca617e306098def4700e1fc5130d4cd9e3fe20b5304368e11a5acf174b06844d59e100216d5056a82b0460d13167953385c7242cf36670bff4f99e2ffe3a671b33cb9ac2e063d8a9d33ce54440cd2a67840582c2c1816170b05f582e6c6f4d2467840082fc42daa1ec118c64819e100216d51d8582b526f4f272706ae49e9e1002171d0b6a82b543fca08151d934b69e2ffe3d8b04418354c2ffe0a0b1bb58fc2c1c160b83192549a9e2e5a3c811f234aa9e2e3a0d530bff85dac11d6250b0ff98382c2d360bdb04ad8fc9e13861f0304418ebca4e4f30c70bff4ec9e3d2a2b278b4a8a402664f16d5056a87f944e152d2786a985ffc1bd60bdb05e987bb4108617b49f13cb6ac1b112e27840085fc4184a17ff0f8082204121216d91be34b09e790231469a13c28941bda08250ff185dca604f374b06124809e1c16095b1fa34bf1e678e17fe9be3c5ffc1b4234c71f508cf1e1d16178b0ff985c2c2d360bdb05ad8814a538f0883127d82f4a438f17ff07458362c2f163a190ff98382c2e16169b047582d6c471534c79ab482f6c3fe60e8b1f504c31e2f06169505da4fd1e4f3617fe97a3c7fcc17b6356893a3c3a2c1b16178b0ff98382c2e16169b061582d6c5a293947858e8a51e5a760d1c98a3c394c428f364704a94f91e1ca62e4799238254a6c8f1f1d05a987f8c18263a5a9923c7c7416a61fa305d18d11e15ba17e306194e11e123a0bed06f6836241866347505d18a0424f0f1f1d0bd38339c1ca60953060988a025b0f0871192d4d61e740a2fbc92c3c25143ec939879ef5825143d3131879d2585b0a430f171d0bff8256c1c7616c3155587c0c117a0d5c9143c5fc4169616cb068482ec43d91388785128cc1c7e0e1f649043c26c449753f078ff88289416a60b4506a48b0a2560f2b21058e4cc1e16a60b870423834ec3d7616e704d3830cc1ada0b1c9083c2e6c5d72170b1b03c2c2c72a12607870682fc459ea0a1a9903c2ec41be12207990a85ffa780f2b7505a94b01e147217d89a03c2e8c18da1f0c9c03cffec144928078b5d8aaa415b920078bd18254a7ff7217b0fe28def26ff70abb05fd49fee2ffe0b4b15bd87fcc3e063b749efdc28941bb21f2e9afdc20042fe2171d0bff82b942dca0db7042187b0c14b61ff305a5837ac1a121eed04da4b3ee144a1ed90517493ee2ffe178b178285c2c17060b5b0f614bdee10023fcb158a8f55410312b7b8b8e85ffc16961f4b0ff98382c14b6099b14294a5ee16520af098bdc371411f1217b8ff882d4c11f61ea704f3836246952091c993dc34ec3ecd227b85e585aac3fd20c789a3dcfda4577627bb183d4a1ee77760a24983dc36844a76095b07058392c497527bb9a5d8309277770dd90b9b4aeee18020c250bff836844576087705f085b8412821f3b1a82822ec181e323b057983014681233db04bb48aee184a24bb185d8d2ee2d4a203a925dc30942de20aa504f84c2ee2ffe0c4b07258252c3fe60e0b068585a6c12b60ceb1e354f4ee3fc20876969dc7fc44db60b52929dc5ffc3d8609c3104087c0c14ee0b75043b8812c747708431c404a8ee6eb60952991dc7fc416a608fb0f538279c58c20d1d0636829b455b5203b8612826946ad20bdb16b88b68a77b70d1d04b68a0a267b708a3196d85e4a7bb71ff105a98369c2f4e0d3b045d82a9c11f609e71630834744db7096d07368ab6e78c20d88996dcb0445a5122db86a98374c2dae16f713948b7a469a128db86008d41441b70ce104f0825025eb73c6912dc4dd6e7cf21f1c93adc5c741726179306718b2a246b708010430835841d01355b840082e6c66f2170b04308358479f13e5b8f8e82d4c142608131d2dc2b741b460c32992dc5cc41d01225b861282ca46ca20df09a2dc30043e3a0d19048c89cac15b9205b8b8582c2c6ca12f9b8fb28d6543e5d279b84e187b0c110633aa99cdc20042e3a0d530bff8339415ca0a6f05cf8247c2eaa250b0bb5823ac19d61ff307058342c17b6095b04ed8b9d26937261b0fb24926e184a17ff0b6c8f7544b961ec29f8dc7d8c46112f1b84418a6aa6e3708011fe58ac541bd22304998dc5ffc12ea093e9e8dc20042e3a0ae50f728327c155e16cd057189e5464520c4c9b0dc220c1165261b931582d4a74371fc51b2987d94123a3c1b9d1582d4a58373021140c4d06e3fe20a2505a983524168a26a9048e4ffae2f460c3297f5c5c7476d6)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xd850bc985c8c5db95ec18bf88354c1a12379f07198a6d2cd830b4b1bae87fcc67d95ac19bad92602d58317ff048f823542ed61f6b04758942c3fe60c0b070582d2c17b60a1b06c58256c6ad216d105688270cda820d5f0bf88354c2ffe0843052882f4c1a120a330599838cc1712178927208243479021f1f0bd3821b411765940b6a0c3094180a1fcd1df8555062fe20a490bc483032f28327ff058f565063fe208fb1f13525062ffe1fbd2a0082c7cf302091f05be8357c9c8317f1061282894165248410faa85dac11d60ceb0ff98382c1a160b4b06c58252c2da20ad10528834242f120bf10fe7837e47f3e0aaea420c5fc43fe20b5305e6827343e3e0c9f04368bb3c4f0e08bb0f538279c123a08ed05f6837b41b120c3305c4828cc6f3e0d090ba58232c1816170b05f5820ec65d57981860082dd4477e7c80a4c0ca0ace9020953069195a04184a1f1d06fc82abced030a13133c55a0691021ff3062582fc414626281064f8f0a4ec021f1eb140c7c7485030c13133c5f20611f61ea704f38a51c58c1748186738a0ac12a67d01278085b9c12da25eaa440c5fc4144a0b4b06f587f3cea020d093780c2e247c394f018ff89f4042dce0be7069d87aec154e0afb058e834741b12086d05f69b402fa0332471b239b4063e3e1ecd064f5d40616a60a511bcf836d4176a0a33047682bb41b060d1d064f82a9c1a7616e7060b8d09c186576018fff83a2c18960c1b0f8d85b441be2080d1445831c43f5a0aaf05198218c4bd16c01930f8394447ea0deaaa00c30943faa0b293c00c9ffc144a680186ec87f3a90030c250bff8301416fa339aa000c2d4c3d4e09e7191a4dffe41b60c0093ffc5d441b42239f0fe78d5a4184a0a250b8c885fc199a3b7f052a822b41c5a381306af8327c180a20bf10cf87fcc4bea0c4b0fde837c418e20aaf0fb4831141b8a0c190fb2899a415313b7f8bff8247c5ede1f5505be823ac1abe0e0b04968362c4726233890bfc5ffc6e7e0d5f1e3f8247c6cbe0b7d10cf8906411a93c7f860085fc4417e1ff3074587bac15a216d1052882a441a12174b060582fac5b7e23bf845d87cec6ebd2dbf8ff8828941aa60b530bff823ec3f0e09e71a5f82f4c146608830619828d4104a09ad1ecf87d92697f0d5304d985d4c700e30bf84768cbaa417f0c2505a583014433d373f8bff87c4c473e35691c1f8b8fc1b16178b15af8382c2e1608430fcd82d6c11fa1ec2971fc5fc415a216d1052882a441a120b4b0ff985e6c14b608fd1acf4e0fe1aa60a551b2f8867c1696174b0ff98302c2ed61eeb05f587d5411aa1fbd156f8cbac17a608ed0676826cc193e3807045d89e1c179a1f1e956fc5ffc1a860883051a826b41b5a1f1f04e68327c4f0e08bb06e3823d458c1375f8b7082f8412813b5f8ff985e6a56bf0d530bff83a2c1b16178b0ff98382c2e160bdb0fcd82d6c17a608fd14c94d97e184a345f06028357a54bf0aa70f53834ec117625d6962fc965c7ee9345f8612837e4155e0a250fe7837647f3f1f690622882ba6f3f0a5105688d7a45a4d2b9f869d824ec7ee9239f949785fc27b3f2dab04a2836226b3f0d530bff8270c6bf63a4a98cfcf01c71c1219f8bf8898bc2fe20c2506a983a2c13160b8b0ff98302c1a160deb05ed827ac12d635691e8f8342415220e35072485eb41b4a0bd304398cbaa7a3f17f106128354c2ffe0a511693836d4110616c9051a87ccc1b49261f8bff8394414860bb4990fc20042fe20ad10b688324415223d149c0fc5fc47d0230a10b684807e53de08989ff7c8d6c3e3234ef044c49fbe3eea28da9df7c24ec3e7616bb069d822ec3d761f6704f38219c55dd29ef840085c742da2371b17f58bdec1982089d0bb44abbe6eb62a2b04a98c91c6c8e33569a77c20041be20bf10b9085b041d0120ef8b87829bc70ed2f6f8400830942e3a17ff1b378339415ca0a6f0b6a85dac3fe60bdb1ab485b641aa617ff12bb898a26cdf08010b8e87ffc70ee1ea904d4836a417521717071b834dc2e1e1f0f05478293c129e174f056787a742f3a27750612828942ffe370f0b6c8a23c5e9e0bf316978c8bc1c1e0df9068787da4188a0c19105789e042ef608fb069d822ec3df617a71bc0482be144a0c1906e287d94170e1f87069d822ec1b4e0dfb1bc04b4be2fe20c2504d28d5a4525f0bdb041d87fcc2e160e8b0465898be2da20ad11517c2a4461d1322f861282ca42ffe0d431a6785f942f1e172d176789e045d2e2fcf8bd38339c7902095313c38394c3f460ba3042782d8c4bd239cf8687831c4639f0df11b658fb3e48220c4a9767c5dec11f60afb069d822ec3d761f670bd382f9c4d4d34cf86a985ffc2daa3f090bb58942c110632e297a7c3094144a17ff04e782bcc7c9e0c290fd2831944f0234c90fbd85cec180a09871c274f93e184a0a2512478219414ca3c011a6487b9c2e760987106982ca4709f1f99061c89e3c6fba2a23068783064531d278f86a985ffc2ea6088312b68b87443923f091d0c820d42da1298f86a98df745dba328f05c982d8c1b6616f904d88c142651f17f10b6d8b42418161f8911e84923e184a0c0516114a23e184a0a250bff87be41cca3d0e9b87c3094144a17ff0b548e43c3df23d0f84b28964c139e0af316114e43e184a17ff11fb87dcc11e60af3059285a946ad209cf05ed85f6c3fe60c0b0bb587aac19b616d5056a85f942f1e172d054a8213c13c6394b053c8343a47ef0c251f7b8273c5f7a1f3b045d8301413ce3c0116114fbde144a0bf306a985ffc5f7a093b0b5d8965c1a761ebb0bc787bec110e08670bf28f2042daa176b067587fcc1a160b4b05ed8252c69a239771f84895de6696250a9cbbc3094144a0ca5070782fc414620d311d3e87da477ae0c45068782a642ef2347c9a3bc203470221f6a9c3bc30942ffe3937055b85b64576d2fb786ec82f3a6f6f16d10568832444bb12bb7861287d84165235b70b528ccda6b6f080113d385dac11d60ceb0ff98382c1a1617f306c58252c5c2216d106f8832446f91) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x32e522305a5c6144a17ff06ba8b25c3ec22ae705c782e44dec24e7184ec99ac2ece30c250bff8220c2f0a3caabd38cf6ac3e395a71860994682d4e30a250f9d822ec633e38e104128f5d2f8e33a571c70571c61c4a0a78b638c200415aa176b0fb587fcc181617f3070d8286c189a1f7104388ea641c194071849d87cec2d760d3b045d87aec3ece09e704338f204b76309531f2d8394a976317ff073a8e85aa76352d11c0258ec61be23ecf073c5f6c612960bf0aed8c5cb4125a0bbf3b68832faab630e790b9087fa28b632ce318685e6c618021f1d0674823a4f7c171b1861982b7416da0a631e545fac62f820bb8af58d2a843ec96eb1864c826641cb176b195ab8e144a72166b185128371450d17ab1986b82892b563080106009b2c412820c21048c83a0415f2173110435b2c610020d4137a883a0410e224baa258c3094180a0dceac58c2a0c75c568b1860082a842d4216f8a858c289416a643313398833e410260c3307228d32474f16731851282d4c174a17c505e2830cc1ae217a31d74825ea86630a25057c823e43f26085305d282a644a6e1eb8a298cced41865793195c982ffab2630ad5103389c2a92630c010f8e87f045bd60894a098c20042e3a17ff063a8ba2c96a23e67159382b528c6316b10b8a85a32b4630b173a6882e3a94630d530bc982e4c4eb617231f8d5f0c6e862171d05858a9c4797174318b8e85fcc16161ff30b858296c15b60b9b05c985e4c694617dd1c585ff46100217ff065585dac14b6175b056d85b5415aa53910f6185e4c681239710b5a87ad462ce0e80aee8c30942ffe0af3116d89ca414b60e5b04ad87fcc18160e0b0bf98236c3eb60e4b0f6d8e544172639290bc95db4610027d91296883a0410e20d9506268386cc6a2091aa968c5cc4142a0e0d13038f82418356cd18553893c42d4d74d18fea96e42a9a30ddb19c8593461002176b0fb587fcc181617f3050d83a042e620a1506065fd461a620bad06065bd46146208e906dc5dd461832575185128371419f1475185b8820a2f6a30ce90431836e2d6a3173b047352d462ffe0c75174594e42c6a31ff306058312c2e966510b6a8c3094134a356905ed87f6c10761ff3070585c2c18960a0b15888232c89214151a52885ffafca30a2506828d61c790208670f5d85aec5f794651851282ff41a0a0e52b528cd3447fdd4a51843a8fd1ae4a30a5b04ad87fcc1c160b4b072599442d8a3173116849fe44d0a15451843682cb4162a088d10788b182d0a3171d0bc98228c2e460d5d16718d822ff23169b04cd87fcc1c160c4b0fa58e822cf230ce7235051e467bb63c811ac356e462ffe0e7517b752e461896176b123354e462ffe0c750f4a82b52fb2317f3050587fcc1c160c4b0fa599442cb2308010bf885ffc198622db052d8256c3fe60e0b0bf982d2c1c967c90b748c20042fe20c2504d28d5a417b61fdb041d87fcc1c16170b06258282c11967c9185f8952441be16c918ff882d4c125a31a2aa48c5cc41a6223b0a248ca65c1be178919c558243ab1230d532d88929842f263e230f9182f4c72c61fdb041d87fcc1c16170b06258282c119638d6ad88d2c4418496b118bf085dba96230adb06ed8f0343fe6170b051485fcc1a9639e2a688cb01c1cf17511b2888237aaa235f211bff5944669a22f5aa288c7fc416a608fb0f5389e042d5a1ead050e584462e3a0d530bff82b6c3db61ff3070585a6c17b6095b1f9387b0ab4232bd70bff5a8466a42349110908d94480216211856d8b424f8231ff30bf98d942d8230b4b0fa58232c3fe60e0b0b858296c1336083b1029520462d360bdb1fc954046117647e0b008c20e4715540118bf882b447d021f9106849f9844d023013102451f8613ce5be0bdf0ca01c12815be19e009f202d7c30e8b1a4887fcc2d363012b1f0c7d2c9bc22120bef0c2a9cbbc30d3b36f0c24ec98414de197288c04aebc35ee113c055786144a0d590bd287d62f3c30a5104288e082d3c31f1d0bd38339c5056375b0509899e412a55ee1847d9bb8611764ee18f9d93082edc30bfd06ea55b861002171d0bff955848ac216d1056896d8414a208513f308c6e4d1c217831fc983574448a095b07408382c18563528b470c20042ffe1ec31f858256c1d020e0b06608a68adec30e070483834ec2e760aa70fbd87b9c728d5b6185ed85f6c3fb61ff306058382c1396082b0be58282c133631b9100f555861d162f4713a35158615a217f11f4087e44fcc231b9183c881244d020d08bf30c20042fe2099b05cd8382c2e161f4b0585834244d020e80b530c2dd4fe414a618b4d8266c17361ff3070585c2c18961f4b05858e35ae8c30dd9049755186100245a10b8e511861532786186ec8243ab0c31f1d05a987e8c174621e8a830c7fc411f61ea71ded82c72bf431f1d05a982f1c1c4e0da70b7385bd415ba364705a68368c635173a185a98254c1ca60ba313545f6863fe20b5306f682fb418660d8905d18eb8a8b430ce5057285b943dca0d0105ce97082a343093b0f9d85aec72560d3b045d87aec3ece09e704338851a8d43086d158389a9ab543086d058a87c3295430a2505a9827cc2de60c32a150c5ffc3ebe0b7d0b5f5b28673260e52a650c2f343d9a08deaa50cd91c2dce0de7069d82aec2d8e0ac71a705c2865f9e278704e68213a814337c905785fc8698425f218f9d8de24117608fb04f38b4ec58c147218bf8830941aa617ff1bcf9c4846bf608430f618296c1ab60b5b0ff98342c2e160deb04b585e2c136a16d104398cd12e2430d530bff82f4c17b61ff307458296c2da23aa104e15588617821eb0b310c382c1c7546218f8f831c47a355a2190cf88e7c16961ff307458296c2da20a911acf5708660327420b610de004163d4c219baf83002e8430c25051285ffc92820b293ca087f54d5820b751eed9f20411760ce72d608357c15e60c0536009f7041cb60b5b060585c2c1516178b0b6887f3cde021690bee0c5ffc13861ec305818210c59961f1f0be699b04bd820b890698894345a12) (ReplayFast.packedGroup 6 0xbdb1ab497824127e3f5333c485e4c1be20bf137cc8e8642fba0e3314d550b6616de20ef0fb757366ac121ff30bf982d2c17b635692f04974242ebd58d98bf88354c3e0a3494b86cc7c7416a6341b07398ecac3fda1eb3060983934166a0add0f868369c1a760826b5acc995c14494b59851282d4c10da0ba316d582474765659410619825cc174a3986b2acc7fc4144a0c450fb287f141b8a0d89041c82ac413714159a7f89396491315e598bd38339c54754e598bf8830941aa617ff0b8287c14110a0ab70737827bc2fde16d9059499e64143e0af306028369418d60e6b04b587fcc1c160d0b0bf98392c17163651112d82fc47ed26f99840085b4415a208c11be459e662ffe449905b7835d43ec274d10fb78f76c8fc208bb05238339c184a1f1d1e4091a8412a60e53047782d8ca3320df93b40822baa3330a250f8e8bce413b249313d4c822bc14260c19056e85cf4c6e17a99840087c74c7621fb1063883a0419de17f3060987fcc15ba0e8b111085b443e2254a0a24cc28945f6e5518ac4cc300417827eb0a44cc20042fe20c250bff9746413a20dd105db85bdc17ee27bb0b6c82ca4c6320c0f398c91aa410ed73198bff835d4406d6319861283014cf121ef0ae8cc30948ed20ca50b529f862aa336ee1328cc7e1c3d4e2c61068e9a4663fe20a2505a98c67c71c20b731f3a5f866184a171d06a9830141bf20da137f487f0c1cbe0dff0fd797fc4bd120cbf26108277c983208bb0bd39dba2983308fb0f538279c58c247e1068e9b244135a0a3f047682efc976217e5197899342bfd30dd90b975bfa618021f1d39f4827941bca1f9f05af923a41a3e50093b705cfa63fe20a2534f487bfc18de48e905ef93b8411761f8716308c06471c20dc51f3a5a7a62ffe7ee9235497a242dbe0d7518b55fba691d25ff1261095ba43d5d76e986739bda2add372e91e409fda411f61f87065387a9cc9d172e986d382e9c2f4e0d3b0b9d822ec170e0aa70453823ecc9d309e7068e9b244732a7c710617523a62ffe0d7510e38ad644d024130bfb4c22ec19ce4f68b7b4cf2049ed3095307298218c2f4625e8a3b4c30942e3a0d530bff981a4178617c30f698397c153a1f530b6c82ca41b423f692b0487fcc2fe60b4b2b34837fc5d260d930b6d87b6c18160e0b062d8362c643e0c82ab34d7fc4f4d24c2104ef5e9a6100254690740909a4147e31d72f44832fa84d33ddb23f0822ec19ce46a13b58832faa8d317f115048e64454a216d50fa4823ac1a120e0b1d69581a6184a171d06a985ffccd521ffd040187e7c2db20b292ad492ea4db5216dea5d4c5ffc1aea0ac304ad887541c162a0919ea5b6a6144a09d9353893082ab5317ff1b2887d842fe616df0ff99fc8414b6083f04ba82b0a83530ac1158b5faa62ffe09752d0899b04743256a992548c87acd530da13d5451aa6bfe24c20bd54c30942ffe16d9395452aa6a7220e80b954d9a2497920c2505949d0a4fa5250a91ab482f6c10761ff30b8583a2c189608cb05f89bca41be150a9ac0491ca2c15317f10bff8342414ea2680b794c20042fe208c107188ed243ea1472985129b0a4e0921ff304ec82d2cd4e24b492e8495e22fa5308010bf8830942ffe0af333c49624417e20df10460838c4d8521ff305a585a6c1a121f490fa88262c1b160b8b0bc58302c1c160d0b0b8585eac3db6096b05ad85e4c172626631a5182112d85317ff053a95822e8530c01061287c742ffe09e505f282d7c15e66c5133c48227c17e2323b0518822ec144e0a8d04468348c10da17930b8f825d4c2214bc98400830942ffe51c905af82ca4b9920af30fcc9f0c4cf125891074082fc41be2638906d887ec4d29151c9861285ffc16525cc9276482bcced914ec9ac0490322ed9308011ab49b54417b61fdb0fdf87fcc1c16372306258282cd09237c906f8573261002169b04cd82e6cff221ff3070585c2c1d160c4b0fa582c2c1be2534907405032610020a25382483a04fa920e4b33c48382c1b1609d935388214490914b498bff835d4af1153498bf8836c4b5120d08bea4c200417e20df10438824841b621fb1292496244c7126949a0a487fcc1d161f8b2d44832c2829317f106128354c16961fab068487e24b5120d8b05c58382c1a161edb04b58abd2a49317f1051287efc18de09d91b9183714d0921ff305a583424171225bd17cd5a1261d164849970895e22e0930a250bff85fccf8621ff32b04827641aea6a712bc4d308417bd678986258352c64c61ff30b858376c2f263863175158e262e3a4d8906a58c98c2e1654d0a6c4c5fc42e3a0bf106f8834c41b620d0905a587fcc15b63b0905c9835742d7a30d0af44cc8ec18c608bb0bd38339c53016689861282ca4c5117a898b9983692b51308010bf885e241c6237c90fa858a2618021f1d0bff8c064ee1209e506f2829d4ac121ff30bf982d2c17b635692f0485c7c8fc208bb0ba39db841a3e29952e845dc26b01217ff2ff89308414ea56090ff985fcc16960bdb1ab4978249a125d0993d98c2ec56ad4d098f8e85d7c7bb647e11e40822ec19ce0e5304a98218c15ba17bd31b887da4185d5e0986a985ffc643e29c71d0c55826100217f107458312c2da20ad105f8837c42f1208c1049087d2470415c0986258392c3fe60e0b05a58362c643d440984319e0262f463446ac04c5ffc14ea0e511a4882b42a0130bfd05a385d1c59ca1f46aff8c5aec75ca3a04a7f8c3004184a1f1d0bff85ea43f5208690634824dc111e1f4f0b67836042f02175d0b6c82ca4fae20c25051285ffc1b426b713db88373c15e609d9387882e941c8a0a451c70822ec1bf60d87069385d9c15321ed531788313c5e2a3d53058758bc63fe20b531bd48362417da0d1d0553834ec1c0e16e7072c830cc1b923b130fa65c3c6144a4f7104438d3241a761fc504128c6aa9ee31eb919b48348c146262110bc95edc617fa437131b85adc6131e08112d18940441b756371997282a6286e3786105125f5c6184a0a250b52912c41bf20b0f34b88263c17fa))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x71e50fd4821a4126e088f0fa785b641b425814bc0ad22e460415815b23282e3ca02a42c536dc54056dec267e52a628871c5bce47b905c897d14a7ca55e0b3f2c7f84131d47e5861285ffc176e0e6f0fcf85b64fbc953e592548360c4a164744bef2cba2c917275e50ff08347aebcb0c25181092d44eff256653a5c8871c1c527e60b8f2c30942e3a0d530bff90314a9ca1ffd04018374c2dee16d9056190d1414b60b5b0b6f87fcc2e160b750bf982d2c2f16083f125483684a87154e5861285ffc2db27da51e9d83684d6c948e58b4d88e143fe608511efa50396ceca1ff307458296c15a27405042888e12cecb17f30b4d950e441127404b5b2dcd943fc20b6eb9b2c5ffcacca2fc7265c9f5961002171d0bff82b4410a20a513f309b9943fe60a5b0f618fe4c2f06083b06ae85c2c42ce08cb2a325b996100217f305a595192accb0801061285ffc19e609a51ab48b9ac17b6083b0ff985c2c1d1608cb3632c2b4410a20a512a32d82a41d01646586128b69cbf4a09a51ab482f6c10761ff30b8583a2c1196321eafd2c354c2ffe41b9125482d2c119627fb0ff985c2c14b6083b1ac95ce961b960aab10aa58e962ffe0a43062c5f69614aa0da1040085fc4144a171d0bff9d344d94a09d106e882f441c120e0104828d1ec5d1616d5056a85a541aba169b04cd87fcc1c160d6b060d8296c3fb60d151ab48270c3d86274b1d1d5b2962fe20c2505128354c2ffe42c50b8287c14110a0c09066982414b44a0af30b5282694143e3f750400824ec3e7616bb20388965c1a7608bb0f5d822bc11de1f6704f38219c7902095307298348c16c636471b6c85dac3ed608eb0ff98302c1c1617f30b558286c11360d8b073c85b4415a209211cec83a02b44b0c25051285c742ffe47b904ec9f714143e3f75049d834ec180e53c50ff985a6ceff208eb06758382c1a160d8b04ad8276c13861ec3058185e0c1aba17dd0bc982f3c154a16d10f8887da4188a1798a9e2c3094a18a0aa53fe85f7167eea0a250b8e85ffc12760b3b0f9d85aec4b2e0d3b0b9d822ec3d7608ef0fb38229c13ce08671e408254c1ca6364706778b5544caa1ec304ec85e0c1aba16dd197382f3a858b54c523dc8871cbe8a24a9174591d12a98b0c2504d28d5a417b61fdb0ff98382c141650c5874585dac8e8940c5851282414b6895f4585a587d2c3fe60e0b0bb58266ceff147458b6a9cc1415a95b459fba87cec11763019328c54d161bb20d2eb1a2c2bcc17bd43458b8e8354c2ffe1ffd040185bdc15860a5b04ad82d6c43aa1ff3070585c2c12c20b4b047585e2c449616d4b722c30942ffe0af31e7955916184a1f8512c851916184a1ec50b7687b22d48b0c250b8e8354c2ffe0bc30be187b4c13a60bf70b678397c153a1f530b6c946143df20aa50b52829d41b427d850b49837fc3e3a0b531fba824ec3e7616bb069d822ec3d761f6704f38219c7902095322048394afb0b17ff056d85b6c3db61ff306058382c2fe60b4b062d8362c12b6321f1fe0546161b420c251dc991414ca0a7c8504d2834943e4a24a9143582d2c3e960d930ff98382c1bfe176b050591c12f90b17ff378285fcc14161ff3070583a2c2ed6085b052d87d2c2da20ad1056a97c143d6a0c83056157c16545e17f0b782d44141bfe43050705823ac8e0b16d5040092aa4142a2c5f065f5cc16100216d120d482b42860b080106c587d2c15a2085107408b06cc15165058ff08277a8a0b17ff0fda825d41aea0a3f3f908277aa20b0c250bff82bcc1b261edb04ed8382c1a160d8b04ad833ac49357a059ade9f012b40b0d5317e594812940b088f261082dbaa40b16e305e95881618d67c112eec5f01682b21fb506d097fe2980b1fe31ff55d0162e3a3a130bff590162fe20c2506a985ffc1b4a08c506628342417a617ad1b0d5ffe691723650affcc30942ffe16d92bfc5dfe6b262171cabfcc20042fe275f904e8837441c1216f705fb89eec45760877125d82dd41c962027053b5d7e6184a171d06a985ffceaf2527905e185f0c13a616cf072f82ca4d9f20af30b52837fcac121ff30bf982d2cca7209df05ba828fcb8120bf106f88a65c17fa5cb905df5b3e6184a50f90bf987fcc15b656090b49837e41bfe1faf3ebc82892a1f30a252dbc8277c16ea0a3f2a1c85cbc1b160e0b0f6d85a4cf8720dfeadbcc3094144a65390602837e41bfe1faf3ebcc2764baf361b90b975b5e673a20e511ec85d5e6184a171d06a985ffc3ffa080306e987d3c3f3e0ac305948296c16b61ff30b8585fcc1696178b321c8c87c2d4a0c0506fc9d6e444963f08a93cc3094b0f20e6f0594951e42d4a356910d895822a8f341b90b8f82dd491d20d1eac3cc3094a5720aa50b5283094180a0df921dc8223c143e4fb984578289413b261b905e751ee62ffe17f3058587fcc2e16176b052d82e6c78d543b9a474906e4eb726db984c782dd4171d75b9b4dc82dd4127e09af167d986e4145d69b98f5782f7c185e399530dccfe7c144941b986a985ffc5b4e4ab90ff983a2c14b6321f04e18232c4ff608831de852ae616960bdb2f0454ae6184a4f39044782ca4e0715cb9a610969c454554cb9b608892a2e973171d1ab38819c15aa16d10b4a8bc441d1548b98bf98282c16163f0b0ff98382c2e160a5b10c553ce6100217f1061282ca4bbb246390fea82dd4e0720c0905b7994e42fe61ff3064583a2c189616d1157882fc2ca730801309c8362c1c1608eb0b6a94e4454120e80b09cc20042da20ad11ab38214419d60e81068582304fb614639beec908e485b25cd910908d2446a42381f1054508e6b8727038be1cc7b64e8715c39851282764179e74399df793082a87337b70400590e612b60b5b070585c2c1c96178b34ec5c0e62fe256090ff982d2c17b635693dec82d6c6492170b068485e2c50317bd98bff920443d856bd98bf88256c64920e0b06848392c640d7dd9ac6c9c762bbb30c6b0735825ac3fe60e0b068585fcc1c960b8b34ecc37c4df320bf0b8ecc5c741aa656090ff985fcc1696) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xe810658824842de14bcd861285ffc15e60b7d23dc9d344c9295dcd861285c741aa617ff230687e742ffa1f4f05f787e7c18fe0c9d04ce8234c2da6083f0b8c91b343dfe0c0505be87f34bba146cd851287c4c17e6259322ba87cfc179a43450fde91332f99b0a5b05ad87fcc2e1617f305a585e2c758144cd851287e6413b27c4d06e283064ccea0d2f045d8be24c3715f4d840083094ac12620539289f6443fe638b905a582cac1bd617eb046d82f6c114a34931f318378c14960e4b06058382c15160dcb05558286c11361f5b06c582b442da24a4d2d269193459162a09072a8d72c1d01464d8f518f4a41a715a4d84008330416d14a4dbb688df643d460d3113408b482f89b0c250bd7837e4ac121ff30bf982d2c17960b2b0b558236cc87238b9059282294ee1a17d90f988e35c6a220a4b07258252c17220c0b07058342c1b160ceb06979d634db1a0d7905d89b552db1b080106908f992eb1b09e30f4692634171a1f5506fa8a824e749498d8ff88289416a66d0d330687d9c11ce0ce705738348c1a76173b045d82aec12f6177b0b7d85fec1c0e0a670b7387f9c3f0e0bfb13c09a2343f8a082506c4830cc1d063ae2b446c30043fe20a250fb282514dd620d89054c8d94c2d424750bb86c2004861a09e33288831c41c96294b113d8382c1a420d8b170850c36c7620a790fd88f992da1b08010f988e35c6a220a4b07258302c1c160d8b33068348c12a60c53049682d8c1b7e37d9120989a041a422424b306d4b44e749460d851285c741aa6787505e185f0c3f8608230b678207c1cbe0e7f0b7f82a743ea60ad3051f9b1d41bfe0bf31ade915d4197e0bcd37fa87ebcd8aa65f4b7fac2004184a1fff06fc94ec4ac1276d129688d7e4c7621ff307408231415d60deb064d827b4d06a08510f4a836d2cbeb0a250f8e92bd43f4a0c65065489e046992177b047d834ec11760a7b0f9d85e9ccf6a3c81233a8d16c1a32267905dc52bd63fe20a2505a9975d4177e76d1054a9b1c43f7a5375045d823ec3ff60d070fc38279c1b8a0c1930dc87d943d320e45052299ac412b20c3306c4835441b920a732dbac390c2df279b139badfed41d0d537586fd8306415321f690b97575d6125a506107098f76c11763c812eaa515d62e5a2ecf38da89e0411763ddb33c8545d6144a1f1d05a982e941c8a2979333a539d615ba08632c4c559d63e225634b33ac5e9c8ceb0c010f8e836ec1bf60d87054c85f0419d20811056e8284cd1616c75861285ffc15e60c0505be9f6146dd57875af5a8d5a43fb60e0b04cd8bc64e6c960758400936d42fe17fb5869d87bec15316fb5abda83064ef6b1f69054c55ed610723bd6b3dad5884180147b5976789e02f76b0a99143091442d76b39010f7d52ed612b20b9106c18cbcc5c2143b587298254c628e324712bc536d61a1216910fa482304f0a945b585319f552f36b1ff105a991444c36a6518b8dad14448fc151b586ec9dad2c36b16ad058e506d6926a0c24bf5ac7d84bd6b7635212a5bad63dbe0b75061f5dad6145e0b75061759ad62da20ad1054883244f3c16ab5ab9a8c04c9e6972b59b289b192a56b7c311b2897852856b0c250fde8bc6418a6169b05cd8cde43ece08e70ff985c2c1bf20d3b0b9d8312c1616086f049d83a1c190e5ab0a79acb69c6ca241b8ab9ac5a6c13360b9b0ff98382c2e160e8b0fa582c2cd2696335861282c94114a16a51ab4970d43fb6083b070585c2c141608cb349acd944643d49358bb082014adc151358495834ac3fe60c0b07458202c6ca25438bb1adbf545e3156358622881a2cc6b1f690bcc518d63fe20a250b94822a41b114a358b8e82f7413ba08b8b11ac7c7416a67b513c04570d66cca0c24b61ac2944b9a94c35a0ea9d352e86b169b04cd87fcc1c160e8b0fa59fb52d06b171d06a98300c17a95035854a87d52c06b1ff307058256cf7b15fd58bf99fd52dfab169b04cd9e754173557d58ff8823ec3d4e78d4bdeac22ecb7ab17ff06a18da5a97ab60d5178c85a6c13360b9b0ff98382c2e160e8b0fa582c2c8ba965d586318254a8bab30212b545e7563fe60e0b0b8583a2c3e960b0b3f6a58756573e1f66a0eaddb545e317ed5925490b52bdab0b751274837529dab6cd5048e5db562d36099b05cd87fcc1c16170b074587d2c161624a9181090b5615a27cd5960d9735610a27e60b66adad641b114cd586d095182e9ab781539b2553562dae0bd717135135616de7364bc6acd8a4123958d584a185d62d1ab1fff056f85cfc145a09beb06ad91945b4e3020bfaac7d2c49524304b7aac7fc411f61ffb068387e1c3e4e1ea704b39e9541b114b55b1aa87f34139a1fbeb1aac2f7c1b9a08debeaac2a0c5c955d5586738394adaab1fb13732535562e3a082b061587fcc1c16169b04ad89ca41ab949558400979542fe15155840085fc43f6a73652f2ac27441ba20a7705788ae4482a1665596d38ac54c8c97a559d0d82892b4ab356134f05a956144a0d050502831baa4ab36513ec2589561652425597e3922e46ca27d64b62ad7fa414494c55ac2a8309416523651207251156562a56a8bc2aca5ec184958558bf982c2c3fe6170b052d82e6ce80940559254829d4fb095f95851285ffc8c2a1f7305f9829d4ab29479584009b1441d025cc931c452e5618320a993aca962641772081105189a2c45a122528bacad64543e3955958b8e8354cb52a0bc30be187b4c13a60bf7054e87d4c1bfe1693056d87fcc16960c250bff85b6449520da13ec256a56100217f1061285ffc9e2a09d106e8838242dee0c0f0b6c9d256184a0b29318c59256184a17ff060282ca4da824d1528628d0243d8609c30ff98b2dc2d362ef2a78ac30942e3a0d530bff994543ffa080306e987bfc11860a5b0ff985fcc169616d9125493456184a0c051b28990e2ca2b0c250bff85b64d2295915871e8358ad22b0c253f0a8287c16520c05310296362fc2b0da139b257856184a0c053e1895824c8721ff33dec5185618020c250f8e85ffc2ea27a0535228fda48fca) (ReplayFast.packedGroup 6 0xa553dbe97bf4155e7ffd0512828149dc208bb04f38f00489fa5518bffec354c70260e2d064f897d4f3fa0bd305ed85f6c3fb61ff306058382c18960adb0be587aac3e560b930bc98f98c1b421f99040c8bcb2f3fb17f10bff85c8c2f2616db06058286cfea262bd068457bf62f7268fd2d7e82c7cd4c20b2d07169c2f4193d5afd8bf8830942ffe097504418b1accd82256d04e182a441ab60d09068582314531944fd8fda82dd4f28158fd8fda95462d1fb17f106a982f4c17b6083b0ff985c2c18960adb046585e4c1b420df117248d9c2f6fb0d530ba983684a6f94b7d9e009cdf6ddc209e6a9bec5ffc14ea4720a1bec3004d162589904a05b5f6fd7a557d369e8215aaafb7e7d32bec2004cf127c312fca8896c6ca24795365e8fc8c8e7a08debf3ec2004144a171d06a985ffc13520da905d4824043d3a179d161187a3c10ca0a6504b2837cc78020d750fb08d3242dce1ee733608f93c3f323bf125c8834ec2e761ff304dd87bec1ace098705ed830e4ab7a0d0f060c9aef42ea6298eb5dec354c17a62e1d070785e4c3ed216db25ca8302c13ea0b6b068a556f61aa617ff1d3e9af64138651bd05e989f2461e951bd86a985d4c544541bdb95e85ffafd7b17ff395e82004144a171d285e87aa413520a8f16118219412ca68bcb95ec29d4a9a952bd91038ce6ac57b0a7514da50af62fe208090bc892cb2d97b17ff06ba9b912e97b0a2506e293b84117609e71e008def2d17b1ef32d9e93082e17b46210557542f610025f9533c49f0c444b60b2d07168d9448f2a0d3f239ec21c4fa520e80ad9ec289416a6093b0f9d834ec11760b8704f38f0047b696d3d8bff835d4a9a9753d84008c64c2e39653d85e9828cc8a61793d8bff9535416fa0c36a49ec20042fe249dd064087b4413a20dd1050485adc2dee0bf7043b918f6e7ba783d06d382e9c2f4e0d3b0b9d822ec188e08270fb385f9c128e0927047d8279c93da603cbc1ecf204825a7fdd04f3822ec4eae603d84bb82f34d7b97fdd8ff88b09c9bba08e70b9d8309c3fce6bdd05e69257412ed6bddafca8f7645a9573dd855387a9cc7bb0d3b045d8369c2dce6ddd86738b09a9bbb17ff06a1900b4584e0ce7045d8371c5f7a08f4a4eec30043fe255ad045d831ec11f61ffb068387e1c198e09c706e38329c3d4e09e7040b8285caf3a1f670473834ec2e76093b072382f1c1c4e0da706438309c8b5a48dcac6ec3094f0da17fea46ed51b48ab970dd860087fc4144a0b530b7a9717418660e6d048e82fb41b1234750fb283714a25a7d5d070c8e5ac153217c104a05f5763e3a0add2fd0962c29abb171d06ae823f476be169aa2aec7fc42ea23d6b272e9257610da6f9d048e82fb4fb420d89059a82ac457554e5d8600828943e3a0b530b7a9717418660e6d0bd183914b13222a93116509763e7e7f9d3e265717696da0e431a1353176184a681d0bff551765e32645d9b8883a2a88bb6c3505685e1762fe20a5b04ad87fcc1c160b4b072597e741a117f9dbc5685b7abf3b093105785be7616a6086d05d1881d2af3b0b533036962742ede0857048f8277c2dbe0b6f20168b09c1b4e0ba70fd3834ec2e760abb06238209c128e09270fe3927b42dea649d06198bef43fe20c2505a985ffc2db2549d0fde8254c15660cb3048e82fb41b1249312c56830ba853b36510678829841742080b1ab58e082a93b7ff92056592763fc60e53057e92db2b13b08010b8e82d4ca43a0ce5057285b943dca0d970537825bc173e0c5f0b4e82e74584e0da705d3834ec2e760c4704138251c124e49ed0f8f82f34823a0c330ff1837b41ca60a53048e87ef41a4609ad1a3b85d52823b0a33061285ffc2db21f61059487d54d842176b073687fcc123a0deb05ed8c2faa43b08010bf8830942ffe481d070885b5c17ae54d5178c85a6c3fe60e8b340ec5b645c21481d861294bb4160a09ef0bf78b09c1b4e0ba7069d85cec188e082704a38249c93da08ef05e697e543f7a2f19072985a6c17360e130ff985c2c115e0e8b062582c2c1bf239513696527b618020b532576830cc80020ba306369ce84fb420a5304fe839343e1a0c8d059a820843e294aed8ff1894accad952ed85a9971b43f7a3c8104fe82bf41b4e0ba70433834ec2e761ebb04138251c124e16bb2eb68bef4a8da586d32b6830ccb0c240012dea831b414a60e4d3ed082cd43e194b6d860087f8c1bda0d4d05a68268410a95d6d840f97e54179a0cbf17de905b2cadb1fe306f68294c123a57d505868b2ac1a9a0a71042a505b6144a17ff06a1827648cda1fe3047a92d6414a5466d8ff882d4c18665bd52c30900041cda0a5305f69c3641b115c6d87298254c3fc6446d2a36c289413b222d6a236cffac16a5786d8b6c9d0d2b0db0c250bff97e54179a1f3f26d6581b63fe20a89070b87adc2f6e09f70ffb9ceb418ed67ad87298254c18261fe32c305aeb6184a4dad0bff5ceb6184a17ff3ed687ef49b597dad85a98394c980a0952a6d6c5b64e9a975ada8d682e6aab5b17a70673966b28b5b17d1041889f5ab35b1f1d34d6cf2041ca6428104a9546b62e1636073fc8506b6100217f1061285c742ffe1fff05a582bac1bd60c9b0b4d9a0d41aba1783065e82ed4136a35cb0528827b41d020d09305483314170a5c34bc56c2f343e7d58ad8bff8350c11ea17d514f5825b4156940ad843b91352fe5b1ff10b7382f9c1a761ebb055382bec7051472d86ba9d352f65b0c250bf98dfd410154b2d8b4887d42e65b3fa938da54cb610020c2505948896c5b0e0bf0b696c30942ffe16d905949a762ca5b0c7112ca514b63fe60c0b06258202c44b5492da09689e02e25b0bfd2e5c544b618020aa104b8504b62ef608fb057d834ec11761ebb0fb385e9c17ce3146bd16c37ac17d61ff3060583a2c10165438b116c250415ba0aa11cb5570b616a6086d050e837b48b6a0c32b216c30942d3637f50f4d560b62fe60b0b0ff985c2c15b60b9b13ad500b6127616bb069d87aec4dcd4fcd8f4a821445c22288906da51f361002))))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xd4b06ba9b4b296670c250b8e8354c2ffe59330b6b85bdc193a099d046985b4c180a1fcd0b6c97742b2670c250bff830143f9a16d906ba82ca43ec26913185d8b68c9799763385f8958ce1be217311c02518ce3fe20c2505a985ffcdba616ad0f5687d5c3eee0a4f0b4f831fc1cfe0d7f05799c0cc19be0b7d0612830143f9a6e44b819c30949dc208bb0f53830148fa60c25059494ad4fba60ccd2ee151f4e60263e5106128301469a27dd32ee182cb4df860b3ebee9c2dd4d56a17deb6e9c3094144a54133b099a44cb0a66853061487e9418ca27810b5482aa46992177b0fbd823ec19f60afb069d85cec11760abb0f5d826ec3df60d670bf38241c130e1f3b0bd38201c17ce7353043b8277c2dbe1e8f048f9aad4180a175f229187ef460266fc3215085a6c1b421ff32b0492d548846775121be8306415720a98b9a9c2004184a171d0bff82df4a4a60a8104d4836a417520e3705a78333c12021e9d0bce830143f9a1f6117a787e6418326d41332987a64976a66b0b329c7da4531e0a33170e92e542f2609f518f95494e184a171d06a99114c14ba1ed305fb82a743ea60c0525f15114eb226791335895614e139e4912b429c2004184a17ff0ba89b44cb7260a81071b8333c3d1e0b7d0bb8830143f9a0b293f3e56e4ef126087704ef8247cf5264783040085fc460260a930b4d8266c17361ff3070585c2c19160e8b062587d2c161624a9355a8d9442da20ad1303a820242f127e61049082bc2f5270c2532498c04c2d36099b05cd87fcc1c16170b0fa582c2c49520c051b2895822c9270c25060290c0af127171d06a985ffc16fa5b13052e82f0c2f860bf70fe685a4c15b61edb1eea87fcc1c1609612fea56c4eb2266b138612830143f9a6cbd3189c20042fe209d106e89cc62da27171d0bff8217418ba16df05be9e44e3f9a4344ac89c7f3490016913bc9e8215a92270c0f06af830dc1bfe1eff05ef8309416527eb4a709c30a4fd697613861285ffc15e60c0f06af830dc1bfe1eff04e782f7c6ad21fdb07058282c13362f19181095992a8270c250bff93b84117608fb0ffd8281c1a0e1f870f538279c4f0263e323f182d3c199e09cf05799dd8a8fc746e32b7190f8c2e5e7762a5f1cdbac15b63bb1292a58f8ee3c60a24a1f1c5c7410ba16d70b7b8e2e414b60b5b0ff985c2c2fe60b4b0bc5892a4a3c571e386228f9a2a3c70c2506028d944c872321f0666820fc16ea79b4ab71c37fc3dfe7762a371c3094144a0d530bff823cc19e60af30592822942d4a09a506078357c186e0dff0f7f970d417a61fdb07058282c1b8a1f65062287a64144a36510f97959d42da177638ff88289416a6216906c282e94188a0a45072287a641b120c3305a4826cc9cc63a350f97820042fe2173728b18220414220e1135f08c09aa2c70c25059487f3cc7c26be106d0900429cc73a350ff88309416a60b2922318303c1abe0c373358830641aa2095907218372414e679b1229185be43f7a7374a231c3094180a7b2d321687f3c602654d50b9b8c04c6ca27364afd1cf5c460256fa3a038930829f470c010ff887c7416a60c850742826dc12826de10b5d8a8ac1a761ebb05098221c10ce79b1133c87ae2ab470c010ff8828943ffe0c41048882c4415ae0c57051b82a5c17e608ad34f0822ec140e5635044b59a8e18d60e6b0ff98382c2fe60e4b3951cd944a65952a38bf885c741aa617ff0bf982d2c15d60deb0b4d82f6c6ca20d0905e9824c4d64657230b6187cf41aba4a3505558302c13160a4b1a1955c8e16b6785d0b8587ec42f166e64b591c5c742ffe0b430f6e8220c9aba41ad05ea832f418e235cb05788c844dcc94523bffc9cd92f247472d0bff5648e144a08fb0fc38279c8c6a5eb0b091c320c2fba39d8bf11d588c2ffd5e23861285ffc12ea0b29279a5588e12ea6654b311c3094165263c2bd11ce7ac18655a239a688373416961ff3056d85e4c17261f63067188c8ad8470dcd1b288896cff225a89175c5108e3e3a0b5306898244ce3614823a15e83a02e0471ff104e4835c2c0470bfd070f5008e3d9a355abfe1c5ffc14ea41b4b7e1c5f346026169b05cd87fcc2e160c4b05858d94417e217312e6454f0e40b60b9ab1e1c30942ffe0af320215770e144a0e1d0bb282872eb870c250bff97b0c11ca17b70b47829bc12de0b9f062f9e10c2db20c05374157b0ef5861ea9069b87c3c151e4842b361c7c4414ea16d0bd61c289499860b050f5b8223c1cde7f210bb29144411761f3b25025330ef1860b9705db87e7c1cbe4342bc61c3094180a68c38b8e8354cd6861ed305eb82fdc153a1f531b7582b6c3fe60b4b061285ffc1b4216d9202a5ad0eaa861e970b5b82fbc86856343bea18200286873c7d23c15f50e1b9a67893e188896c6ca2473caaa1c30942ffe16d9352182c5c126e1f4f23c15c50e2e3a0b4b0fa587fcc1c160a5b056d8266c1726179304518d28c8b620d5cad21d260c86056a4386d082894c48609f738215890e100217f10bff9a10c13a20dd1053a9e154c8870c4b301a8392af0870a250b5495442d08757832421c2894e0877f210bb29810eddc24510a021c5f34df067c311b285be0e2f9a7c3123ca5de0e16520c24abc1c385c1a6e478386129ee0e16525b839fb490952d7070ccd0596838b4cf127c31040085fc4a3060a1107088255c16ae4a310f6d8382c1b16698386d087d4293070a2506b29ac0aa3070801112d8d9448f2a473d1af15ba0e1002171d0fff8239419ca0ae50b728365c2f2e0db70bdb85a3c12de169f04cf85e7c14be588313c0823ec11761f3b26109a20ab10770833441c247c3f9a52bcb841dec0c199a0c2506e682ca4193e47030fda82dd4163e0da12d1051c0e6e464c20bd81c2894d0024302b581d06f4184a0b2913ba942f4caf94303860087fc4184a177105949d80c2fa20c31070b834dc2f6e52b53e188d9448f2a6cbd3f5487ed41aee0c772a28839daec0708010b8e9b5f411ca0ce5057285b943dca095d06cb85a3c1a020b010b4e82e74a57a) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3c8106d099ed4f8e608393bcd9fe6a80b7092d20965fe6e184a17ff0b6c835d49735779b840085fc413a20dd10b7b82fdc84566baaa5cddba6c199a092d060e83094ed365dcd34cd92f542f5e0dbf0638837e41be235f92e045a66e184a171d06a982f0c2f861fc30fd7837e4bb616e9b91c0988d41ca5769b85eb8fdac75b1669b840085fc4184a0a250bff85d44c2560bf3244d828441c2216d705eb85b641aea54d5178c85a6c3fe60e8b06d08234291370c250b8e8354c2ffe59eb0fce87ff410060c030b7b83274133a08d30b6985b641aea55eb21a287ef4da35631b86128269449522de91c5c5b46e184a17710fb082ca4cc3656090ff985fccec36172d049687cfc1b7e532d2e04820fcbe9a17b9212e5d86ebfd61e8d350d5986e184a0df90bd7986e41a5d6a1b8512958243fe617f3240d85ebc18320dc52965959ac10260a13340d87cfca65a5c092fa65a06ef2d60b52a40dc5ee418e2225b2e04820fcad56425caff5c36fce7ba412d24ee83474163a6c912ee6823b4135a7f2d3d16826d42f6a4fcd05c48395414a238210648883a2abd70ccd04e69fe74e5d60dbeacf5c30942e3a0d530bff9beac178617c30fe18208c17ee0d9d0b6c835d4c5d60ccd05e682734197e0bbf3975c9d5c93ba4daab175c30942ee21f610594989acbb6256092fca87fcc3f7a0b4b05e585aac1c36736b0fd790c34118a318105c49edac177e73dd209692774fe5a6c90bdb5c31c4189a36cb06ca87fa2e6d70a2505a9830641b8a52cb2b358384c10260a1305df9db44197e796b97679618412a61f670673834ec117617fb07038299c2dce1ea731e5830caacd70e530fb382b9c1a760abb074382fecaea20cb9054c589ae184a0df92ebc87ebab8d752cb3e39829141c8a08bb047d87fec1a0e09e706c487a64186666b104ac8204c1aa20dc92dba5beae100217f10bff9d6ac13a20dd106ba9ceacd7572d4b1eec98c4ae7570ccd05e68273412ee0b77249e9b6ae4eae4dab845d99462eb570c250bff85b64865545ab86a982d4c186638070519823b474e151abbad6834c4420d41ab86318254cf7aa0ce6b755c30941bf256333fc855aae18021ff1051282d4c5d9e0c6304368254c3ece08e7067382b9c1a76173b045d82aec2ff60e0705838299c2dce0c87061387e1c3d4e0bbb231899564123a08110f4c9ad6414320ca106ac99ac41b120e5906b9820e415620a453d1150cae2ffe0d75261a574ae2d36099b05cd87fcc1c16170b064583a2c18961f4b0585931748c5616d0b095c30942ffe1fff05bf87dfc19ae0cf70b6c835d4d455462b94f2981d2f457522b2d15c5a94bd696a2b86d09d8d4f245722b978c9d352a457560916ec9e48a84570ccd21da5f0ae2e3a0d2f0b978357298570801051285c743ffe1ea906d482ea41a2e1717071b834dc3e1e0a8f05278253c169e174f066782b3c12021e9d04e782fcc8b161fbd068289dd49b9563cb8ff88289416a60b450b5993b529b970c250ba882ca4af1659cb06d096b2ab3970c2505128e8d4fd960df9068783714a5957ecb851282d4c195a20f530ea8254c117609e732659648ab5970a252a6583714999662caa965df32c144962cb85128e8d4f9971f650fc3822ecf8e54ccb8656901c47ee954cba2658343ac99708251ff55132e2ee20e0f05129c92c188a1ff1051282d4c2ffe0d432ea5822ec11f61f8706e38279c102e65190fb2820943f8a0c3306c4835b42f462811047a5752e2fe21ff1051285e9c19ce70a1072985e3c16c60bcd2d3985b9c17ce0d3b0f5d82e1c15f61f650ba287f14c7620a7906c482ec43d560b8906058b59ae4970a25066685cb4125a084f0638837c418961ff30b558e9f418f20b890ba2831143eca34c905c385e1c1a76173b0583839ec1072778bb3da8ef5aaf170a250fd2831941552278106548d3242ef608fb1767834ec11760a7b0b8399ed4f8e608391deb8383a8b170c2505128f1f4be160b25045285a94134a35692e1a82f6c10761ff30b858312c1ad6176b0465834146caa333906d085fc4c9162781176782b442f1e0bcd06f89022c17e1648b8ba882b442fe27f0b3a6885b541be20bf1068a9022e3e922990bf85c333484155f0b8512975cc1a0a36552705833342e5a092d0bc78213c4eea0da106128354c2ffe0a95056a898a42ed608eb06758942c3fe60e0b06858210c16960bdb07358252c17a6173339058d24adc170df906875382e2ee2560abb05c5dd48f21560b861285d4416521f6113ba9082cc016720b86fc8343cc3720e0ea105c5ffc1a860bcd04e685e3c109e2ecf13ab9cf7411760dc704f38205cca327ef3047a5802e184a0d530bff9d3441b1e6d792af9917cc109e3a69054a82b544c52176b04758942c3fe60e0b042187eac1cd6712104e29ea22abe743730427917cee7ba53732f7985e3c5f9e2ecf045d8279c102e7ef399b38383abde71f1d04fa9abcc2dce09e7069d822ec3ece17a734d65abce144a0b5320169cdcc117608fb040b8285cbee60ba70fd385cec15760947049387f1c2dea5c5d0619839b41c8a17a314088383abee73c81161387d9c15ce0d3b055d825ec1c8e0bc7071382fece1b973738bd39b772a6e70b8731ee87e1a86e70a9506388c9a2bae70a250fd2831941cca0d65055489e04195234c90bbd823ec15f60d3b045d87aec14f61efb0fb385c1c2f4e0be713538f204cf6a4272ad39c394c12a62c2705b18f96c739e084ea139dbed41c1d7c73860c999d2b8e708010612828942e3a17ff0fff87c4c15e60b7d3c5987aa413520da905d48345c2e2e0e37069b85c3c3e1e0a4f04a782d3c2e9e0ccf0567824043d3a179d3659830a43f4a0c650732835942d520aa913c08d3242ef61f7b067d85b641aea1f61060287f341a76173b055d99b045e9e6d4104dd87bec1ace090704c38201c97221ff3061c9cd4c17b655bd06875b2ce184a17ff060287f342db217512d215e2ce96660bd705fb830942ffe0c050fe68a1c46dd60adb0f6d8376c3fe60e0b0b8585fcc1b16) (ReplayFast.packedGroup 6 0x1ff30b85828ac16b616991fb28fb049aba16c3055e8220c4c1943678ff88289416a64c213896824ec16761f3b12cb8a8ac1a76173b045d9bd54170e0aa704538279c1612341b10558e582eccf1ecd27135599e3f0e1f270f538f15cdeaa08ed06f682e24b04e37bcb133c7fc4144a171d06a985ffc11f61ffb068387e1c194e1ea704b38279c102e65192b438a85c1b1216c335ac87f143e7a0843048e87d949aba0bd304d6836145bc94ba78f6694cb2e74f0c25042b821dc2dbe177105949969adb4f556122b096d846ad241b4b2d3c3094144a0b532353837e43d5e0dc5060c9148c3f7a66752965822ec1c8a566b04f38ada2cd4f0abd296351a9e1b426f26bd53c5b4415a23e81064882a443f223820b153c5c742ffe580905218394415a20e8b0bc587fcc2e160a2b049582f6c16b6169931d28d5a4157a16c30f6e93572de4f1ff1309398c9c927a73dd1eed82c741a3a3c8104b682fb4825a0d88b193c237ca93a1fbd269395aac3ebd4d27a65095824fb221ff339519e49e1c960e0b06c582b4414a2085137325849e2ebe64650fde906acac4e1f5ea713df644b81272a2ab13d9ad49e760e8b06c587fcc1c160e4b3413924f4f58e412d39ee834743d5e6c910476837b4fe5a0b891c439609e2e8a7e3ab413d3284ea214827845d8339ccba950278f8e9102416a5402793f78215cf78d5fc78bd38339c628e0e5304a993284648e1f5ebde3df944ec16493d046f9f71cbf2a1ecd1acb87d7afb8f1fbd1acb87fc4144a2fbd049d82cec3e760d3b0b9d822ec170e0aa70fb38229c13ce4ec737aa57b1e184a16a5374853b1e16120e531a0d96f6c3ec946c7852a92b1af58f493d07099b284ca314ac78b8c9cb1e3f3240daa963cb8d4630d62c784e6836fc16ee6cdaae63c5fc41aa61f05044285a5c156e088f0737827bc18120cd33fc382dbc2ffe0d7506d09051c13ea0c2505949ad1c888e09cd06779911cdb556b478400830942ff25e89322382734bf2a2f190b4d82e6c3fe6170b074587e2c1896176b0585931742da247cd0560940d2828f0801061285ffc11de0b2905e697e54888e097d178c85fe42d360b9b0ff985c2c1d160c1b0f8d85d6c16164c5d0b6887a8c6bb16447a49e833ba888f5f95178c85a6c17361ff30b8583a2c18960b0b34ec5fe1e1b424f873896833ba9f0f0c252610901c44b2e2a2b0457823bc16c60b290638837e43d9a63b0a1c3c30942ffe0da135dd92a1c2d2e0ab70b87829bc1cde09ef0bf78287c15e64bdb05b785b64aa321fb505ba87dbcf50e4c54ab43c7fc416123a572bea5ea1e184a3013059492392950f0c250bff92c1c1abe09cf061b8303c16be1eff06ff85b642ffe58873e5d5e21e2e3278daac43cfda4d10f1ff1061282894aa324c2105ba824ec3e760b29049f834ec11760b87047d87cbcd67673db06c452c1e10020c250b8e85ffc15e642070540836a417520d17071b82a3c169e0ccf25ed87a3c2db255190fda82dd41b1e77830602828941aa60b5311cf8383c9842093b0f9d834ec11760b8704f395aecca794207861285c741aa617ff20fd82974178617c3041182f5c17ee0e5f054e8367497b609df0b6c8834caa320c250fda82dd4147e0b292b9a99ad41b160e0b0f6d87e643fe20a250bff87a4c2efa4c21049d87cec1a7608bb05c3823ecc3f60d890fe287d94188a7c2ab0fdd38ec2e5d41fb861285c742ffe6cfb042e85b5c2dee1f9f25ed85b7c2db255190fda82dd47172631b041f82d6c6b2266b4b67dc30942ffe737b2dbd99dece1f6091f0b6c85ffc18ea5912b87dd0d0c6026169b0ff983a2c184a17ff0b6c82ca414ea445cb3bdc200411024bdb042b56dee10020c8125ed821dae6f70c250bff829542db20c010f8e9f9ec11ca09e506f282e5c176e48bb0b8f82dd4eb8665190fde822ec2e8e0dd4bf3dc20042fe2467b0440828441c2258fd3f9d519ee100217f10612911ec190209d106e8991ec3faa5519060282ca4f0aa5fa328aa551ee16524954b23dd7eec14ed447b8612954643f6a6fbb39b282ca46026169b0ff99feee1d16445cafddc2dd4aa316fbb8b8e85a74a8c177bbb2328c04c13364fdb24725eeee1b9a449105f85aeee18020c250f8e85ffc1c821ea90bd487ea4162e0937044785a3c3e9e16cf06e792f6c15e6098f2258922ec171e6db93461994643f7a4ebb845d837ec153156bb8bff826cc108674bd1bde8343c2e8a08e3053c916accc4209aabe5dd10ec17bd5cbb8bff9b2ee14ea6a1135f098f84802253c318095e2ee11ca0d1f25ed82d7a91770c250bff85b6412ea0b29355a5fceea9aa3027322e8c04a9e770b4b0fa587fcc1c160e8b05058d944cd696b3b851282e24128a1f650ba283714104a0c6f1c03823b4fc761ff3074599ad46ca20a6105d08202c70420c0b052882ec44ad57e3b8bf882d2c61d22286a71dc2004144a0b8904a287d942e8a0dc5041287ebc700e08ed261d87fcc179616ab2ad88e9f298770e8b056d99ad4853a0992a21dc35d4d9b5783bbf118c6e42d36099b05cd87fcc1c16170b074587d2c16164454a7edc382c3e9624a8abedc200415024c2b0f475ef6e97b64c2aadedc20944c36217aa5edc2954b8e573db8fe288ed2a7b70c4b17a39910a87b7082706138289c1a76173b045d85b9c11ce73a120005e76e3fc63d9707298c9ec1c4d71db840085fc4eb5a0df105d887ec47d2d6edb85a982734179a0a9f044f8f65ca5b60b1d0f8682a9c17462e68a96dc2d4c18da0a6d3f96830cab9b70c63044f5b36e184a17ff0b6c930d2a9b70c250bff85b6497a978db85128381481b60c0f061b837fc3dfe75aaa06dc3094144a17ff0fff99a6c185217650fd2831948cb60b7f0fbf8335c19ee16d906ba92f543ffe1f61332d83334139a09bf2b2d9a56c175e5d2b39155a56e18320e133a6a87ffc3f7a0e53057382aec17f60a990fb4824baacb75a2b06125996ef4560c24a32dc28942d520aa913c0832a46992177b047d82bec5d9e0d3b045d87aec14f61f670b8385e9c17ce))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8010bf887b4413a20dd1048b85bdcd756463d31635773e144a65cf0f688245c1a0a69ceb2e7dc73c4b2669cf04eb9148ad39f5f95249e98b1ae39f09f735d65473e13ae6cdab0e7c7f5c3fee0a25068288e044f025fe9259b55b3e11760d073e8751b3ea3562f18bd67c30941c4a08c5066294a8ae59f17f106128354c1d160ccb0635830eccd6a365105058382c3fb66f4f071282314198a6405068482f4c12660a91049882522de9f17f106128354c2ffe2a0106d282f4c170a084310c383422e69f0a2506ec9f0aac69f0a2536a7827dca68a4e4eb6a7d953c1cee4e4f28da82892ca9f63352f1187ef412a608e70b9d8321c18021ff1180c9393c10626e4f9c5587cda9c9f2781291b5d93e1b420c010ff883094144a1fff3abb824441a220b110b8883a242e2e1797056b82604170217090f8482fccd51e1fb505ba827541cae0b29279d98cd46032239f335a92adc1d16098b05c58225c3fe60c0b068585fcc1476096b33078348ceb1e08bb0bd39a63c5055758f85038341ccd620a9732028361440d1698f8f8e92ddc1aae4ba70bab8384c6c8e0c13054b85b9c15ba6405069d85cf41b0a0c0706cc5aa3e2ee20bfd05a99e03c1aae660f3e0793c3c1b4e17a7069d822ec188e0b470b6382a9c3ece09e7072987f8c18660ab306d19383cf3ce5dc2a787db43c50560e53045d87d9c1a0e0d3b04bd82f1c1c4e16f52e87944b4fa1f4e7105125743e44d65fa0b687c7c746c8e0c130b7382b741a760da3059e834f4168e16c7059382a9c1baa08b504a687db414394e0f85a982acc19660cb4b307d796412a608bb0fb38239c1a0e0d3b0b9d82c1c190e6bf6be07c5d5c3d9a7d91061282ca4a81f4ba73207c5ffc14ea4ab6bc07d17dc4f0e08bb068387a9c13ce67ad0fb38239c15ce0d3b0b9d82aec160e0da7064387d1cc7ee6bf785128225c13b266b1300858fde3e3a0b5305d187e8c18660add06f685e54a5ee0a1ca2fbc2d4cc5ee0da705d385e9c1a76173b045d82d1c154e1f6704a38279c1ca6095339d082e8c143a0c330b8685f8c18aa0dd4a97bc5c341ba962f7851287c7416a609d9044b9fddc17461fa325bb82b7450560e19045d8341c13ce0d59072c835cc18657f77af2c8254c11761f6704738341c1a76173b335882c1c190e6010a5bbc7c74648e1fa30f7382b742e760e1906de8241c1ab17577851282d4c3ffe517705f9827cc2de61eef39be830caa2ef1ff105a995edc190a0a8504c2929da9cef4c210b7082cec2e76087b04838399c16a233d6a53bd808c9842093b059d85aec54560d3b0b9d87aec180e1f6704838219c12a60a2504ec87c74ff6e22210b9e82e642f9d7fb78f8e82b741b7a17bd04ac5dedec08646a8abdbc2ff49842093b0f9d85aec54560d3b045d87aecdb6d63b7861282ca4ff857db78f9d89da4ca6d6db78fb38279c10ce502704a9596deb4aa0a24a2dbc7ed4e8ad79b7845d8279c954169b7a610824ec2d760d3b0f5d82d1c10ce7a7106ea5bade69a27bbaa75bc7ffc15be4bdb067f59ade100217f1049882cc490460d08a55bc312c3fe67926a95bc28941cca492ca15bc30942e3a0d530bff87ff410061f9f064e82674107e1eff057992f6c2efa0cc30b6f9355414b6095b05ba9550c3fe60e0b066685fcc16960e4b35285acdeebce17fea59bc5c74870e1f13291b829741cba46c704ef954dcd4c20a3eaa9bc7f5486cd65378f8e82d4c127616bb1515834ec3d760a13040987d9c10ce0add1535830ca9c6f093b0f9d85aec54560d3b045d87aec3ece09e704338b91aa46f0c250b8e85ffcffae77d704728365c1b6e168f053782e7c2d3a16d9281b97eec440e4cd4a81bc5ffc163e0975266a5ff5e3d52170f054795b9cafb577d7861285ffc2db27bd6a3ebc7d3cf10d7bd7860087c742ffe5cc7294b827941bca0be5066e82e5c176e1f9f24eb87ed4ca3208bb0ba3831d4edc20d1ea4ebd148c3f7a7d57328c822ec2e8e0a2706938339c1baa0e5304a98347c16c62f190b4d87a6c13360b9b0ff98302c1c16170b062585dac12361f4b05859736c10020b53376d8e544a6ae16af07098204c2f460a9f061982a542dce1f55069d82854154e0e81068e821c411da0a4ca9abdbb6c72a234d137555f55e184a74570b8f9536cf0760b29319a9095c153e7657044f83684184a76670417837e42d5e1f6919ab830649d75765786d099ad4473e098b0bc5820bc1816170b051d82d6c904e6266a12bc2d4cf3b64697061282ca4c8ad745785ba9b36c1a3d6457851287f54a9b66335068f93cec1b4266b511cf83a2c13160b8b041787fcc18160d0b059585aac1476096b3acb9765c2d5e0e1306e291944732637bcaecbd599c11760dfb3bda5d65e2fe20c250b74830642d5e0df92b33822ec19ce0e5304a982d8c1a4664050712829e41af217d905d88b6f28d2f43db1a03830cc2dce0d3b0fb399752a52f0c010f8e9a79c2f521fa90434831a4162e09370fa785e042eba72170fda9645c9e2e7e150fde82a6417f60abb0573997529e2f45230fde82a643df609fb06fd82fec1a76173b045d82aec16ce16e70b9387e1c3d4e0ae707299b36c131e0b75102b8243ab22f71170ff19e85c8a457117a29182d4c3f7a0a990f7d82fec1a760abb0b7382b9c400e0c32a30bc7ef415317a178fde8394c15ce37fb054c5c85eca3208bb05bd82a1c1b0e0d47069385dc49bce098f05a998dc43f7a5f9505e6827343f1e0c4f21f39bf9c18660ba33c485bf9e1bda55e70ff183474154e0d3b070387fc410aa1f4d04b88372417920e58a1f3c5b9cfe5a0d3b053689b8a9bcf0bfd31b85d79e12ea783aaaf3c2894102617c5067c5e79e129a0c9506ea5a79e8d8e3f6927735c79e1bba0914a8f3c20042fe209d106e89e152bdcf402318dc5bb9e7c220df0a773d009ce74e56e7aa8c82dd486cd46e7861285c741aa617ff059498cd4ae6a5e233fb39ea9c6ca217f304058282c3fe60c0b07058296c1a560e2b0fed8fd942d323ec1335393572fecf171d0bff83a2c2f16) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa0b04858d7943fe60c0b07058342c18d60c3b396787aac3fb608ab320285f64b8e1b20186d085f8544019201bfc8834c45d71a201980c83094144a17ff0b709308417c2093b059d87cec2d760d3b0b9d822ec3d7617bb060382e1c154e0c670fb3821ec120e0e67047d87fec13ce08673d3894bfc3f6a0b751e3e9cffc18fe083f13c08f004966e0b29335a834142f161eff0b8582bcc16b638b8b9ffc289416a67eff0bb287e9418ca0e65065487ca44f020d9105a887f4c2fbe33d73bdd87a641afe09533e57998d2fdff1ff1051282d4cd5fe16ad0f5685f7c123a77bb05f9835fad5ff0a25257fcf0041c0a4b36a97fd13fc99fe378916308f0046b7a6918a67fc7fc416a616ad0f569770a89ff0a250bb291442b1ff1ff1051282d4c150a09850444820cc13b26b11273b5bdfe2ffe587f0666991fc2efa3013064985a6c3d36099b06cd82e6c3fe60c0b07058342c2e160c8b07458312c18d617cb0f5587d2c11560b0b1a6887e64bcfd617f861283894170a2c94af3fc5fc4184a48bb1b289b1fcf0aa7c7f06d282314cd6e0d090bec85e246d966d8d0fa85f1fe184a0e252a3f5b1fe10021fb105d895192a8ff4d113c2a591fe17fe0b5f04ff9267ab0ff7dbf061489e0411f608bb0f9d9befc60260b5f2bc45befe2d36099b05cd87fcc1c16170b07458312c3e960b0b112d8d944176260a92e645f6fe100217f1061285ffc3f326a3f1809839f42d361e9b04cd8366c17361ff306058382c1a16170b06258332c18d60c1b0bad82b6c18761eab05f582a6c3e9616eb0fed822ac10360b0b1a6892cfc3f620c7105d883a0415ea0d0907189fe443e824f3f06d295d7c3f0a0e4906069117a9e7f0c2506a983894198a0879195182f4c12660992a59fc20042fe20c2506a985ffc3ffe0df10f7885d041d020e210510968fc1c4a0cc5046282f4c1a120931042485f646d960ae30449827b4116664050ba182d0cd06a17b4ad1fd5d7c59f16a3f86129717cd2be0c7105948309493be63df2f7399a8c1b4a783f0b55914b43d55783fb82f9df7c1be21ef105308d9441742090b12128342c529608ab16035df7e10020c4b0ff982f2c2d363ef918dc87fa414020e211d5258f7e184a08c522ef820041be21ef10ba0834c417423820a2efc312c3fe617f31b289c4ba93bf08010bf8830941aa61f310f788312c14960e4b0ff98302c1c160b4b0b6582f2c2d56169b05ed82b2c15560b6b050d828ec1cd631b92d029bd7c1c4a0cc504629217c17a60d093b3882eb42d465645068682b0412296f5f8bf88309480be0d52abafc5fc4184a0d53180985a6c3d36099b0ff98302c1c160c4b063582b6c3d561f4b0fed8369454020b8505e989f8c1a11695f85ff82d7c13fe0bdf110992a7a82bf4d5d06ee82774e5460ba104058242c70420c0b06858211418a21ecb0455895243d9217d906c68ae82b8bf0bff05af827fc17be1fbf071691a7a88bf0d5305e98268c11c60992a42fc7cc49469705f8b8e82af43dc60d78a02fc36945402241305c282f4cdb1a4645068459e7e184a1ef906fc831bc96fa5412a5cfcd5a4bd8e1fdb07058282c6ca17d9faacf82f7abb3f34d11ca8830941bf271daaacfc28942ffe0d751a4c87cbc3db27886a4cfc30942ffe469f13c0823ec2db208bb244f87cec98420bdf06ba9384a8d3f0c250bff94a7c2db24a9fb5308cc6c993d529fbe5d85ffac53f0c250bff8236419b20ad93c6d5327e144a4c210f9d822ec603209e71e0083814d10d489f861282c94114a16a504d28d5a4b86a0bdb0fed820ec3fe60e0b0b858322c18960a0b04658fda4a63f08010bf898cd46ca216d10568981d42f12268120505947e18020a250f8e87ffc1c8217a90fd4831a43e2e0b3706478393c1a9e08cf0f67836042f02776f0fde9dbbcb03e1f1305f983414d83e43713e0fc2a64d76a4e4eb60fc3334115a172d04968263c3f1e46cf06275607e184a17ff06e782bcc97b6301304c785a6c13360b9b0ff98382c2e160e8b062587d2c16165def066682cb41c5a1f8f06279f7be1b426510aef7c2894bdde6c6f07328259469a217ff245d9bf0c6ca20b8f0fc782c5410da0b1d33619b342bddf1fb536dc83684ef7576ef861287be4154a44b10612828943e260bf33877822b4195a092d04c7837e4161e48ef327782f64965d64ef854c87bec1a760e870b73942c291df1fb5366d5c3be144a177104878c064188a5237065487ca44429776fa6b7830942ffe636f06e782bcc97b6098f2f119b6e4975d636f851282fcc1a0a5faf0fda9148a9adf0c250bff83334e4de516f04568263c16521f6106ba948aaa2df0c250bff8373c15e64bdb3e1899e24131e0b2d071687e3c189e5a2312fa83684f775726f861285a94896208ad04c787d8491d16c6f851297ebc3ee60b6505f98f0041b9e16e725ed834ec131e1efb054c87ef491764baeafd7c30942ffe75af06e782bcc97b6098f05129cebcf0c24386a5d7d330c171d73af8512835948a2208bb245d837ec171e461726615d6be184a17ff0f8985b64144a41af04c782ff413b27bb53deb586be14ea62a6a0d7c28942ea209d93deb830a415524b2eab57c30043fe250af060883444162209170b8b8265c2f2e09d732575f2be3e3a0b530bff8350c19660d3d04c1592beeb560c5706129d93c1bf20a972b679a782a15f4f2f180c948da815f17ff06ba93174a8ba54d4a797c9e048a220afb045d87aec2f4e0ce705f39f4ba965f17ff052a835d4a9b61f6123065f4be47023c8128138394a9a5f0aa92f175d4beae6a734eaa97c28941a0a0bfd04a98239c2e760c8737275c4bec81e0df0a897c3414ef6d612f86129d93c1bf255a2af17c2764966d6e2f84ec9731a9c5f57db30e7968bc2f2e17b73a1782892b45f0a253e17831dc18ae0d0511c08e6549c9d7c2f8512910bc18220e173a17c3414470209d92727510be144a5fcf073283594c05e1ed1048b9ff3ac05f51cf23e79ff3e47024e4eafe7c28941a0a7bcf180c9473cd3ce47cf84fb9b36af79f) (ReplayFast.packedGroup 6 0xa8a0dbb0d77843ecdd7618456ba3032ec31fff043faa2841afdc76185a587d2c3fe60e0b06258282ce545eb61bd5883a1c130e0d3b0b9d87d9c174e1ee72dd878d87d1829520d1b0c3095754217fec1b0c375d6741fd61861285ffdcac20d1f0f6f8337c131e08570b6cb648572c21fb52a4e79586184a17ff0b6c835d4a9aa74d4dcb0c20042fe20c250bff8333504c21697055b827bc18120b6f25ed8287c2db20d75049685cb485b20cef047787f544caa2d55059487d847132176b0fb5823ac19d61ff306058382c1a1617f3050d8226c18b60d8b04a593174974e16a5042883a042e629060c130c30942ffe16d96fd0821dc1a3e176f04c785b7c10ae0c250bff82ca5d0c23f231bf187d7c2e5a7d9f057983014c685e861a5cf96e0b50c30c010f9d85e9c12823c81048c919d320c308010b8e85ffc138616d105608e12cc245dfa18bff92f6d1f4216d706ba90d131f4308010bf885d454f42bba10708902bb4f4308010bf8827441ba26baaddd0d947d5742cba175d0c387cfb3daba1bc5db2e86195a0c25059492cbb67430c010ff8830942ffe1fff06208290418220e89048b8265c15ae09d70feb820dded420ccd64d092f6c146e092d0b9685b641aea175706ab8dd543ec23569247472686184a17ff062b822b41c5a0b2d051b85d5c1aae0af30602928c44bea582d06ed85c2c1a968ea186d09badbed430c250bff85b65b5421fb5061285ffd11420a375d50c2bccf705daa1861285ffdd1420e5728e78315c16ea88a1051b82bccc4a9e2a1861283685594216a504d28d5a417b61ff3062582bc359430c255a508303c180a547ada50c289417e60c25051282ca511420d052610901c4a2aa0df9045b7a286913e5e22d450c22b52a41c8a1a79db140311430a250682afc8361430a25705083414ad5de0a1851b8303cc8fdc0a18bdb95abc1abdff21853aadc837e430a250f89b8d033e43086d39d09770b5e430c0537e173c86df864042c790c7fccf59df721848687c7b6e430801061282ca48a4630130b4d8266c17361ff3070585c2c1d161f4b05859cad316430a2506ec8225b66430c710f669277b26430c250592822942d4a35692e1a82f6c3fb6083b0ff98382c2e160c8b06258282c1196531eca90f648419bea34105ba85f7cd66e1fe14c60764877c42176f0b8cac4841c3e0c250602a188362430c25051287c4c1a0a764f0552b0d043fc2b440df10c3094913ebbc10fdabe8858c421ef90402a588441a6647ecb10c289417e64d2f4c60718862e3286218fccbba03f4430a254810b7085f8420bf3323f952746026169b04cd87fcc1c160da1074587d2c69a2445cfe10c28941c0ac4c0ee10c289418521765073289e0411f60afb2a4e822ec3d761fbd05f3ba084c8fe30130b4d87fcc1b427fbaf410d4adcbf8e2ecf046f836843ebed021bec89503b20430c25051287be42ea2e7c10fd28359415522781047d95274180a0df9045d87ef4c8fe7c730f5779f0789820c25051282fcc180a647edde0c5dc5b1820c25426087c4c180a48bb0baf83094144a0b295b6085d943f4a0c650732835944f0244ff0bbd82bec11760d3b0f5d87cec1bf60d870bd382a9c2fce0be72dc1830043e3a1fbd37e18c04cdefe1f5f0b4d82e6c3d5e1ff30b8583a2c18960b0b36118237cb85a4423056e9a2c41a320941047482a636d835b830ff8828942ffe6fc318099bdfc3ebe169b04cd82e6c3d5e086d0ff98382c2e160a05064583a2c18961f4b05859b08c6ca208df62608f0045e420be705f687aec14ea0afb0b6882b441b120b89303a71306732a4b36c260c2894c8fe0d0569a0763062e3298c18fccad103d1830c010f8e87ffc13ca0de506b787a7c1b3e0d1f244f85dc4184a17195a2082ca55682171f05bab6d0416be75c306029bf0c3f7a089f06ea821b42e8e5ed5045d913fbb6830a2505f99ccb4edc1ab41861282ca42ffe0975355a91b9ba6830a2524cfb8d0617e656aed1a0df78499fdc341e0a0be5051a82ed41041fa750616ea4842f6a0c5ffc12ea8d011c5c635062ffe6cbb0512991fc17e60d05285787ed41b4262a6fca0c289417de5cbb070f83414144a0e1f05f9830942dc20be13b27837e49f460caee0a0c3094144a17ff0fb982bcc164a16a55b2082fbc1c3e0d053b276d906144a171d06a99227c10060a030f7f83414ad5e1fb505ba820fc1ca25135052c62906184a0a250b8e85ffc103e0e7f054e836746b7acc41059483594d4c20a3f04ba9d4bb98835ee113c092df4966db441861282895dd021ef90652837e4180ae58178208207c1cfe0dff04ec82fccebc24b36f820c28943e3ae781180c835fc1b5e0bfd05f9830641c5e1f69054c87bec17f60d3b055d8369c15ce09533b4091943cf030a254dc082fbc3dfe09d905f99d784d3cd9b818ff88289416a68d81064282a14130a0889070f832bc13b20bf334f0996dc117616a9063d8341cfa1e16e105a863606144a647f05f99d78413b27bd6f2c0c3004144a0d6f0f4f8397c3f0230190b5782d7c1b8a0c1905f982ff49c9e7bd73e0f85dec11f61f29069d822ec65d21f67055c8254bdd030c010612828943e3a17ff6980827941bca0d6f0f4f87e7c1cbe1f8105ae8c0641b4217e10b6c82ca4913eb8816e4083414140a0b5f0b57922ecdefe171f22db9eb0bb9030a25664082d7c17e67bd6e640c7c4c960e48bb1e0085c7c2dce45b73ae1834ec3f7a0b4706ea6e206144a17650fd2839943e5227810bbd87dec1a76173b05a387d9c10f609070733a3c0416be48bb0b8f916dceb861fbd06ea63c062ffe0d4305fe8254c8ca276e1069182d8c3f6a0b7539b285c7c16a25735279db14042d5e0c19040996353a6030a2566808207c1cfe09d90512930843e7608bb047d8279c4f024afee680d63fd64018d01852d82d6c3fe6170b0bf982d2c2f166934e280c5fc5dc02239f335a92adc1d16098b05c587fcc18160d0b05e582cac2d560a3b04b599014f8fe1fb105d88f994c2fe0d08f700c30946ca20a6105d085fcc1016)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb2b10b98834c42fd20e810684836543eaa08a105fa8ff630d6308010fb8821c466320e8106b4828541b821f550bc695503656308010bf8892ec2e620d3107408342412a23168de58c5ffc1aea7cd5262e7b2c6100217f105128320413a20dd105e882edcb6f69c51060787ef45e320bf30b4d87a6c13361ff306058382c1a0a0c4b060d8246c3fb69f315f9087ed45a9662c7295b9ef3b3e630d530666824b42e5a24bb05bb825dc12aa0d550606831343f1a0e0d05d9824cc7101db318400b64c419020bb7043ba7144184a0a256e9887be4180a0df90607822dc17e608ad37d1774c6144af9310ff985a6c60260c0f05f9822b41a0a4c210f9d8a1ec117608fb27277e4c618960da128f3764c6184a17ff6898823941a3ef76105af82bcd0921d1318612828942ffeb7510fdea6b44123ed921066685dc5ec621ef9068298d1595a1f631851285c6558620c290bb287e9418ca0d6513c0832a46992177b047d82bedd1c20d3b045d87aed75a20a7b0f7d87d9c2e0e17a705f3bae844d4e67b537da830bb58630c257a1882695d1c1f4318512aeb45d7420bf3049685cb411be1f5f54e8a2f443d5e0c71061282ca4187217f1061285c758ec266a368108d94414c20ba10bf98202c12161ff306058342c3f160c4b05d58306c2f961eab045587bc42fb20d310684823144c2a0da5382f9057c7cc9cbd185c49de2b17a32eeb061283685f3a20b2906128bd6c1c960e0b0735836941b0a3995051287d9469920b870fc38e1f41a7608bb06d385b9c1bf60ce75f687e746184a0d25681076746184a0b2933518369353a30c2506fcac7443d5df1d1bcd882a6363a31ff1051282d4c2ea2301930dc830641b8a5c6adf68c28943e3a0b5328baa9b442f8a0c330bd18314c3ef20a131d5482a634da31f1d333aaa1841a324e74dd68c3094180aa5e0cd68f334551424b7d456872b47d122a2d0c568c30941652e8e17448b0b443df2a2d1b7bf9a95385a3bcd11efd8fda4cf3dbcd1b7bf831bc7ed23019061c918cb99a308010b8e8339415ca16e50f72834041602169d05ce92df42ffea0d10666822b41c5a0d5f064f85df4144a1f9904ec8d6f50dc1a0d1851285ffc1b429d41261082c7c3e760975045d823ec4f020e052e106dd4610020a250b8ea714419ca0ae50b7287b941a02169d05ce8247d86a20d5f05f9822b41b423f69051283414ebc25c20e1a8c30951f2217fefea8c30942ffe091f56a8a3e441abdad518612828942ffe1f1305f9a4544199a092d0b9687c7c1aea0b290fb09d4f446721f6b04758302c1c160a1b06c5955042da191518bff835d4184a17ff059487d8411aa176b0fb5823ac4a161ff306058382c16960bdb050d8362c12b63569056885b44138617f105128354c2ffe88a127178348c60320843052883414e2420d09272782ccc2f122ecf7b90671472d22f4510f688385c1a6ef690fa28c30942ffe1fff77c88345c1c6e1f0f05478293c129e174f0567b83843d1ef0510456a4143e0a30c250bffb814520a3d69104e778146184a0a250f8982fcc1a0abf91a610b4384fb6e6e0af7c8fde443dae1ef773c863e4615e6fa90fbc8c7ffd8f220cd7067bb9e462ffe0a75229171e46184a17ff59c887d5c3eee1e9f04bfbf58414aa8b91cbb082bcdb521b391840085fc4184a17ff6748827441ba20a090b5b82edc2feeb991060782bccb6f6f99148c883684180a51e729ed825d4f1860a76fcc8c3334e929b991851287c4c17e6f1910666822b54f420876f8c8f864410ee88a148c8c2dd5c541e191851285ffc14aa0d7558509cc64179a5dcf04bb839948f69ce91a0debda431d230e1f323f7da46913e4782db48c30ddad230af3744865a4618021ff10420826242e2e8360fd48c3094180aaa90ed48c337d5142e8914bb06aa463e26a2914870b8a4414aa1fcd1b2a8ce6bc52317e1048f68a463e3a0b530fff92f6d0922c49107018240c1bee177f0f6f930841276e8a13311834ecdd6ab890e248d5e0dd12184918fdb8217dd121b891861f822fc2d8e2ee2f448c30943ffe0c056b8887d5c149e1e9f043f831fc12fe0cdf4a90833341c5a0b2d0f5f82cfd6e227c3133c49c50d1d41b711e3708c04bae23171d06a985ffc3ffedd11062e87ff4100616d705f782bfc16fe16df498885df50c420ccd527064c4645b6c31176a090adb8623862106668ff8c1b426590ee88c20042e3a1fff5d08836a417521f0f05478253c159e1e8f06d0828941c0a778304ecb8444109e0e2d261087cec117608fb04f389e0478024b06f088c5ffc1b9a4c21049d82cec3e760d3b0b9d822ec170e0907047d87fec13ce27811e00a18441a1e0a753bb16184618e20ae318e76e8463ffef3e1047f8335c3dde0d9f056f85c648f061fbd180985a6c3d36099b06cd82e6c3fe60c0b07058342c2e160c8b07458312c18d617cb0f5587d2c11560b0b1a68836843ffe7bbb04df828943ffe0e057008972ec175e5e7f06499befbc0230a250fff922ecdf8609d9060c87f7c2e7e68d5277082c54117616e1261087fec1a0e093b069d87bec15321f693cd887a642f2a66b134db82e443f6a0ad0f9f0c20042fe2a5e10508838443d2e0b970beb8215c184a17ff05949fcec12ea0a574ea09ae0c6026169b0ff983a2cd305a5e1861287c7416a681e1046e8308c1c460ddf0594922ed5dc20e3f2610824ec1a7608272d50b3c84157d81e1f1b0a738413360e0b0fa58d3455dc3a3614e709bf0c2d360b9b1f9187fcc2e16d4e11bf171b861b429200c370c30e5f9c2ece105578246c1a360b1b063882b8c18160d0b0b8585cac3f960dab0bec87fa46d95fce18bff85ee414ea6dd2ce70cc04d46c1ece1840085c7415ca1ee5064f994b4155dd4e187458312c16166c22d270c30942ffe0b29053a8e2e414b63bb1268a7a3862ffe1f43499072386c76e61af0bff7c38612dea8a1070f74386115a764ec870c7c4cdd05e0e1852a9ef6b41c31f2d261087cecf36e4e36dfb0c28943e3a0bf30456bdd8411bab7613c987dd87aec2) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x227b05008ea931f930da10b709308412760b3b0f9d834ec2e7608bb0f7d82e1c10f6090704c387fec13ce4aa1681087fc4184a0a250fff837e4175e63e306e2830643d321f65072c82a6416a20cb906e49eac36b930a25052a92f6c9d6e0d055d6471726184a17ff69a4830942ffef549061285ffde3920c1f5aa47c726144a8cc9052a92f6d89920bf3049685cb4184a0a250b8e8354c2ffe17190682a1b243ffa0803057f83274133aa471066ca05c30d93d2c94d64aeb27336208d9396366b26184a17ff0bdf82afca3562f195964c5b6538a1d2c9861287c7416a60ca50552ac7c538a20c2305118248c2f7e0abf1a5c90ad319930c250bff8f1f563e20ddf0456b5a4417fdc4c9a5ed82ffcc53eb1f0dc64c7ffc2ffa1ed70bcf85bfd2192177ec464d767c72a209250bfcbfac321930c250bff85b6538a20b293ad587b7c115a0b2d04ffabc84117dcf49fea4b5d242f3e16ff64a475d274e92168f0b67b25234e93fb490bdb87fdd9291fb498fffb2d243efe099f64a47ad26184a89490bff72d26184a17ff41a4a4d25a6930a5f5aa464d2746920dc364a468d26184ab5490bff60d263faed548fea4c30942ffe1fff06088385c162e0cd70f6bbd5262faeb5498b6cac7c3aa930c250bff87ffd929217970bdb85a3c2d3e099f0bcf8297c2db2e970e4a4cd6f562918949856c87df538a1b149861285ffc2db2171d06a987ffd50928e497b2485ff43ffa080304eb827dd10918e49853fbae23ec931fff532482bddb49298490507699263ffeea490bbfb6925309209feed24c289417e6e848f524c289416a617ff0fffbd125d0920bf304f985bcc11fe0ad70f778367c186609e7045d87cec88761fff261082b7be8930c250bff87ffd70920ad7067f82bcc97b60c056e886e12730920a37474866127fe4217fef424c7c4d9091a8498fa79947b90933f6950246212617de1f9f057f83274133a817105bf681263e3a0b535dc487d742ffa0e0306818375c1beef789366d87b7bef130a25059783764188a1f69261082e6412760d3b06036ee27d7120c250594ace23d7131fff046b823dc10fe097f58f86ce263ffe83890fcb87edc1b3e095f67b860e263ffe8d89041b8203c15fe08ff366dafd841bbd8d89f4c4a66c42e3a0d530fff87ff4100609d704fb82fbc193a099d473882dfbd3131fff6b44a86252312e97105bf9d93c15bd918984eb9d93c18ada1898612837e5bd12cf7104eba3a23bd131fff056b87bbc175e6fa3056f63a279ee20c574590984bbad130c010ff8830943ffe17d10fe8820c418620c89054482bdc13ee0c774e28a4c843f7a0da17cf8b2384db4eeb614ff8832dd08120e774704bfc241aeef489255b9d8cbe91317f10b8e87b34956ed7090bf98242c3fe60d0b0745835ac1836081b056885b4415ea0a51305483424aa5e0d3105248348ce3ce090cff84ca97c10da0b1504468209c184e0d3b0b9d85b9c11ce9f20eb84c20042fe20c250bbba0c2526120d770f9882bc43f620bb10740834244d020b850745a3c84b8699309843682c54cf5a2321044660c27ba120d77400487cdbba1317f10612ad424f0aa173106988912c58c9b509840085fc4184a0d530fd882ec411e20e81068489a0411220e8b04c58362c2f161ff306058382c2e160bcb059585aac11b60bdb056587e6c16b617d92b228d85476c98e09840082d4c3ffe0b4b0fa587fcc1c160e8b06258306c2e361f1b2b048282c3fd60ad10b688a794aa5e0d23042883a04158208c10f9b82bc418e21777041682bd4e7ba090d04d687eb4bb860a3306f6830cc2dce32a91deb610263e6e98092e04b20255be198098bf987fcc1d1666b4e404e80242eee3bd704438321c1a76173b52f8680263d9a0d774004cef5c18c60c8735a88254b3fe30c250fda82dd41cee5735335a83a2c2f1646e70ff985c2c956e08db05adbad84196e0df956f8b4fc43d9a0d7717678318cc69dd3f18b8e85ffc2eee405b31a78348d914208bd04f18357410862164d6f8c9f5c1be208870643831c41a76173b0bbba97c61b4e16e704738b09bf3e30df975b0832dbb3e32f1905cd85c2c161639510bff835d4b1b9b1f1d77887d5c3eee0a4f0b4f87a7c18fe0e7f3ad5830942ffe8b91066f6bbc610020c250512bf3c415020d17071b87c3c151e0b4f0667b83843d1eb2f1457887c4c17e608ad5fc862bc6184a90510bff6cbc6184a0a250bff87be41a0a09cf0579b5c43f9e3171d06a9b3dc414ba0bc30be182f5c17ee081f072fb63c413be4bdb06ff828942e320d05362a9cb1bb1e30c250bff829555ee20dff0579a2904199a0e2d160982efc180a0993056d8376c3fe6170b05a58352cfbddaf718456a29039ee308010bf882895d2e217010440838443d2e0b970b6ba71443f7a40af042ba55c56ae20bf3045683684184a0a250682a83849842712d04ab901c416ae3ea105948325c3d9a0d8b06fc831c4ddcdb5718612ada442ffd95718bff87ed43e86f9717448830dbf2e30a2505f9822b4a25e0a24f4b8c5c741aa68871042e87ff4100616f705f787e7c193a099d40b8c5dc51ce216df7738822b5b181ee71861285ffdad221efec738c289414aa4bdb0f7f82fcc184a0a250bff835d416521f6112c9a91c440322a993e6687ef4717216a53e1583765d8e22781202d8bb3cc58e0dbf0f9f9f64508e1ec71aaf59ef5cac12092d0b9687fcc1b7e1f3f0bf9a11c348e30a2504ec91f5b08e30c253e668e2e42d4a72a363b08392c78223ac0c438c5ffd7f6216b704b7835bc88760c250bb7bc384180a81e0dfd8f6cc414aaecb10400828942e3a17ff4cd88239419ca0ae50f7285a75faa21fbd05be8357c17e60d0565d883685c761cbb1866682d54139ac0a1064f94adc9279e3b186128881c16521f550fb5823ac18160e0b050d8362c2da2e5b1119c824b4a56e49dd6050796c6144a55410f8f87f3c2e5a2ecf06ec9393b33639c51178c85a6c13360b9b0ff98382c2e160e8b0fa582c2c69a239515e587fac618ea08010bf8a1ac44976) (ReplayFast.packedGroup 4 0xcda9861285ffc3e260af372d48c04d5351e5a98b4d87fcc18d60c250602830942ffe16d905948d25353530c250bffa86a4199a6a610fb785b6412ea4c54d0d4c30942ffe5f950596838b411de0cef060285b65b3a1cea9861285ffd9e920ccd435482c5c2d1e16cf0b6caa1230d530c010ff8830942ffe1fff479482104182209890bcb82b5c13ae0dd70febace8501520c5775a492f6c12fa0c7d178c828dc2d361e9b04cd82e6c125a172d0ff98302c1c16170b0bab8355c3e160c4b04e585dac1836088b0f6585f2c12361f4b0585946ac69a288c8c054c3094115a0b2d0716828dc1aae17570602adc431e530c250fffa0ca41c2e17b7057b827dc3fee9329045682cb41c5a0a0f06bb85ddc180a0c250bff85b656e229c50c994c30942ffe0c776cf8acb2306530c250bffbb4a414fe16d975c47b4a6184a17ff0fffa54a41b3e085f04afad5232a530c250bff87ffd7192d92906e1ad5243efdd9298fffb172416fe08ff066b87bbc133e0a250fff85c656b920adf1ade9d184184a17ff0fffa38a419fe0af30b6cba2431c530c25051285ffc3ffe1f13069682ff43e5a0aad04df85cfc2fc216d90594a7145d1c28fc90fd2836842dc24c21049d82cec19760d3b0b9d82aec14f61efb0443835ec130e1f073811830943ffe1f99541482ebc1bf2c76132888312c3fe60b2b0b55a20a350530c191abcbc743105317f1061287ffc175e08390638acc842fb29fc904628342597a2092ecfe4c2004e0be))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0xd050b4d82e6c3fe6170b07458312c18361f1b0bad82c2d14d21fa5063283594155216a913c08d3242ef608fb057d8bb3c80b63951069d822ec3d7608ef067787bec3ece17a705f3b1ea4974d8a698400830942ffe0d751810b8ea416524c5d369685b442ff21ea3663485cb46bb208eee634db8bc14498c69851285ffc1a0a175106ba83684184a0a257dd487e9418ca0d65055489e046992177b047d82bec5d9e0d3b045d87aec11de1efb0fb385e9c17ce0bcd1e409016c19de36d90bb5833ac3fe60d0b0bf98252ce546c7a986fcafb44115dfba98612b8ea4bf2a092d0b968db642ed60b290ff985fccca720df927dc78ea6199a56af04e69911b07530a253af0b36a4143e08ad05f983414ff0d) (ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x17ff0fffb7da43d521717069b85c3c129e174f0567ad523bed317f1061285ffc3ffec7690f6883824122e0937067b87bdc2feeb548e3b4c5fc4184a0a2506a985ffc3ffecea9058285c143e0a08850b4b8265c3d6e088f0537839bc15de16ef04f7837bc2fde1fef06048334d07520b6f25ed8287c17e616d90612828942ffe8c690fde825f45e32) (ReplayFast.packedGroup 0 0x184a))))))

private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check : (ReplayFast.runProg 8 (ReplayFast.evenMask 8) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = neg 8 ||| neg 12 ||| pos 22 ||| neg 39 ||| pos 45 ||| neg 68 ||| neg 84 ||| neg 87 ||| neg 90 ||| pos 103 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 8 ||| neg 12 ||| pos 22 ||| neg 39 ||| pos 45 ||| neg 68 ||| neg 84 ||| neg 87 ||| neg 90 ||| pos 103) :=
  ReplayFast.finish_target 8 8 (ReplayFast.good4_fromStore2 (Replay.init h0)) pr check

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  C5SharedInput.rootMap_claims (Replay.init (Packed33Bank.Shared0.bankLink m sz extraU0 extraU1)) _

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 8 ||| neg 12 ||| pos 22 ||| neg 39 ||| pos 45 ||| neg 68 ||| neg 84 ||| neg 87 ||| neg 90 ||| pos 103)) (b8 : f 8 = true) (b12 : f 12 = true) (b22 : f 22 = false) (b39 : f 39 = true) (b45 : f 45 = false) (b68 : f 68 = true) (b84 : f 84 = true) (b87 : f 87 = true) (b90 : f 90 = true) (b103 : f 103 = false) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [17, 25, 44, 79, 90, 137, 169, 175, 181, 206] := by
    by_contra hno
    have : (neg 8 ||| neg 12 ||| pos 22 ||| neg 39 ||| pos 45 ||| neg 68 ||| neg 84 ||| neg 87 ||| neg 90 ||| pos 103).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 17 : Nat) ||| 2 ^ 25 ||| 2 ^ 44 ||| 2 ^ 79 ||| 2 ^ 90 ||| 2 ^ 137 ||| 2 ^ 169 ||| 2 ^ 175 ||| 2 ^ 181 ||| 2 ^ 206).testBit k = false
      have h17 : (2 ^ 17 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h25 : (2 ^ 25 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h44 : (2 ^ 44 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h79 : (2 ^ 79 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h90 : (2 ^ 90 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h137 : (2 ^ 137 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h169 : (2 ^ 169 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h175 : (2 ^ 175 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h181 : (2 ^ 181 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h206 : (2 ^ 206 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h17, h25, h44, h79, h90, h137, h169, h175, h181, h206]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 17/2=8 by decide, show 17%2=1 by decide] at ek; simp [b8] at ek
  · rw [show 25/2=12 by decide, show 25%2=1 by decide] at ek; simp [b12] at ek
  · rw [show 44/2=22 by decide, show 44%2=0 by decide] at ek; simp [b22] at ek
  · rw [show 79/2=39 by decide, show 79%2=1 by decide] at ek; simp [b39] at ek
  · rw [show 90/2=45 by decide, show 90%2=0 by decide] at ek; simp [b45] at ek
  · rw [show 137/2=68 by decide, show 137%2=1 by decide] at ek; simp [b68] at ek
  · rw [show 169/2=84 by decide, show 169%2=1 by decide] at ek; simp [b84] at ek
  · rw [show 175/2=87 by decide, show 175%2=1 by decide] at ek; simp [b87] at ek
  · rw [show 181/2=90 by decide, show 181%2=1 by decide] at ek; simp [b90] at ek
  · rw [show 206/2=103 by decide, show 206%2=0 by decide] at ek; simp [b103] at ek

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
  have b8 : CertH5.Sinz.extAssign p w 8 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (8 : Nat) = CertH5.slot 7 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (7, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 7 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b12 : CertH5.Sinz.extAssign p w 12 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (12 : Nat) = CertH5.slot 11 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (11, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 11 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b22 : CertH5.Sinz.extAssign p w 22 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (22 : Nat) = CertH5.slot 21 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (21, true, false) (by decide)).mp ⟨i, (coord (q i) 21 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b39 : CertH5.Sinz.extAssign p w 39 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (39 : Nat) = CertH5.slot 38 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (38, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 38 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b45 : CertH5.Sinz.extAssign p w 45 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (45 : Nat) = CertH5.slot 44 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (44, true, false) (by decide)).mp ⟨i, (coord (q i) 44 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b68 : CertH5.Sinz.extAssign p w 68 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (68 : Nat) = CertH5.slot 3 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (3, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 3 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b84 : CertH5.Sinz.extAssign p w 84 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (84 : Nat) = CertH5.slot 19 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (19, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 19 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b87 : CertH5.Sinz.extAssign p w 87 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (87 : Nat) = CertH5.slot 22 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (22, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 22 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b90 : CertH5.Sinz.extAssign p w 90 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (90 : Nat) = CertH5.slot 25 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (25, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 25 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b103 : CertH5.Sinz.extAssign p w 103 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (103 : Nat) = CertH5.slot 38 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (38, false, false) (by decide)).mp ⟨i, (coord (q i) 38 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  exact Packed33Bank.L0Data.block (CertH5.Sinz.extAssign p w) result b8 b12 b22 b39 b45 b68 b84 b87 b90 b103


namespace Packed33Bank.L1Data
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def s0 : Replay.Store :=
  C5SharedInput.rootMap (Replay.get Packed33Bank.Shared0.bank) (C5SharedInput.unpackIndex 32 0x3398139a1ffd07fe03fe86ff60bfc03fd0efe837f017f70cfe04fe807f43df81dfa06fd86bf02bf405fa1cfc0cfde04fc18fd047e803f07df41efb03be0dbe82df406f83afb835f015f432fa097c017d807307b341d9a06cc1acdf05660166873341998099a18cd8233003343e9a0f4c074dc3698169a034d0ea60f3ec1a980a9a194d04a600a6f0f260726819343498149a024d871303134089a084c004dc3f181f1a0e7d033e03c6c3718171a038d0ec606c6fc0b18331a098d00c60f4683a36068c1a8d054680a30723706460246862341118011a1f0d83c301c34361a0b0c030de1d0c0d0d0286864302434021b0f06070681834341834fb828300834381a0c0c040d82030003414fa1ff4027df07fa03fa86fd417e807ea1df5837d017d433ea09f41c7dc03e83dea0ef5063e023ec0de835ea0af5017a067af027a043e863d411e801ea1f7583dd001f43f7a07741b75c16e806ea1d7506ba07dec0ae832ea097500ba0f3afe0e7406750d3a829d009d438eb063a023a821d400e83f6b83ed01ed4376a0bb403b50edac1b680b6a19b504da00daf0f5a075a81ad43568156a02b5872d032d4096a18b408b5c01683e6a0f35039a0d9ac1668066a1d35069a029af864d024d4026a1e340e35031ac3468146a02350e1a061ae04340835001a87f503f5607d41bd505ea80f507757837501ef4377a0bbc03bd0edec1b780b7a19bd04de00dee1ebc0ebd035e86af02af602bc1cbd065e812f062f7e08bc05d50cea8275007543dab076a036a86b5415a805ab87350335409aa18d408d5803507d541eaa07541b55e0b5403550eaa83550155432ab005e04aa805543ca81cab8195069543e7a0a54025587150315408aa08540f3df039e002a86cf43f281f2a079586e502e54072a1d940d95c0b28332a099500ca0f4ac1528052a1c95059e019ef064a0e9e812541128012a1f1583c5034f40e2a1b140b15c06283a2a0d150c8a029ec1228022a1e15070a030aff0d0a050a808543828182a193d824f004f4082a08140015c3fc81fca07e505f20ef28379605e419e50f1e82790079787b903b940dca1ae40ae50172c39c819ca04e50c720472e00e41f6507b281d9038f6063c1b650d1e82d900d97c3ac81aca05650cb204b2805960a3c023d0f32870f030f7021e041e839940cc834cb053201328719418c808cbc00c8007a1fdd07ee03ee83e960ba403a506d281690669704d200d287a941d480d4b0d52055286f74054817bbf01ee0e52832940948314a08a5802907c941e4a07241b25c1648064a1d25069202928249601241e2507128189068978777008941bba05dc19dd0e12c1848084a082500120fe2e0fc407c50de282770371605c401dd0ce2827100717c3d881d8a1edd03620d6283b760ac402c50e62833101b7702620c6282314018835bb0fa207a281d143688168bc06883a8a0d4502a20ca2805161e440e45056e81910691705220122871141888088b0422002287e1405b81f0bf81e107374170a03841d8506c2c19b80b0a198504c200c2e1e840e85034286a102a14050b0e4206428121409b8110bc010831ba08dd01820e82803760d041f5d028286410241700820702818143408140b01020e02830140808100be00041ff907fc81fe06fe417f301fc0efc837e40bf033f3827e007e43df20ef80f5d81be06be415f202f81cf9e0cf8075d027c863e023e43ef303bc0dbc82de406f03af386d702d7406ba1d5c0d5d835e065e412f201781e79f8157019e414f202780c79023cc10f000f21fb907dc03dce1bb80bb90cae80ee076e605b819b904dc825707ae783ae01ae405721cb80cb9025cc3170117200b90f9c079ce015c1e5d039c86ce02ce603380e5d0e9c8197034e7c0a7032720939009c071c868e60a3802390e1c830e010e7041c001c869743fb014bb012e0e2e81f6437b017b3c07b03bb20dd902ec0cec8276601d81ed9076c81b606b67056c016c8736419b009b30c6c046c8036418b808bbfe0f58085d002e87e703e740f3b0dce03ac86d6416b006b38756035640ab21958095900acc3cb0173a039d072c032cf0ece052c8096438b018b204598216001641b3a1f980f99c0f3037320b9901cc02cec3b301b3205990ccc04ccf806607a641d3206981a99054cc393019321899044c004ce1f180f19038c866702676019c1e9d074e81a706a7786c602c6406321d180519054ec12300232029d0f0c070ce06181a190e4e8327012760a1802190e0c830601067e00180fe903f486fa0627417d3044e01f4802743bd03e3b83c701c74363a0b1c05e90cf4c13d003d20ee903740d74f01740e74833a409d011d200e987da03da40ed21b68031dc16d006d21d690e8e068ec0ad00a3a196904b400b4f879a039a40cd20a6802690e34c18d0323a00690fd407d4e07a81ba905d480ea02476011c1da906d48787016a7866a038740c3a09a801a90d0ec1d50143a06a905540154e0ca804a9010e822a07ca60f2807290d9482ca00ca7f06940294864a4125002521e298707038a4183a041c1a29c1038145202290614000e87fb604280fc903e483fb06f2782f200f243b9207ec1bed02e4c339003920ec903640d64e0bec02c90e6483320132618c808c9006487d203d27c0e9036921d4902a40ca48252603ec1ded00a487920392703240d24829243890189302240424801243f101bdbc0bd81f1207890dc40cf6876260d8805890cc487a203a2703440d4482a24051013db0e4406448122403d83ddbf0776004483c240dd835da0b0980c2074241a1205081909c15d802121e0901760704c39d80c121a0906760104f0e040604810241010001204ed87fc063b41fe207f01bf1c17e007e21df106f802f8c33e013e201f10f780778f81bc06bc411da0af002f10e78c19e009e218f100760478e00f01f7107b881dc06dc60b7003710eb887db035c7815c065c412e20f6c01710f38c1ce00ce21a7105380138e1c700c710238821c001c61fb00fb103d886ec02ec7f80ec076c41b6205b019b104d8c03603d6206b10d580558e02b01cb10658812c01db4116300580f9883cc40e603663c166006621d3106980298864c61b6c09310098878c038c703180d18828c404603863061805b6810c406d80063e1fd00fd103e886f402f443adb06e802e88274403a03da383b4035b40da21ad00ad18734033440ada04d0196de18d01f5107a881d406d4416a301a80ea8835440aa012db805b0654412a201501e518394079b41cda06501a51f82940094438a20c5004510428c00a03f220f91033603c8e1b900b9101c88764036461a6c05910cc8829b02647809b006443d220e900a910148c38d8392204910c480636e0890046d078881c406c460b1003110e88834401447c32201222011104360708801b602100c110408800407f870fd607f081f8417c007c30ef007d68178433c00f5bc375813c201e105d60f7083b8606e01ae1057080b807387067001d68138431c011c300700ed687d841ec01b5bf81d800d843ac20d6005610cb0c0b58335a096104d600b0e1e600e61033086980298404c30e3006308218400c0035bc3f401f4207a10dd005d080e861eac0ead0ed08368016870cd004d0806843d401d4303500d5081ab415403943e0ca004a10c508228002843e430790039086c841640064386ab074841a4205200aad80ab072b4195a04ac18ade1a2008ad005687cb03cb40e5b0d96011083f043780165b80cb074b417820d2c052d864b024b4025a09c001c1f87b003b043c5a0e2c06c10d60c158005820cc103160260e08c000c10fa081d006d061a2c0a2d0116875003507870b005043c820a4002410620c08801082004106160fc0e0f801b8105c0810b00e06082c1d8106c08160000b7c3300130201810f40074081a061a8002810e40832007f3702400440802043e001e0307e603e681c0436001603c06003a021bcd028005e680f36090001010f0087730380703000d00828041b980b9b01000e008300410000003ff).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1d730ab98dca261531e331054c75cc60a13f299bc8899446e53305105b849ca62ffe1f6b0675878cc2e661d7315c4879ac761216029c94c5ab42ffe1e1d050e8f8a61ac63f1105814d8a62c961f6b0532822d41ac532298f72832c43e2a1d7516808352a48531e1b068d82dec19f627109014cfe8414ea2fc98b8d8301a6f930b1b06a049f262e860d629de4c22c4196208a299e4c20042d5a09e50450855b43ae20cab14e4c78cc14e531c98fe885f442e853ec98400827042b821fa5066c85d0a55931721068c4cb26170a17ff0f8285df42c060a6b04b5878cc3e661d7305258c1442d8937498eea834524e9309050f344ed262e360b1a95a4c59642f0933499e008249246930c890ac94f5263dc616330599878cc2e661f6b1604857ac73213e498b5687b8c3e0608b706b18ba443ed61e330b194f1262d5a378905ce8258c3ed616eb0f19832cc3ae615731dc44de266f2226511dc4cc1443ae12b898f71858cc3ae61eeb0ff58c1447612265105b88e6442ee20b850f71823ac19d60aeb069985ccc3e661e4b062587d2c5aa20bf10524859242d8a0993050982f0c2ea52709852485b12761308010bb885ab42f3a0b9d04b1823ac15d616eb069987ccc19661e4b0fa5855cc3e2a0b7104e08b54444131e81059882fc2581316ad0bff829ac3ed616031804c2e7412c520098f1987baa7fe31ee30535879ac3c6617330f75833ac14260bc304b14b7c63d021f3112f8c574417e139f1840085ab43dc617ff05c1830743c3a091d06218adc45d222e7110d887a0411421f1506a585d2c3e961e330b9987ccc3dd61e6b05758c5c256e31ee30bff858cc16661e330b99829ac3ed615eb18b8c580c42e3096305298284a5ce31ee30bff8dec43c661d730f758c14414261d710f39855cc2e660cb30f3585bac2c060a5304b14dec63dc617ff0539829ac3ed61d710b018258c60a20a530fb98284c63630cb30ef5486c62ffe313118588aac43c660d4b1f484aac62ee20b850bff875cc60a20bf1052485b147ca20c4a9858c2e143dc617ff0f648574416e20a730f39878cc2e661eeb0625879ac142616c506a98580a6263177105c28251478620889054482dc43b821673069985aca786317ff1c1887754160524318699827aa7063166b06998762c17f12031840085dc4170a16ad0f71855b4195616ab04d5878cc2e660cb3053987e2c2c960d4b0ab587dac2ee608b306b18c1445d221d7105b88b54417e20a49059885b143d021e93046c87f442e852f5184218310c1861275186b18ed46183a156c95a8c34cc125533518bff87df46ca13d5184e087a025aa308010ae882f443d020a65045087c5242a321c104034f9462e66174b1f484d9463baa0d029328c7b8c2ffe0a730f39855cc3c661733065987bac3cd616eb12c84c1462ee20b850f6485b2417e137918f7185ffc3ae61f730f19832cc14d61f6b0ef5896462c06399184b18358c1786219185498284a7d231dd5064a4ba46100217a1063087a0275230b8305094aa463d5a0a9d124848a4612e63c918f9987d2a5923156d04218358a4923169d04294e2462e660cea9448c2394112930918ab6882463c660caa9f88ca78419d52f118411855b26e23178306b149c463d2a1e549d88c78cc3ed52b118fb58cc463c66168a9188c278c2ffe0afd1d104d44610fa08529288c202c3dd139118b8d8256c1a1131118f56825743cba1ed29708c5e1413c6165b05ad8786c15360bbb044385b1c124a0aad06568233474c130118fb885e1419922a6104928233410f60aad054d87a1a47c308951ef0c79ac2e66174a9af0c25841a8125e18ab6876f4160529e18b99879aa63c335010684487863f5e1f110f874bb863ee2178504f18256c3f760a8706638fe841a120cad0664830b4124a30e18fc98224a41c31d8f0f888327a5ec30b110b888323a4ec3256104924ed86112a1ee919b0c232c19660c0a9eb0c78cc14161e0b1ce0495862b0a08929cb0c30043d5a0ca50b5287ebc199a0aad10908795274c316d304494a9863ee2178504f1830b419920893049287d1c50c31e1b05dd4c1862e360a869030c30b411253fa185438331c6f433c01055649e863d5a1d8705a382fb419c6095d0b714b6862e361eba9ad0c5e1414660c010f5682ab4110e0c8705438786c1a36171b04c38201c168e16e306718257417da0ca50f5282ed26143177105c285b14149216709b90c5ffc3efa0ae50f3483462664315a306718f486180209470f0d8586c724309610bb08350262431da50bca4848643820cfa9f10c5aac2e6615ea9b10c7d1c4c431e1b04434e8863b260a7c9510c346c100d322186498224a444316ad0f7185ffc2c662fc113a04e0862d5a1ee30bff875cc7c822fc18f1982cf42e7a36009de0c7ab42e3a0c9d0b7148f063e0a0d189ee0cdc045d812dc184008d0042ee125c18b9982cca73830be90b8c4a7063b521ee898e0c7cb443830d1b06434fb061a3616ba9760c5ab43dc622c10b9e8830461020a129160c2e142d5a1ee30bff8780c1a060b3d1860c774c142520c18b5687b8c2ffe173d1bc049d06170a16ad0f7185ffc2c660b330459878cc2e660cb30535857ac135628409f20c2e142d5a1ee30bff875cc2ee61f730f1985ccc19660a6b0b55877ac5083370105098774c61020d031bc0c75f42ad927818bb887ffc125e0bf099c0c8a043bd123818666834227b031f710bc28572417920d089cc0c596c12b61e1b0b8d8251c3b0e3681914085b8a4d0317711a4087b8a55033c0106564ca0615860bec9140c7ab4147a1fdd05f64d20610260bf09240c5dc43dc615f105094c206170a17ff0ee9856f41605370185c285ffc2ba6177d06814cc0614d61e330ae54f406420217fe9680c78cc3c5535018f0d8596a4a03156d1c80c7a04520309ab0659822ca42031dbd0eca4f8063c6616ca9700c786c2c35360185358780a4c030b850afc82ee42d8932018684876441a813c018bc28900413c53401940087a0248031fd306198224a50030b330b9985dcc17e1) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x892980ac5f0c142520158699859ca7fcb33e50bc24bf96140a08929bf2c29ac3ed60b0305498358a67cb1659060b48f9617aa09769ef2caee42f092de5853582c0a6bcb0cc71b4c8fe8273cb3365047b4a7963ee217850b0d82c6c3c36171b05dd8fe8455cb158904924cb9616060d6304b18294c432134e58602856da49cb1ee30b4587bac12721fc305094fd963ee2178504f1856242c0a27990f964cd962f0a1e0505428fa94176d35658ac2824924acb0bbb05c48c78252cb158518b2c5fe41249216584928201411252e658fc18ee946f4a0d629d32c7b8c2ffe08e5068a8352c2e961e330b9987bac3cd60a1305be8340a7f4b0d630b6c8de9611d60d3306454ee96170a0c790fc1857e415b13da5850982e142ffe177d11e04e6962f0a17f90adb4c6961126174d0f964fa965e4a0a2316c287daa4d4b0b9d0ab64ea963dc60a6b0f35878cc2e661eeb06758dc44142538a58abe85ffa514b0aa90f6c4c2961426308112624fc963baa17fe9792c2e143f720a2304b14ec96195a09250f4382a6c10f53d258bfc85e125a4b336104f44d49615d60d629292cf6e42f093925868d8576a524b1f7104f182c6c64d2171b0fe68256c198e3fa11b4c83422444b080105308c112584b1e59049c4d0962ee20b850f7185ffc2ef209af05e985b125f8b0ab10511875c46c32096295e2c32cc2dd533c591408ee62478b0b850b98834143c7135c5860087dc43d5a0d090b2d8256c3c36171b0fcd82aec16360d410f1482ca46bb21dd90f61824c2498b157d0ab64e3162e6628c58af58c762618b0a9b05c388a027e8b09db0eed82f6c3c36171b044d87d1c150e3fa10ba38d6126a8b16ad0ece859a2728b0b0906844a5162c660b330459878cc2e660cb30535857ac135631d912f0489163d5a0c9b12c282a6c187a17dd05c382fb2608b1fa10f404811610021e810f30858cc3c6609b29dc2c75cc17e12b858b5687b8c11060a83049c4b616662209389ac2cee64195925858b0d82c6c64d21e1b0b8d8251c198e3b991fd049a1610020b85045885cc43d022dc10b1987b246ff124858b1982ccc3c661733053985dcc77112f05868585a2c3cb21e389d82c34243f9a36989982c25643c361f3a9e82c22cc3d012d058bc282164132d2505840082aac3d5609ab069987ccc19661e8b0f85822cc64092a05987c82002640b1e810f2c822c43c712c05840085ab4164a086f064a82f447eb120058f648ffe619562a791bfcc78cc17a23c189dfcc32843d012bf9860685834133d23f98449823a42d462ef89afcc7ab4151a0aad06568ee6443f317dd061e82fb25df308e31b7cc5b0c17d926f9860087ab413c61e29049482ca43bb216b906618f76271f317ff0eea87c5a61f31633144c87a027ef308010b5682ea45382156d128c87a0266f308010f7187ffc196208710f4087e943e2a1e7510bcc2ad42d6a169306a64d9e63ae20b710f988dd6254f31771065585aac3c661733053985dcc6f71387986598a1e61356156c983ccba4452022cb89fdcc7f443f4a20d89bdcc2fc460a21f310eb84aee618b215b699dccbd643ae123b98f24875d27b730c5904474b6e63dca1e809adcc2004192a08951d5c87e943dca39009f5cc28742f3a156c9b5cc32c43d0126b98fd287a02757316ad064a822542f4a16e50ab64b2e62d5a17ff0f6e82b742ad928b98bb8832ac2d5609ab0f1985ccc19660a730bb9822cc17e23051174887cc43ce1253986618214a727331d910048352a62731f990bc2484e6159a2fd89f1cc31642f092e3992e0857aa6c7322a90eb9498e62ffe0afd05188762411220911061a4b0e63d5a09e30b518268c5073089305f68331c2e361d8697ecc28b43e5937d98f0d82aec3bb13bd98598875c257b315d50bff4cf662e360cc691ecc7d1c11253dd98b518224a5bb336990ec44d76618021ead0f1482ca42bb131d985c287b8c2ffe15d318604db663c661fea936cc77341a913ad985428249255b33be904494cb6616621e80916cc2f443e620bf0966cc35a42b7134d9847287cc4112a22910eb84c36617a20b70906cc32547eb3229105b84bd663e6609729bacc32c43fa22dc09dacc35a419312b59857287a0266b31791068448d6619fa0a989eacc5dc43dd61deb0f19832cc11e61f7305f88c14417a209889b2cc28b4115926598b548206274b317110f2a4a966105a3a18992cce2441ac522598bc28278c2cb60b5b0f0d82a6c177608870b6382494195a080513ccc7f3411253b9984f185b8c15c60b931eccc234c11252d9984c482fc26b33173306758258a733315a905f64a6662c361e1b055d48666124a1e8504494ba661086156c9b4cc2b34112526998fb885e142f220a85114cc34243ff20924964cc58ac2e6609ca924cc7b943e293899958c82002513308010b5687b8c3c160cab0ab688304117a2b19956485c62663316ad0f7185ffc167a173d0b01494663e5209e89c8cc27a42e66080a988cc20043ae20b711de48b0626c3316eb0659855ca74331f4d06844a8662ffe23e10581488663c663c19853982dc2583331c90f404d066155a362104494e066107a0bec940cc32b46033082d0684480665b421fd89ff4c3424112637e985ad82a6c2d8d3be98f0d87d1a57d3178504dd856ec3b761e1b068d85c6c157608c71fd087f6478021f4d05e28bb824dd308d906b14eba63dc60d630fb5823ac3c660d330f7585fac2b260a129474c5e14157616bb0f0d8346c2cb61f470bdd8f6046691336984258312c1a6617330eb5879cc5cd13969850985df4738131698f988a1a242d30a730ab58b9a616e20bd10ee885d0a74d3171b04ad8f60264d3161b058d8786c2e36088706638aa0270d3200905094a1a63dc60a130451827ac5f530d330bb54dea63ffe17a7041a85d9a575317ff05ea876f47b5317ff064a8f784160525a9869987b2a7353163106844a6a63f661f6b17a88358a7d530b850fff830c43c9a15f90ac94aaa67c420a129954c5a14159122a98f19829aa79531f6b0b75878cc1966) (ReplayFast.packedGroup 6 0x16ad0bff890f4660716dd066e855b27a07233d04468267a6a0708010bb8857843bc217189881c29f41aa9210384008f2a43ae22f150be88cb627407166505a6859526407088705564880e2f0a16051f6e4b00e16fa0a129a01c5ab43dc62bfd050987bac2bd61e330b9987dac2d5626a504b14aff62d5a1ee30bff825f414a6156d167e8258a73fb09b305358cd443cc121fd8f71832ac3dd63cbc9b7ec7ab42ffe0afd05f6824f4130e1e1b0bc34b3f676220caa9a7ec5dc43dc60c8905f887de410e234249fbec5dc4170a1789138449df62d5a15731328832cc173a16eb04b14b5f62ff22c5c9abec2fa45129257d8b5687b8c2ffe0a730f39855cc3c6617330659832ac3cd616eb185e8258a78fb08010bb882d442ea209709c3ec29cc2ae61e3306598cef42dd62b5c9bdec32b4155a082d1d824aef65c720a1299dec5ab43dc60cab0f758d0f26b7b1fc31b1e496f6100216ad062e858e42ada0cab0555878cc1a660a7305f9859a412421d709e5ec90f414252cbd909e82002697b0d6304b18bcf4142630bd852982f0c76a21602979ec5ab43dc617ff054982e0c4d4a1602919ec34342e1a0bee969ec278c3e8e1dc7140a4e4f6524a082d19344c4f613820b70909ec57441312174105b84d8f62d5a1ee30bb987dcc2e660cb30b55877ac687b3a910ab6490f62d5a0d6304b18310c1786156c9feec20042f0a16ad0414828a42c5216270fcb859dc2bee0bad04368a1741612097919ae8bb727dbb0acd04294bb762ee217850f7187fe4182e2c5d05428d954176e1e330fb58258c3f860a1304f5877ac1a660cb30f4587dcc6cb92b5d8fe18258a66bb1785064987fe44cb92d5d8bc28278c157628e90f0d87a1447b1215d8bb8875cc2d16365d91e282fc24cbb178504f18f674182d325d8ac28224c78bb229d06634b1762f0a345d8492891761776385d97008b27250bb0b850bc28278c5c3a08c50adb8305c6c3a219d064985fe47b3b2c9d0b0d82c6c3c36171b05dd8331c4ec1219d8f718d2743c661eeb1b2a8284c18a6251d114ec5c6c793b0b1b164ece4841801349d8bc2829cc3ed609630ee18f87418a61fc305db835a4150a251d0b8d876ec2b720d311a8ec76843ae1251d8bc28278c3f760cc717f2824927c3b1da114b64b876703a361d84bc85e124c3b08930ec282492543b1f7105dd821ec3c360a9b0b2d87a1c5031381d860087dc42f0a0919132687684679a296d12b687be47eda09630ee187f0c2f860bb7047b82a142e1a0d0d049282eec3c36165b04dd879ec3bf60a070684878d42b62082d0adc82fd413420ae905f24fdb62ee21f710bc287dac79521e330444875cc6caa0bf112b2824924adb252d1c368305a52db1ee3050987bac13d61deb0f19834cc19660a730fb587a2c3ee60d6304b18c14478e9386d8f7185ffc575a1e330435829ac3ed6096305298eab2575b0b850f7185ffc3ae630511e56823ac19d60d330b99831ac18961e6b0b628354c755b16030570825dc17aa17bc9e56c2e143dc60d6304b18794c2f8616c5047b8312c66d2170d068685ccc12ee17770f3982dc43ae208b51558494b6170a1ee30bff8e0b460a234350f1987bac14263a350b628312c149617330f99833ac12d624949c16c7b8c2ffe1d730fb9878cc19660a6b0fb5877ac42e20d0299e6c5e143dc615e310a68dfd4761a1e330eb982e2c60a215b70bfc85aa4699a0d630bc1886342eee28e906868e792699b177105c285e1419d616eb1e5485ccc196609d10625855cc2d8a1d710f0282924124a28e9064282eec2bb208391982485362ffe0c170eea82b8412ed264d8bc287b8c67ea15e314468bb842e361ebb16c68c13457b2398c9826c5ffc761a0b030f19879ac3ae617331828833ac3b42218d06b14b6362f0a17ff05de8e6362b6e1d7718c6c5fe45529218d8bc287b8c2ffe1d83054982c0c3cd615b70b9985fe42d521e730fec8274416e1288d84ea8dfd43b423b0d0f19875cc60a2330c9d86c7b8c6fca17fe9986c5dc4170a1ee30bff82e2c681a0d6304b182a4c16061e6b04b585ccc3e661e730525875c42d8a0a39052483212681b17ff067585ccc3cd60b0305de875dc3faa0c169bfac7b8c2ffe09930f498f8a267eb17710fb882e142f0a1ee30bff8ced43df20945143a8275446ea1e330eb987bac6caa0a13049282eec3c36165b068482e2417e208890ed082dc479521e7304b185ccc14a61e6b068148dd63dc617ff0539829ac3ed60d0306b18258c14a60a1304f5877ac1a660cb30f4587dcc3b423c758bb8885a43ae20bf111e28c5a250eb2bb50f198562c3ed60d630ed08d15442d20bf895dac768479a933b58f7185ffc734a24b518288305c3ae61f730f19832cc14d61f6b0ef58258c14260a53068182754552a1d77057088f92496b17710fb882e142f0a1ee316ea827543b4234350f19875cc3dd6365505098249417761e1b0b2d8342417120bf11d1a85b1418963369192c4e8d63dc617ff0f298354c12c63f1106814d0d62ee20b850f7185ffc14e61f8b053587dac3ae216c506818258c14920a3905298cc525bab177105c287b8c3b423cd50f19829cc3f161f6b0eb885b1412c60a49051c8794c66293cd58bb887dc42f0a1ee30eb987bac6f2a0a130bbb8d954124a0bbb043d8786c1536165b0f4383424195a0b89041682fc411ee0bd10be18f2a412c5365596ca85e124cab1e99064c85d7419f9325586298224a44ab0a4b0b624f15614e6362905b84d1565cca2e150bbb8de543c660a730fb589ba416e137958bc287b8c3dd60a1306298e654124a2d958f0282a1449ca0bb69ccac278c1776087b0f0d82a6c3e8e1e87044985d3415592a958fb885e145c220d0904c28c0447649249584b18294c1a0528958f718782c3dd63da49f8ac8aa41a052f158bb887dac79521e330ee88ee12662b0b850f718284c3dd609eb0f19834cc3f16178b064285b127c2b0b4d04564b856148608311fd2498563dc61d730fb9878cc19661f6b0ef58358c12c61783180a4a0563da6))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2d6b840085ab43dc617ff0b9287c943d9e0b6f06778b00c3ea9266b8b5687b8c2d161eeb0ff585ce414261f9d0ba9491ae16ca0a749c35c5ab4528a17fe9835c32cc3b7a28789fd5c586c6196091a9bd5c7d0c778208529dd5c98842c352bab84498330c17b123ab8ec9878627b5717f304c58c28a6b571ee30bff82ccc6c663ab298d5cbecc160521ab8bc28278c3f1e3cab0bcb49aae2ffe0b030bca896a42cd522ab9b958da4a7957158505888b762695720ab0ec48bd84112e0c910b0b482ae2f0a09e30566895826e571f83062188f2a765708e50b1a4acae163a1ed90ed587ccc15152d2b8bb887b8c2ffe3bcb0681829ac3c661d730f7587fac17e226cb05094a8ae2f0a1ee30bff87eec150e254b049287cb419261e0504e68ef2c5f970d0311658e1a414d53bcb8f718e68c2ffd33cb8b1e8e06247972f9318854f72e3f9a1f2c96e5c7dc42f0a1fbb05438249419921f2c90e5c5e1413c61fbb0663898724d970b8504428ab2e179a17529965c848c170922cb8bff8340c2ea636d905354932e105a09f504da87cb261971e1b068d8221c2e0e2fd89ba5c5e142d5217f90eec4ad2e2ff2098e99a5c278c2c2621389ea5c988419592d4b8bfc85aa42bb1254b8bc28278c3f760a8706638249474c21f2c9b25c200414c20c950ae0827a264971fdd05714892e3d5a161b064d8786c1536094705c38c82a609716d305164812e3dc609e30f3e8294c3da63b8b99108284a57171f930f664ce2e2d5a17ff104585c8c173a3f1505b54e62e2d5a17ff0f75857ac3c661733053585aac4d4a0d029545c7ab42c360c9b0f0d82a6c128e0b8710fc82b8a51171e230b118822e2d5a1ee30bff855b45a160cab05298fc5266170b850b58834145e092d0b8b56855b41a462fa905554a42e554609629885cf7cc3dc5210b841185f0c43e52e0b9c0582e126c17306106564982e3d5a1d8705a38c82e17da0ae30f8e8338a58171e3306558931248170b7d18f94e02e3e720845059c4c02e12460b749005c7b0c66413ff385c285ee43c7137f38aca87d524fe70b8504228291478f933f38f19829ac51453df390f98578c73e535f38b3e897ce2e9a08529cf9c5ab44b2617fe98f9c2ef4142521f392718bb8a7de715eb05094bbce2ffe20f305be8b3cc2d5a2a19044a88ccc56c52cf384728f2cc170a2363163987ee45dc520f3840085ab42ffe3a331d598340c192a0895053582b943c661e810655821942ad929738b5687b8c2ffe179d05ce825f4112a0a130fa582a4c3e660aeb05314b1ce2ffe1eeb0af5878cc2e660d4b053585aac5f6721a306814dece2ffe16330599878cc2e660a6b146282c0a5b6715eb04d58e88a4b670a0504294e6ce1a96174b1d19878cc2e660cab0f75879ac74453ab38bff858cc62660b329159c33942ad93cb3840082e142d5a17ff05e982c0c54323da90535878cc2c660cab0672855b46667086515ac48cce2d5a17ff0ade82874183a0c9511318e8ca62671e330b99829ac2bd624329b19c5ccc2bd62c029d19c5ffc1a96174b0f1985ccc3dd61e6b1219cc7641a0538338b4982c725067080105c285ab43dc617ff05e989e4c135a3d4917c98578c6fea3b0d0f198282c3c160b8b0ae587cac5ea6179d05ce8258c11d60ceb0575834cc2e661f330f25879ac3e960b03068a82ef419820a6497a9c20042d5a17ff0681879ac12d617330f9985d2c19d60a4b04b18217410460c5d06118345419821e810b108914c2ee20be9058c83214129216d49229c5dc4170a1fff0b6285b54109217cc97c9c5ffc7fe2254293c9c5ab43dc617ff12718bb8c2bc63a3518c98964e2ada34031f8a832aa632716ad1c9489a4c183a369395518358a4d2708010f7185ffc16062b710535859ac3cd6096b1112878cc1a6617330f9982ecc3be60a0b0f058332c2b960cab0ec587b2c2e56174b06758292c4e060d1504b18348414a616530fe187a043cd217411df18bf8c18aa1695056a8d5f42ee21591047882fe25fc717710fff87a2412993be38bb882e143ffe16c505f48dc8443c60ad50b4a831542e12094c90f1c5dc43f1215909771c5ab43dc60a131d86878cc195633bd0ab68358c7e2230809271c5ab42ffe1eeb0af5878cc2e660a6b0fb585aac4ea20b0295b1c55b441220d4a91b1c5ab43dc636630ab682aac2d560d330b9985dac2bd608a31fd14d98e2d5a17ff0ade8307450d20a629131c7b8c1a961f4b0f1987ccc3dd60aeb05098294c14c53fa390c88298a5f4717ff1748858cc166608b30f1985ccc19660a6b0af5826ac4c4539a38abe82df441460a1290d1c5ab4192a3eb9044a4da8e2ada097d05094ea8e2cf20b849551c5ffc3ed60ceb0f1985ccc19561eeb0f358988a5147157d06814c28e2cd217389051c5ab42ffe1eeb0af5878cc2e660a6b0b558978246471f710f5685ffc15fa0c2d0464894742fd226549091c7ee412c53e238ffc85e125c47156d04be8340a4c470d031d11c5ab43dc617ff05be8c29278471fa90ab64b08e3d5a09e30b4187a0c19c5282393e1875da604708010b5685c94578617ae9be1ccb0c142527c384728af0a77871d790bc24af0e170a17ff0ad28fb0c1a2a1dd30ba58a784758529c384f18584c159a36589f61c23944d852ec38f868568c2be926c391618e992758717ff1d328cb0e177a0b029161ce4e41a293cc38b0d8596c640134c3840082e145d223051058a85694174a0a350f40832c416ea1d710bdc82c8a468717850bfc8323a5a87082319de4d50e61220a6a92a1cd00c1a0539438eea8eae252871771182882dc43ae20bd105f887cc47efa0d5f0f2f8c76244870aad19e2832b2588708050eec4d10e1a3609290694833b41676164711ac4fe0e2f0a09e30ac287d4c11a60a990656898841a753d838b5685ffc3ed60ceb1cc1c78cc2e660cab0f358fa0e16060d030ede893124d070ab10b9c4ea0e10de088d0ed74ca0e2d5a248306b18258c18862f109241c5ab4660617fe9441cf40c2fdd30838fe185cc43cc609710fac834e24e07) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2237171b878cc195633bd0ab68358c624225a904754b8de3dc616cb0fb58c4841ac616931a01488de75d21f951f008cef2686f17850fe68561415461ed2981bc5ffc548e0a029febc5d344b652fd791f38af5a6faf2ddb1c6b49f5e2e661e6b18f34af5e3b422d9712ab8c85c2f0a21d7048682f9c146630d70fe34875e170a1fc7164e82c6c2e360cc71e008aa8c61ae0be70b3c8b76c12c638d798858e62c782d30d78bc2875e42ffe2c9d064d82a6c170e228112c287f546ace08670ede8879a4aaf0b850bc285ab42ffe09d305e98c76417ce1eeb04f5857ac3af21e33069985ccc2d961dcb0b5587f1c593a0ae1064d85e9c15360b871140896143faa35e71fc38219a5b2f0b850bff85fd4712e0bd318ec82f9c3dd615eb0546832343e1a1e330b9985e9c14ce1e6706a585aac757138979c8b8fc5c17ce2ddb190b4fc5e3dc617ff0546832343e1a17a7053385e947b522c730ade8b1ec14253917988b89f9c17cd311785c2859e44796310b1d86878cc3dd63c17190bc5e9c15c21fc69e0bc5ab42ffe3fe71d198340c112a1e6b042e8d6627fcf16ad14b985e74543127e78b5685ffc151a1f0d1e7348f9e2f0a1fc90fe34b79e15621d709af3c5ffc6f5239e78abe8339419a931e7978d85ffa43cf1fd51bd48219c62421da50b6589aac65cf1e330f758c76279cf17a70f338bd9c1a0638a50ab6832ac3c660d4b14484bd9e2d5a0a6b0f35878cc2e660cab0ba5855b42dca08949ab3c5ab42ffe1fd51bd48219c74ce0bbd0581829ac58162a469d33cef2c548e28c69933c2a3474b5226786008331c2e361f6106b08df2270cf16ad0bff89e9c16063da90f3583474723127a78b56828742c3a2d25064a48e9e2d5a25a70bce87e7476c125a78b5685ffc1a063a330f35822542e660a5d128849a9e4bb60cac9d53c2254192a0b710eb882704594f08a10f404d29e2e3621da9253c55e42f0938a78bb882e142d5a1ee30bff855b412fa1f9d0f7487fcc10161e330b9987bac18960a130bbc87de42d8931278400832ac13561e33065987fcc1a9608b30f74822546c963bf89613c2b8c684f28270b714909e15c62fc70b714a09e3d5a09e3055187a8c7d352fc78f568278c158608c315e3c2fb41946089291e3c7cb4105a1fcd06848224c7eca08c31a884c71e3d5a1d8705a382b8c2dc61ea319404eb1e727a2c9c9563c9614593932c78bb885ffc70420d0305f8829ac13223d609463ce7ac2ffd30c7860282492418f1717041a82eba5e8f178512a38ad1c12493b4786988e0ea568f1f710bc28278c2c0a15891a0c4d51e6c420aac92a3c278c1776087b0f0d82a6c3e8e1e87044982b3415593a4784d1826e2548f16ad0bff829ac2cd61e3306998572c19561ecb066a833947f0f156d0ede8c4826f0f0b850bff8231460a23639068148e1e13562a7906598d61e11662e9092c3c26f4140539878ba98861c53921fea90c3c20042ee21753040d8306c14360d330b99832cc12660b7305858262c3de60bf10b98835242e721671145d85c843cb217d10f404cc1e2d6a230785b88805414552d078b98875c26a0f35e504f14941e16b21e589c83c7dc42f0a17ff057e8256c2e761e470684833f4130a0a989903c230c2e9a0bb49e03cfbec2f092c078fb885e1412b6173b0684826142f221e989ffdc2f34559617310b11835243d223d3a99fdc5dc4170a09f905f882f3455961731143d8588c4df521fb866185b8a7df73f3b04c2894726df7089b05ed49bee10020b850bff8c1442e6216c506a487a443d023d3b045485f442eb216710630833042bca0b1d0faa876f42d29237b8f748f08c10021ee9128c8a56a72f717ff0eb98b6ec3c661dbd16f24b9ee13c6165b05ad8786c153609470b638b3ac19c52c7b84008beec2ee1247b9cc08342270f73e390b0b4a1ee2d5a0cab0ab68588c4cd52fbb8af082f843cce17ff05be857344bd60ad49eddccc043ea92dbb8b5685ffc3ae617730f1985ccc14d616ab17114baee2f0a09e3056d85b6c3c360d1b05dd8221c118e0925187087cb2717715a313054a2ee170a0b05069c482ee150a0ab89f9dc7dc413c6095b05438331c1a1236990f9648cee3c3609469e9dc77cc2d1616690f1c494ee1a7225bd1ff94a4ee2d5a1ee30bff8258c1ac60c1d19de8294c14052a3b911d85e126477243b05c2488ee18b216569e1dc2e147076203b121dc7d1479b5383b85c2879c42e8a1570901dc5ffc14e61e7304b9878cc2e661f330655879ac3e9631aa96edc2e142cf229da92edc7dc46ab609e294edce4a446663da890edc7dc413c6095b05438331c7f420cad0ba687d3472b53cdb85c282b1463b21eeb14e48f1f251b70cad06668c06241b71f7104f18261c3b0e1e1b0b8d8221c12b60cc71fd0832b46ab70ccd04668e56e40c20d0894adc5ea43d01315b8f718304c11ce0d37198c8d8e460a13a5b86008891464b70d610fb08350278b71e3305398d16e61b23678922dc87e43d59385b8b568258c1ac60823174c4fe6e10020ba1043087a024f3717ff1ad582ef46f65339b8400826ac7ff20cb305d0821847a09399b8f568278c134616a31f4dc2fb43e8608929b4dc5dc4179e09d70bd382fc265372b11170548a6e2ee20a6b0b35878cc1a661d7306798b662613717ff0abe833942da92f1b85818340c177a3bca9d8dc20042d5a1ee30bff82c942e4a1ecf05b7876bc1a2a3a3306a585d2c3e961e330b9987ccc3dd61e6b05758cb927837165305094b06e57d609249a0dc5fe4111d241b8f718358c12c632830fc18ffae2f862aa897f5c842c521537eb85de88f2a4fd7210b04b14efae177a159295f5cc12c13c533eb84c288c8c124a1f2d15c58278a4bd73f150ae54e7ae77960d0294f5c7b8c2ffe0a130f758cfcc414536eb9890855b24dd71f710bc28278c2b1216051ecc87cb259d70cc304494d3ae2d3a24eb844e85b8a71d71ee317e585ffa61d72a9104e1829d27ed715c305ec4bdae2ffe157d067287d5276d70a850bc24adae2d5a1ee30f818220c2cc5) (ReplayFast.packedGroup 6 0xb4d11e350f062ee216ad0f7185ffc192a0b710bd282194143a1e1d050182df4142623491f545470610022e913b8083254112a2fbf19e4878cc3d020a73189e51b067c7e0c96bd60dfa04bc815ac19a1b8ee2ad5830b850b5687f54a1821f4506628c7643dd609eb0af5878cc1a66173306a58772c2d56315f0ab68f36cfe0150c1a5a09f602c18316ad0b1982ccc11661e330b99832cc14d61f6b0af5826ac12c620df0ab652d061002177124a08280419e21dd734a0878cc5f7e1da52ca082d2c1a661db30b08565063b420c94b4a0c56cc2c214941b7208befc3c660d4b36c09f9063b422ebeaf20cdbfc2d596e41840085dc43dc617ff29c09ae043b7a1da528208352c1696174b0f19834cc2e661eeb0ed987b2c2b561e6b0eca8280c2d120b7d0b088284c2d823832a820c20042ee22ebf068a85d0415ca1e810b19878cc2b6616cb0b0885a243b296b8185eb95c0473665e80a9c0c2e14168a39b33f805f60658fe1dd736c0c2f5cae0239b32f40876e4170a1785164e8586c2f721e1b0f2788d0c17763ad8bf40dbc042ffd5e818bb885ab43dc617ff3f808befc3c660a730fc58592c14d60b030681855f416fa156d0b55826ac2e660cb30bb9857ac1166305105098ba4416e21d7104c98fdf45aa20bf0bf80c5ffcee026f019ad5856f46f65770197488c9faae030b850bc282314168a73010ebc8d7fc3d3d7301840087ab43dc617ff1aff87a7c3b422c9d0b0d8246c16361f1b064d8786c1a36171b044d82a6c13b609470b038331c2ff60b871f1f88a041a3e1e351fdc8fffc3c6616330ae587bac5f7e1e810bf68c9fc2f4a0ae505f682d2c19aa17690699827f416fa1de90ad58284c2e521643058e4fffe14e60d4b0eb8822546b720d31134287d94163e2ec30f274d7fe2d5a38ff17df878cc14e60d4b1e7f8ba446dff09330459834cc19661dcb04d58eefa79ff080105b88325413823c549c7fc5ab43dc617ff04d68a5fc3c660d4b053587dac1ac60b83060e8787414060c9505be8aef45d21297f8b198ba4464fe174b0fa585ccc3e661e6b05758a4ea64ff0801064a8cccc11292c7f95df8ecfc1aa229be9c3fc572c5f7e1e6b05758c57c52752fbf8b568572c19563bbf98af855b2577f0b850bc2876e4537e2b3f0ebc8791472bd39bf9c338d2fa537f0b851fef82314168a3e5e975fc20042d5a0c95044a87694174a215e915fc5ffc6f660bbd145f4d2fe2d5a23a71893855b2517f1ee30bff82ccc70d63ab30b99825f47de53b3f94ef8acfe2d5a17ff18f3829ac2cd61e3306998572c19561ecb18af8fe1a7c7f0c8d11408909a6c7f16ad0f7185ffc1a96174b1d19878cc2e660cab0f75879ac507f0b030ede82ef46d453fdf8b568c79c50be0a6b0f35878cc2e6615cb065585d2c62be0c950ed2855b253bf0b85046287914168a3e1f1caf8f97a4dbf0d4b0ba587d2c3c6617330f99832ac3dd61e6b05758258c52be20df8b5687b8c2ffe0b9d05e18c7cc14052b5f84008ba44192a08950ed282e9467921e809cafcaedc3d6d295f949d855b262bf39e70bff4857e15ca391e9f2fc5ffc50be2b1f18cf8352c2e961e330b998a9bc3cd60bbd1867855f41405285f8b5685ffc5d2216330499822cc3c660d3306598352c3b9609ab10b787694102a156d0abe83352633f08010bb885ffc563e0d4b05a587d2c3c660d330f99858cc3ae615cb0f65825cc17e20b710ae8832243d021f950572827f419a92b1f840085ab4192a08950ed282e946792391f867289402523f0c95044a8769445653e1f8bb887dc42f0a09e313d785bc41712336f18f787684593a16510b0d82c6c3c36171b0bad82eec12b60cc7068483014124a158510558224c3b120c9304e88886454dd31ef8fb882a3c191a1da1164e8d3642c360b1b064d85a3c3c36171b054d8221c128e095b066382e1c1a1222810fa68fd942dc608c312a54cdbe2b4a216f06a582d2c3c660d33153787b2c109a0b9490b7c32546cde386f17484d9be192a0d1506728a1ba54df1ee30bff8572c3dd60a1305e682df415a9386f9f00858ca50df16ad0bff8ba44102a08b3183585e524f5f08010bb887684593a09610b28829442c36091b058d87c6c1936093f069f8786c1a36171b044d82a6c2d7e09470b6d825ec12b6177b066385fec170e1ebf0f4a88a04137e1f3f055f856fc17fe1dbf0eff82efc2bfe17bf0fdf821fc14fe157f0bbf8cf3c197e16e3057187bfc504e2fc7057f833fc126a1de51a6787dfc117e0d4b0ebf823443c66167f0be58ecac2e7d33cf8bb887dc42f0a092d064687c34699e0d4b0fa5878cc3e661d7304b98f1f417e20b0906848261415920d310eb84d33e112a0c95047285694133d30cf8b568352c16961e330699832ac3d9636ea95a7c20042ee20b850bc287ffc3e0208810f70827842bc20be10ef88309c3c4e0aa70ad38359c2ece0ce704f38bf5c3b320cc50f2282d14164e1fc70fe48768415c22c9d0bb0825842f4e161b048d82c6c19361e1b068d85c6c1536159b0bad831ec11f6088704a3825ec12b6177b066382e1c780234f70fea8594414a21e950433824fc1a7e1f3f0b5f87afc137e15bf0edf82efc2f7e1fbf1b7b8aedc17ce1d79114082afc17fe1dff0aff827fc2dfe08ff05bf8afdc191a1f0d0533835943cce1de50ad282cfc11ca0c7f04bf85cfa57ef0cbf0b7182b8c3dfe2fc7057f8299c1aca1f7f0ad282cfc3afe1e7f063f4dbde2f0a17f504868303417ce1e670ebc8b3de45022c269a7bcc9dc10ce3f770bfa8583443b60a669fbbc5e142ffe2bb705f3875e445022585064687c3414ce1e670ad282394192a0d4b05a5878cc1a6615cb0f658335413fa1794993bc7dc42f0a1f1104a885e443d2a0d090602833343b120aad06aa879543f7a15b50bb24aede2d5a1ee30bff89cdc13fa1dbd05de882dc3c661f6b04b18b2dc2ada0aab0b55834cc2e661dcb0af58f06c15a92cb78f718339417860cd50509890c43b9520b78b568572c195622b3066a49cde2d5a17ff181b855f416fa)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa332df88b274185e091b058d8fee41a36171b0f4085c1cc8120cb10bf6858bc3e1a54a0a304c20042ffe0d633604970243b7a0c4304218315415820c30ae04cc724c8116c098fff87cd4129974098ed282e94c81308010b5687ffc5d7e0d4b0fa5878cc3e6616330ae587cac195609730f40855b43ae20cb123f8c2c842f9a309aadf8c5e1414664d10a5f8c20042ee20b850b56987c416a2175128f882314168a09710539825cc3c661f33065587d2c3b42291ea8f8c7684787561f18ed0953c283e31e573f78cb52c2f095ef18eb987bac3fd67850bb78c2e146c7e0b45287051bc611821ed8bd78c5ab42ffe0ce50ab6876f489c20b55050150bc63b7a37eabe78c5ffc15fa0c990f4c85da419f954f185c285e148dc21d99046283314168a641139b8828ccdee243710ad757dc677d2159ab7b8dd5c4c6e20a3f0f1f85f9c3dbe15ef0f0785e5c96e33c5d1e005cdc62f0a0979253858dc6eae209b6a1b8d43845d7d7d718eb88921412e63c9115af5d5c6a1c260e0aab8c5694192a0d4b0fa5878cc3e6616330eb9825ccc2a161718fb885e1413c60cf9057c824929ce31f7104f1856343b1a0b670b7b825bcef621696a538c7dc413c62ebf06a585d2c3e9650e10f1985ccc3e6616330eb987bac3cd609733dd8856343b1a0b670b1b85bdc12de16970f6f99ec4ef631f2d2bd8ce174110d67b18646985442b3d7bb18f568278ca36252b10b7687bb4197a0abd0f5e976c62e2616e70f9b8565cab631d8f114e916c62f0a163b16038301416221618b8d8c5c6c2c7551b18f568278c2d061e830ac1878fc2f1e4ab106718351c1a3616bb1ba556ac63ae2493105b852ac6191a6151042f54ac63ee2178504f19e2c419f20af90f538235c14ee1dcf1a2e8345af1631785239885c9c2fce1d7105b89854413a265110b338259c3d8616a90bfc88064a9a14731b488948c42bde1e0f0fc7826dcc661533186b4882eac6636151062f9f4c63ee217850eb882dc413a241310bfc8b174593a09851c8882c6a926308010bb8877442fa22208a098c5dc42f0a0b09060287d3416220bf10ec485cc43eb616cf068d82a142f760924a918c30043ee217850f569db4412821e2905948295c3b0217810fb6833b43b6e6ed12768875c416e20d3104e89944419ee54d10b8d87aec2cf6157b06038781c16ca0be524e896744bba20d09060285762bba309e30f2d82d6c1a360a9b05e385b1caea20892ace8c5d3411860a74a4e8c5e14130a1791041682b243bea0aa3175d5bb46191a4ed1b0a887ddaeda30c0139a8879043cae4ad10646985443fad4ad18eb882dc4c2a265110feb830dca9a2171b2668c761c450231c6aa68c5e143dc609e30bff8331c2b8e17c72ba88224c19260a050ba68230c1426085305be8961aaea31ee30bff8314c686e0a130f3e82ef414057351b0a896e42a6a31785164e8586c12360b1b0f0d8346c2e360bbb04a387b1c2e0e0cc72a5082494415637ab12a55854698221d70a0a8c7dc42f0a095b0fed85cec3f760b070f8382a1c3c8e5c51292883424e4a309851191549463ee217850bf88301458355c518bc28278c780e1f2d0b0985614618e1eccbc28c5dc43ee21ee304f185ffc3dea15f5041687f343b860d09044982c2419260bf1050982df455955b91860087dc43d5a6891065282a943d4a1f0f0637832343ae20b71069882744ca22166f3d488876c2e360c070f0382d1c10ea17b50f7a857d416c61f4d04168ee646fd20d08bd48df2442e360c070f039ca462f6a1e2d0f7a58a4615461fcd0b7a5f2463dc609e30bff8331c2b8e17c72d708280c3cfa0b7d2d605a2463ae20b71328895b843d5a4d1105478267c593a161b048d82c6c19361e1b068d85c6c153609470b838331ca9420b870eb6828f4684e224aa688cb274ea230b1b19ec97d82ca2308010bb8832c45be1591192f887a02d22317ff057e8205c2e2e0a170bcb875c498220c9706469e8442e3666118afd830d443b57a118ec382d1c45020ae30b718c71c158608c3054b8b0e415621e16a608c20042ee271e105b859046100217710bc287f243c4a0825040b8565c172e0d170b4b8209c2e2e0a171ec08596c12b60b5b0f0d85c6c153609470ec385b1cc3c20d4b0fa5943843c661f330bcb858cc3ae609731f1f875c416e20c9738f0c2f447f722208b0f0c3254c1c215a5236085e5addc30ba50ab6827943d0156e1864687c34133d46e19cd98bafaf5c315a5064a56b862f0a1ee304f185ffc137a0bbd05098314c4a3a3c07044987b143c5a08c30429513862ee217ff0ede8f404624216890b08543864dbe16acb070c325456be1da5306057d862c360c9b0f0d82a6c128e0b871f1f51d863fce6b60bdb0c251c170e2cf6b5b0c205c6c3a0b850bff82bf4e0c20995061a827ec2bf61e1b0b8d8261c3e8e0b472b3085e5c17a67e4106a585d2c3e9639b30f1985ccc3e660b451c3f559867c7e0c970ad296504170a1ee30bff8352c1696174b1cd9878cc1a661733066287bac5f7e1ecb0f35876f47a020a0304268b00ae0c308010bb882e142f0a572106a585d2c3e9639b30f1985ccc3e6608c5066282d142c661d730ae587cac5f7e1e6b04b982bac2c2e315f149d85e5c5d220b710eb882744d5420ae50f40857447f720bf1064b8a9bc2e6216a90bfc87b0c19261e1716ae87f62d54308010bb887b8c3ffe08d5066a8254c2c920bf10be6857446d7154a18bc287ab42c360c9b0f0d82a6c128e0b87114082fb415c60ca30f5189474780e098515f555c86170a6a2105a287d14f5822aa33e9085e5c3b42089506728bbcafa43080105c285e145d2217b9064a8225440761e170572823943d020a9704e087e943e1a15a31c1d8325c1ad20a85069887b0c2b720ce3119d826ead4430b850b5696084198a31d93d60827ac2bd60d330b998772c2d56315f0ab68768464fd582185c297a04118a1e4528e0858cc16665e410f1985ccc3f660a730595829ac17d615eb25e056f0617062c03050152f063b4243c0b9e0c7dc413c6) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x22aabb9cd9ce417095739857085f3ace731f6b0b758bc543c660cb30b64858cc2ae62102b19cc7dc413c6158d0ec68567c3fde088d0b96554e615c21576b29cc5fa419314539ac9c85fbaf2736cd9204c564e660a2345ab49cc7dc413c6095b05438f6042b1a1d8d0596578e62d5a1ee30bff87dac19d61e330b99832ac3dd61e6b141f8340ae47342f10bff548e61ac61783042188f2af8730cab0f758e88ad873171b3a1c530e612b2374aba1cc331c78024f58b21cc786c2c3658d8bc1cc5e142d3209c50acc520e674463ab2b81cc5c6ca0730b1b2c6c580e63af640398f1e82a52ffb317d52e6c57f66195616ab04d5878cc2e660cb3053985dcc11665ab0b5ecc31643b6d4bd98f568278c158608c3141c50f663ee2095b05438a36c15594dd984f185b8c15c608c31ecc517663ee209e30fe6820b411260d0904618880ac3b3161b058d8326c44961e1b0b8d82a6c128e0cc705c38d09af5b30b4d1aa38f8fad5b30b4d0b3282ed2e5b3178504f1820cc2fa60892be6ccefa478015cd9ac6c9b366163632690b8d8256c198e25db1fd05e36617820930ac6cd5864180168d98eb98e0b43c663b0ca86cc5dc42d121f09055a5fd6686b217aeafacc268c6df16f598f518dbe29eb3095b05438331c4d4e3fa0a3acc768460a21d730f198352c15c21daf274c82c5286b35959058b5f5663dc617ff0ae58772c3c660d330535827ac9a3179598fc687cb2b2b30b850bff9aa643b5e605905e98c76413de1eeb04f5877ac3c660d3306598352c2d961dcb0fb9931642c1a6698a92cc7dc43ffe09cd0be687cb417123a18a62cc5dc42ffe0d150afe85ff42f2a1d950b4482fc43eaa50598f2483352c0b317710f7193a64ab3209ef0ed093444162a086f06a582d2c3c660d330eb98572c3dd61ecb05159b864b3320a1305f882f345ad5559985c285ffc2cf209dd1d8d5666617a20c4d055a5266617e21f310ee6875d2c3331ee30ae587bac142615cd16b553a66121a160d04f799a669a22086ea34cc278c150e0cc718d25aa66170a17e5041a8c99c13de16793a4c85fd4141a609905375d2669132651904378ea0cf13321db0b8d82c6c81314899bf8c829bc2e1a60999c9e9026664b60c00bf8cda4643dd61deb0f19832cc14e61f8b0b6587dcc3b42177105b8875c43e6234fd05f887c2417295d1985b888b643ae14d1986818902c160555198b268564aca33084d0bc19b86459320cb4b48cc7b8c142617c30ae68b5ac2aea0bcb0b99834aadc3317ff05de821343b29561985b0823841a8146198f1985eaaf433171b18e3568662d5217f9233452866180a0d08b90ccd41c5dc15219931087cb2c4333f9b0f749ffa413d15c19841a8e96ad833161b058d8326c3c36171b054d8251c198e0b87122d8aa2c2dc62fc7141390542ffd308010eb882dc43e421ec10f4055fa6100216ad06148ff742c1d5be9840082e142d5a1fff36b483494164a17250f928769c19ae16d70f3b87b3c2b9e1e6f0ab785dbc15de1e010580832541a960b4b0fa5878cc1a661f330639875cc2b961eeb0ed987b2c2e56097305758c76486d208c505a282c5c6c3a1771387496fc43ae22c0505f8831242c9208d4b874c5dc43dc609ef04b18358c3ae20b7125b48284c2f861fc30f58823c42c226c0905ca52da63dc617ff05de85a4c3b2943698f7185ffcee522a18b6b4c20042d5a1fff2694820a418520a290b148249c3f2e0c570fdb821dc2cee0af70f7b877dc101e086d1ef2921a4182d46698bc2835a4150a092505dd87eec3c36171b04c38776c67015c699988829cad8d3165b04ad82d6c3c36171b054d8251c3b0e16c71f1f521a6170a17850bff87f24af521db906128ef0c2c1e0bd31fee55ea6170a17ff3f548274c2ba60bd30b2287d1463b2160f0f75827ac3c660d3306a587a2c2ed60c95044a856942eee0c8d04729c6a611ee0d231005824e4176d7ea985c296aa42c1e2c9d058d85c6c2cf20cc71e008ff72b5531785051987b8c2ffe2c9d0b0d8326cea221e1b054d85ddc13b60abb05c38569445020c9506a587d2c3c661f330eb987bac12e630512b948f6a4ee53240b1d1955ca6170a178505a2856dc16e209d105e8885742d527ef10bfc82edc3bd208b9162e534a62f0a1ee304f185ffc3ffe61490aef82f7c3ece1e37049b827dc125e0d2f0eb787d7c3d2e4fc90ede87694192a0d4b0ba5878cc2e661eeb0f358c764cf120a033b78876642fbe098f3ba4875e416fa0a1306498b2742c360b1b0f0d85c6c17760cc7044985f4c52c94fc98fff96f24fe9217df0bc2875e4c7915bc985c285ffc2ba61dd3066297522c7930b850bc285ab43dc609e30bff87ffc5d7e0d4b0ba587d2c6c7e1e330b9987ccc118a0b450b19875cc19561eeb0f35825cc2ada157d050182ef414260c53164e8586c16360c9b0f0d85c6c153655713eb882dc4ca220947066382e1c3b3e165f044988a0411860b0d041985b8afe930b850bff82f4cede22ebebba4c7dc42f0a1dc904e49ed261a12229d04ad5ad262eaa0b5535605cd262ea609cd1e0358d262d5a0ce51aa18c79aba9308010b5687b8c142622bf0f75857ac3c66173306a585aac192a6ee1044a585262ee21ee325f882de42d4e0b570fab831dc139e1e2f0b9782abc15e21ef105f187f8c170a17850bff8245c3f921659344487684e71209af05e991e22b09316ad0bff8352c2e961f4b0f1985ccc3e660cab0f3582bac2ada3009068159e263b4a2ba8a3c4c5ab42ffe2ebf06a58e60c2e95738985c285e142d5a17ff0519875e4593a161b064d9d4443c360a9b06178276c170e15a51140832541a96174b0f1985ccc19561e6b3d4487d141a062ba912625ea26170a16ad0bff972242ada157d068182b147f726408ae44c7ab42fda0bed0bb4877a42d520d0ea244ce4942d7578898aca8780ab11333d91e005a226170a08c5066282d141a1e1da10bc2825e4100217853a04832541a960b4b0fa5878cc1a661f330b19821cc3d96172b0eb5825cc15d61d7105b891824135e) (ReplayFast.packedGroup 6 0xc98abaac7dc42f0a09510bc883424180a0819061d828ec3c76093b0f0d8346c11360a9b05bd8321c19b61efb193b5e5563ee2178505cd858ec12a208190bc89286282ab1f710bc28278c2b1a1d8d0b7b87b7c593a0a330b0d8988411596a558fb88278c2f46090d2232834d4ef2a158d0bc682bdc2dee1e6f046f82b7c593a4db90b0d85c7c3c361e8f063d823ec3e220d550f2a87ef42ec977958f568278c972a1eed065e82af43d7a55b0a5cacea8c872a7c950ffb9cfe2872b08010bb885ab43dc60b250b9287c94134e0cd705b7833bc3e2a0d4b0fa5878cc3e661d730ae587bac12e60aeb182882dc43ae20d6304b182f442f060bf10509831242c920a530f6a5f25610025f150f73822dc56d61f6b0b758f2a43c660cb30fe882f442c661d730ab989a0497ca1e80af8ac5ab43dc617ff290a9cc542e7a08e7069b8227c17aa37872ab85cc563ee2178504f1936e416ee169f164e8586c16361f1b06478786c2e36089b11a1830ec15760bbb04ad8331c197609790b548f004124a09850542856141a12095904498bd8447561dd8a90ac2654882a2c9d058d85c6c198e43051e0099b92a82b0801280a85dc2882b0c010f56878a41a521e27042b9e792a02b73e506b187dac2dd63ca90f19832cc3fa20bd10b19875cc2ae61e8105f892f9660a23bd8b9f2c20042ee2178304218d00c40623d491f948de44789265e58fe89179617a22208bcf2c5e143b6e1f113622825e42ff21d83040c8358c2c763ca90b8d827443d7635d8b372c5ab43dc609e30bff8586c16366cd90f0d85c6c18f608fb04838221c3d8e095b0bbd8331c131a4a650fc68233411260c5339b282cf42e7a08e7069b877546f0e0a030535879ac3c6617330b19875cc3ce66150b9b2c2e142ffe7a65046287914c2ca0d631d7487dac2dd608030f19832cc569e16330eb9855cc78fa6150b0b2c7b8c2ffe178304218284c3dd61e3305398352c3baa3cfebd32c5ffca20a1dd5291c529963ee2178504f1822b4105a1fcd0f4a8342411263a590b028aa442ec9446585c291fe42cf25064b432c775411ca39b3044a541962d5a49a50b36879b42e061ee7045b8303c15be083f0fcf8adac593a1f6b0b758f2a416361e33065985c6c2c661d730ab98331c60a21d711e009944443b60d0d06af52696100217710fb885ab43dc609e339fc9d494164a17250f928269c19ae1e770f3785dbc15de1e010ed6821bc3e2a2c9d06a582d2c3e96161b058d878cc1a661f330f0d85c6c3ae608730f65875ac12e60aeb04438256c198e305105b88358c78020c310ba182c243e120c89064982a4c1a120893042a830b47c2a17aeba92c7ab413c656253be287bb41a7a0cbd0b5e85e7c593a4db90b0d8327c3c360b4d047d883841aa956258fb885e1413c6158d0ec68359c146e16f704048567c593a09790b0d8246c3c360d1b04438316c2b76172d0456834343b8a0a5f05d893014ff894025b288875c2ff8b096317928770c59b20b4ebbe2c5ab43dc617ff396282cf42e7a1f3d05fb87f7c2b5a1de305cf8b2742c360b1b0f0d85c6c110e0cc71e008876c1a1a1e5f2b628227c17aa0a030b35879ac1a6617330eb5833ac4f9156c58bff82d34115a09cd0eea823947b760a02b962c5ffc9b7241052e62999e4ae895cc5840085dc416a21751042b832dc2fae383b164e829cc2ae66cd90f19832cc1a1a16eb041b8358c12c617c316a155d16170a5905046290c14a70a0d6304b18760c808a6c45164e8586c16361f1b366c8786c2e36089b0acd85d6c18f608fb0ffd8221c12b6177b0bfd97114169a5f05068685f0c1046093519de878cc14e60d4b0eb882dc412ea09d10f8a8269418e95c45993b82a3ad88b0c010bc287ab43c520d290594876dc12f2374b0bfc87c443d7671b1040c50116180217850f56877143f8a0c251e008a3a4198e171b058d8b274165273859ba5876daa70b17850fb585bac79521e330659827442c661d730ab9875c4ca224e850ee287f14184a3c0114748331c2e360b1b1aec8b2729d0b1f710bc2952143eee0a8f164e825e42ff2161b058d8b1743c36171b04c285d6c12b60cc71a5583422a90b0c010bc287ab4be0a2c9d0594833dc3b6e09793f7883434d8721ebaaf82c586c16366cd90f0d85c6c1a1a159b0bad831ec11f6088704ad85dec64ee168ea182c5e143d5a09e30af685a0c2b06178f164e825e45332374aac82c5ffca20a09630eea8df5aa20b17ff0eea8aa8a820b1785068f8775c16ee169f04338b27412f2161b058d8786c2e360bbb06638f00443b60d0d058f9ffe4d80b70052602c7dac2dd63ca90f19832cc2c661d730ab9994447711700586b18258c104639f110185ffe6170a1785046288d0c5f8a092505428793a8ff30b85063c916e4bbf25cf939fcc20a415ee1df7040792dc4afd15df9840085dc42d5a0b250b928269c19ae1e770f3785dbc15de086f0f8a8b2741a961f4b058d878cc3e66171b0eb9825cc198e30510eb882dc478021dd110ed82fc41a1a1f310537573e62d5a1ee30bff985e41a7a0b3d0b9e8239c1a6e0bf7046f87f7c2b5a17ad0ef185f8cee722c9d06b18258c2c360b1b0f0d85c6c2b36175b063d823ec110e095b0bbd8331c78025179044f82f54140637870535859ac3cd61e33069985ccca1715179993b8563ac2f30b850bff936e4a37208c523dc919e488f266798eea8ad3a8cf30857051b82cdc196e17d71e3e8b27414e61573366c878cc19660d0d065585bac65060836a23cc7b8cee725fd906b1890f43f060a1310fe857ac3bd61e330b99832cc14e60b330fb996ac28f730d1f0eeb82ddc2d3e08670b8f8327cee722c9d120d82c7c1a1a393ca6dcc5ffc132a0bd515a7985228b7316ad0b36879b43dce08b73b9c8adaaa37308010b569eae410520c29057b877dc101e2c9d1fee9622416357ab98b5687b8cbe720a6d0473834dc2b5a17ad0ef185f8c6632315b0535859ac3cd677390f19834cc2e660d6304b1942e62c660b6b0eb5879cc62315f398bff877547636))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6b6d2eb6856343b1a178d0b1b85bdc12de1fef0acf8297c115a51d531ea9d1b4c4da088706438eae43c360d1b05ea8586c19f6171f3cb6828843dca0d410f8a83444134a1e54b5b6c5e1411ae0a770ee78ad243af2245d30b8575b62ffe696d050f8257c2f3e656dba36915b6c4da3942bcb6c2004ff6a1e80b4b6d6cb45692566d3b369b9b4186e0cf70b3796eb2dcdb726d0400539b62f620ac8bb36c2ebc8cd9566d863787f5cdf59466d84009beb42bae1fd7061b9c9b6c7aa486d0f40589b61a961f4b0f1987ccc3ae609732c9c5d1b6170a200511c3591b617da08e91d235e1b62b5216c30bec5a1b61a360d46a436c5ffc3baa39b32dea581b63c660d33053982dccb2716fadadd6855dc3eee47ad28ea90eb28f5b75d53eda8347ab75b73ad28ea9f6b417dd73adb6d69f6b4ebaa43ad84ca9dcd2fb5b17ff34328267adb5b080105f785fbc9f9a63d50f4082884f65a1def2c569b4b43ee21785164e85d842c36091b058d8786c1a36171b0acd85d6c18f608fb04438316c2db60b3b0b238256c3fb6327704a885fa42e227e75068482614fc9958ad8fb885e44593a08510bb08586c16361e1b0b8d8566c18f608fb04ad85dec47024d4cbd96dbf342ffd5b2d8bff82d04f4ea6bcd05f785fbc3bde51d527e69bf32da5b229d0bbd534b62f0a1d79156388a048a5b0b87054d8326c5939692d85628c7643dd615eb0f1985ccc14e61ff30599988629c5b17850b128f004bee20950a316c75cc3ce6080b182898862945b08010f7185ffc2baa2aa318f39a364e4720d630b35879ac60a20d330b9987b2c2e561e7305b885744158209c1062a85a4cd8116fcd8aea8c79a9f9b0a6b0f35878cc2e661d730f39964e2b79b15d517f55af363ee2178504f19e934146665cd0ac68763416ce16370b7b825bcf01965cd860087dc42f0a7ccd0620829042fc21fe10f0485b9c3bce1fa73b668596412a176cd8bc28566c1736179b0f0d85c6c113609870fa382d1c2d0e1d791afc5f3362f0a0ae10be78287c3c3e15770aeb82ebc569273d50646875e4593a161b048d82c6c3c360d1b0b8d8566c2eb60c7b047d8221c1676164704ad87f6c2ef6694d04568c9dc2fd24d4d04289f9d29a9b1ead04a885e448e6a1e953ca6c5d94153a0d54b4a6c7dc42f0a08cd066683424683621cabf26cc9dc2f2217e90564832641ad217b0b326c7b0c1769464d8b888e582f49b4a4d3bc69a93615c20baea526c30043ee20b850bff85f8418221e09048485b9c3bce1fa70bf382f4cd7ea166705a6822342cca1e55047d833ec3c360d1b0fa38321c6f41778d8bc29943413a61dc50b1287f4c18666d8d0b1b85bdc3fde1edf35fa9a034c6716d8d84f192634123e0a3f0ad7826dc3c1e1e3f11338224a931b6bf530c695ce4f519618d8f568278c3dda0cbd0b5e87cdc143e179f1d019203411f57a8d86008278cc11a1e1f0abb8575c11261f4704638331c158e1e1b068d85c6c1136159b059d82c6c10760d4105c882684db69608dab86830043ee20cd10f6885adca7ea1fd6ab86c7ab413c67d0d1e00857b42d060983042f82234d5b2480d0ffd5f43618021ead0bff82bf4118e3443113359436170a17ff36069c43417a66bf530865c436147e15af2806584363d5a09e3250694034197a16bd050f85e7c74060b4d0446833ec43820aaca506c235c14ee17cf051782d34111a680d05565b0363ee209e30ac6876342c6e16f73c06c7fbc115a680d8443920363c36161b204c5403618021f7105c285ffcdbea0cd10f6885adc2bae09b705e994fd43fae6bf58fe88f2a4cdea41f4a9fac2d34111a16650bda8bf247f416df585c285ffce5ea79f505e99475418bd79f5b4fa82b8417dd69f58fe88f2a4cdea41f530fac2b84123d41f58b568358c108617830ab68d00c7e5156f58ab699bd6195616ab0f1985ccc14e617731b945cbd63d5a09e3069a82d3489ea168304c18787c111a0aad10a89ab6289eb1785042c954e4e1ea088d3c9c5c3d63ee209e30bff82bf48cea2c9d0b0d8246c16361e1b068d85c6c2b36175b063d823ec110e1f87059d85c1c2c8e095b0fed85dec64ee08ad0f4a85fa4fcea08c90428828b48e6a0d550b098799414f97e758fb885e1412a217110684830b4130a7cf0a33ac8cf4758d7a75840082e14ff6a0ac518ec87bac3c660a7306a582dc413823f25064a5d1d688ea7db52c3a85ffa88eb17ff04ca961d63baa55b51bc38e6cc112a607585aa85d54bd017fb5aada8c1443ae617730fb9878cc2e660cb3053585aac3bd663b4a5dac2d1cf5b173b5906d88a04558d63b59f928e88c6f0d7db58bff82f54b7d16db584a8832643e2217e8aadac20042ffe1dd5101d8e6cc627a0c94a4dac5ffc836a50353e1a82e12836b0b85305a85d7cac6a1f710bc285ffc2ec22c9d0b0d8246c16361e1b068d85c6c18f608fb044387b1c2db6095b0bbd8331c94ca0ccd12ed83424130a17910564834c4ce6960b58b3a8b2742c366cd90f0d8241c13197735b11a9d8d4fa696735a71a875c28e6b1f710b0d82c6c3c36171b047d8256c2ef6603506845f4d6bc6a0bd1040085dc42ffe1dd5101d8e6cc3ae208952dea833945b821e8110798312416aa7ac0af1ac5ffc16e24e358eea880eaec6b0b852b1ac5b243d92305116e0875cc3c660d4b2dea5c8d616be1f0d1611588d6170a70353e1ac7b2460a21d730bb9878cc2e660a7306a5830ac16560b330fe59ff52e06b17ff281ac77547f716035866687a5474b17fd58f7187ffc3fa21fa50ab88cde42c6a2178a3eac29cc1a963cfeadeac5ffc3baa0ae5044a5cf56d9b22c9ca9eac7754140563d58b1982ccc3c661733053985dccb27175d585c285ffce3aa0bd52ab898524158a08c518ad5c756113e7314a8eac20042ee20b8505628c7643dd615eb0ef5878cc2e660cb3053982ccc3ee60b7132f2875c2a5ab1f7104f187c346f797cd5aa6a8596c3c360c3b0bfc82062a9ab1f710bc29e5542e36167b2baa8566c3b361e1b068d834ec147608190f628301466b2) (ReplayFast.packedGroup 6 0x7fc3a5e18215c2eae0ad7059b832dccf87594339ea51f0e58461e3ebde1c5e142cb26bc38ebc8d172978716ad0bff9070c63b21eeb0af5878cc2e660d4b059985aac3baa45c3844a8c9fc456559c3860087ab43f8234eb0bb25470e7782231113d05070e2ffe1dd51cd98225419ca6075107955b0e100216ad396185ffaf58708010b5685ffcf4ea72c38eea8e6cc90da7f011c8f82252b9870b4d0f618d68299871e3104b2829d2a987176104b09a95289871dd53c61d4414a8862ef2b461c5ffc569e0bd504335430e3d5a0ccd0b889e53474b15f438f718358c12c6385b0bc18ffaace8753433da151d0eebda17febda1c5ab411663d491c3c52d0e7e4a7a65141954d0e2d5a16330459878cc19660a6b0fb5826ac12c60d63179e8307456e159438fd89920c16f20ca70fab831dc139e1e2f059785cbc195e4e8305e75590e135e0bd30b5685ffc3baa6b832c21878cc2c660cab2a21855b464fe39290fa59af747b5154438b56826b419ca5849044a5610e100217ff04458352c14d6156b0fb583254112a5bd506818358c72523ec905aa85d54bc821e80b5c1c5ab42ffe16610bd0831845d221633049982ccc9b721e33069985ccc3f160a6b0fb58e7f42f660acb1a1282c0c1ac621e30b4a83074bc814e838ed0925743f9e2b493d4151a0e15621e38bd41cb2742ec2161b058d8786c2e36159b0bad831ec11f6088704ad85dec64ee0d0eb241c20042d5a5e030414830a418ae08770b3b82bdc2bee1df70ffb8203c12ee0b850bc285ffc3baa73030b0782f4c2cb23fdcb981c5e14191a1f0d0bbb823dc50461659164e85d842c360b1b0f0d85c6c2b36175b063d823ec110e095b0bbd8c9dc2b6d5e038b5687b8c2ffe43fd0636829b4167a173d0473834dc2b5a17ad0ef185f8c183e7003061f832343e1a0b9f0f2f877543c060a6b27e6878cc2c662e90b801c2e142ffe0bd318ad8cc6414d6166b0f35878cc1a6617330b1982dac3ad61e7306758ba4412c6311906b150ff62ffe75fd0f738ad3c9bfb1dd50bd35d7f62d5a1ee323be859b43e0608830641822dc2c3e6cfd0b1f832343e1a1f9f06af87684edfb080131ea94bf43d020cb10f7282dd43c56606d049554bf63fa21fa50b5a8cc1c61520c2ab67ec20042ee20b850bff82f4c56d63e490fb585bac79521e330659858cc3ae615731828875c4ca220d5f0686997943f3d477d85c285ffca8ba73dd0ed78275c2f9e1fef050f8787c2aee15d705d78247c17a62b492f3e877bcc2fa0bef0bff857547b065238b0bec34342fde7e7dade685ffabcfb75bd068682d342ec20c010fb8825841a82161b048d82c6c3c360d1b0b8d8566c2eb60c7b047d8221c3f0e0b3b0b238256c3fb6177b04569fef464ee0d090bf482324fce97fbd860087dc42ffe0afd0bf885c4412a216a106a08246c16364735068d85c6c3cca17070bbd8a70c3d2a327718815d6f617de1da13cde596f618023cc30fb85e6f6fd7a17ef130a8c1448a723ff930dec55cc578a385abf5ede4f4c57a2c9d0b0d82c6c3c36171b063d823ec110e1ec704ad85dec198e4a64b15ec30043ee20d110fe082f04da7a58bd0456820b43f9a48bd0684562f6110e24290643522f62f0a09e33d9e8786c16f61f470f4a8224c3caa16050b7d8762411360cdabd9ec5e1413c6175b047d980d43b121f7b0b028226c158e0892b69ec596c1ab61e1b044d823ec3ef62710bc9ec7dc42c5a08cd0666984f42f227b48b09ed78f4593a3bab301e578f618021f710bc28278c2ffe0d110fe0825442b361d9b0f0d8346c2cb60adb05bd87d1c19f60d090f4a8224c12aa09850629826f415923aa50fba8580c3cfa2d3cb01ecb2742c360b1b0f0d85c6c2b36175b063d823ec12b6177b193b8223ad7bb1f33060e8d492e7bb61dd3aee9b774cbba1e770ae79cb72dbbb08570bab9cb72ebbb1e0f0ad79cb72cbbb0b850bff82f4cdaba2e911ea49557417aa386ab0eec2e142ffe0b370bb7828fc17a66add24ae9b014a82a095f068685e7ad5bb2e9126dc95572e5bb0b850bff9fd742f420c612a6e9c574100265ed0f405537610020a810f5b8c8eca1ba083706869e9942fad50dd8bff87754a20a27eabfaec2004aeba0a810f5b8c8ecb209575d85c285ffce2ba6d5d0af7826dc3c7e1edf3eae83434baba175ebeaed057418bd5d5db43285ffadabb0b850bff82f4cb209555d8b198f5243c6620310fb58e7c41ac5495d84ca9f6d2e2bb09ef05e987754ab31415da8ea93974fb6a54150f4f53976132a541524da55976100217710b5682a0416a217510f5b8c8ec70760a730ab989df43c660cb306559d1762dd62c90aa2ec20042ee217ff064687c34c73a0a8105a885d4413ae1da10eea8f0eabf3b1fd111839ce729f3b080106a582d2c3c660d330b19828ace73a1e80a5cec30742c05739d8fe887e941569639d840085ab42ffe469d059285c9410de1daf05379a67460a2499d0eb95a6763b42519ca4cec78cc1a963748a8cec5dc43e2a0d4b0fa5878cc3e661d7304b997462ad3b0bd1052682ad28d3b1da133765ea76170a1ee30bff85b143bf23968a94ec31743cd1629d8ba087d0412e21f3105f8831347ab1749d840085dc4170a17ff3d969f56414d6166b0f35878cc1a6617330eb982bcc3c560b6b0f65828ac3ad61e73228e881142e821f410660825c43e620bf1062688a6c18aa1eb50efc827e43b7a0d42a28ec20042ee20b850bff878842c420d2104b882f4417e21dcd06a485dd42daa08850abe82c8a8c3b0ab1390e5e876170a0ac518288d8e4f659721d840085dc4c03a31d93d96829ac3cd61e330b99875cc3ce609710fe882f441062204505f8824846615601d840085dc43dd609eb0af5877ac3c660d330b99832cc14e61e8b0b8587dcc12e21fd105e8820c4408a0bf10f2c82484478975ed85ea98522abdb2e9132f6c58cc166608b30f1985ccc19660a6b0af5826acddd941ed84e8826a42fb15eed86b49dbb2dddb17ff0eea920e2eddb1785054285ae2cddb0c010fb88278c2ffe)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6122a045c2e142ffe0b99046282d14ee17785324f155c2e2f0a420b29059a30c8e861faf0b4f8775c16ee082f064f85c7c3f9e0c6704bc85e142cb25a0b051982e143b422c9d26888586c163647ad0f0d85c6c168a088704ad8331ca5aa5d5d058f5182e2f0a0a851dac5682e170a17ff0f4f82f4c9645520b861391d0c17ad420b860087dc4170a099532a9876e4168a1f452aa9993cc1aa20cd10504858243eae1f370b5b97fcaffe753310bc257fce170a1da10b3c96bcc136d57f38bc287ab417da09870ac38786c1a360abb0add9b7cc3d72092504028b0e2dbe7178504f187b143d0a2baab2f9c5e1413c608e904d187f74137209bb0f0d8276c128e1de904718330c13b22198bb79c7ab43d761dbb0ec39e1b4c8d95af38bff8775473665d5d2b6183254186e09a50fd287c343fae0b4d0f61880a2c9e7178527b987a9c14ee1dcf1d51856bc14662c9d0b0d8786c1776085930b853dce3d5a09e322b985bb43dda0b130b7385cbc170a1da121b9859e4147d43738bc2828cc593a0b1b0b8d9757412be1f0d21ec515ce2f0a1ead3239827b42bda1de705579d1cc14661da1164e8586c3c3609472eae9c8d2cce708010600909cc1a820a210fb487a0413721fd11da3509ce10020b4120f687a041962383aba39c2e142cf21e3eb239c2e142f0a63b3051987f4c186660730b3c857bac0e70c010fb88278ce7660893066385c6c16365bb30bf087f849c595bb3964e9aece170a16790f075cece170a16790f6f58ece3ee209e322d9856343b1a0b670b7b825bcaf6208aca2d9c3384170a16790bdc8ad24836571b3860087a84134215b8a0d9decccfe667439366c85c6c3b761ead0bff9d2cc3bda0ad704e785db42bde1dd50ed09730c736656c3064a87e9418dd74b3b2598783c593964b3860087ab4e76a0b29063b85edc3b425d5d067b902ce2b465eecbf99c30043ee20c41052085f843fc217e7338982542f66717ff3a998289c2d4e17e70eea8e6cc191a1f0d0b338259c3b4235b8ba99d78cc2ffe09af0f5b8775473662fa32eae95b0c192a175f0fd28343418bd5e338f8694f4ccc660c7722e9833dacc674c3326e985d84593a43d30b0d8246c199a1e1b068d8221c2e0e2beb0456530ce3ee2178528198b2742c360b1b0f0d85c6c1776095b114c540ce2f0a1761164e8586c3c36159b0bad82eec18f608fb044382494100a76d33ce985e4412a153d384e79174c2cdd43d38bc287b149ba609611ae25374e2f0a168504278353c8ba71da12eae5e74e180235e104f18246c16360d1b0b8d85b6c198e0893061682144159176d3860092b4c1a82091b068d8316ce5a60bb0a569c7a84180172d3860087dc43e921ea106a08246c16360d1b0b8d8316c2db60b3b04ad87f6c2ef67e4ca469c5e1413c653533ba985ae42d46089304028a3a44df177538bc28278c3d8a1e850b428224c17620cc31bec8216aa6a7178504dc82ae42ec61f630f62877a489121dd8aaa9d99e42ffd65538bff999e418021f710bc29544cbfc616410f208354419a216d10504858243eae1f370b5b9494c184a3c010fa38786c157641f0a929c2e142ffe6b9304db82f4c170a17ff0ed09848c173208c524f15e14e2f422e91049982ccc11660d330b99832cc2f661dcb0565826ac2d2a17710b5685ffc3baa38ff3dd15ae4ee7261f110f2b5ce4e832679930ed085ffc3d2a1dd505bd87dec3c36089b044382b1ca12579938bff832343e1a1fd7061b877543b427e62a0c9c7684fa2617ff0eea85e143af2549305569424c169a1f4706638786c2e360abb063d823ec3f0e09472ce182554fde251c2aa49c321c150e0d1b0b8d85aec14f60b473f789384aa12709e30556832b4119a0b4d044987f5c3f9a7e63061b59c4e2b360b9b0bcd8786c2e36089b04c387d1c168e168711215f44e2ffe0c8d0f8687f5ccada0c36aa89c30043ee217850620829042fc21fe10408830443c1209090b738779c2cb25a12a709c33ec108e51c306aa82554169a59c2ad09c25442b361d9b0f0d8346c1a7609870fa3828ec19f617270bc287ab413c6501304499004c17da15850bb483262a02708cd043e8355280271fbd0f5482862bfc70c0105c287ab42ffe53230ecc82e64118a0cc52f31832942d4a0ad704e78773c12de08ef0f77887843e1e17850ed09678c146669e2acf1d738cd3c715ef24f1c20042ee216ad0bff8775471fe47d50f1982ecc199615cb065585a542ada35ff17b5833943c9208950ac887d2c164233b8ae71c5e142ffe1d7933b1825442b361d9b0bcd8786c1a36089b0b2d87d1c19f616870f2a94b54169a166f06378ffe48ad967638fb885ffc2f221dd536b18786c2cb60d092326832343e1a416306375b58e3ee2178504f182eec11f61e550466833341a120b5b054d85b1cc2c7296504495058e2cde7e63b1368d6e2bcc70c010bc287ab4e8c61e290494834a418ee0a770b7b85fdc3b021db70f888768419c254c30f07828ccf9a974638f568278cce467063065e82af43d7a17132ad85c18e3ee209e30ed09668c19f216f905878b2743e22161b0f0d830ec4cb17ba38ab68d7fc5ed61e490ac85ce8e180209510b50835042c360b1b0f0d85c6c2eb60c7b047d8256c2ef63276acd1cb27419c209610bb08586c12360b1b0f0d8346c2e36159b0bad831ec11f60887062d85b6c1676164704ad87f6c2ef60cc73f918f004c946327706879530c3f1d64a38fb885e143af27511296a87a54a1860d0904c288c8cfc997f238bc282abc2f1e54c3193b828cc3c7d672384f187c4c3c5e73230f6f92c8e3b425822b991c5e8c82a95323a091828dc3c5e6923329187684baba0a5f0f86939c2ca470b850bff87b7c17a66122b491c5e1413a60a330f6f9848ea0467822a091c5dc43dc65c2305bc85de43ef208f905ab831dc139e172f055782f8ccf861785051982e14ac8617feae11c5e14d04609d3051987684838659050f5b5e08e898617feac11c3384a98568238ed09ff0a90470cb30abe8a1e2a0470b850bff82f4c9685) (ReplayFast.packedGroup 6 0x1e170f50941eae0f70c231c3e541ee2f0a0a850adc8249450c209bab7ddc5dc42f0a1ead05b8875c413a21fd10ae8834c4192e0bf110ed85cc42e361e170eed87aec3b760a850ef487f642b7258d904ae87c746df949bb853987dac16e20d6304e887f443b061fd9064b8d29c3d7556bb860082e142d5a1ee30bff9856cc8760b410b8b85e5c17a6674335fa93d6c192e21db0b8d82c6c3b760d41299d8c1443ae617730fb9878cc2e660cb30535855ac3ed616ab0ef58358c12c62f3d050989c0c14a64b9d0ba154cee2d5a1ee30bff82dc43ae215d10698998ec3ae617730fb9878cc2e660cb30535855ac3ed616ab0ef58358c12c62f3d05098c72414a64b9cb31dc5dc43ee21785328882fc4152e0b890b988785c150a0ce90adc8768c6272225917a383422c8771717040082e142d5a1ee30bff85e5c17a667430f40828849eb663db1828875cc2ee61f730f1985ccc19660a6b0fb585aac3bd634bcb1edc30042f0a0b710eb8827441a620cb10598822c4152e1e171c9e82a141a821771189c826a41ad242db065585aac3c6617330fb585dcc1ac6096305f88760c3b860bd10adc8afa4192d42db8b5687ab496b60c9710ed85c6c3bb61dbb0ec3877a42b72479b04ae8770c3e2e36fd04b1925742fda27290ab653d6e14e6157313be878cc196616eb06b1895f467794b5b8b569f56c2ae6277d06599d172fab717710b5682dc43ae20bd1059882fc43ae61e330fb58a6a412c6156d05ce8de42c2b71717212d9e96c192e51d5332d96364ad861f16b32dd6364e8ea1f16bd2dc876c3d86171b252dc761c168e3680a92dc5b0c19862bc6a12dc326c618a2584ae2dcfd143bd16c5bb5ec85e1298b71f9923055d16edfd65539222d5916e543a0924a22dd616cf0b70ae104eb5616ebfd66a4d1b0e92e6ae0b7237b0b565416e2ffe7b2d0aea8f60c14d632cb06b1878cccb95579b97928288c6535479b99e587ab2f7370cad0ba689e62d7370ab1300e52e6eb0365a9b0ecc82b84111e178504f18b2742c360b1b0f8d9306c3c36171b044d859442ff216a9061d82aec17760cc7065d824943c32158505428224c12b21d931ba556a6eae361da12e0c82f3c183e5f1b364d877bc3faa4d2cb64dcb2749a22161b064d82fbc3c360a9b3d968251c170e4fcd114085fbc15c67f1b8f5198762be374d1128ea82fba9e370ae105e75dc6e15c20c1eab8dc2e142f0a17ff057082f3c183e091f05e999d0c2cb25d1b3e8dd306c59395d1b840085e1413aa1fd5346c877bcfcfa31e70bf7879ac2e661e73182887684593a0a512516875c42c36091b058d87a041a621e1b068d85c6c11620bbb044385b6c12b60cc70b2782a14e8d54c1b8bc282c6c2e36721917708561453c9581ba80d82b84170a1679048f5406eb8320b850bdc963ac2c9d5feb85708587adfd717850b5687b8c3ffe17e5365585c0c3e06088306418204c3dce15e7045b82adc181e16af0b7782b7c107e1ddf0fe49adac3b721da1267582e142ffe16790b1f832343e1a1f9f06af8775411ca0801044a8352c16961e330699858cc3c560a2b05ba831c4196226b90b5a533ae170a676b0b3c85ee42c7e0ccf2c75cb274d1d7161b058d8326c3c36171b054d8251c198e0b8711409ddae2dc6399b057159dae170a17850519859e42c7d6b6b840085e142ffe496b04e9828cc2c7e0d630fb582bac3c661f330b1987d2c3b423ca90eea90eaa92d70b850bff9eeac2c7e0bd306b187dac15d61e330f99858cc3e966cfd35355e9ae2ffe0bd53d705a9ae3b4208010bff87754b7aa0c950f4082e94153e4c6b8fea9cf52e8d71f710bc2824947eca0d09041682b22d0d71ead0ad18e2ec19c60ae306ae857d43d861e34b7d5c75c4b8d20d38bbd5c32343e1a0d5f3b7e87e7af75717850ebc87684bb554bab8400829cc1a960b7121d5c3254b7aa3d50aed5cb2749a22161b058d8326c3f3e1e1b0b8d82a6cedfa0947066382e1c1abe22810f868b09abd571fd5193b5baae100217850fb5878cc3be6168b04bc85fe478ba3c01162e82a14199e2b85069c87c842cd16cab85c285e142d5a1ee30fff93f2c167a173d06098239c15ce0d370b9b82fdc3ede09df0fe49e4ac118a0cc505a28fc949a5608010bff8280c14d61e6b0f1985ccc2c661e730ba58ea9a9a5717ff1748858cc3c660a6b29ea5e4ae2ffe2d053f158ba442c661e330535877543c057e2b85c285e1494561db90b3c85ee4187e1f4f051982a145afa158ea515c20042ffe3f250f01829ac3cd61e330b99858cc3ae61e730ba58c144754d782b8535879ac3c6617330b19918b2a0570b850422829e42f720d191c4c879a29f9717850fff9e12c2bbe0bdf0bb387d9c3c6e093704fb824bc1a5e1d6f0faf96d2c2cb279caa6e5cd00c6f2175cb8bc287ffc569565cb861187f0c677979cb8ed093b2ab39717c10fec5a72e2f0a1f470b638786c15360bbb05ad9d12c12496ecbb49682e129d972c9d0b0d8246c16361e1b068d85c6c17760b3b04ad87f6c198e744b3665876e4f5856ccbbfa585fa4f1967ac2aa65c5ffc3baa39b33d455e32e170a1fff0b3c85ee42fbe174f396c9032e4d32460abfa5c2e142f0a1fff3d61859e42f7217df0ba79cb64b4315b4b85c285ffc3ffe1d9905cc82314198a0b4504c78d8743b422c9d24ae8586c16361f1f0f0d85c6c17761ec704ad8331ce8964e4b396c9dc2c2fbd4e4b8fb885e1413c61fff24f185f7cb8961ec504c2856141a120893043e85b344a715c4b98b285e12d89715e90ff483262e8971f710bc28772413920d08bc25c5e143f92570b04ea87f54569e6149290587ebc2d3e1dd705bb820bc193e171f0fe78319c96e217852c45875e410020b85214595a2c118a5bf1068f87684593a091b0f8d8fee41a36089b0b0385fec3c6a3fff0f19858cc3ae61e8130a888a44b7a9568b9cd99fc043b427a8b840085ab4112a0c952b6183394138256f4a145c2e142f0a0b450fa28e6cc2cb21da1044a83394d69220f2ac45c2e142ffe1e9f05e99022c2cf2))))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2fc715fc5fe5ed2727438afcbc2e1411ba2cb90471832ac13563ff904a38351c3c660cb30bdc8786c1a360a73045982b3c2c3609bb0b5d999caab2f171b0b1d85fe44cb179978b56820743fda1ed8a4cbc35742be971978b5687b8c3e7a1694a0cbc239416297e978f1985ccc3cd67686a74bc7dc412b60a87278b59a5e2e3646978bff82bf4cc215a978f5682b0c49d60874b94bc5e142e9a1e2d10e587b1415915c978f6185b8ad92f784b0acb5325ef0960d16ba4bd025c3e59549784ed8776c17b61e1b0b8d8226c3e8e0a870ba3937643e594097b34383422fe2f784b05cb57c5e11ce1ee715a753c5e74321f2cbb8bc2434d955571784ad82a1c198e52d4bd8bdcc5c19c6082d1b0582d1ae62f1f7106718251c168e1e1b0b8d8596c3e8e0a87068494b54155a1f4d0bcf5645e3d5a165b04ad8786c2e3609470ec38338c147e0becb70bc7834eff54e178bff85754658d56178fb88278c3ffe158d0ec687d7c2d2e1fef041a85cb2c42f1ead0bff82bf4e34d5c178bb882e143dc617ff0fff85c143e0a0bf1050985f342c9a0bbd0b6a87f9418a94017848685e5affcf1f7104ad87f6c2e761fbb058382a1c3c8e69e7068456f9e135e090d05e752f9ec7ce090d060685d7ac7cf091f050685fbafbcf343719105779e100216ad0fce8297410d23ab31d1985c542b821e80b4f3ccfac2f0949e7841b820342fad51e78b8d90542c3cf17850ebc879e42d9d5ee78f718284ca4b209eb0699822aacdcf3fd70bc251b9e3dc67ea70bff56b9ed40e1784b573c20042ee20b850b5685ffc3efa09050b6282fa471321719068c87a0413220c6905f8855b43d120a890ede8319418a940e78bb882e143dc61f850b8287c1417e25519050951d9e2d5a3899294e83462d6cf1f7105c285e1412b61fbb05438331c124a3f650f7c834242d8a0b8904168321418a64698b4b3c7dc42e9a15c30f9687f64105a39a8bf33c5e14834e09d31e00828cc198e171b058d9899c874e6da7164e9636471f152678aea87a7ac4cf5c670ecb9bfacbfd55c67a2338215c15ae1fe737f59026413ad4467b4338265cdfd6771ab433c2e142ffe53a705cc82314168a43a735d396e9cd95609170bcb99e9e9b721da124f15ee9e1ad21de8add3c55dc934d6ba78bf296364e74f5539050b54e9ea34e5da721d3c5c5cdfd66a4caed3dd69cdb4f0a1737f5954e2eb4f1da12c6c9269cd956179705c2859e4f18549a7964e87c5ae34f1e5d067e5469e122e6feb278d5069ee8b672a6bf53c75cc3ee6397b0f19832cc14d61deb1be151a9e13e6088b145256a9e2be60c8b145252a9e17a6091eb953cd874a90e09d50ed097c9af94f0aa316755729e2d5a3e830bff5329e2ee20b850f7185ffc2d8a0d05058282fc41426164d1df55429e2ffe0c530fe182df4e6915f2785c287b8c2ffe56c70ecc82e64118a0cc50f2282d14122e1fe70b8b8285c3b2e09970b0b9f09c2c660b330459878cc2e660cb30fd9829cc1a960b2b053587dac17d615eb04d59289c3e2e17d5044b93a1c2f2e60c106b1876f4b7814a278b5685f9492ba089521e088acaf84f08010bb89df1c2fca468724ae92eac3c660bb3066585a548ec24fc70fa587ccc12e61d710590831242b214fc7a2e185ab2ef8f17850f8b85f549d0e17970bfc9f71c3c2e0a850492963645c020bbabee3c20042ee27ec705b8875c4116217310f408574417e21d730f1987dac12c60d6306118d6f2fd8f1573065985bac12c6707b06b155b1e100217713a6382d442ea215f1069b822dc64763c3b04eb8e0ec2faa1e7313eb8775ae98f09970ecb85c5c170a79470fa282e142cf217b93ba3831dc135e084f0bc287e648a8e0d0ebba3c285c2f2e1e171cd99a3ac968e46e137fd52d1e112e17d50f8b8225419ca20f30baa82d54ae414d478b278247c111e252522a3d68642f097947850b85ab42ffe091731c38e6ccdc8e08b31d599fa0490456e4785c285e142ffe53870f8b85f54112e44470bcb82f4c9eb6505b1551875c462721e1704b1834c41ad21dc333c3941ea888f7b870f19875cc3dd631d918f3879ac2e661e3d0f3982dc43ae26511054b95e1e8f0e58d8b3c3c5fe42c2d4787bf8d8aa2af70f0a6b3d9694754192e75112c6c54e1e64fe54cab1c3c2e14158a30511bc3875cc2ee61f730f1985ccc19660a6b0b55877ac744549878b1982ccc11663ab30f1985ccc19660a6b16d953a1ed83258d8bb43c5ffcf8720d02b343dc9442f0946878655826ac3c660cb3045992eaae50f1f710bc285fe4124a098505428342412b2163105ec5521e142e09172c435121e18020bc12ce55621e3fce5086b443c2e142cf24f5b04b85421eb60e4006b043dc0e4810f1fbb05438fe84195a1f710bc28278ce4322ee10b698ab92b60f0b850b5687b8c2cf217b90ed09281c190616ef0b1f8333c84b67a5b0fcf963642c3e71070b8d8761ce40d710784ad82a1c198e3fa13a1c832b4a5aa1f8d054f827341abe7a6b0ad28c8a49f396a07862c82e3a940f171729035c81e168e6806a903c265c2f2e1e17212d963643e2e4db9044b8836ce87222810b8d82d1c900d680791409201e2dc60ae30b618330c587140078ecb8265c3b427bfab7fdd63643e2d4ffba30e9d272eff70b850bff82f4cbc725238bdfdc3004170a56bb0ecc82314198a4c1b0b0b85c5cc9f617972c6c87c5c92ba0897106d9d0e44502171b05fd8781c168e7ad9064b95bec16820d4105b485aa4b8b556fb840098bec14e609730f1987ccc2c661f4b2dea87a02c5f70b710eb882f441a6226851b3c8785cd0d60a96b27dc5e142f4616a90bfc929ec8af60b710eb882744b6f61e330fb58358c3b061fd90f5d8a3a42e361585390c56dee100217710bc2858cc3ae61e81328882cc411620a9705f88785c16120a85322d515ee10020c010bc2829cc2ae61e330659858cc2dd61e8106b18258c14421d83383d835043c2e0a85147482f043fb14a7b860082d041a820b6924dd878cc3ae66fbb0ab9832cc2dd60d6304b18770ce0f6) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5b6f8bb885e142ffe0b890b42981bc17e26b67054887c243efa5c173d4e555be100217710fb885e142ffe0b31059082fc416120d09041685a148d326b67062987df4a4b216d4b337c2e142f7216cf164e8586c12360b1b0f0d8346c2e36175b044385b6c12b60cc70fb88594414a2606f274b834243c5a3f650b1887622c0df082d0ad892abaff5f0b8505d28b2742c36091b058d8786c1a36171b04ed82eec110e16db04ad8331cfd5e55cf0ef4829449a5e17710fb885e142ce20d3139579d1ac17e21ec5058483424e52e2dcabf57c20042ee20ac10ae882fc417125caeb357c7dc42f0a0d0932de820b465514aafb94b87cb2e55f1785185085cc43df23ad90b67572be3ee209e30fff8256c150e0cc70ae393a5c1a121fcd1fb28224c192615c312f982534137a0c54b797d7c5cfcce090d2df387adc187e163f200b85e143faa1e9f115f9e87473662e910b2c8f174aa5d4d2f8bdc835a42d9d552f840082e142d5a65cf0fa285ee48dce7b2d3eac85b3c14d61e330655940bc2ada634904ce85c54174a1e8105108b2742ee21f71048d82c6c1a36171b04bd8581c12b66c4f05f282fc416120d090416856c48d321da30efa540be2f0a1ead04f185fb4ab9e452d05f6823a4593a161b048d82c6c3c360d1b0b8d8276c1576088705e38256c3bd24c77044982014d2cd55cf8b5487e3acb9f57b12296820042d5a17ff164e8246c16360d1b0b8d8581c12b664cf04d6876f43b4a17150fb282b943d027c8f36479ecb42cd61e6b069985ccc3d96172b0ad5879cc8d1e1670b267c2e142d5a17ff39a78574c3ba631d92f7387bac13d615eb0f19834cc2e660a6b0ee585aac2ada7b4f8672855f45ed678890b8a5cd3e1002177105c285ab42ffe46e73d969f564c6920a6b0b35825ac2e2a1e33069987ccc174a0b8b065587bac3ad617eb052587a042ada704f0abe829c4d89e0bf129bb82224168616c5265387814c89e40e735b35b13e17121e91274b827346135644f8f7185ffc177a159514f582d4c3ea9704f840082e142d5a17ff0fff9763c2ba631d90f75827ac2bd61e33069985ccc14e61dcb045585aac2ce2156d059891fc2bb1f08010b5687b8c2ffe7b2d3eac829ac3cd61e330b99832ac17561e730ab6859c42afa0b210f90822c42daa165d0b298ce2a8d1f08010f7187ffc158215d10f6083154163a169304a65f23e1a620a712c475b23e170a17ff0fff97c3aa91f16ad0ab698d24718a16aaac47c2e143d5a17ff0fff85fb43b7a0bed298797c3e3ba631d90f75878cc2d960b2b05358780c16aa3d010bca828441299530f8bb885ab48dce7b2d1051829ac2cd6096b0f19834cc3e660c7305b585acc3d9617eb05259983c17e21eb105088770418aa091d0f449329acc1f177104f1823c42e6216cf0f9182e8c5a561df5064989e62f81f7df72dfb8261c2b0e1d870f0d8346c2e360bbb063d87fec128e1ec704bd8581c12b60cc733db85f5c2c1a7e67046e87f9c15c60aa3343b56fdec7ee0cc70b8d82c6c593a1fe6b1fbd17dc3faa1fe6befbc221c150e6df78f0d85c6c130e1f4705a38b3da8bef17ff057e9835c59ee0b470b8d857ec593a0c34a0fbc30043ee248370b8d8256c3f7615fb05438331c2b8e17c7323b8251c1a8e1e1b068d8586c3cf61dfb050385aeca06e4737347b593de2d5a156d05ee91864195568f78bff82bf4593a1617061a85e1413c673c10f1a9eddc1126087d0466828144a717b77ba5b823f4686d6b778b988762413a21670a9bbc5dc414d61e6b0f1985ccc3ae61e732b3b82fc2aaef17910564595de3ee2178504f18224c8d32174d0402820b41a1216310600967443b1230eb041082d92acef1dd10b38599de3dd609eb0af5878cc1a6617330ff982fcc2d5609e90f748fde4eeae0968a63bc5e143f9a1e851888591defa6e48770be79835c934d6877b99b85b8a90ef40770ae79835cc0ef2c9d058b501def36e5f17046e82b8c2dc60aa3399b87f1acf6f0c0104f1996dc11264699046185d349bb245d90671828f411ea0bb50fda8295418420b64b2dbc2a8c649668b6bcdbc278c9e6e08dd114087f74130e158705c38786c1a360a9b0ffd825ec2c0e0c9b164e91cdcd66e68b7044992f648d3246970ba68338c11ea45d9052a82ed2e96f0c01055187f342dea09f50ad082f92d16f0aa30fe68338c3e5a4e9704da8932c2dea09b105f253cde15c616e3055196cdc8e6f17850fcc985c2b66f2ceb04f15acdefcce160d064b5ccde2f0a09e30b2c985c459d57d37860087dc419a20ad10f68828242dae1737055b85604170215d7167b8261c2b0e1e1b068d831ec3ff6097b0b039b0dc3fae5a97291b82b8c2dc61ea3055192f62a46f1fdd040b87f5416ca0be539485b0de2c1a5437046e9e0daa86f09e305719f29c2dc57837a905960de3faa0816b41bd175c135548378ec382d1c9bad5037866885b4483e1403784da94862ffaf09e30bff82bf411261f473deb8786c3f0e0c7cbdebc5e143e8e08c70f0d8346c18760b3b0b2387864c42e1ec504cc5375e3d5a228105719bd642dc545d786598d61ccde959d798e396a5c17da1ea324cb5475e2c1a51d51cdf5075e2b467ed78f618338abdaf1ead0f51835742de976d78fb887d1c2d8e1e1b054d8221c16b62818a56bc5e143f926098a96bd0b5c7b0162d78f1e95e1a85af165b04ad82d6c3c36171b054d8251c3b0e16c716135e35e2c6608b30f19832cc3ed609ab1c2d5835e2c360c9b0f0d82a6cf6c16f578bff82774ee2d7757840085ab4194208690b8a834742ad96b57b8ab83234d8d23d813a6358d5e100216c105545f55e100217211aa25b55e18021f710bc282494180a6c4b0684877a4464609a127365c55e191a6c693fcb8f6042e3620db25da5b95e2f0a1ead04f187b14100a23f9352b5e95e17da16c322435a95e3b0e4a57860087ab42d361ddb0edd877a42f8215a90b7082fb4134671b2b22bd615c1ad278578b54877a2b0af09593f785a15ef1b20c00a42bcd40413b57057857185b8c584e) (ReplayFast.packedGroup 6 0xff81840085e142d5a1fff0414828a42c521627049387e5c18ae08770b3b82bdc3dee15f70efb87fdc101e160104368583c1466ce01046e875e52b021d990adb8305c3f922c9d0b0d87c6c3c36089b32df82aec197609590bfc8dd2c1986265ccac0c5e147bca0c170fe48fc95fd0217851e4e85c6c3f76e1810f6282e142f720bb706b49151cd77de18185c285e14124a0a8524ff7fa06793a171b04ad87f6c2e761fbb0f238331c2f8e0b850bc28278db1020a45182882dcc1a661e8b164e8586c3c360947414082494150a158505db8224c12720cc30ee18238b050317850f62af4043e1a08f7664091a0c176dcc8186b487dc4593a161b0f0d8276c3bd23e23068485e448c166c4b0bf47620751020bb732df856db51031f7105c285e143dc617ff6a8087be43d8abd010bfa832343e1a1777047b82ac47c460d093343bf4043c66168b0f75885743c722e0b18ec82f44160a1dc304b88284c409616730f39829341a6617330ed9833cc3cd60989048182ef43c21fd0185398d4737a031785277f8d395da034d113ff36b4063ee2178504f1858143f267496ea80c5e14124a158504c287dc413c6095b0f8382a1c198e0d09044982c24159a215d0f19829cd82021f2d215f8afab820317f50f86823dc1562351cef00c5e14124a1fbb0b8d93dfb9c030b850bc285ffd7802d0010ae9859143e8a31d904f5834cc3d16176b0ebc876842f0a757f060ba08043aee495d0bfa85834181a71a90bbb608069dfe1fd52d7f6f0062f0a1d990adb8305c3af21fc90ed093444593a17610bbb8586c1636160d0f0d85c6c92ba159b0bad831ec11f6088704ad85decbd561d76e800c5e14d5fe1d791f929c7fc2fea0c8d0f8685ddc11ee3de50ed082e143dc617ff04728225454320d4b0ba587d2c74661e330b9987ccc16fa1d730f758312c12e60a1304c99dbfc528549ff8bdc82edae3ff0c17277f875dcbdfe1da124ae57bfe2c1a4d110bbb53bfe3faa73b4bb7fc5ee4176e45470adb51bfe17766df70fdd56bfe2fea5942b57fc5e142b8a17c50412828942f923d8105e48a3a42cb6095b05ad8786c2e360a9b0fcd8276c128e08bb0ec385b1c7c7e2281342b9915c2b6d4f7f86b49a95aeeff0b850bc285ffc3ffe17a305e982774d2fe0927062b87edc10ee16770f7b87fdcaafe757f8fe48305aaaff0b850b3c82434182e3fe539fc5a5fe3dc61fff313f85c0c10261ee70af3822dc156e16af056f820fc3bbe0b850bc2859e4121a6cfd3f3387f243b2d627fbe3f9bd5c132d7c7f85c2859e4121a6f570ff387f1c122e612305c285ffc3ffe0b9904629bd5c3d2e091733d35fefefd8e0b7137dfc75c43fa22684bbdfc7dc413c6174d0fa68ffa2f77f08a916dc56efe3f921696b5dfc256c3fb6173b0fdd89a64ca7143bf8f5685ffc15fa171d0b3e536fecb7e088ebadfc8a74810d55bf8fc7996fe2f0a17f93cdfc5e14150a2c5cb4dfc5e143f921796b8dfc5e142ff23ad8b0dfc7ffc3d2e178537f585fd43af266bf1e2e9cb62cd7f1fff2d5f830342cbd5abf8fff858343b3e4cd1295fc5c6c198e42bfb06b8b272f97f1785325f87f243e2e0a97060691d0ac97f1fff040f8597c3d2e0c0d37f5522fe7ed60892b85fcc144141a1d730f1987dac1ac609630be18208c6c79573f8f1e856bace7f5f59057151cfe15c21716bd9fc20042ee26bf505b89ccfe8bca1d70a99fc5ab43ae617730f1985ccc14d61f6b0b558258c1ac60843179e9372c2ad9693f85399fa5c3ce5713f8bc287f24f271613f85708205a827f5cd90f129c0e4d2716e3fb81c8331a9c7f17850542940e42e360cc71e0089472b47f0ae1060b5a8fe2f0a09e30b0d82c6c3c36171b05dd8331c78022164a61fdbfac2e2d743fb7f587f9aa87f0ae1048b590fe2fda0bed0bb49e15ab07f1eb704d7830fc2c7e1f8f0bcb87f543d3e629f3f338583418be3c5d114e85dc42d5a17ff04ad87b6c3f760a870ae39147c2d9e50df0f75827ac2bd61deb0f19834cc2e660cb30ad98352c2d960a6b0ee5822ac2ed60b330b5587dcc5d2274df0abe82df413fa156d0691876942e2a0ae53d7882d547b5617950b988284417e174df8b5685ffc1406425f0ab683394d33e1715292c8dfcaa1bf16ad0f7185ffca2be1d730bb9878cc2e660d4b0b65829ac17d60b330b558ba44dabe0a030ede82ef42ada699f05095b57e2d5a1ee30bff855f416fa156d050987694cc3e171505aa92da2a2bf17850f718278c2ffe565f05be8284c19266162ab2fc5ffca4be16330f19829ac14061dbd0ed09ae7aa4bf2e9135cf9097e100217710fb885ffc3b7a1da50501859ac3cd60d330b9987b2c2e561e730ba585c5415ca1e813f57859c42e620bf10584828441a12229b04169e562d73f16ad0f7185ffcbd3e156d06729a67c14260bbd0501829ac3cd61e330b998572c3ce6571eb4cfc7dc418a61623234c82734105a39451cc357a7e3dc609e30bff832ac3c660a6b0501826f4177a0a1306298224c2b8666e6b14fc5ffc59720bfd065582aac2d5609ab0f19834cc2e660cb305398352c3b96177304599847c793a171b06638ba44fa620c152b8fc5dc43ee2178504ad8236c3f763d250492826149d2e0d0904e682c24435616d505f88274418921670a28fc7dc42f0a0a8504928fd941a12179130375847e10020c5f0ad2858345d2266f5058a9587e3fa22b58b30fc278c2ffe0c9305de8224ca43e1592b90fc7be46ac9521f8fc68f72ac43f17ff3797823743dba09dd0f5b826bc187e0be70b1f8b2e419560aab0b55826ac3c660d330b99832cc14e61f8b0b6582cac2ad60beb0b798242c2f161dcb045585dcc2c1615eb04598c14463b22e91040085e142f2e1fd50b2c87a7cff5e1e810572999bc453a177104ad87b6c3f760a8706639e3bc2d9e08b10b3898bbc17120bf10ee88222416864ca6b177c5dc43ee20b85274b83424139a0b0905f887a441a0a0d48bc77c5dc43ee21785041c955bc2ce21d712db793a5c1a1209cd05848fd9417e209250f48878141a91))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa91185c285ffc2f328fa0f888ffe0412edb111c088bfe03a22316e97fd0644462b0a2beb1f9d684470222bf60e088c7d4c15c581118bf29ddfbfc23ce11055198a44140eee118f0d8251cfdadce11c90887c3dec231f7104f1aa8443c36165b0fa3834241126b211046185d342f762a2105da6a84617761ffb59089defccc99b2118bc28261462c992118fb882e142f0a17f1058487d359fc21ffb04038301d8fc21e1b068d85c6c10b6165b050387d1c2f760c87046d8311c2b8e46990ed8857d44dd645d9049290efc3c0a0b110ec4827451fc20cc52f78878cc14e60a6b6c709f24463621f72e7f0c58c42f698fe18bb8a2f8417e217310b38829cc65ce693ee3f0c7fec100e0c070f0d8346c2e361f4706a3937648d318be18fb991b9c19661deb18ec64f8615466291057188cec140d83e1840085dc4d06e1d710b98822c4b221ade184f1830342c1a166f0637b5786c522f9e1055682ed4110e08c3156c7e78613c6174d0fa69db5c1125e9e1865585aac3c6617330535857ac63b27b2cc8f0c7b0c18dde1e18bfa832343e1ae4c0c0f0c5e1412f2bf60df70decb44f36693f3eac829ac2cd6096b0f19834cc3e660af304a58332c19561feb0679857cc191615ab0bf58292da9c2d2e105c2b03843dc5d2e18bb882e143dc616c5265383414160a0bf129bb8284c3ba2164d061c8790c13126357066c75386170a16ad0bff855f47796156d0afc8790c994dd8e18bb882c243e9a0b1135bb82fc311c31eeb0af5878cc2e660a6b0b558b2e4b94dc0e18fc2857e467f60a12dfb0c2e142f0a1fff793087adc17ce163f061f85f7c2f2e1fc91f92a6584118a0cc5062287914168a1f8f25b885e143b422c9d0b0d82c6c3c36171b0bad82eec12b60cc718b287dc42f0a09e30f6285614130a08930684886ac159a09d17cb085fd4dfd666f5165c7e586810e3fab0b3a960fb32c30b855d309bfac59720cab0b55826ac3c6617330659829cc2ee608b318288ba454cc255bf0b6785ee5a64268370eb88317cca22175f0686a29834cc317850ee287f4cd47e2c9cdd30c5fd42c1a0c0d25f38317c96e28a61b10f9f46be4c317850fffbfe843c4a15c541309dd243d2d826185c285e142ffe1fc90be48f6042cb6095b05ad9b1a43c36171b054d8251c3b0e16c71140876849efe1fe704cb8765c3f8e0c970f0bac0842f728061054bb1a84c4da2cb91ca1601863e1a42d6ffd0c5e1574428621051987f1d5f4309970ecba3e863fce0b85615082314188a1e4505a28585d674217f50b0683034192e0a97266885c6c810ef3a184ea907db674317ff6ed082a5c3e1a7e670601907dc810e171b241b77686100217ff515082ac5f5427e6706468325d8d421da131ea875c4c4da0a730b398d6e43c660d330401877cc1a16168b0f15a3a841062fea10bd28250c3e2a7bbf15957fa862d5a156d0b728c02ca33a0b350fd296a9b1d4316ad1782879644a7609ad0bd2892642cd1c6a1b41b82f44470dfaa18bff87b7459720aab0f559a0dc470e0d330f99877443d161f0b0f2c894eb454345470f0b70a862ffe1dd5471087ec5e1420c8d0f868325c152e98a11748858cc166608b30f1985ccc19660a6b0af5826ac59726eeccc50d7574170a2cb93a3685ee5e641f0a1bf338237459720cab0b55826ac3c6617330659829cc2ee608b318288ba455642e721064b87b0c2dc6669705a379c862f0a0d3569908785c150a4f7f6f0085c6c3ff27fe6d590e8c84192ed3217990c785c8a8e1616e990c2e142f726fbf337a68c8618021f710bc28278cd8d21ec305a685b8c128e0d4705a385d1c3c360d1b0b8d8226c2fb60d3b0f9d8291c3e8e16bb040387eec150e1e9b26619ca1c3e5a16e10bf499a1c16d216a10b4c9182c1a120c990569825642c621ff9245f638862fea160d06068325c152e4cd120fb85c6cae2d86218fff87a5bf4430a8527bf6e8863ee20b850bc287ffc793a171b04ad8236c3db61fdb0b9d87eec3e0e0a870f238331ce5b2b7c104ef8777c2ece1e37164e8586c19361e1b054d8251c170e228158109d72c124a0a8504c285d3c1a1217b90584a4083e043d02105c26c0862fea7056e810c21e4b5619021b7f58b2e4195616ab04d5878cc2e660cb3053985dcc1166278118288ba445a0db7c18bc2a9d043d8aa7c0f3e0d9a1caaeda7c18fd8bfd05d78258eb0bfa9bfac11bacc80f5e0c20042ee2adc10ba887d441a6e08b706808255ddb8217f537f58b2e5bc820cab14e489fcbdb838dc104f16b70613c6a9c146e0d3bfc810ead01044987dc42f0a09e37680830142b1217e90f968334c14a21e98d4e0c2004170a17f5064687c34dfd608dd5d608239c3dce09010f938299c3cce2cb90558832ac3d561e330f99829cc3e161da10eb88e0ec148a08310f2cb7903758316ad0f71b430505821f0304418320c1abe77ab0558828545d220b7515a8824cb0583e4c10fb885e14593a161b048d8786c1a3609db062d8563c180a335936ab79306170a2cb97b20832ac135668370f64878cc19660bd10539822cc133e2e9116f3743063e9e0ccf04a78b2e5ec820bd1341b7fd06170a17850bdcbdd04dfd608dd664085fe4121df7418bfa9021c13aa41f726888afe34e831f710bc28278c124a1e05054285614130a0893068482b341612fd41046e9bfac2fea40870f96827558081fd4185c2ae5042fea1f0d37f5b65042f721f270fa78333c12ae0d4f165c8a2e413a21d8905888243b7283c241164e7650610021771412085d443ea209f1069b822dc1a0209576f209b2ac2fea0c0d15639f03c106dde41965c82aac1a660bf30f458d5147fe5f6418bfa832343e1a6feb165c832ac2d5609ab341b88e1c3c66173306598353c133e0a730bb9822cc3fa23051174889a143ae1c241b06b8feab0483b44105938b2742c361f1b0f0d8226c15760cbb04aca010368831da126888b2742c361f1b0f0d8226c15760947065d825650082158f05c782a3c2c1a6feb165c8a9e42d1e1f0d343b7010683ee2beac020c330c6e95) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x98f1a04385c6c180e1e0756f0623c68e7e0baef878c2375a2e240870b8d875ec180e1e0705a382a5415c616e305d78770c59720cab055585aac13561e33069985ccc19660a7306a5824ac2ee608b348f08200413c6ade11748b15c4149e15a30b518330c2cde0893047287d1c162a1e1b0fd28221c3d020cad0658827342ee9b5718ad2ae5c42cde15a30527b15c75bc22e911828b4c8372e308010ffa8ba44162a1ee50f4087f4451720c4d0f5a745c62e2e08010bff87f54418e1faf056e87b7459720cab055585aac3d5609ab0f19834cc2e661f330659829cc1a960c2b0535855ac3b96092b0bb585dcc2bd6082b04598c76548e20c6f0ad2b51c42c6a2e91182885835e0420b15057287a043fa2739d0b5a821341a85d4718ffa823943b420b14d238c278c5d22f0710b37a4f858fc23207044987d1c3c3609472e4b7c1c62ffe08e506068d30c162a0b7d0ae68dfcc1205ffb1860087ab58ba21e290494834a416521e27042b82fdc3b0217810fb6833b53fa209d542d8833dd4762b3b1046e877a417b6089b0ba39725b67637e67050b820d4181a1576d1d8c7ddd53620a170fea820d416ee15770ad28b2e43fea08e50655826ac3c660cb306a5822cc5d220b14c2d8f7ac43eeee9b10551a10c55361e9b1f8d8aa6c6fcce160d5758855dbe36309e3046e877a413b60bdb0f0d8226c3e8e174710fd8224bbd630d350fd8b3ac55d630835050b73ac613c6157742588584c3f9a0aa3050b87f55d962bab1715885edb756395d104dd856ec3b761e1b068d85c6c17760887046387b6c8a3de2b18bff82bf41072c6317e58c216c1a761e7b0503bf743d963165b0f2d8786c1a36088704a3825ec2c0e1f2d0671826d4e96d84b185c28278d886217b70bdcba8c55c621dc364988224c1926174d046185b8c11ba0a170fea82ddc457e39b33d0e8ba457662165b0f0d831ec3ff60b650bc282ed411ea46990b8d87aec5885bb318bff82bf5a662b5310ffd8786c1a760a47067ebb8c3a66308010bff8269416ca17150b3d83394a91e0ae50b8d876f43d023907364782c245a55b5318fb882ed4b3a208f5067a82bd413a2469947f085c6c16121e0724e88342392631f470f0d830ec15761f8704f185ffc15fa0a170feab68c418fa08c30bc987763dc630a510b4c6b8c613c617ff057e8338c11860893050b87d1c3faac6318f0d830ec3f0e0c7d6d18c594414321db6f518c278c2ffe0afd04a38351c168e1e1b068d85c6c2cb60d3b052387d1c1476084704e391a64112645d9067e85e4c142e1fd50b4c859f418a20818e218c568d30618431846e82b8c2e8e36fb0ef4660c6142e1fd50f618b9ec19c6094706a382d1c3c360d1b0b8d87d1c3eb60a7b04038271ccaed9fd1a04385c6c14b61ebb0edd855ec3c0e1fb16ae8855dc13c65c5b046e9f99c2c1a0c0d0fbb833dd9ba2b3d104498230ce709b3d18fe6a574415460cad04438786c1a76fdd18fb882f943bea1db105a485d241931cdd18fa39db5c3c361f4d1901757463c7a5c5acae8c5e142d461e850b5c71747b1a299d104ea9821c9a5a1f16cce8f1b443e2ea9d1b04385f5513a31f710bc28278cb1b262d70b0d8246c1636751115458786c1a36171b3ff382eec110e1707066385fc44dd6334b13b079b463d5a525b04f171b46b83217a755687eb462ffe0d030581876f4177a38a6d568d34b49dfe41f70bf7a8b44fcce080d268882fbb45a308dd268887dc42f0a2c9d0b0d8246c16361e1b068d85c6c1776088704a385c1c198e7fe70bf882b8c4dd691110492763462fca98d18b74aa343d1a315a520cb6a3461232f260e468f434413d188d1bda785ffbe1a34025337a6c346181a0a96e868d779ccced90d18653831dc139e0b2f4da882f3c122e1da12688830bc7e4a160d3f338237459724eff1563832ac3f9edb510f19856941a964196eda8d07dc2c5d9b51ae0c8245bd6a31da17e88a8d443d9e09cf04d7a0444179ea311048b68d46170a17ff4ca8827bc2c1e0be70f5b857bc187e163f52a882e642f3217970570afd84123da5518bcba8c44123e75bf04eaa6583b2a316e940f06654610020b850bff82f4d42a216810b3ba044412eea311060b685462d5aee510b3685bbd0222161f51888765bdca316ad4b28829b43ede8111060fa8c44132d9651e9c8a144594a29a510bd7b6944d9b26076ed28c7f54162d9a51c088877bc98d61f16e528c265544a18a51840082205022217a6e928c20041502811104eb689462ffe9c5104d3876bc13ba090d3eda67146170a81110f8b85e9c13ae2c9d0b0d8246c16361f1b0b3c8786c1a36171b044d82aec177608870b6d8256c198e4087065db7e44fcce1e0d25f382fbc8a3e095975888223bbf232483065582aac2d561e33069985ccc3f16081b0bb9857ac60a2ab91044782e142f0aed110bc28781462c9ab9185c285e14188a088f14b2b3443a7230b857b4882314168a473f51888585c3fce0b170fe3963642c360b1b0f8d8786c2e36089b055d82eec110e095b065db7a4449060cab0b55826ac3c6617330659829cc2ee608b3504882a5ce37e8e910f0b8325c3c1ad320ef48df99c3c1a0a0d064b82a5d1d2371bf5f887da468e7ea3110fe387f9d0d22a691844b85f54c10d869185c2826542cf20b1730439636413aa161b058d87c6c3c36171b044d82aec17760d0704438256c1976df111241832ac155616ab04d5878cc1a6617330659829cc3f16178b0bb9822cc60a209190b0ba8244152e8091064b971443c1a1fcd6990938fc3c2da09185069009416e18091c988820e57e230959758877c46fcce6e173d0e9ecb4141a0c970535825ac152e1e330f9982e2c149609194988820e412b216177588c5e142d5217f939439fbc4d2ce1db512a564c462f0a99110f0b68c46106a40991da49021bfa231e775e88c783d022273a6ce88d36fc2c9ded118b629c87d9a2317850f718278c4a3a089305428324c2c9e50a70509614461a4a0baf4088857bbb2230ae10ecb66446150a6b66f488c2b84162d) (ReplayFast.packedGroup 6 0x8270bdc8229d9b5208dd0b718251c3c360d3b4264736a6dfd60c0d0b068259c2cce4cd10b8d85ced0991c5a98bc2aa6a42e6e09970fe4bc52414b2158ed4d4c2e15ee5241f7755485ee515520c010fb885e143faaacc90b2c8334415a216d1061b82f5c1aae0c0d3b7991d0c2e3608dd0fdd8331c2dc686a9b2f98351cafe60d1b0b5d9e1b3d55317850aebb32a43e2d8aa9840b8e1ede291b2a98bc28579c156e1d970fe4859653c9182a98bc2a32a42bce0ab70ecb87f247786cca98b2cbc523195308010bc285ab5e1520b250b9287c94114a1da7066b85b5c16de0b170fe487f542f5e1d7973247c2a62f0ac0a9057385cdc132e94c9060f702a62f0a16e96664bdca5f65215d70fd387c5c3af28f298b2cab923ee531f710bc28209417921fc90ae48209c102e247afd94c30043ee20b850bc285ab413c617ff057ead72410820811041387f542cb21d7906338768547926cab74f09e874930e39b345f0830342c1a09670b33933448dfe171b0b9d8311c198e15c70be3b58a42ba631d90f75827ac3c660d3305358772c1156a6c90f3e855f42ada78390f4c8d0dc2fda15e90f628224dea1235f2eb14c7b8c13c617ff44709ecb414d6166b04b5878cc1a661f330579877cc14161e0b068587fac3d96172b0525b40a43efa6ae70453bd0a4137a0bbd0b938284ccdce3254fa14c5e143dc609e37c148284c192608930f42bcf23f0530b8504f18314c65921f05044987be42e9a0be923b38a8aba053177105c285e143dc609e323058229d65921e5969e4a2f243c0a1ec50ac285b14112646990649897cc139a0a131c758bf8c137a288b1ffd8769417e20a89062a62f262f0af3c9849285fe42e4dd3c984f1879f4fbce3bcad1e4c23742dc6094706a38786c1a360d3b0f9d85aec8c1609591ba585c9b6b930b850bc2afb24102e1fd50ebc82f5c83ee0c370ed08303492ba2cb9065585aac135623870f1985ccc19661ec9053985dcc1166f0d0df64c5e1559921d791c3db63435d93a6c90abe87bf42ada1da50b8a82b94d91e1e80d364c5dc42d5a17ff0fff8780c3b7a156d0672a23442e2a17cd0aca9416365930b850bffa2384f65abee104b587df4120a4e170f99827e444a9ecc9e3508b2e3599394c90bc2733262f0a0d5105138275c3fce94c98ebc85965b1a1a4c99ec0ab9238993f8c95c646132698b61784fc64c2b84104db8c98bc28278c3ffed0c90519820cc2fa60d2f371f8224ba1931f7104f1af52419f20af90b7cbdd23fe9358d905b08246c1a36099b059d8591c3f227cf0fba4d5cfcb1b2161b048d8326c55161e1b068d82a6c18760947059d82e1c2dc617850fcc87ab546923bc10f4e83064161da3498f5682fb416ba1f5d054c6f5263c7a58d90b0d82c6c19362a8b0f0d85c6c15360947066382e1dcda216e2e2a4c7ffc103e61bf6ca46e52660a2a090eca4c7ffc103e81110bef6a5262f0a0825296b625263c660d0af8a4c5ab5d6a217a35724859b43cdad8d10b0fb7924ffb20a9eef24c265513a19e49ae0ca63442c3dae498bc2a992574920d250f3b85c3d84920b16f324d1d6486b1a649841487edc2ceea9d178886e926170a17850bffa47c417321799046282d158c12ec49063b8245c1a1ec249a77f8f274b7e2171b3ff383014a6a1ec49d024bc1242fcaa58949c4a4225b2a20c010bc287ab43c52092906948760416ee1db70fea87c44a9aa17f917087c1272092df892a9c93bfb20930a17534887c5b409309956bc4b7e24142e89d10f8b77e26aa725c190447934b4793a5bf104ea907dca3cdd7898bff85f9417aaa58949c4830043d5aa8d1042b85e0419da1fb162c4b8e24810e171b0abd82f9327131e27688878e2721121fb1060087ab551a21e2906948215c2f021f6d0676876dd8b120be50abd85c6c2ca2f508d2c4c2fddb2a1c589860085e143d5a9089714487685f2127e6706068583551a291090f14824a41a520b290ec085e043eda0ced0edb833dc3eee0a510b28bd4242e361dbb0b3d82d1c81660b657044a2a241186174d05028338c103208f518e0828eb15137fd70fe682a8df9624037067178a2618021ead04f19021c2e360b1b0f5d876ec2cf60bfb164e824a41a520b290ec085e043eda0ced0edb82d95c1121e35049ab37448166d08904498fe0c3f9a3d4b7e58742261186374ac844c285d5221e089fd849021c2e360b1b0eed8301c3c0e0c010f568278c593a1e290494877a411ba7e6706068583419eed5e10fbb7ec2618021ead0ed0be424fcce0c0d0b06aa34522121e290494834a43eda1db70fbb833dc14a216517a8485c6c180e1e07190398a44ffadf50984f185ffc15fa163b06238286410321793063e7e42611ba2cb90655826ac3c660cb305398352c1166cbf1488474426181af0d0c884c30043d5a09e35468878a412520d29067687ddc3bd21ddb05ed9525c2e36089b0fa68b01c2e8ec1111c837182618021ead0bff83294154a1ea50ad382b5c139e1f6f0fc087c3c2e2e6a4d64f88265417aa1fb151f8bd024fcce0c0d0b06859bc18de1da156787d0262ee2178504f18237459720cab0b55826ac3c6617330659829cc1a96177304598ba4597e20c6f73f8830342cde93e17b08b1f8416121f4d06028c81c17e217b5044982744d3961671054285cc4149de7f18bc2bc34507c21d710b378293c1a6217f906b48568ca0f5cbf18400858342b4a68370eb882c543fa22ca6d1f8d021c2e360c070f0382d1d31e243a7046e8b2e415c616e3065585aac13561d830f61878cc2e660cb30637829cc1a960c2b0bb9822cd6ae1c9f18bc287ebc43c21fd51cb08c63323e30c010f5685ffd21a2ffb1065282a943d4a15a7056b87dbc3f02c6f104ea9021c2e361d7b0eea900e4175dc6f1f8789f99c3f62b2f10fd7bcbc4810e98f10b8d980e4175df2f18fea85c5b65e3099545f088afc60a288f10606858345d22166f063785c5d31e2acf1c2788293c2b46d8f10b8d8256c3db61fbb05438331c8a3d84f185c2820e42f72fe10ec78c2d1cfdad)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x179f04af8233dd3b21ec30ad1a77641a8e0b473d8b87d342c621ff9068d85c6c3eb60a7b0403857ec4c72246ad1ecc5e142b460a8506b482a65dc220d3aceecc30043ee25917067183424128e15b104168786c15b61e7b050399abc3bea098105f2767663dbe0a3327387a766170a17b920eb8233b13b30cdf0b6fa5b6363b31fff0697822bc3d5e96d8d0ecc5e1583b31d79476c607662fcea458ff6cde26493cdbed98b6badda413dd9ed984f182a1c198e7b9b1fd063b662f0a17a3766c6db66106a08274b6ce9b6519b21feed36ceeb6519b217cec36cc5e15f5b31fc93de16eb6719b2dad9e96cbcb6478020cc70b8d82c6cb74df2d98bc2825e5c5b1d2d98bc287f243e2de2d99292bc52345b31fff0eb7a3364175dfcd98519ad0642e2ddcd98bc2a3c65d9b30a335bb46b367eeb215aee66cc75e589918cd9a39fa036549b1b4d9857085a5ba9b30b850bff82f4d1631a4d98570be36389b366f505e88a9e3f1b331392c6c8586c16361e1b0b8d8221c12b60cc7486c85a5c7b0190d9ab0b85e147802097978a4603663ee2178504f182be42df21ff10f0987e64ae72ff48fbacc5e1414667bc2ebacc5dc42f0a17ff7c2c85fd548b215dd1241833742dba0a0d06318218c19560aab0b5587aac3c660d330b9987ccc14e6088b0fc582fac17e61e8b0ee5822ac2ee615eb0f858c14412328e59045885cc46a8a0bf1772c9329dbcb2d15905cb85c5c3e2e08970bea904fba2b317850fe4b056415c21e1ee0acff9648e7e8510ff2cc2b8498d61deeef2cc287d3cb30ae10acb7b966170a1f8504fc8b0931cb3080105c2be9643f0a0d390b9c8941c2cd209210b387e9661002177105c287b8c3ffe16c5058283414142617cd05f8a09643ba21671237891a9b04b308010bb885ffc3cb22e0b0b349f55c12420ca10b38832242b261ffd0b7e85b5348b31e3f0af7828fd1e31f859840085dc4170a17ff614c8920c2dba0cab055585aac3d5609ab0f19834cc2e661f330659829cc11e61f8b0615855ac3ed60beb0f458772c115617730565857ac3e16082b04598c145ab3208b1055885cc43d02163505f885744cdea0cc16ecc85b156d321df90f4482ad50531dd9985c287b8c3f0a0b05051c8b2f4142616930f31756661002177105c287b8c2ffe1fff0eb8825c43e821e81049085885ed321f8505828341414260bf10ee8832243cb22e0b051187e8c2f9a1593265387ff42dfa7197056a7da664a0ab6998bb882e143dc62483065582aac2d561e33069985ccc14e61f8b0fb587a2c2ee615eb0b628980413f20a13184182fc38533ab19048f60a663dc60a130ba187f0c3cc59c9984189e65bd93316ad0ece8248c2e718c99848f9a6fd693317850bcb9b2ac59721659065585aac13561e330b99832cc14e617730459b4263113330511748ac2679e320b84e84cc2e142f0a1da1164e82c6c60a2171b06638f00412f255bf0b67b3c662f7283e0c78cda6fc2f2e17850b2c8b2741636171b06638f0059631fb1985c285ffc3b320b990bcca078356330ae10bcb72c6612f2eb50c58cc2e142f0a17ff04e98574c3e8a31d90f75827ac2bd61e33069985ccc1a960a6b0ee5822ac166616ab6f0c828fc3c7e15ef488c85e5c3f929919165c987d332337e6705708247c181a2e91480ca286498d61e9ec88cc27542f2e17ff7f0c9c4fca4cdfe198bff87754123dde198f56bf0642dda17850acb87f2415c20a1f165c85ffc2fca2e91480c9b25c181a095f690cb2864193e0bd5450c72866453a43d8c50cc20042d5aaec90bff74866100216ad0bff827543faaaec9064f7f0662f0a1ead460c827b4172eac198ebc8f4848f858c19f00ca50654031b4198bc2875e5fbd194198bf28ba4520321785540c875e5fbd217175bb4827557ad1a8198bc2820943f923d810b8b9b1a4192d90198b0694753c0332cb9500cc5e143af2fde90b8bb13243e2ddfe9860085e143d5a1fff04a0878a412520d2905948349c14ae0a770b7b827dc2fee0a0f0ec085e0419daeee9046ead7a57a2217a30519875e57bd26c5b0ef49215d4991fde9c8f485e137bd317f50546832343e1a15770fbbbb32419edf5e98ed0964e36bd31db935d982e142f0a17a30519b87a43d1a1f0d0bdc85edd93d21659050b727a63bd209db0f0d826ec3e8e48d2c8f4c7f251e51e1e98bc287ec43b6e31390bfcab924179215c91ae27bba735d2178553748783d02221577050b820d412f2e8e8d374c5e142f460a330ebca43a43f32ba48cd74c5fd549d2c4e905c285ffc3c1e0bd3408899d0c9eb61577044685c343eee0cf7385f898543b42a090d674c2004156268870fe8820c43d021e59049095e6b49d36bb36274c2a342aee784b050b6e3a6444a1ee9382db2343d1d317854474828cd7a2188e9d07485e1521d26bd975a8643a62f0a1fc9050b683a6142e17850fe4859653fa1bf698f568278c2ffe0afd0ec98327418f98f69e26487e9beed335851fd06dda78ed217850413a8da43f928368e3b4f4da5ee523d81349c82d6c2e360a9b0ec382d1c2d8e2281736882b8ba6d383691f1c8ad242c2da3698bc285964104d8369d7249fccc104dbd69bf33907dd61a19d6985c285ab42ffe84690ecc82e642f3208c505a2bdca5a8d2f11174b4859b42bce0ab76ca88587bd2d30c010fb885e15f4d2084104088769c3f4e08270b93875e59cd26feb06068583412ce16672acb933439cd308dd0b718251c1a8e1e1b068d834ec3e7616bb4264930e3f4d317854d3485b5d88d19a69e5348309db2a217a6e534c30043ee23bc320fbbb12419a216d10b9b8575c102e0c370f2b87f5417ae0c0d23a1823742dc67ef11f608351ba8d317850b5387d5c195ec4698ebcab92308d31785583485a9c3eae1fb70f67832bc122e1fc90ebca434360d308010bc2bc445bf5208810f708309c2f4e94c90fe377ea610020b850bc285ab505521db90ba2b2ea4164a17250f92822943b4e0cd70b6b82dbc19de0b170fe487f54feb1cba9d954830043ee20b8562d4820443f4e) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xd845f422b0e14183de845e422aa116b47e0976e422c7ffd208af045840f87ffd7071d0458b8692b5b208b32177022eece5408b88f1536c85fd5470a0cab0b55826ac3c6617330659829cc2ee608b31828b6e15b1f2088d0b868325c152ebb858ed0b1363b70b0ae14dc2c7684100266f50eb8a82442fde233d05e887f4465b2369ad1c2c920d5b09c38585708265b070ba7390ad77f6163af2bd858546b1323bb0b1e776ff4676162feac4c8f6c2c5f956221ad8585c2859e54e098d858bc287ab414660a8d62c2827b5e90a47c2e2c2ec2154e7185858fffada142fca9e8564c2824dd530b784b040b726163ffed1850f1b9e12c3fcdd1858fffb7fa5bd0a15df05ef834bc3ade1f5f62a477a16fe2ede04cf42c20043ffe1701061385d9c13cec004db42cc85c3ffe8a8506a88215c2eae0ad7051b878dc166e0cb704eb87adc151af8b8c542c5e143d5a09e30fffb7fa59e0ab48504f685a0c3d0616b705ef878fc3c7a1d7905198238de90b643904a36d217e20a613f0fffa12143ade08ef7842612173cb29885558c6e2163dd66b9b1e2d662162f0a1fff0ebcb1324151ab838f842c57bd610b0a8d516c742163ffe1f5f539c87b7b410b7ff304dd856ec3c360d1b04a38561c118e776ad782e8b652db1cf058fff8207c175e0a1f0ff78575c3c3ec804d382c2e142ffe0bd3408893d6cce86990565828787dbc09cb05d29c91cfd4db2170d044685e1415c20a97068b8325ce17e533f2fa19ecfc3ed61e330685ab3a43c2e1e791c3d940e474d250390b8d87eec198e3c0138df8585b320b1fff05ef834bc3adec438c482c5b9de8f1f1058fff858dc12de1f5f066f85b7c3dbe16976f029bfad4e71de0585c285e15800a0baf050f85f3c3fde15770bd3b20143b3208c5066282d14111e1f170fe49f99d67f20d2d0feabf0146c3a1da10bc2a93e42ff217ef3cdfb03e44679fc058bc28247c3af23c9d164e859442e36161b0f8d9351c2c760c470f0d8226c107216a90bfc8786415760cbb04acafda43bb1c805d36cacfe413aa1f170fea877bd17c222bf7f9c700162f0a81113c25a17e42f2e4c97050b87f1cd92e16970519aafe413aafb190ebc936e4112e39b32af69ad5cad860c950fd28325b57f3b3f90bc29f99c104adcd8d9fcc5fd587f20b2f05e79e12c122dc3f985c285ffd01f21d9905cc85e64118a0cc505a2be7e50bf2e5f90be78307d73f1e5f9b7f5a45e41a2eb9f8c2fcd30fc175df9f9ba1f8275b73f317857e7c85e8c1466f1f90f8b8285d03c1f1f98bc287f24dfd655390447875e4793a171b164e85d841736095b046d85dec15f60a8706238586c3e360c9b0f0d8226c153609db055d831ec19760b87193b88a048a8e16a90bfc825643bd21dd9162e87c641132bf6922d87f3e62f0ad8f90fe49bfac2aee17a704478247c96e2e8f9119e8a20c6c3aa4f98bc285fe4f37e1da117e28593bb1f31f17408885e5bd1f317850fe49bfac111e091f25b8825e42ff279bf0ed0b03e6ff7e164ec07cc2e142f0a17ff58bc8275c175e17cf0abb8307c2f4e1fb10f8b87f254af20d3559bc85fbc3e1a8c9905e9859e49eb6533f33a18c1443b427b3ed9bcc2e142f0a1675042ca35e41466469d0edc85ee42c9e3c9d0542835a48a8e9038c6bcc2e151932098d0b3c8241cf9b2477cd2bcc2e1417de0c8d464c859e496e2477cccbcc300416361d8706a088a043ed24a56d8bce0445c2f29179b7f58265bc2f3784b0ff387f1c2ffedfe90b8bbe9e4191a0c97264b87755ecf18e79989cb0a83ecf31785533cae9e4104a0a255468699e6170a1661053c9475bf4f315af464c6e9e62f0a8c99051987c34191a1785064b82a5c3af2ac791adc8352c2e961e330b99832ac3dd61e6b1ee08c4e57ec1ac799748888846272afa0fa3cc30043ee21fff0620829043dc217e10ff087824144e16a70fb382b9c2bce1de763dc85fd5c0f217e53c258209bc0f30b850bff87e9c151a170d044685f9c12ce166705e9859e4be8626153c6b85bac1966157353dcc76857291c7b98bc2ab6e43b3208270fe4b0ee413aa08350fd39e12d022217e70519a75a42c1a1ec30b3370ee69c5addb9408882b843f4dddb98bc285f9c3af27f32d6dcc5ffdeb721dd55b9c7d6e70b720c675b9ca04442fcea1d962dcc7f54104d85b98bc28265517c222bf7f9c85f95022261490bf3828cc2c1a166750ec87b0d3ad1a1b98fb885e1413c6ceb9067c82be42b5e0d17575cc28cdf5b1ceb98bc2a07641466160d540c8ef0da6d2b4195eb471ae62f0a0ba70f6b8773c12de1eef7e6ca144355730a335a0c72ae6170adcb905d387b5c11de1eef05d7a8b64151a088d0af7a7f6418dddcb985c2bfce41aa20a270bab828dc166e0cb704ebbe2e4151a088d0f5ba7f642fadf8b9d85c87addb17317850ff3adb643f924ad73f3382834106db0b98bc2828cc3fceb6d90fe498265fdb2745aff9cec4e4bc7296390bc2b74e42f460a336f2cb5ce56e73f8c90fd375ce78e7216df0ff7a9ce6151a96d8e39cf6ce563b2bad95d9ce94e43c3ddb398bc285fd4151a1f0d06469f2fc2fde3051741c82fbd12721d790b2ca10e4170a17b94e88774e7ea721fa7050f8787c123ec5394b6c7d4e70a72c5397c64a94e53cb296d8d29cc2b84172dc5398bfab60e30a7317e7051f87b7c3c7e15af5d6c85fd415c2e838c49cc2e1414f2e038d89cc2e142ffe0bd306a287d14158a31d90f75827ac3c660d33053985bcc3b96092b0bb5b0a65cc729639b09f8575bcc7308010bb8a48e43f4edc390bfa87c34191a6ecb0bf782fbcb2726b9b228e98a743d0192398fb885e14151adc39048485b9c3bceccd8ee1cec76513b2d4d8f61cc7ffc2bbe0bdf0fb3824dc13ee0d2f0eb787d7c3ffec439dc1cb152308737b2d27fd93f3370730ae10f4b760e6170a1679401c7a0e6170ad039044682a34192e9fd90bcb740e6c2921f16c81cc5c6cd77de0399fcd9e0ac6736fad0c01cdb85c12c6233d10858a20b3fb31679370b7bf66170a17850b06830342f72) (ReplayFast.packedGroup 6 0x1f170b2c8f275942a171b04ad87f6c2e76cc80e50ac5e14124a28e905dd87eec48ba1e1b0b8d8261c3e8e1ddb05a3be053b82b0b850bc285ee42c9e1f170b2c89175682b3c9d32df85c6c12b61fdb0b9d85fa48195f8158bc287ab413c66e57700a87a1411260cc30471832e4134639990ef4780563d5a6a574cbc823a4f4adffe585c285e8c2cf2e044cff2fa4454e728fe57122aac631fcb0b850bff82f4d5631d7e5f122b5d64c3cde7e5d4f2ba4443b5dc7e585c285ffc3b5e9be55b72827bb37cb17850bd1828cdd3ca17f50f86832343d1a0a6f043785e142ffe0b170fe4bb7942f5e0bd518117b796170a17850fea9920c3b7217b9062785964793a171b04ad87f6c2e761fbb20659151c2fd1e9e5da0c82c5b53cba8e568728205c3ffef6e50fcb859dc15ee1ef70efb8203dfdcbed8504bb82e142ffecee57a728583b9dcb17850bd1bf613edcb15976b726db9617a6b6a4eb72c7ffc3d2e1697437269b97a10a0bd3469261b963fce17855672bb3942fca81114e72828cc172ede05068b85c5c2f0a0c0d0b0682a5d83b209d51de1aa06483ed9ce58ad7a9163d9cb0b9757826b3962fea1fc75a726339617cef4e585e9b891369cb94e50bf2b461329cb0b85678282a3571ca1f45401285e5b71cb858505c285ffc17a6d1c4d472c30043ee2084104848249d1209d0e5860087dc4170a17850bff87ffdcf4a09d30ae982f4c3e8a31d90f75827ac2bd61e33069985ccc3fe60d4b05358772c11560b330b55a15943c820d51050485824184e0c57049b87cdc2d6e09b70fe4a75942fea0a8d37f5b3c133acbf6a50bc285f94dfd61d79060685834186e95658feb933442e36f3a14f6c615962f0af4650bf2bfe04dfd617f5793287f2522cafe650ad787b7d48b1916584f182c4c2e260ce7059ba2c63fccbde65716297c5bbccb09e37b32a599412260d13065ba2c63eccb0ad70ee7825bdbc319665e33285d5c146eccc8e332c7dc413c6ea656f0c856343b1a77b0f532c7dc413c60cf9057cbdd63e4cb1fff0aef82f7c2ece1e370697875bc3ebe17df0bc2875e42f0acc655632c596551a1cc658bff8775571d1f4658fffa5195a8cb0ae1040f651962f0a1fc97432859dc15ee1df70407825ddfb0a160ef432f219415c217a6e432c7ab5c0ca16ed059b8287d24720a3ef032f7e95ff4acf050546aac63ff4bdc390f77abc13bf4b1757056b828dc196e1eb704eb82a34106ad0457f6c9116bcf4b080105c287ffd7b4a0c8106a885d5c15ae0a370f1b82cdc196e83a504eb820d5e04a16790f5b82a3543b183a58bf2a04452c89bda5860087dc42f0a1fff4b528790419a20ad10f68828242c120c57049b87cdc2d6e1fc97b5285f950222784b04db85fd414660c0d0b06830dc3fae17857f52827543af241f6ff52c7ab53db2171b06038781c3b0e0b471de19675bed4b0ae10aeb6da96170a167968e265a962f0a1ead04f187ffdae4a0aed0b7682af43d7a0b130b898339c3bee0b6d04768577c3f92de590bc285f950222784b051f85fd414661d7906068583412be179f0bc285965ee4a09d50fea8327c457e7a1d17488b27414a216510b0d8246c16361e1b068d85c6c2eb60947059dba76547b21e9916038233c3d8a0b090fa68762413a28fe0fb92fc0959432efd8eb92c7dc42f0a09e30fffb54942b1a1d8d057b825bc3ebe16df0fe4a34942fca81113c2587b7c2fea0a333bd868c963d5a0c0d0b068297c2b3e31c72f6b82fb41586089d05da634963fdea7397122b4213aa4b0b850bc287ffda44af0250edcac49410ee1ef70407bb61412ee1fc90b3cbb8942c1db12585c285e15544a1fc9671282a9c13ce55530bd3859e417ceee25851982a35a6d1ce258570b3c150222d1850bfab1ae43ee209e35d12833e415f2acd8dd12c5e1548b20a334962ab323544b1fff05ef834bc3ade0ae162a47489613aa5f176412876e5304aec390bc287f24106a1fd57c12a0445a30a17f5635ca50943d5ea1b8ca12c5e1548b20a330f28a4b155c91f8258ef7a2f84457ecab8cc12c7ffc3deeed85441272097a38a91c4c412c20d412edf025ffe2a3f143f2e08770efbbb615ad8a80258bd1b8913ff8b08010b8082a9c19ced6c50bd1a0445c4898fc5f3e282b5c3b9e08ef68e2b5b13cf8b1fff45e285fd50b0a17a37322b47143c6e088d0beb87684acb98bc58fffbf7142eae1e37059b832ddb18a81116c5cb9913fb8b1f710bc28278c3ffed1c548e2a16142e2615df051f87f241466de5906068583412be179f164e8586c16361e1b0b8d8221c12b60aad152c832b3a38b17a3632264717818ad8c57f62820a43c4edd84ff62c7dc42f0a09e30fffb5b1419f20af90ee7834bd5d7215aeeb62c7ffd668a17850fe4a6b141a4a16770f77a43142bdd9ac58bc2a8b14101e0aef0f1fa1614146617f54962eb0642f09e2c5a6fe85ffb458b17850b56a331412da09ef0519ad0642fea1e8d05469780b198b17857262bc44567f294c5d55ca9163c98b17e57c628583c7786bd84fc62ebc142fea8584ec62c20042f0a1fff064082a042eae1e37065b87add218b8585051985fd56831c0c5840087ffc13aa5f177ba28320410ae17570f1b820d51c89f745eba2820a5bb09d7458fffaad1410ee15cf0ee7834bc3d5e8585041a85fd5437217ced5a2c5e15e68a1fc95ea27cd163ffeb34585ef87bdc2ade1d6f62a485f7d0b0a3bc34ec26f516100217850b56820d43faaf11144a2a16141a4a0b250b9287c94114a0aef04f7876bc1a2a0a3306a5875e43c6620a93fac625162f0a17f570a282bbd557209eef0a2c5e1548b20a33635c85e159c8a1e1f0606875e47a427234e722eb325b5b18e45840082a0415ae0cb74b22f33243d6de6458bd1b49458c8baa45058bba9142fca090d1f928ec6bd48b0ae10ed76a9170222de5959228575dc489b245b09fb8913a48b1ed70477b8916170a1fff0b3cb61141ace0af704b787d7c11be16df0ff7a5b642fea170d04468297c2b3eb84533a193d6ca67ea7b8dc22eee144905))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1edd056e8777419560aab0b55826ac3c660d330b99832cc15660a7304f98352c18561eb30b7982fcc1256177304598ba442b2e3d210b7182b8d91ead10904af8568c119e88990b0687b0c2f3dc8f585c28211410f217b9046787b0c2b46179f15fca395412bdff758bc28763c18b217f90b54963641832161b0f0d830eb6eeb1ead483abadd413da1de70b5b91f0c128e1e1b0b0d8b274172deb75860087dc43ffe9d750f208334415a216d1060482824126e17377ebaea79411badd75c7daa58e33aeb1fff7b3a8277c3ece0d2f0eb7aa79411ba8e75165c832ac2d5609ab0f1985ccc19660a730bb9822cc60a22e910f4bac5d63ffe9e7568848597cb1d6174f444c858343b3e52bf18e3679d6170a1fff0bdc963ac2e9d8e758fffafed3eceb0c010fb8a0ad4148217e10ff08782415cef47947b4820042ffe17e5165c82b7419560aab0b5587aac1356a1d90f19834cc2e661f330659a75a58b720a7306a5830ac14d61dcb049585dac2ee615eb0415822cc3b060c6718ec8ba45e0e216350f618599c2c1a15a5058a9587c2d6990758fff82d9c2c6e1f5f0b6fa0ad3ff6b8d850f0f6fed78992081eefdac7f5cfde21ec30b5d9a1b42dc58fb585c285e142ffe17e5408887b7415ba1ddd165c826dc19560aab0b5587aac13560a330ebc878cc1a6617330f99832cc15660a7304f98352c18560a6b0f5985bcc17e61dcb049585dac2ee615eb0415822cc63b22e911828bc6d42fea1f0d0646a2265e0420c3772aa87f5be36b178560da82754102e1fc90b2ca3ad3836b1785040b87f242cb28eb520fb960dc186ef07105eb63ad6170abab50bdc8355d5a6a76f30b8d87eec198e86a97bb46ead6100217716884858d4186e7df7055687e35856a1fd70b0697e74e67e66f4e15ade8653db182b58fb885e1413c617ff689a856343b1a0b8d06b3828dc15ee1e6f04b78237c15bea9e5046ea24d42fca81110f6e82b743bba2cb90f6f832ac155616ab04d5828cc3af21e33069985ccc19660ab30539827cc1a960c2b0f5985bcc17e6092b0bb9822cc7e4a17850fd88ba4460a2a5354e9a8221c190e0a870f0d8346c2e36161b05038261c100e2c9d5192a22646272fa2105a7674d62f0a5bbf0f966b4d63d5a088705438786c2e36098705a399cfc94b5a53585c285fd43e1a0c8d444cbc08414be159f7868821151ca9893585c285ffd4dca1feee89ac2005fc6a16810fcb859dc3feefee4ff1ac5ab54c6a166d0b5785bbdb222161f4088858fc2f0a16e90ebc96b9d51a1a635840085dc5006a17010440857843bc20be105538569c11ce090154f2af0d42f4e82350546adb6543b1823585c2a33942ffdbc3585c285e142ffe17e5408882b7459721ddd05f382aac14660d330ebc82fcc12161dcb0fe387f25fbd216590f86a4e243ccee0350efe8d40c4e920b18f01ac5ffc3efa08e5066a600d62d5a1ee35f6a829b4167a173d045e834dc3e5e1f6f0ad685eb52fabbbd5060fb1614170a17ff7a72830fb77ab17850bff85f9502220c3f05198265c3baa17ff5a0ca07542fea1f0d06468797c173ee9d51748b575412060a6b27e6878cc3be61e0b281575756170a16450fa282b14c4da345b0539878cc540a1fa520cb7a7562c6609330599878cc1a661733053982fcc121617732815bd7a303ab17850fcca96237dab1f7104f1a6b5419f20af90bab8573c3b9ec6d54088856bc1a2eaeb90bc271b56170a17cf41c2b16142cf2a044cd6ae36542fcaff95040085e142d5a17ff0fd8afd541a4a0b250b92822958fca08dd04ee827bc14661d797a6a8768589a9f4d58bfa87854181abed90537aa52483edc4d5858bad0643e1a0c8d0537821bdd1ab17710bff87754162a0d4b05a5878cc1a661d730f15986641456569d24cc6fd56170a17850bffaa795022208dd165c877743dba0add065582aac2d5609ab0f19834cc2e660cb30559829cc13e60d4b061587acc2de60bf3049585dcc116630511748a15542bde0a330b8bad0642fea1f0d0646ac265e042166f0637b9557e1a2084562aac77551ca98555ccaaa0764d37e17f55a4c665562f0a0a33772ab4425a2aa17850ebcbc153a2ab08010bb882dc43ae224a74c2aad0643e1a0c8d32f28267bdcab0b850edc85ee504a98e55840085dc554aa383b4a2a87f4417a20a690f4082fc43dca0b15055085cd44771aa558400831c4196228b90f40832a43f4a1dc1058a879d4a1b182558bc2a21543c2e8e790ae285f14144a3d8114748256c2e361d87700a65156100217711c1d87f4417a21e8105f885a444db19855854b87c355292f3a1476c6215758ca1784f82ac5fd43c2a160d0606a3b656832a81920fb82a5bff2b08010bb885e1415020b510ba882345a4a2a9e50f5b8b2e414660cab055585aac3c660d330b99829cc1856092b0af5bce5568321fe6f9cac7b8c2fea1f0d06468e0ec106e17d7050a85854156a0b750eba85ad42ca6169312406365610021771674a82a0416a21751056b828041a0209d754f285e142dd2be950f19832ac49061eb7051982a343af258d9058d8a8ec2e36095b52646fa5613660a73574a85fd52db1ae958f308e0eb9d2b0b850bffb1a541a4a0baf62c2857bc17a6d244e34ac2e142f0a17ff73f2823753fca1daf536c85fd43f62e2950edc875e4954ed7e4f14ac5e142dd288950f12857142f8a0a251ec082f2451d2165b04ad82d6c3c36171b054dbff943f3609db04a3822ec3b0e16c77d3c8f8fcd0ae6457044762256170a17850f718278dffcafa79051987c34191a17ef05f7b7055cc2a164f055889495d22a1e055e8a8251460a21f170eb982dcc2ee61f730f19834cc2e660cb3044587a2c2e161deb764c993dd39321e59069c8788c14260c93192e6f4562f0a0d590ac287b8c13c61f175c428f2742e360cc704498324c14261e230ed08d16cdf560a7344a487963d22b1f710bc287c5c48ba09250bfc87fe4793a171b04ad87b6c3fb6173b0f23834242fd2179173e08326416d217b1062d8346c12362c9cf30acedac2f0a) (ReplayFast.packedGroup 6 0xa8d044685c342fce166704b3859e57089ffad860087dc43ffe83ad0f208334415a216d1050485824184e16d7049b85cdc3e6e0ab70b5b984fc2bae811104db87c34191a0c370febaa614170a08dd47da8b2e4168ac6a0c1d6c2e142f0a1fff48d68359c3cde096f0faf8237c19be0adf0b6fa41d43b320b450f4785a5c3f920979057087fbcd95681110f6f828cc191a454770f0b4303235b0b850fffaeab41a4a15a70eb787dbc11de16ef0f77a0ad4168a1717057082ebcd9568511165c87c34191a166f6350831bb755b0b850bc285ab43dc617ff0fffb8735f15a166d0b8187c0c11060a830b5787eb43bbe82b50ecc82e642f320cc5062282d14171e1d97469687f242c3e6eab05468798c2c7df8ad8fffbfcb417be0d2f0ab787ffc2dd2f0450bc285f95b2921d79546885e143ffe16590f4b7fcb610020b850bc285ab53a5a0b250b9282294134e15cf05b782bbd056a1d99066282c5c3f92ea450bf287ec5265a09ef0f868323414de086f0ed0ba353265b17ff04ee8768412c21761352a925743faa17aece96c2e142ffeb52d0553bb9331a5b17e54088a07836a5b1f710bc28278d625a0cf9057c87abd056a1d99068b87f24ae7217854088856bc14666bc2d896c5e15939a8c2d0bf2a0445639a0a330f8683234170a17850b5687b8c2ffe16e90ebcb68b4167a173d045e87f7c2b5a17ad40ea82e652fa9da2de916b28b57eaa1d995468728b616be085f63508b2e4fe2dd22d85c287ab413c60b450ba2a0ad553ca16830f418560c16be085f183c97e5b185b0b850bffb10b5056a1e1f0546bd3943c7dc42d85c285ffc3b321799046283314188a0b454fe682a34111a170d057085e5c152e0c9704cb8768589b2345b1241986f33f9b17850f568307c3c3e088f0f8bb781411bae5cd048f875e43e1a0c8d0bf782fbc3b422c9d1a2d8586c19360a7304b98786c15361e330f998276c170e168b0fd5a7734c87e0bdccee6c5ab43d5a099d0ace8767417da26830f549ee9c2c9de5cd9241832ac2d5609ab0f1985ccc19660a730bb9822cd3709c9cd8f4685a3419c2d8f8d8e6e04443c7efb19415a787363d5a09e30fff834f4197a0abd0f5e85c4c19ce176f041f8577c2b2e96cd0ecc956c32d9b0b850bffaa795b19a811177a687b7415ba2cb9051fb5bd419560aab0b55826ac3e1a0c8d0f19834cc2e660cb304af85e7c15660a7304f98352c18561eb30b7982fcc125617730459b1a85899b889917488211410f2c554ec66c2b84143d98cdc4a6a23342ede083f7e2662337a19a1e6f056fbf133a19ba0cd0f3b8303df899a0cdffa685b5c156efc4cffa6c7ffd9e9a1ddf0ab7bf133de9b0b855e2685ffb9e9bf74d0ecbb9933ee9b17850fe4b9d342bcee64cf3a6c5e142dd2165965a6834943b9e16ef0f77a23c5022294c4e5a6c2b85269a15cf067782bbdc499934d8fb88278d3a9a0cf9057c85f3deeb281114e72675366c3a17856aa68787d022281d90519a4b13aa9b0b850bffa0ad4173208c505a2b65354222161eeca6f25352a1a4b710bd1bb123929b81117d8c6253610020b850bff87ffc11021ee106138789c154e15a706b385d9c19ceee4d84f3a0ad43b320b990fe382b842f4e8a516ca8799362f0a1fff7e26834943b4e16d70f3b8573c3cde156f0bb782bbd006a1d99058b87f25c49b361d25b8bad442f46fde8fe26cd8753899bc4d8bcc8777553c99c4d860082e142f0a1ead0bff87ffde21a1d9905cc85e64118a0b4577c6825043c520929069482ca41a4e0a57053b85bdc13ee17f7050785e0419da0a177474820d42aee81115d868783bdf1b1ead04f1b9e342dda0cbd055e87af416265db0f3c6c5e143ffecb8d0b1b87d7c2d2e1fc95a6c87fbd0222d9d8e5c6c7ffdf21add8d05ef87d9c126e0d2f0eb787a5d7b1a17e550886f6363ffed464eec6c30043ee217854d468790419a20ad10b6883024141216b70f2b8205c3f92f6a50bc285f95022209b70519b1a34186e918d27e5858352ac9918d8bff8237418062cb95042907dc195616ab04d58355d856a1e330b99832cc3fae0a730bb9822cc2c1a8898e346c3034dfd608dd165cb1a85bf699a8d860087dc42f0a09e30bffbdc34148217e10ff0820443c121de77a3c8209c2e4e08dd060187f25877208350fea87e9c18ce8111165c85f9c195616ab04d5828cd3ad21e330b99832cc3b420a7306a585dcc1166d10965f88259c2cce31c705618230c2e36f5090b9d8331c2bd208930ac283263ee1b17856d868773c3dde1717447885f95022285115d86c28cdfbd1db0d8fb885e1413c6bd0d0bf2a044539ca0a336186833e415f286d9068b70c37fa1a0b977d8c7f437258afde8de86c5e15aa1a1e1f0be787c5d2a1a1fc90bd1828cd7491d50dd29ca33632a1b17850f0f87c5c3f924b7175a87e43615ce17370f9787dbc3fbe09970570a8444183df10d8b5687b8c3ffe900d6706bb8341a7a0b3d0b9e822f415ce173745fa7b83753ca08dd47067383619be9074c706c30043ee21fff75068790419a20ad10b6883024141209370f9b85addbae9ea0d8fffb88342bbed20d051fa0445bcb1d20d8bc2828cda019e20d8bc28278c3ffea40d6806828cc106617d305ef87d9c1a5e1d6f04498331c2e360b1b164e87a5b481b0b850fffba0343ece17df4088859e5d089e80de40685f9d39c9c80d85c2a04442cf2b7394822740362f46e00cc806c2fddbfd1e00d860087dc43ffec1f504eaa9fd43c820cd1056885b4418120a090b04824dc2e6e1f370b5bbf5d34feb16ad0f7187ffdc3ea907551fa82cf42e7a08bd0573a2fd63e5e1f6f0fef856b42f5a97d504ef68fd618021f710fffaa79411ba8df50520878243ece1de750ec637d63ffed1f505ef834bc3ade8e75165c824543d2e0cab0b55826ac3c6617330659829cc2ee608b31828ac5d3a3eb82b51f92bfed3c3eb17ff0eeab796383eb1ead04f1addd42dda0d3d065e87af42dce1f3754f2823750dead6f5982885dcc2e6616ab165cb79630deb17ff7fba8287c5972)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0xcab04d5878cc19660a7306a5822cd8eda1fc9048b71db62f0a17ff048bad0642cb217f50f86832342c5e0c2f1748877558ada0801122ead054109e0ab11c1d87f443d021ee5058a8f2742b4a171b0fe782e6c150e0d0f0bb087c44e745c56d8feaba3443f9df96d848bad0642fea784accb6c2e143ffe98cd0bfabd9b43c4e0d27052b879dc13ee0bf706078283d201a0b45050b82b842aeede054088af7a43c1df66d860087dc4170a17ff0fffbfeb410821ee104848769c3ece0ae70b738579de8f2f06d0fd3bbd3502221edd056e8b2e42fce0cab055585aac13561f0d0646878cc1a66173306598259c2cce0ab30539827cc1a960c2b0f5985bcc17e6092b0bb9822cd8d42305162667c1b6170a) (ReplayFast.packedGroup 2 0x1002aaed0b4087edddb0aa844d576c20042ee20b850bff87ffdc9da0a8106a8857c4144e08570bab82b5c146e1e37059b832dd056a1d9905cc85e643fce8d2d3c2d793b62f0a1fff4cb682de4194e16a70fab831dc3d9e09cf0f17824bc165e172f065782abca87e0bcf4088826bc146617857cb68b2e43af2))))))

private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check : (ReplayFast.runProg 8 (ReplayFast.evenMask 8) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = pos 8 ||| neg 12 ||| pos 22 ||| neg 39 ||| pos 45 ||| neg 68 ||| neg 84 ||| neg 87 ||| neg 90 ||| pos 103 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (pos 8 ||| neg 12 ||| pos 22 ||| neg 39 ||| pos 45 ||| neg 68 ||| neg 84 ||| neg 87 ||| neg 90 ||| pos 103) :=
  ReplayFast.finish_target 8 8 (ReplayFast.good4_fromStore2 (Replay.init h0)) pr check

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  C5SharedInput.rootMap_claims (Replay.init (Packed33Bank.Shared0.bankLink m sz extraU0 extraU1)) _

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (pos 8 ||| neg 12 ||| pos 22 ||| neg 39 ||| pos 45 ||| neg 68 ||| neg 84 ||| neg 87 ||| neg 90 ||| pos 103)) (b8 : f 8 = false) (b12 : f 12 = true) (b22 : f 22 = false) (b39 : f 39 = true) (b45 : f 45 = false) (b68 : f 68 = true) (b84 : f 84 = true) (b87 : f 87 = true) (b90 : f 90 = true) (b103 : f 103 = false) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [16, 25, 44, 79, 90, 137, 169, 175, 181, 206] := by
    by_contra hno
    have : (pos 8 ||| neg 12 ||| pos 22 ||| neg 39 ||| pos 45 ||| neg 68 ||| neg 84 ||| neg 87 ||| neg 90 ||| pos 103).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 16 : Nat) ||| 2 ^ 25 ||| 2 ^ 44 ||| 2 ^ 79 ||| 2 ^ 90 ||| 2 ^ 137 ||| 2 ^ 169 ||| 2 ^ 175 ||| 2 ^ 181 ||| 2 ^ 206).testBit k = false
      have h16 : (2 ^ 16 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h25 : (2 ^ 25 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h44 : (2 ^ 44 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h79 : (2 ^ 79 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h90 : (2 ^ 90 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h137 : (2 ^ 137 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h169 : (2 ^ 169 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h175 : (2 ^ 175 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h181 : (2 ^ 181 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h206 : (2 ^ 206 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h16, h25, h44, h79, h90, h137, h169, h175, h181, h206]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 16/2=8 by decide, show 16%2=0 by decide] at ek; simp [b8] at ek
  · rw [show 25/2=12 by decide, show 25%2=1 by decide] at ek; simp [b12] at ek
  · rw [show 44/2=22 by decide, show 44%2=0 by decide] at ek; simp [b22] at ek
  · rw [show 79/2=39 by decide, show 79%2=1 by decide] at ek; simp [b39] at ek
  · rw [show 90/2=45 by decide, show 90%2=0 by decide] at ek; simp [b45] at ek
  · rw [show 137/2=68 by decide, show 137%2=1 by decide] at ek; simp [b68] at ek
  · rw [show 169/2=84 by decide, show 169%2=1 by decide] at ek; simp [b84] at ek
  · rw [show 175/2=87 by decide, show 175%2=1 by decide] at ek; simp [b87] at ek
  · rw [show 181/2=90 by decide, show 181%2=1 by decide] at ek; simp [b90] at ek
  · rw [show 206/2=103 by decide, show 206%2=0 by decide] at ek; simp [b103] at ek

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
  have b8 : CertH5.Sinz.extAssign p w 8 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (8 : Nat) = CertH5.slot 7 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (7, true, false) (by decide)).mp ⟨i, (coord (q i) 7 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b12 : CertH5.Sinz.extAssign p w 12 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (12 : Nat) = CertH5.slot 11 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (11, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 11 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b22 : CertH5.Sinz.extAssign p w 22 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (22 : Nat) = CertH5.slot 21 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (21, true, false) (by decide)).mp ⟨i, (coord (q i) 21 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b39 : CertH5.Sinz.extAssign p w 39 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (39 : Nat) = CertH5.slot 38 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (38, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 38 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b45 : CertH5.Sinz.extAssign p w 45 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (45 : Nat) = CertH5.slot 44 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (44, true, false) (by decide)).mp ⟨i, (coord (q i) 44 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b68 : CertH5.Sinz.extAssign p w 68 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (68 : Nat) = CertH5.slot 3 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (3, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 3 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b84 : CertH5.Sinz.extAssign p w 84 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (84 : Nat) = CertH5.slot 19 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (19, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 19 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b87 : CertH5.Sinz.extAssign p w 87 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (87 : Nat) = CertH5.slot 22 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (22, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 22 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b90 : CertH5.Sinz.extAssign p w 90 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (90 : Nat) = CertH5.slot 25 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (25, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 25 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b103 : CertH5.Sinz.extAssign p w 103 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (103 : Nat) = CertH5.slot 38 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (38, false, false) (by decide)).mp ⟨i, (coord (q i) 38 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  exact Packed33Bank.L1Data.block (CertH5.Sinz.extAssign p w) result b8 b12 b22 b39 b45 b68 b84 b87 b90 b103


theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 :=
  (Packed33Bank.R0.main Packed33Bank.L0Proof Packed33Bank.L1Proof)
