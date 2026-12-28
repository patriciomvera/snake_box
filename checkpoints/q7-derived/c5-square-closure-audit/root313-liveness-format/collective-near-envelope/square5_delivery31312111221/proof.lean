import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
def pivot (x y : Nat) := ((x &&& (y >>> 1)) &&& ((2^562-1)/3)).log2 / 2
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


namespace Packed313Bank.R0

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
     q i = (fun h => n.testBit h.val) ∧ q j = (fun h => n.testBit h.val)) → ((∃ i, q i = (fun h : Fin 6 => (55 : Nat).testBit h.val) ∧ s i = s 0) ↔ False) →
((∃ i, q i = (fun h : Fin 6 => (47 : Nat).testBit h.val) ∧ s i = s 0) ↔ False) →
((∃ i, q i = (fun h : Fin 6 => (37 : Nat).testBit h.val) ∧ s i = s 0) ↔ True) →
((∃ i, q i = (fun h : Fin 6 => (7 : Nat).testBit h.val) ∧ s i = s 0) ↔ False) →
  (∀ z ∈ ([(59,false,true),(61,false,true),(59,true,false),(6,false,false),(12,false,true),(37,true,true),(42,true,true),(42,false,false),(31,false,true)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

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
     q i = (fun h => n.testBit h.val) ∧ q j = (fun h => n.testBit h.val)) → ((∃ i, q i = (fun h : Fin 6 => (55 : Nat).testBit h.val) ∧ s i = s 0) ↔ False) →
((∃ i, q i = (fun h : Fin 6 => (47 : Nat).testBit h.val) ∧ s i = s 0) ↔ False) →
((∃ i, q i = (fun h : Fin 6 => (37 : Nat).testBit h.val) ∧ s i = s 0) ↔ True) →
((∃ i, q i = (fun h : Fin 6 => (7 : Nat).testBit h.val) ∧ s i = s 0) ↔ False) →
  (∀ z ∈ ([(59,false,false),(61,false,true),(59,true,false),(6,false,false),(12,false,true),(37,true,true),(42,true,true),(42,false,false),(31,false,true)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

theorem main : H1 → H2 → OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro A B s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 u2 u3 jall
  by_cases en : ∃ i, q i = (fun h : Fin 6 => (59 : Nat).testBit h.val) ∧ (s i == s 0) = false
  · exact A s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 u2 u3 (fun z hz => by
      rcases List.mem_cons.mp hz with rfl | hmem
      · exact ⟨fun _ => rfl, fun _ => en⟩
      · exact jall z hmem)
  · exact B s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 u2 u3 (fun z hz => by
      rcases List.mem_cons.mp hz with rfl | hmem
      · exact ⟨fun h => False.elim (en h), fun h => by cases h⟩
      · exact jall z hmem)

end Packed313Bank.R0


namespace Packed313Bank.R1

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
     q i = (fun h => n.testBit h.val) ∧ q j = (fun h => n.testBit h.val)) → ((∃ i, q i = (fun h : Fin 6 => (55 : Nat).testBit h.val) ∧ s i = s 0) ↔ False) →
((∃ i, q i = (fun h : Fin 6 => (47 : Nat).testBit h.val) ∧ s i = s 0) ↔ False) →
((∃ i, q i = (fun h : Fin 6 => (37 : Nat).testBit h.val) ∧ s i = s 0) ↔ True) →
((∃ i, q i = (fun h : Fin 6 => (7 : Nat).testBit h.val) ∧ s i = s 0) ↔ False) →
  (∀ z ∈ ([(31,true,true),(59,false,true),(61,false,true),(59,true,false),(6,false,false),(12,false,true),(37,true,true),(42,true,true),(42,false,false),(31,false,true)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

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
     q i = (fun h => n.testBit h.val) ∧ q j = (fun h => n.testBit h.val)) → ((∃ i, q i = (fun h : Fin 6 => (55 : Nat).testBit h.val) ∧ s i = s 0) ↔ False) →
((∃ i, q i = (fun h : Fin 6 => (47 : Nat).testBit h.val) ∧ s i = s 0) ↔ False) →
((∃ i, q i = (fun h : Fin 6 => (37 : Nat).testBit h.val) ∧ s i = s 0) ↔ True) →
((∃ i, q i = (fun h : Fin 6 => (7 : Nat).testBit h.val) ∧ s i = s 0) ↔ False) →
  (∀ z ∈ ([(31,true,false),(59,false,true),(61,false,true),(59,true,false),(6,false,false),(12,false,true),(37,true,true),(42,true,true),(42,false,false),(31,false,true)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

theorem main : H1 → H2 → Packed313Bank.R0.H1 := by
  intro A B s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 u2 u3 jall
  by_cases en : ∃ i, q i = (fun h : Fin 6 => (31 : Nat).testBit h.val) ∧ (s i == s 0) = true
  · exact A s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 u2 u3 (fun z hz => by
      rcases List.mem_cons.mp hz with rfl | hmem
      · exact ⟨fun _ => rfl, fun _ => en⟩
      · exact jall z hmem)
  · exact B s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 u2 u3 (fun z hz => by
      rcases List.mem_cons.mp hz with rfl | hmem
      · exact ⟨fun h => False.elim (en h), fun h => by cases h⟩
      · exact jall z hmem)

end Packed313Bank.R1


namespace Packed313Bank.R2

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
     q i = (fun h => n.testBit h.val) ∧ q j = (fun h => n.testBit h.val)) → ((∃ i, q i = (fun h : Fin 6 => (55 : Nat).testBit h.val) ∧ s i = s 0) ↔ False) →
((∃ i, q i = (fun h : Fin 6 => (47 : Nat).testBit h.val) ∧ s i = s 0) ↔ False) →
((∃ i, q i = (fun h : Fin 6 => (37 : Nat).testBit h.val) ∧ s i = s 0) ↔ True) →
((∃ i, q i = (fun h : Fin 6 => (7 : Nat).testBit h.val) ∧ s i = s 0) ↔ False) →
  (∀ z ∈ ([(51,false,true),(31,true,true),(59,false,true),(61,false,true),(59,true,false),(6,false,false),(12,false,true),(37,true,true),(42,true,true),(42,false,false),(31,false,true)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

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
     q i = (fun h => n.testBit h.val) ∧ q j = (fun h => n.testBit h.val)) → ((∃ i, q i = (fun h : Fin 6 => (55 : Nat).testBit h.val) ∧ s i = s 0) ↔ False) →
((∃ i, q i = (fun h : Fin 6 => (47 : Nat).testBit h.val) ∧ s i = s 0) ↔ False) →
((∃ i, q i = (fun h : Fin 6 => (37 : Nat).testBit h.val) ∧ s i = s 0) ↔ True) →
((∃ i, q i = (fun h : Fin 6 => (7 : Nat).testBit h.val) ∧ s i = s 0) ↔ False) →
  (∀ z ∈ ([(51,false,false),(31,true,true),(59,false,true),(61,false,true),(59,true,false),(6,false,false),(12,false,true),(37,true,true),(42,true,true),(42,false,false),(31,false,true)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

theorem main : H1 → H2 → Packed313Bank.R1.H1 := by
  intro A B s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 u2 u3 jall
  by_cases en : ∃ i, q i = (fun h : Fin 6 => (51 : Nat).testBit h.val) ∧ (s i == s 0) = false
  · exact A s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 u2 u3 (fun z hz => by
      rcases List.mem_cons.mp hz with rfl | hmem
      · exact ⟨fun _ => rfl, fun _ => en⟩
      · exact jall z hmem)
  · exact B s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 u2 u3 (fun z hz => by
      rcases List.mem_cons.mp hz with rfl | hmem
      · exact ⟨fun h => False.elim (en h), fun h => by cases h⟩
      · exact jall z hmem)

end Packed313Bank.R2

namespace Packed313Bank.Shared0
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def bank : Replay.Store :=
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 131956428636256) (leaf 141304224686273)) (.fork (leaf 141304224555201) (.fork (leaf 97) (leaf 113)))) (.fork (.fork (leaf 698225385127853240133640929290) (.fork (leaf 15033172059) (leaf 15033172027))) (.fork (leaf 26) (.fork (leaf 4292891) (leaf 4301323))))) (.fork (.fork (.fork (leaf 4276483) (.fork (leaf 638797008801739530532833755139) (leaf 16107044955))) (.fork (leaf 16107044931) (.fork (leaf 16107044923) (leaf 2)))) (.fork (.fork (leaf 955748349207967563039883952259) (.fork (leaf 95117487743109) (leaf 120900256599719085723467912))) (.fork (leaf 4489617) (.fork (leaf 4497955) (leaf 4473257)))))) (.fork (.fork (.fork (.fork (leaf 4506001) (.fork (leaf 4530727) (leaf 4522433))) (.fork (leaf 4555235) (.fork (leaf 4563499) (leaf 4538755)))) (.fork (.fork (leaf 1193447346517305449837751713954) (.fork (leaf 127005875314855) (leaf 100616656707719))) (.fork (leaf 226) (.fork (leaf 130) (leaf 99135754491495030974873608))))) (.fork (.fork (.fork (leaf 44535523156041) (.fork (leaf 132506789404873) (leaf 132506789388489))) (.fork (leaf 13422362683) (.fork (leaf 13422518344) (leaf 1015176725534081272640691126410)))) (.fork (.fork (leaf 139103322218653) (.fork (leaf 876496006111077417330701516834) (leaf 942139))) (.fork (leaf 876603) (.fork (leaf 98) (leaf 942171))))))) (.fork (.fork (.fork (.fork (.fork (leaf 876635) (leaf 100949364644899552838074382)) (.fork (leaf 44535388921925) (.fork (leaf 100949364644900102929432590) (leaf 56630151028807)))) (.fork (.fork (leaf 55530505183301) (.fork (leaf 4424081) (leaf 4432411))) (.fork (leaf 4407779) (.fork (leaf 9664421904) (leaf 9664159760))))) (.fork (.fork (.fork (leaf 17) (.fork (leaf 4538769) (leaf 4555249))) (.fork (leaf 100948774286038799349235726) (.fork (leaf 47834058006599) (leaf 4407707)))) (.fork (.fork (leaf 4227401) (.fork (leaf 4235779) (leaf 4211023))) (.fork (leaf 90673421238059478307651620) (.fork (leaf 55528357437477) (leaf 4489627)))))) (.fork (.fork (.fork (.fork (leaf 84122371432581) (.fork (leaf 84122371432583) (leaf 149916247450678124873384112))) (.fork (leaf 138004750229731) (.fork (leaf 138004616012003) (leaf 250)))) (.fork (.fork (leaf 56627600613383) (.fork (leaf 120900256599719085723467916) (leaf 121506572230797))) (.fork (leaf 17114833147) (.fork (leaf 90671650296583557193433100) (leaf 90068884532267569981440010))))) (.fork (.fork (.fork (leaf 4358499) (.fork (leaf 4366867) (leaf 4342019))) (.fork (leaf 4522465) (.fork (leaf 40134925950983) (leaf 4489697)))) (.fork (.fork (leaf 141452438435198677238186132) (.fork (leaf 123709890928797) (leaf 117108525703317))) (.fork (leaf 140848787191138354948751506) (.fork (leaf 4440533) (leaf 4407763)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4465183) (leaf 4456929)) (.fork (leaf 4424161) (.fork (leaf 145080544100153216701431968) (leaf 123709622493337)))) (.fork (.fork (leaf 86322065875085) (.fork (leaf 123318403422882320981590152) (leaf 120900256599719085723451528))) (.fork (leaf 4424089) (.fork (leaf 4473315) (leaf 4473289))))) (.fork (.fork (.fork (leaf 137825513366366805143617672) (.fork (leaf 123709622395033) (leaf 14228676692))) (.fork (leaf 46734412161093) (.fork (leaf 13423370312) (leaf 15033983072)))) (.fork (.fork (leaf 124808731320451) (.fork (leaf 124807926014083) (leaf 1109271653573455062324326301856))) (.fork (leaf 103914386186389) (.fork (leaf 136905372803303) (leaf 136905372803301)))))) (.fork (.fork (.fork (.fork (leaf 4473241) (.fork (leaf 79187223900077411688054791) (leaf 30239321546759))) (.fork (leaf 86321394720901) (.fork (leaf 132506789388457) (leaf 132506789404841)))) (.fork (.fork (leaf 144476007394360208863641758) (.fork (leaf 4407775) (leaf 123318403314792081432674440))) (.fork (leaf 122713866717090412655427718) (.fork (leaf 4260169) (leaf 4268551))))) (.fork (.fork (.fork (leaf 4243789) (.fork (leaf 99135754527527676485877828) (leaf 100344827939109294114897932))) (.fork (leaf 40134925950981) (.fork (leaf 57731139051561) (leaf 99135164195684672269221896)))) (.fork (.fork (leaf 92368640737296) (.fork (leaf 132504104607913) (leaf 131951059927056))) (.fork (leaf 131952670539816) (.fork (leaf 132504104607889) (leaf 106114751733905))))))) (.fork (.fork (.fork (.fork (.fork (leaf 140204578693311) (leaf 106115691307167)) (.fork (leaf 149311710749391465442230446) (.fork (leaf 139105067049149) (leaf 131407143526599)))) (.fork (.fork (leaf 145080544100153216969867424) (.fork (leaf 139639713815582235803861134) (leaf 139639123456720932223631502))) (.fork (leaf 138430640403998419151503498) (.fork (leaf 4407791) (leaf 4407759))))) (.fork (.fork (.fork (leaf 4407755) (.fork (leaf 123710025097375) (leaf 1679437))) (.fork (leaf 4276579) (.fork (leaf 84628054252200188107210760) (leaf 47830433718279)))) (.fork (.fork (leaf 40133852209159) (.fork (leaf 84628054252200188107194376) (leaf 15944596496389))) (.fork (leaf 139101174472885) (.fork (leaf 123318403422882320981606536) (leaf 145080544100152117189804192)))))) (.fork (.fork (.fork (.fork (leaf 121506572230805) (.fork (leaf 136904298930329) (leaf 15772418144))) (.fork (leaf 122606218076311) (.fork (leaf 105014032031895) (leaf 89464347826477860678582280)))) (.fork (.fork (leaf 25841275035655) (.fork (leaf 4358441) (leaf 4210947))) (.fork (leaf 4342089) (.fork (leaf 123159530176596) (leaf 137221566992414602499211398))))) (.fork (.fork (.fork (leaf 132507192058063) (.fork (leaf 109411541508227) (leaf 4260137))) (.fork (leaf 4243757) (.fork (leaf 99135754527523827993837576) (leaf 47833655336967)))) (.fork (.fork (leaf 78582687194285503361908741) (.fork (leaf 46732801122309) (leaf 29139809902597))) (.fork (leaf 42336097181701) (.fork (leaf 4210971) (leaf 4211043))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 99135754527527676485861384) (leaf 4243717)) (.fork (leaf 4227369) (.fork (leaf 55528894308389) (leaf 89464347826477860678582308)))) (.fork (.fork (leaf 106115288604825) (.fork (leaf 47832446984199) (leaf 4424129))) (.fork (leaf 4407711) (.fork (leaf 125132013540254747425161358) (leaf 89464347826477860678565896))))) (.fork (.fork (.fork (leaf 99135754527527676485877768) (.fork (leaf 43435608825863) (leaf 89464347826474012186542088))) (.fork (leaf 42333143932933) (.fork (leaf 4210987) (leaf 56628540153895)))) (.fork (.fork (leaf 56629748359175) (.fork (leaf 4227429) (leaf 107598678076773038304034852))) (.fork (leaf 59930162339885) (.fork (leaf 29140078370853) (leaf 35737416605737)))))) (.fork (.fork (.fork (.fork (leaf 35738221977645) (.fork (leaf 4407683) (leaf 136617030250594996665729156))) (.fork (leaf 134705544192197) (.fork (leaf 128108474425541) (leaf 138003542139035)))) (.fork (.fork (leaf 136902151184537) (.fork (leaf 138001528610971) (leaf 138001394393243))) (.fork (leaf 4424177) (.fork (leaf 123318403422882320981606548) (leaf 1925267))))) (.fork (.fork (.fork (leaf 85222285795459) (.fork (leaf 85222151577731) (leaf 122608365592731))) (.fork (leaf 92918464454789) (.fork (leaf 92918464454791) (leaf 35736342749209)))) (.fork (.fork (leaf 17044108140551) (.fork (leaf 103914386186381) (leaf 110510650499205))) (.fork (leaf 110510650499207) (.fork (leaf 141453323878914215296663700) (leaf 4325657))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4334095) (leaf 4309289)) (.fork (leaf 77524764762243) (.fork (leaf 92487031319406406267060242) (leaf 30238650343447)))) (.fork (.fork (leaf 84626873552489231146975240) (.fork (leaf 93089501971846011145191444) (leaf 29138736029701))) (.fork (leaf 4243765) (.fork (leaf 4210995) (leaf 4309321))))) (.fork (.fork (.fork (leaf 40133852209157) (.fork (leaf 123159127523406) (leaf 132507191861423))) (.fork (leaf 123156980039726) (.fork (leaf 139639713752531290929283214) (leaf 4227353)))) (.fork (.fork (leaf 4243813) (.fork (leaf 123158724870216) (leaf 132505178546321))) (.fork (leaf 132505178595473) (.fork (leaf 1712209) (leaf 56628003282983)))))) (.fork (.fork (.fork (.fork (leaf 35737416622121) (.fork (leaf 132507192058031) (leaf 1876069))) (.fork (leaf 4260121) (.fork (leaf 4362575921) (leaf 4362477601)))) (.fork (.fork (leaf 47830836387863) (.fork (leaf 95118293082253) (leaf 123156845821996))) (.fork (leaf 106113677893777) (.fork (leaf 1286173) (leaf 1302559))))) (.fork (.fork (.fork (leaf 106113677910161) (.fork (leaf 4473219) (leaf 1105927))) (.fork (leaf 129968307114532419996532878) (.fork (leaf 4456879) (leaf 4440547)))) (.fork (.fork (leaf 1368103) (.fork (leaf 132507057823917) (leaf 1892455))) (.fork (leaf 101553901350691461298454544) (.fork (leaf 69825364353055) (leaf 105181121531399715726983196)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 935920755438411884356153589818) (leaf 68727329300533)) (.fork (leaf 64328209031237) (.fork (leaf 64328745918563) (leaf 64328208916533)))) (.fork (.fork (leaf 93091568025198314593337380) (.fork (leaf 80999653353768227677749252) (leaf 86441664369572614550765582))) (.fork (leaf 4292945) (.fork (leaf 4243805) (leaf 4243725))))) (.fork (.fork (.fork (leaf 4211067) (.fork (leaf 4210975) (leaf 4276505))) (.fork (leaf 39035280089091) (.fork (leaf 21442020302851) (leaf 21441483431939)))) (.fork (.fork (leaf 4362592305) (.fork (leaf 122) (leaf 469803011))) (.fork (leaf 93091568025198314593222676) (.fork (leaf 35736342732825) (leaf 29139004497941)))))) (.fork (.fork (.fork (.fork (leaf 35738221977629) (.fork (leaf 119691183188135269071143044) (leaf 120899075936032527735685256))) (.fork (leaf 123157516910646) (.fork (leaf 106115288719513) (leaf 4489665)))) (.fork (.fork (leaf 123317222723171364021371016) (.fork (leaf 126945623585573977877397636) (leaf 128108474425509))) (.fork (leaf 129363770408741611181998220) (.fork (leaf 139104396091565) (leaf 4424109))))) (.fork (.fork (.fork (leaf 4424101) (.fork (leaf 106115557073053) (leaf 128759233702949702855835786))) (.fork (leaf 1351717) (.fork (leaf 129363770408741611182047372) (leaf 4489643)))) (.fork (.fork (leaf 29139004465157) (.fork (leaf 4407727) (leaf 4456849))) (.fork (leaf 4440493) (.fork (leaf 139101174472877) (leaf 1155085))))))) (.fork (.fork (.fork (.fork (.fork (leaf 106113677861009) (leaf 123155503644696)) (.fork (leaf 59928551661581) (.fork (leaf 42334217674757) (leaf 30239724216359)))) (.fork (.fork (leaf 87421443301511) (.fork (leaf 4210951) (leaf 140200686117023))) (.fork (leaf 30238650327047) (.fork (leaf 43432789794823) (leaf 24741763391493))))) (.fork (.fork (.fork (leaf 123157382692916) (.fork (leaf 136903762026649) (leaf 103367511405016791359471638))) (.fork (leaf 102158438020455122562727954) (.fork (leaf 30238247673863) (leaf 40134926082057)))) (.fork (.fork (leaf 35737953542185) (.fork (leaf 83417800140907063963435012) (leaf 15944730714125))) (.fork (leaf 20341837570051) (.fork (leaf 102762974726248130400518164) (leaf 68727329300565)))))) (.fork (.fork (.fork (.fork (leaf 68726792429645) (.fork (leaf 4227433) (leaf 108807751488355205487820840))) (.fork (leaf 35737416622125) (.fork (leaf 90673421238057828838834188) (leaf 90673421238059478307602444)))) (.fork (.fork (leaf 127004935774343) (.fork (leaf 4211047) (leaf 136904835915945))) (.fork (leaf 141453323896930263275028676) (.fork (leaf 131781917195880447467733140) (leaf 139104933028021))))) (.fork (.fork (.fork (leaf 105015642841239) (.fork (leaf 152334099125940578825207992) (leaf 136905775554793))) (.fork (leaf 136905641238745) (.fork (leaf 153543024963568506460930236) (leaf 126945623585576176900653188)))) (.fork (.fork (leaf 90719172731011) (.fork (leaf 141303956119745) (leaf 99516339658901))) (.fork (leaf 16107921520) (.fork (leaf 16107659376) (leaf 136905372803241)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 103915460010125) (leaf 117877573070759544562450567)) (.fork (leaf 46732801155093) (.fork (leaf 48933972287513) (leaf 1630279)))) (.fork (.fork (leaf 131955623329876) (.fork (leaf 139103322218709) (leaf 4456839))) (.fork (leaf 131954818023496) (.fork (leaf 131951596797976) (leaf 131953475846196))))) (.fork (.fork (.fork (leaf 16107044899) (.fork (leaf 16107044883) (leaf 16107044875))) (.fork (leaf 123709085524113) (.fork (leaf 132506252353681) (leaf 145080544100153216969932960)))) (.fork (.fork (leaf 123709890961617) (.fork (leaf 99517145063557) (leaf 99517413531813))) (.fork (leaf 137221566992417901101244610) (.fork (leaf 4456903) (leaf 132506789159081)))))) (.fork (.fork (.fork (.fork (leaf 10671595675) (.fork (leaf 141303419248833) (leaf 16108052592))) (.fork (leaf 4424189) (.fork (leaf 4424185) (leaf 4424077)))) (.fork (.fork (leaf 123709085573265) (.fork (leaf 124527476834463938610626700) (leaf 4440477))) (.fork (leaf 148706731317236538923385004) (.fork (leaf 130303739076749) (leaf 4424173))))) (.fork (.fork (.fork (leaf 61029808201775) (.fork (leaf 132507057856721) (leaf 128104447402149))) (.fork (leaf 15772221512) (.fork (leaf 138003676356763) (leaf 108203214782563847118569510)))) (.fork (.fork (leaf 4227373) (.fork (leaf 128108608430249) (leaf 128152926073696271925018760))) (.fork (leaf 128108608643239) (.fork (leaf 129361999467265690067828876) (leaf 131952938975276))))))) (.fork (.fork (.fork (.fork (.fork (leaf 149311710749391465442230478) (leaf 129968307114532419996565646)) (.fork (leaf 128759233702948603344208010) (.fork (leaf 96218610196615) (leaf 100615985504407)))) (.fork (.fork (leaf 1826911) (.fork (leaf 43433863536647) (leaf 1548349))) (.fork (leaf 106115691372703) (.fork (leaf 127550160291368085226799238) (leaf 1089541))))) (.fork (.fork (.fork (leaf 9060786307) (.fork (leaf 65427854778423) (leaf 136904298930389))) (.fork (leaf 139105067180253) (.fork (leaf 129363770408741611182047396) (leaf 12953575613)))) (.fork (.fork (leaf 131953610063926) (.fork (leaf 131953073193006) (leaf 131779851142528144019587220))) (.fork (leaf 131177380490088539141456018) (.fork (leaf 91819355463811) (leaf 131781917195880447467733156)))))) (.fork (.fork (.fork (.fork (leaf 139105067245805) (.fork (leaf 131955220676686) (leaf 16107044971))) (.fork (leaf 16107069552) (.fork (leaf 15034179680) (leaf 4522419)))) (.fork (.fork (leaf 4456943) (.fork (leaf 4456871) (leaf 4456863))) (.fork (leaf 4424117) (.fork (leaf 4424105) (leaf 4506083))))) (.fork (.fork (.fork (leaf 1925131) (.fork (leaf 15033171979) (leaf 4227405))) (.fork (leaf 141453323896928613806145684) (.fork (leaf 139105067180221) (leaf 51132995575837)))) (.fork (.fork (leaf 55528894341157) (.fork (leaf 139105067245757) (leaf 81923079708803))) (.fork (leaf 108311358775427) (.fork (leaf 4522451) (leaf 4424149)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 52232641437727) (leaf 43433863667727)) (.fork (leaf 29140078338053) (.fork (leaf 134804600693310393056346270) (leaf 4456895)))) (.fork (.fork (leaf 54428308889603) (.fork (leaf 4260199) (leaf 4243835))) (.fork (leaf 2089087) (.fork (leaf 68726792233005) (leaf 136904835670185))))) (.fork (.fork (.fork (leaf 141453323896930263274913940) (.fork (leaf 1237015) (leaf 92369177608216))) (.fork (leaf 106115557138605) (.fork (leaf 55528088969221) (leaf 12645390409731)))) (.fork (.fork (leaf 59930162520101) (.fork (leaf 88255274414894044026257412) (leaf 51129237069845))) (.fork (leaf 90068884532266470469812234) (.fork (leaf 91277957943850287122137102) (leaf 91276186993368266130636814)))))) (.fork (.fork (.fork (.fork (leaf 89464347790445215167578120) (.fork (leaf 91277957943850287122169894) (leaf 84628054144109948558278664))) (.fork (leaf 46731190542357) (.fork (leaf 116557896908816) (leaf 35737953558553)))) (.fork (.fork (leaf 4325715) (.fork (leaf 4260183) (leaf 4309251))) (.fork (leaf 4243715) (.fork (leaf 85837127663781805736230924) (leaf 35737953443865))))) (.fork (.fork (.fork (leaf 83572547584016) (.fork (leaf 4243749) (leaf 132506789224625))) (.fork (leaf 35737953558569) (.fork (leaf 106114751783057) (leaf 12953575601)))) (.fork (.fork (leaf 1450033) (.fork (leaf 136904835899561) (leaf 1941613))) (.fork (leaf 139105067245789) (.fork (leaf 4440501) (leaf 4407731))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4456857) (leaf 132384387839312852956790934)) (.fork (leaf 151729562420147570182111414) (.fork (leaf 135805324288227) (leaf 131177380490087439629828242)))) (.fork (.fork (leaf 4555257) (.fork (leaf 4440461) (leaf 4407799))) (.fork (leaf 4407735) (.fork (leaf 4538777) (leaf 123710025212113))))) (.fork (.fork (.fork (leaf 99516071190661) (.fork (leaf 135801968418983) (leaf 131781917195880447467618452))) (.fork (leaf 147497805479605312215908520) (.fork (leaf 120900256527653245146988680) (leaf 130307766132963)))) (.fork (.fork (leaf 134705812644067) (.fork (leaf 132386453901671256282153110) (leaf 128108608643271))) (.fork (leaf 4506089) (.fork (leaf 4440573) (leaf 4440557)))))) (.fork (.fork (.fork (.fork (leaf 4407751) (.fork (leaf 4407687) (leaf 4522393))) (.fork (leaf 106114751766673) (.fork (leaf 12953559217) (leaf 140202833862815)))) (.fork (.fork (leaf 1695823) (.fork (leaf 131407277777123) (leaf 100615985488007))) (.fork (leaf 4506063) (.fork (leaf 4473287) (leaf 4440523))))) (.fork (.fork (.fork (leaf 4522399) (.fork (leaf 4489631) (leaf 100065222246416))) (.fork (leaf 95667175669776) (.fork (leaf 46730922074117) (leaf 94567664025616)))) (.fork (.fork (leaf 132504104607917) (.fork (leaf 132504104607919) (leaf 98965710602256))) (.fork (leaf 35737953542169) (.fork (leaf 132506252353743) (leaf 113259361976336))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 136902151184553) (leaf 136904835801273)) (.fork (leaf 136902151184567) (.fork (leaf 113259898847256) (leaf 84628054252200188107210772)))) (.fork (.fork (leaf 47832447000599) (.fork (leaf 98967321215016) (leaf 113260972589096))) (.fork (leaf 100066832859176) (.fork (leaf 136902151184565) (leaf 110621361578709332567834670))))) (.fork (.fork (.fork (leaf 100949364644900102929465358) (.fork (leaf 81604190059559036492267526) (leaf 4211055))) (.fork (leaf 4210959) (.fork (leaf 10201292824) (leaf 11275034664)))) (.fork (.fork (leaf 4211031) (.fork (leaf 103366625961301253300994070) (leaf 12214558774))) (.fork (leaf 106115288719529) (.fork (leaf 13825171534) (leaf 8523833435)))))) (.fork (.fork (.fork (.fork (leaf 67626072629275) (.fork (leaf 67626072694811) (leaf 67626341195803))) (.fork (leaf 12953575609) (.fork (leaf 17248559289) (leaf 12953526449)))) (.fork (.fork (leaf 1515577) (.fork (leaf 15771762704) (leaf 1810525))) (.fork (leaf 31337759301653) (.fork (leaf 116559507521576) (leaf 15771959336))))) (.fork (.fork (.fork (leaf 4362575929) (.fork (leaf 4243741) (leaf 4211027))) (.fork (leaf 83022322917507) (.fork (leaf 4489675) (leaf 4456911)))) (.fork (.fork (leaf 4440451) (.fork (leaf 122713866717087114120544390) (leaf 4407703))) (.fork (leaf 109410601984131) (.fork (leaf 138004481728715) (leaf 118482109776551452418818180))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4424073) (leaf 113261375242286)) (.fork (leaf 113261912113206) (.fork (leaf 15772270670) (leaf 118482109704489460334379140)))) (.fork (.fork (leaf 118482109776551452888604804) (.fork (leaf 118482109776551452888604806) (leaf 116562057658446))) (.fork (leaf 113261241024556) (.fork (leaf 108311090339971) (leaf 81922811273347))))) (.fork (.fork (.fork (leaf 113261777895476) (.fork (leaf 128105521160329) (leaf 1384489))) (.fork (leaf 84628054252196339615170568) (.fork (leaf 1253401) (leaf 98966247473176)))) (.fork (.fork (leaf 15771828248) (.fork (leaf 100065759117336) (leaf 95667712540696))) (.fork (leaf 42334217805837) (.fork (leaf 4210991) (leaf 4362592313)))))) (.fork (.fork (.fork (.fork (leaf 1220629) (.fork (leaf 119307280507017) (leaf 16980599027))) (.fork (leaf 94568200896536) (.fork (leaf 16308863020) (leaf 11544059948)))) (.fork (.fork (leaf 13087637548) (.fork (leaf 106115691372719) (leaf 13825957966))) (.fork (leaf 14698528846) (.fork (leaf 16309141582) (leaf 13826023502))))) (.fork (.fork (.fork (leaf 13825761358) (.fork (leaf 13825630286) (leaf 13825564750))) (.fork (leaf 11543863340) (.fork (leaf 106115557138589) (leaf 121508719730843)))) (.fork (.fork (leaf 12953559225) (.fork (leaf 123708011454609) (leaf 61029808365607))) (.fork (leaf 56631493189671) (.fork (leaf 88859811120685952352403462) (leaf 20342374440963)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 17044242358287) (leaf 52228882915351)) (.fork (leaf 4210983) (.fork (leaf 116558433779736) (leaf 10201751576)))) (.fork (.fork (leaf 16107331696) (.fork (leaf 12550602776) (leaf 14698086424))) (.fork (leaf 14698020880) (.fork (leaf 12550537232) (leaf 9866182672))))) (.fork (.fork (.fork (leaf 13087473688) (.fork (leaf 13087408144) (leaf 1794243))) (.fork (leaf 1597531) (.fork (leaf 1597627) (leaf 1597587)))) (.fork (.fork (leaf 124807791796355) (.fork (leaf 10939990040) (leaf 10939924496))) (.fork (leaf 10939834499) (.fork (leaf 1794211) (leaf 1335387)))))) (.fork (.fork (.fork (.fork (leaf 1532067) (.fork (leaf 1335443) (leaf 1122313))) (.fork (leaf 100344827939107644646129676) (.fork (leaf 64327672045589) (leaf 99740291233317385788735498)))) (.fork (.fork (leaf 4211019) (.fork (leaf 56630687899719) (leaf 90673421238059478307651596))) (.fork (leaf 35738221912093) (.fork (leaf 4292907) (leaf 44535388872717))))) (.fork (.fork (.fork (leaf 59928820162629) (.fork (leaf 65427854876711) (leaf 83418980840616371454885892))) (.fork (leaf 103367511432038939215151174) (.fork (leaf 84022336846697872777953286) (leaf 4260119)))) (.fork (.fork (leaf 69826438291503) (.fork (leaf 69826975162455) (leaf 114852675792886373586534460))) (.fork (leaf 8657575969) (.fork (leaf 112434528969722038816768052) (leaf 83418980840614172431630340))))))) (.fork (.fork (.fork (.fork (.fork (leaf 52228882915343) (leaf 47830836371463)) (.fork (leaf 4243837) (.fork (leaf 4243829) (leaf 4243733)))) (.fork (.fork (leaf 44535120453701) (.fork (leaf 51132727140421) (leaf 2007157))) (.fork (leaf 4473337) (.fork (leaf 2072701) (leaf 2023543))))) (.fork (.fork (.fork (leaf 103367511432038939215052822) (.fork (leaf 13087318147) (leaf 4292987))) (.fork (leaf 44535120453641) (.fork (leaf 44535120437257) (leaf 14227824724)))) (.fork (.fork (leaf 1925211) (.fork (leaf 1531995) (leaf 1204315))) (.fork (leaf 1794139) (.fork (leaf 69825364418591) (leaf 68723839311917)))))) (.fork (.fork (.fork (.fork (leaf 4362592317) (.fork (leaf 4362575905) (leaf 4260127))) (.fork (leaf 4243811) (.fork (leaf 68727732084829) (leaf 115457138711701987074490430)))) (.fork (.fork (leaf 67626206978075) (.fork (leaf 10200743947) (leaf 90673421184014633310388236))) (.fork (leaf 13825064971) (.fork (leaf 14227767307) (leaf 12214255627))))) (.fork (.fork (.fork (leaf 11677319179) (.fork (leaf 12080021515) (leaf 91277957943850287122169870))) (.fork (leaf 1957999) (.fork (leaf 1564735) (leaf 4362592289)))) (.fork (.fork (leaf 47834326425623) (.fork (leaf 102762974726248130400632900) (leaf 112434676557187077582389300))) (.fork (leaf 4260143) (.fork (leaf 4227445) (leaf 4227413))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1794059) (leaf 1597451)) (.fork (leaf 1531915) (.fork (leaf 1335307) (leaf 1204235)))) (.fork (.fork (leaf 9663807499) (.fork (leaf 6107127819) (leaf 41233498071043))) (.fork (leaf 23641312026627) (.fork (leaf 14844413698051) (leaf 14844279480323))))) (.fork (.fork (.fork (leaf 13825064979) (.fork (leaf 876563) (leaf 14844950634499))) (.fork (leaf 14844816416771) (.fork (leaf 4496449539) (leaf 2348965891)))) (.fork (.fork (leaf 100344827939109294114947084) (.fork (leaf 13825302606) (leaf 67627146567755))) (.fork (leaf 67627280851043) (.fork (leaf 13825065019) (leaf 100949364581849158054887438)))))) (.fork (.fork (.fork (.fork (leaf 4227421) (.fork (leaf 4227349) (leaf 8389615723))) (.fork (leaf 8255266907) (.fork (leaf 67627146567723) (leaf 67627415068771)))) (.fork (.fork (leaf 100344237589254090412032012) (.fork (leaf 13825065027) (leaf 745539))) (.fork (leaf 548923) (.fork (leaf 54430859288579) (leaf 54430590853123))))) (.fork (.fork (.fork (leaf 54430456635395) (.fork (leaf 54428443107331) (leaf 13825064995))) (.fork (leaf 54428711542787) (.fork (leaf 13825368142) (leaf 942099)))) (.fork (.fork (leaf 8255332411) (.fork (leaf 8255332443) (leaf 7718330403))) (.fork (leaf 7718330435) (.fork (leaf 14228021332) (leaf 39034206347267))))))) (.fork (.fork (.fork (.fork (.fork (leaf 106115288719541) (leaf 12214755382)) (.fork (leaf 11677884462) (.fork (leaf 12080537652) (leaf 1925235)))) (.fork (.fork (leaf 1204339) (.fork (leaf 67627683438675) (leaf 67627817787491))) (.fork (leaf 67623924883483) (.fork (leaf 14227955796) (leaf 7181475939))))) (.fork (.fork (.fork (leaf 1204331) (.fork (leaf 1925227) (leaf 3959676955))) (.fork (leaf 3959660571) (.fork (leaf 67624059232283) (leaf 8255135803)))) (.fork (.fork (leaf 745507) (.fork (leaf 483363) (leaf 70927023825007))) (.fork (leaf 792320313167227029817276104736) (.fork (leaf 69823350956063) (leaf 14227767363)))))) (.fork (.fork (.fork (.fork (leaf 59927477723173) (.fork (leaf 34636696870935) (leaf 110621361578709332567834702))) (.fork (leaf 33538124849165) (.fork (leaf 59926403964965) (leaf 24741897609229)))) (.fork (.fork (leaf 4292929) (.fork (leaf 4276553) (leaf 6913024067))) (.fork (leaf 4496351235) (.fork (leaf 942147) (leaf 1925187))))) (.fork (.fork (.fork (leaf 876611) (.fork (leaf 1204291) (leaf 6644326435))) (.fork (leaf 14227767315) (.fork (leaf 1925139) (leaf 1204243)))) (.fork (.fork (leaf 1532019) (.fork (leaf 1532011) (leaf 1531971))) (.fork (leaf 1531939) (.fork (leaf 1531923) (leaf 1531963)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1794163) (leaf 1794155)) (.fork (leaf 1794115) (.fork (leaf 1794107) (leaf 1794083)))) (.fork (.fork (leaf 1794067) (.fork (leaf 1646665) (leaf 16107266160))) (.fork (leaf 9664815120) (.fork (leaf 92919001391241) (leaf 22541666164743))))) (.fork (.fork (.fork (leaf 22541666164741) (.fork (leaf 57731273482311) (leaf 65427989127267))) (.fork (leaf 4243797) (.fork (leaf 4276563) (leaf 2080612379)))) (.fork (.fork (leaf 57731273269289) (.fork (leaf 4243739) (leaf 4260135))) (.fork (leaf 81605370723245044590043146) (.fork (leaf 15771992108) (leaf 16107462768)))))) (.fork (.fork (.fork (.fork (leaf 123154966773776) (.fork (leaf 4473335) (leaf 4489663))) (.fork (leaf 132507192107241) (.fork (leaf 81605370723237347941498886) (leaf 136905641107641)))) (.fork (.fork (leaf 136904298930377) (.fork (leaf 126945623549545180858433668) (leaf 130307497681061))) (.fork (leaf 136905372803273) (.fork (leaf 1908841) (leaf 109960827043856))))) (.fork (.fork (.fork (leaf 9664618512) (.fork (leaf 9664552976) (leaf 9664225296))) (.fork (leaf 9663963152) (.fork (leaf 9663832080) (leaf 9866109059)))) (.fork (.fork (leaf 9866092675) (.fork (leaf 85221614641283) (leaf 123709622493385))) (.fork (leaf 93696104730989123407757334) (.fork (leaf 56628540203047) (leaf 4210999))))))) (.fork (.fork (.fork (.fork (.fork (leaf 13745439023113) (leaf 18143619768341)) (.fork (leaf 48934106505241) (.fork (leaf 90718904295555) (leaf 116561655005256)))) (.fork (.fork (leaf 48934106603545) (.fork (leaf 6913040483) (leaf 110016824881924623630630956))) (.fork (leaf 106115288703129) (.fork (leaf 123708011454621) (leaf 123708011454623))))) (.fork (.fork (.fork (leaf 11543085067) (.fork (leaf 4292939) (leaf 4227365))) (.fork (leaf 35738356211743) (.fork (leaf 26940786663461) (leaf 102762089264516544363790356)))) (.fork (.fork (leaf 51132727140365) (.fork (leaf 52232641470535) (leaf 1777753))) (.fork (leaf 16309420144) (.fork (leaf 4506097) (leaf 4456945)))))) (.fork (.fork (.fork (.fork (leaf 138004481728683) (.fork (leaf 16309379299) (leaf 16308879406))) (.fork (leaf 16309190740) (.fork (leaf 16846315755) (leaf 6107160603)))) (.fork (.fork (leaf 1990747) (.fork (leaf 11543207980) (leaf 12080078900))) (.fork (leaf 4243821) (.fork (leaf 8389615675) (leaf 1990715))))) (.fork (.fork (.fork (leaf 1925179) (.fork (leaf 67623924949019) (leaf 1990675))) (.fork (leaf 1990763) (.fork (leaf 8255266875) (leaf 1990771)))) (.fork (.fork (leaf 1990723) (.fork (leaf 548883) (leaf 1990691))) (.fork (leaf 1925155) (.fork (leaf 136904835899593) (leaf 136904835915977))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 16309092424) (leaf 46734412128261)) (.fork (leaf 109963377180726) (.fork (leaf 109963242962996) (leaf 136905641238713)))) (.fork (.fork (leaf 91818415939715) (.fork (leaf 109962840309806) (leaf 4456927))) (.fork (leaf 136905641074869) (.fork (leaf 4424133) (leaf 13422649416))))) (.fork (.fork (.fork (leaf 13422714952) (.fork (leaf 13422362691) (leaf 13422362643))) (.fork (leaf 35738356146207) (.fork (leaf 4227357) (leaf 13422362659)))) (.fork (.fork (leaf 132506252353737) (.fork (leaf 117110136348821) (leaf 16308633616))) (.fork (leaf 13422977096) (.fork (leaf 1990803) (leaf 1204283)))))) (.fork (.fork (.fork (.fork (leaf 1204259) (.fork (leaf 4473225) (leaf 13423108168))) (.fork (leaf 11678277678) (.fork (leaf 14228414548) (leaf 10939850883)))) (.fork (.fork (leaf 1335411) (.fork (leaf 1925283) (leaf 1335403))) (.fork (leaf 1335363) (.fork (leaf 1335355) (leaf 1335315))))) (.fork (.fork (.fork (leaf 1335331) (.fork (leaf 16980598971) (leaf 13087653934))) (.fork (leaf 13087334531) (.fork (leaf 1597555) (leaf 16107724912)))) (.fork (.fork (leaf 1597547) (.fork (leaf 1597499) (leaf 1597475))) (.fork (leaf 1597459) (.fork (leaf 124808194449539) (leaf 1597507))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1990875) (leaf 1925339)) (.fork (leaf 141303956250817) (.fork (leaf 15033172035) (leaf 15033917536)))) (.fork (.fork (leaf 15033720928) (.fork (leaf 15033172003) (leaf 15033589856))) (.fork (leaf 15033171987) (.fork (leaf 16309289056) (leaf 15033327712))))) (.fork (.fork (.fork (leaf 15033262176) (.fork (leaf 13422362635) (leaf 128107668906121))) (.fork (leaf 1990667) (.fork (leaf 942091) (leaf 876555)))) (.fork (.fork (leaf 3959644171) (.fork (leaf 4496384003) (leaf 2348900355))) (.fork (leaf 1275158531) (.fork (leaf 1990795) (leaf 1925259)))))) (.fork (.fork (.fork (.fork (leaf 15033524320) (.fork (leaf 13087367299) (leaf 10939883651))) (.fork (leaf 68725718556749) (.fork (leaf 69826975031351) (leaf 93694038668630720082395158)))) (.fork (.fork (leaf 47832447049751) (.fork (leaf 92487031319405306755432466) (leaf 1482805))) (.fork (leaf 69826438094895) (.fork (leaf 4362543137) (leaf 4362543153))))) (.fork (.fork (.fork (leaf 4473267) (.fork (leaf 93696104730989123407855654) (leaf 119307280507029))) (.fork (leaf 144476007398866557538582734) (.fork (leaf 110511187435657) (leaf 109961363914776)))) (.fork (.fork (leaf 16308699160) (.fork (leaf 48934106603593) (leaf 10201686040))) (.fork (leaf 10201423896) (.fork (leaf 10200743955) (leaf 10201030680)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 10201489432) (leaf 10201096216)) (.fork (leaf 10200834072) (.fork (leaf 4440475) (leaf 118482109776547054372307076)))) (.fork (.fork (leaf 1794195) (.fork (leaf 1532051) (leaf 4555201))) (.fork (leaf 4538849) (.fork (leaf 13087719478) (leaf 13087703092))))) (.fork (.fork (.fork (leaf 4211071) (.fork (leaf 4227333) (leaf 8657575993))) (.fork (leaf 135802505322647) (.fork (leaf 4506027) (leaf 4473253)))) (.fork (.fork (leaf 4522395) (.fork (leaf 140202833862863) (leaf 1499191))) (.fork (leaf 4210967) (.fork (leaf 139104933028053) (leaf 13087604776)))))) (.fork (.fork (.fork (.fork (leaf 15504007363) (.fork (leaf 15369789635) (leaf 15235309731))) (.fork (leaf 11275624488) (.fork (leaf 4440517) (leaf 12215148598)))) (.fork (.fork (leaf 129966536164050399005032590) (.fork (leaf 124806583574659) (leaf 124806046703747))) (.fork (leaf 124805778268291) (.fork (leaf 15504007331) (leaf 124805644050563))))) (.fork (.fork (.fork (leaf 149311710744885116767158446) (.fork (leaf 16308830248) (leaf 109962437656616))) (.fork (leaf 11274838056) (.fork (leaf 11274616867) (leaf 11274772520)))) (.fork (.fork (leaf 11274616851) (.fork (leaf 11275165736) (leaf 11275231272))) (.fork (leaf 11274616843) (.fork (leaf 128108474212521) (leaf 110512261177481))))))) (.fork (.fork (.fork (.fork (.fork (leaf 123156577386536) (leaf 11275493416)) (.fork (leaf 12550733864) (.fork (leaf 14698217512) (leaf 12080930868)))) (.fork (.fork (leaf 139101174472861) (.fork (leaf 15369789603) (leaf 16309313699))) (.fork (leaf 16309313731) (.fork (leaf 11275427880) (leaf 13087563907))))) (.fork (.fork (.fork (leaf 15772459235) (.fork (leaf 15772442787) (leaf 15772442819))) (.fork (leaf 93696104730989123407855638) (.fork (leaf 117108257235077) (leaf 4473299)))) (.fork (.fork (leaf 4473301) (.fork (leaf 141453323896930263275028628) (leaf 4325683))) (.fork (leaf 4227381) (.fork (leaf 122109330011298504329281668) (leaf 4456855)))))) (.fork (.fork (.fork (.fork (leaf 4424085) (.fork (leaf 65424633258023) (leaf 140200686117039))) (.fork (leaf 86321931657349) (.fork (leaf 100615582834823) (leaf 35738356211759)))) (.fork (.fork (leaf 136905641205973) (.fork (leaf 114908697043081) (leaf 114910844559497))) (.fork (leaf 4505987) (.fork (leaf 114910844559501) (leaf 4424169))))) (.fork (.fork (.fork (leaf 117110136316053) (.fork (leaf 17248559281) (leaf 35737953558581))) (.fork (leaf 12953526433) (.fork (leaf 12953460897) (leaf 140204578824415)))) (.fork (.fork (leaf 149916247450677025093320880) (.fork (leaf 149916247450678124604948656) (leaf 131407143526567))) (.fork (leaf 125905424130181) (.fork (leaf 139104396091621) (leaf 109962706092076)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 152334099125939478508273848) (leaf 152334099125940578825339096)) (.fork (leaf 130307497681093) (.fork (leaf 137826103698209809360273544) (leaf 137826103698209809360257160)))) (.fork (.fork (leaf 136617030286625992707948676) (.fork (leaf 119309428007061) (leaf 152334099125940578825339064))) (.fork (leaf 135805726941411) (.fork (leaf 57727112241161) (leaf 4358455))))) (.fork (.fork (.fork (leaf 4342103) (.fork (leaf 125906229469349) (leaf 128154696997159993552961672))) (.fork (leaf 128154696997159993552978056) (.fork (leaf 4506025) (leaf 4489713)))) (.fork (.fork (leaf 109412615250051) (.fork (leaf 137221566992417901034094726) (leaf 110511187370117))) (.fork (leaf 110511187370119) (.fork (leaf 120900256599710839184916616) (leaf 91277957880799342247591950)))))) (.fork (.fork (.fork (.fork (leaf 125905692565637) (.fork (leaf 1417261) (leaf 56630151012359))) (.fork (leaf 25840603750407) (.fork (leaf 119309428007049) (leaf 149916247450678124873580720)))) (.fork (.fork (leaf 8657575985) (.fork (leaf 132507192107217) (leaf 131404458746027))) (.fork (leaf 69826975162423) (.fork (leaf 139104933028069) (leaf 15504023779))))) (.fork (.fork (.fork (leaf 134705544192165) (.fork (leaf 90719709601923) (leaf 152334099125940578019901624))) (.fork (leaf 140204578889967) (.fork (leaf 140204444672231) (leaf 140203907735783)))) (.fork (.fork (leaf 140204578889919) (.fork (leaf 4489645) (leaf 4407723))) (.fork (leaf 154147487882384119948886206) (.fork (leaf 4407807) (leaf 129968307114532419996565670))))))) (.fork (.fork (.fork (.fork (.fork (leaf 127005338443943) (leaf 125905692598437)) (.fork (leaf 95119098552453) (.fork (leaf 4522489) (leaf 135805190037671)))) (.fork (.fork (leaf 136905775440055) (.fork (leaf 127005875364007) (leaf 4440469))) (.fork (leaf 4456953) (.fork (leaf 69825364418639) (leaf 4456897))))) (.fork (.fork (.fork (leaf 4407719) (.fork (leaf 146289027247455171178430628) (leaf 4440549))) (.fork (leaf 127008828350631) (.fork (leaf 92919001325701) (leaf 92919001325703)))) (.fork (.fork (leaf 149916247450678124873580752) (.fork (leaf 98967723868206) (leaf 95669054717996))) (.fork (leaf 4440485) (.fork (leaf 140204578889951) (leaf 12080341044)))))) (.fork (.fork (.fork (.fork (leaf 1946378251) (.fork (leaf 738238467) (leaf 12214689846))) (.fork (leaf 12080472116) (.fork (leaf 12080144436) (leaf 12214255635)))) (.fork (.fork (leaf 12080021523) (.fork (leaf 14698479688) (leaf 100067638165556))) (.fork (leaf 97926681115941660810297348) (.fork (leaf 4227409) (leaf 4227397))))) (.fork (.fork (.fork (leaf 100344827885064449117683724) (.fork (leaf 37934560485379) (leaf 4276521))) (.fork (leaf 4243781) (.fork (leaf 113263120072776) (leaf 56630687948871)))) (.fork (.fork (leaf 119691183188128672001376388) (.fork (leaf 128154696997159993552978084) (leaf 81605370651179753903570950))) (.fork (leaf 4260111) (.fork (leaf 55528357404677) (leaf 4260175)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 102762974708232082422267924) (leaf 105785658228184424664121374)) (.fork (leaf 4260191) (.fork (leaf 93091568025198314593337364) (leaf 93696104703966975552176150)))) (.fork (.fork (leaf 93091568007182266614972436) (.fork (leaf 4260151) (leaf 4309353))) (.fork (leaf 57729796874309) (.fork (leaf 57729796874311) (leaf 57729796874249))))) (.fork (.fork (.fork (leaf 108807751488355205487820872) (.fork (leaf 8523833459) (leaf 7718363235))) (.fork (leaf 7718346851) (.fork (leaf 1138803) (leaf 67627683438643)))) (.fork (.fork (leaf 67627952005219) (.fork (leaf 64328477483107) (leaf 57731139264581))) (.fork (leaf 103367511432038939215151126) (.fork (leaf 108807751488355205487591464) (leaf 89462576903014139050622984)))))) (.fork (.fork (.fork (.fork (leaf 57731139264549) (.fork (leaf 69827243728991) (leaf 4358523))) (.fork (leaf 4342043) (.fork (leaf 39033669476355) (leaf 69827243728959)))) (.fork (.fork (leaf 57731273482279) (.fork (leaf 100344827939109294114947140) (leaf 108807751488355205353373736))) (.fork (leaf 61029942616163) (.fork (leaf 56630687883271) (leaf 4309323))))) (.fork (.fork (.fork (leaf 4260103) (.fork (leaf 4227453) (leaf 4325659))) (.fork (leaf 46734814781461) (.fork (leaf 51132995624981) (leaf 68727732084845)))) (.fork (.fork (leaf 64327135158341) (.fork (leaf 64327135158293) (leaf 64327672045651))) (.fork (leaf 47834057990151) (.fork (leaf 8657575997) (leaf 61028197523471))))))) (.fork (.fork (.fork (.fork (.fork (leaf 98531217785703672605851654) (leaf 100949364644900102929465414)) (.fork (leaf 95509714816837451367415836) (.fork (leaf 51132458688525) (leaf 69827243729007)))) (.fork (.fork (leaf 70927023825015) (.fork (leaf 8657575999) (leaf 65426781003847))) (.fork (leaf 4243773) (.fork (leaf 4211015) (leaf 59930430972003))))) (.fork (.fork (.fork (leaf 4276531) (.fork (leaf 88255274414891845003001860) (leaf 8255332459))) (.fork (leaf 94569274638376) (.fork (leaf 95668786282536) (leaf 11543470124)))) (.fork (.fork (leaf 122109330011296305306026116) (.fork (leaf 100067101294636) (leaf 4292909))) (.fork (leaf 4276533) (.fork (leaf 135802505322675) (leaf 140203907735759)))))) (.fork (.fork (.fork (.fork (leaf 4407743) (.fork (leaf 135802505322663) (leaf 146893563953245979992965286))) (.fork (leaf 127007486173319) (.fork (leaf 136905775554777) (leaf 4407783)))) (.fork (.fork (leaf 11543601196) (.fork (leaf 116560447045686) (leaf 7181492323))) (.fork (leaf 11543666732) (.fork (leaf 11543085091) (leaf 11543273516))))) (.fork (.fork (.fork (leaf 11677425710) (.fork (leaf 67624193450011) (leaf 11543085075))) (.fork (leaf 119691183116071077963448452) (.fork (leaf 30239724199943) (leaf 137826103698209809360273604)))) (.fork (.fork (leaf 131406606491847) (.fork (leaf 1613893) (leaf 12215017526))) (.fork (leaf 14228283476) (.fork (leaf 132386453874649108426571926) (leaf 11543928876))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 123710025212121) (leaf 129968307051481475121987726)) (.fork (leaf 95119232770189) (.fork (leaf 11678146606) (leaf 12080799796)))) (.fork (.fork (leaf 69823350956087) (.fork (leaf 10671579283) (leaf 10537361555))) (.fork (leaf 98416693764227) (.fork (leaf 110512261111943) (leaf 110512261111941))))) (.fork (.fork (.fork (leaf 137826103662177163849269384) (.fork (leaf 4424137) (leaf 4292893))) (.fork (leaf 4276565) (.fork (leaf 128154696961127348041973896) (leaf 136903762026697)))) (.fork (.fork (leaf 131781917195878797998850196) (.fork (leaf 4506057) (leaf 117111478853765))) (.fork (leaf 4456905) (.fork (leaf 108311895646339) (leaf 139104664461493)))))) (.fork (.fork (.fork (.fork (leaf 4309291) (.fork (leaf 1433647) (leaf 68725718491165))) (.fork (leaf 48929945329673) (.fork (leaf 52232238784587) (leaf 44535523139655)))) (.fork (.fork (leaf 57729259970569) (.fork (leaf 57729259986953) (leaf 4260223))) (.fork (leaf 122109329903209914249134212) (.fork (leaf 4227437) (leaf 4227341))))) (.fork (.fork (.fork (leaf 8389615707) (.fork (leaf 6107144219) (leaf 112434676557187077582389332))) (.fork (leaf 14227767355) (.fork (leaf 8523833403) (leaf 11677818926)))) (.fork (.fork (leaf 57728185999369) (.fork (leaf 10671579275) (leaf 9329238147))) (.fork (leaf 9329221763) (.fork (leaf 68723839311925) (leaf 123708011454617))))))) (.fork (.fork (.fork (.fork (.fork (leaf 30239992635415) (leaf 1318945)) (.fork (leaf 135805190037703) (.fork (leaf 1138699) (leaf 1138755)))) (.fork (.fork (leaf 548875) (.fork (leaf 14227767331) (leaf 286739))) (.fork (leaf 1138723) (.fork (leaf 286731) (leaf 69827243663455))))) (.fork (.fork (.fork (leaf 68727329169461) (.fork (leaf 55530505150469) (leaf 68727732084797))) (.fork (leaf 138005287166179) (.fork (leaf 138005152948451) (leaf 55531042086981)))) (.fork (.fork (leaf 1990819) (.fork (leaf 14698266670) (leaf 14698578004))) (.fork (leaf 122108149311589196837830788) (.fork (leaf 14698250284) (leaf 14698127515)))))) (.fork (.fork (.fork (.fork (leaf 138003407790235) (.fork (leaf 138003407855771) (leaf 14698111115))) (.fork (leaf 12550627467) (.fork (leaf 17248559265) (leaf 42336231399437)))) (.fork (.fork (leaf 59928551710789) (.fork (leaf 51132458688581) (leaf 4309347))) (.fork (leaf 4424093) (.fork (leaf 134706081079523) (leaf 139639713815582235803861190))))) (.fork (.fork (.fork (leaf 131407143362735) (.fork (leaf 134702322573477) (leaf 122713866609000723063652486))) (.fork (leaf 136905641205941) (.fork (leaf 4456951) (leaf 4456887)))) (.fork (.fork (leaf 88859811084653856798556166) (.fork (leaf 13087432835) (leaf 10939949187))) (.fork (leaf 1794187) (.fork (leaf 4456873) (leaf 105015642841255)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1597579) (leaf 1925307)) (.fork (leaf 1532043) (.fork (leaf 1138795) (leaf 88255274378863047984037892)))) (.fork (.fork (leaf 123709622460577) (.fork (leaf 68723839311901) (leaf 4522457))) (.fork (leaf 4424153) (.fork (leaf 142661511833270045606740120) (leaf 1744981))))) (.fork (.fork (.fork (leaf 116008879808643) (.fork (leaf 11677319203) (leaf 12214255651))) (.fork (leaf 12080021539) (.fork (leaf 106115288703145) (leaf 1335435)))) (.fork (.fork (leaf 1990851) (.fork (leaf 131781917177864399489368212) (leaf 4473269))) (.fork (leaf 4342093) (.fork (leaf 4358445) (leaf 4489725)))))) (.fork (.fork (.fork (.fork (leaf 4489629) (.fork (leaf 4489613) (leaf 4489695))) (.fork (leaf 4473239) (.fork (leaf 140200686117047) (leaf 132507057660081)))) (.fork (.fork (leaf 134705007206549) (.fork (leaf 100617059377319) (leaf 4473237))) (.fork (leaf 12550643867) (.fork (leaf 14698143899) (leaf 12550660251))))) (.fork (.fork (.fork (leaf 114909770817673) (.fork (leaf 31337759285257) (leaf 141302345441489))) (.fork (leaf 64) (.fork (leaf 119309428007063) (leaf 136352864600136)))) (.fork (.fork (leaf 136353669906516) (.fork (leaf 136354475212896) (leaf 147498100627510491568734376))) (.fork (leaf 136355548954736) (.fork (leaf 127550160291364786691915910) (leaf 132386453901671256282251414))))))) (.fork (.fork (.fork (.fork (.fork (leaf 151729562424653919393988822) (leaf 136349106503696)) (.fork (leaf 16644989048) (.fork (leaf 136350717116456) (leaf 1990843)))) (.fork (.fork (leaf 136353267253326) (.fork (leaf 69826438291535) (leaf 46732801187861))) (.fork (leaf 136351656640566) (.fork (leaf 136351522422836) (leaf 16643981427))))) (.fork (.fork (.fork (leaf 16643981419) (.fork (leaf 16643981379) (leaf 16643981403))) (.fork (leaf 16643981371) (.fork (leaf 16643981331) (leaf 16643981323)))) (.fork (.fork (leaf 16643981347) (.fork (leaf 4227337) (leaf 16644530296))) (.fork (leaf 16644792440) (.fork (leaf 16644202616) (leaf 12550848566)))))) (.fork (.fork (.fork (.fork (leaf 12550627475) (.fork (leaf 136349643374616) (leaf 136350985551916))) (.fork (leaf 142662397276985583665217688) (.fork (leaf 4473305) (leaf 16644333688)))) (.fork (.fork (leaf 16644595832) (.fork (leaf 4473321) (leaf 16644923512))) (.fork (leaf 4325725) (.fork (leaf 4309293) (leaf 16644137080))))) (.fork (.fork (.fork (leaf 79791760605864921497911300) (.fork (leaf 20341569134595) (leaf 136351119769646))) (.fork (leaf 33537051025429) (.fork (leaf 65427317907527) (leaf 139104664461525)))) (.fork (.fork (leaf 21441080778755) (.fork (leaf 8246941245443) (leaf 132386453901670706190794902))) (.fork (leaf 132990990575935767857922200) (.fork (leaf 108312969388163) (leaf 4473273)))))))))))) (leaf 131956428636256))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem bankLink {f : Nat → Bool} (m : CertH5.Model f) (extraU0 : Valid f (neg 56)) (extraU1 : Valid f (neg 48)) (extraU2 : Valid f (pos 38)) (extraU3 : Valid f (neg 8)) :
    Replay.Claims f bank :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(m.pairC 47 0 55 0 (by decide)), (m.upC 63 1 [61, 55, 31] (by decide))⟩, ⟨(m.upC 63 1 [61, 47, 31] (by decide)), ⟨extraU1, extraU0⟩⟩⟩, ⟨⟨(m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide)), ⟨(m.pairC 44 0 47 0 (by decide)), (m.pairC 28 0 47 0 (by decide))⟩⟩, ⟨(m.pinC 12 0 (by decide)), ⟨(m.bitC 12 0 2 (by decide)), (m.conC 2 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 0 0 2 (by decide)), ⟨(m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide)), (m.pairC 44 0 55 0 (by decide))⟩⟩, ⟨(m.pairC 32 0 55 0 (by decide)), ⟨(m.pairC 28 0 55 0 (by decide)), (m.pinC 0 0 (by decide))⟩⟩⟩, ⟨⟨(m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide)), ⟨(m.upC 5 1 [7, 1, 21] (by decide)), (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))⟩⟩, ⟨(m.bitC 7 1 2 (by decide)), ⟨(m.conC 8 (by decide)), (m.bitC 19 1 2 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 7 1 3 (by decide)), ⟨(m.conC 9 (by decide)), (m.bitC 31 1 3 (by decide))⟩⟩, ⟨(m.bitC 48 1 4 (by decide)), ⟨(m.conC 10 (by decide)), (m.bitC 0 1 4 (by decide))⟩⟩⟩, ⟨⟨(m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide)), ⟨(m.upC 18 1 [19, 26, 50] (by decide)), (m.upC 18 1 [19, 26, 2] (by decide))⟩⟩, ⟨(m.pinC 48 1 (by decide)), ⟨(m.pinC 0 1 (by decide)), (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 39 0 [38, 37, 35] (by decide)), ⟨(m.upC 51 1 [50, 55, 35] (by decide)), (m.upC 51 1 [49, 55, 35] (by decide))⟩⟩, ⟨(m.pairC 28 0 35 0 (by decide)), ⟨(m.pairC 35 0 44 0 (by decide)), (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide))⟩⟩⟩, ⟨⟨(m.upC 45 1 [47, 61, 13] (by decide)), ⟨(m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide)), (m.pairC 28 0 56 0 (by decide))⟩⟩, ⟨(m.pairC 28 0 52 0 (by decide)), ⟨(m.pinC 48 0 (by decide)), (m.pairC 44 0 56 0 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.pairC 44 0 52 0 (by decide)), (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))⟩, ⟨(m.upC 37 0 [36, 39, 33] (by decide)), ⟨(m.lowC 38 0 [39, 34, 46, 54, 6] (by decide)), (m.upC 34 0 [35, 38, 50] (by decide))⟩⟩⟩, ⟨⟨(m.upC 33 0 [35, 37, 49] (by decide)), ⟨(m.bitC 7 1 0 (by decide)), (m.conC 6 (by decide))⟩⟩, ⟨(m.bitC 48 1 0 (by decide)), ⟨(m.pairC 7 0 44 0 (by decide)), (m.pairC 7 0 28 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨extraU3, ⟨(m.bitC 7 1 4 (by decide)), (m.bitC 55 1 4 (by decide))⟩⟩, ⟨(m.lowC 38 0 [39, 36, 34, 46, 6] (by decide)), ⟨(m.upC 34 0 [35, 38, 42] (by decide)), (m.bitC 12 1 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 35 0 0 (by decide)), ⟨(m.conC 0 (by decide)), (m.bitC 38 0 0 (by decide))⟩⟩, ⟨(m.lowC 21 0 [20, 23, 17, 29, 53] (by decide)), ⟨(m.upC 17 0 [19, 21, 49] (by decide)), (m.bitC 12 1 2 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 3 1 [1, 7, 11] (by decide)), ⟨(m.upC 3 1 [2, 7, 11] (by decide)), (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))⟩⟩, ⟨(m.upC 52 1 [54, 48, 60] (by decide)), ⟨(m.upC 52 1 [53, 48, 60] (by decide)), (m.pinC 60 1 (by decide))⟩⟩⟩, ⟨⟨(m.upC 18 0 [19, 2, 50] (by decide)), ⟨(m.lowC 7 1 [6, 5, 15, 23, 39] (by decide)), (m.upC 13 1 [12, 5, 45] (by decide))⟩⟩, ⟨(m.upC 60 1 [61, 62] (by decide)), ⟨(m.lowC 21 0 [20, 23, 17, 29, 5] (by decide)), (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 48 0 4 (by decide)), ⟨(m.conC 4 (by decide)), (m.bitC 0 0 4 (by decide))⟩⟩, ⟨(m.bitC 47 1 3 (by decide)), ⟨(m.upC 3 0 [2, 19, 35] (by decide)), (m.bitC 47 1 2 (by decide))⟩⟩⟩, ⟨⟨(m.lowC 41 1 [40, 43, 45, 33, 9] (by decide)), ⟨(m.upC 45 1 [47, 41, 13] (by decide)), (m.upC 9 1 [11, 13, 41] (by decide))⟩⟩, ⟨(m.lowC 40 1 [42, 44, 32, 56, 8] (by decide)), ⟨(m.bitC 41 1 1 (by decide)), (m.bitC 40 1 0 (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.conC 7 (by decide)), (m.bitC 47 1 1 (by decide))⟩, ⟨(m.bitC 47 1 0 (by decide)), ⟨(m.lowC 47 1 [46, 43, 39, 63, 15] (by decide)), (m.upC 43 1 [41, 47, 11] (by decide))⟩⟩⟩, ⟨⟨(m.upC 13 1 [12, 9, 5] (by decide)), ⟨(m.lowC 11 1 [9, 15, 3, 27, 43] (by decide)), (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))⟩⟩, ⟨(m.bitC 11 1 0 (by decide)), ⟨(m.bitC 48 1 2 (by decide)), (m.bitC 35 1 2 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 35 1 [34, 33, 39, 43, 3] (by decide)), ⟨(m.upC 43 1 [47, 35, 11] (by decide)), (m.pairC 32 1 41 0 (by decide))⟩⟩, ⟨(m.upC 33 0 [35, 37, 41] (by decide)), ⟨(m.pairC 32 1 35 0 (by decide)), (m.pairC 32 1 47 0 (by decide))⟩⟩⟩, ⟨⟨(m.upC 32 1 [40, 48, 0] (by decide)), ⟨(m.upC 32 1 [34, 48, 0] (by decide)), (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))⟩⟩, ⟨(m.upC 13 1 [12, 9, 29] (by decide)), ⟨(m.upC 51 1 [50, 55, 59] (by decide)), (m.upC 51 1 [49, 55, 59] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 11 1 2 (by decide)), ⟨(m.lowC 2 0 [3, 6, 10, 18, 34] (by decide)), (m.upC 18 0 [19, 26, 2] (by decide))⟩⟩, ⟨(m.upC 5 1 [7, 1, 13] (by decide)), ⟨(m.upC 51 1 [49, 55, 19] (by decide)), (m.upC 51 1 [50, 55, 19] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 46 1 [44, 42, 38, 62, 14] (by decide)), ⟨(m.bitC 46 1 0 (by decide)), (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))⟩⟩, ⟨(m.lowC 10 1 [8, 14, 2, 26, 42] (by decide)), ⟨(m.bitC 35 0 1 (by decide)), (m.conC 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 37 0 1 (by decide)), ⟨(m.lowC 35 0 [34, 33, 39, 43, 51] (by decide)), (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))⟩⟩, ⟨(m.upC 3 0 [1, 19, 35] (by decide)), ⟨(m.upC 51 0 [49, 35, 19] (by decide)), (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))⟩⟩⟩, ⟨⟨(m.pairC 7 0 19 0 (by decide)), ⟨(m.upC 23 1 [19, 31, 55] (by decide)), (m.pairC 7 0 55 0 (by decide))⟩⟩, ⟨(m.pairC 19 0 55 0 (by decide)), ⟨(m.upC 23 1 [31, 7, 55] (by decide)), (m.upC 23 1 [19, 31, 7] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.upC 62 1 [60, 46, 30] (by decide)), (m.upC 30 1 [31, 22, 14] (by decide))⟩, ⟨(m.lowC 54 1 [55, 52, 50, 62, 22] (by decide)), ⟨(m.upC 61 1 [60, 45, 29] (by decide)), (m.upC 50 1 [48, 54, 34] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 47 1 [46, 45, 39, 63, 15] (by decide)), ⟨(m.lowC 38 1 [39, 36, 46, 54, 6] (by decide)), (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))⟩⟩, ⟨(m.lowC 36 1 [37, 32, 44, 52, 4] (by decide)), ⟨(m.bitC 54 1 0 (by decide)), (m.bitC 38 1 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 36 1 0 (by decide)), ⟨(m.upC 46 1 [47, 38, 14] (by decide)), (m.sepC 37 (by decide))⟩⟩, ⟨(m.bitC 48 0 2 (by decide)), ⟨(m.lowC 11 0 [10, 15, 3, 27, 43] (by decide)), (m.upC 10 0 [11, 2, 42] (by decide))⟩⟩⟩, ⟨⟨(m.upC 3 0 [2, 11, 35] (by decide)), ⟨(m.lowC 11 0 [9, 15, 3, 27, 43] (by decide)), (m.upC 9 0 [11, 13, 1] (by decide))⟩⟩, ⟨(m.upC 29 1 [31, 25, 61] (by decide)), ⟨(m.lowC 11 1 [10, 15, 3, 27, 43] (by decide)), (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 13 1 [12, 9, 45] (by decide)), ⟨(m.upC 43 1 [47, 59, 11] (by decide)), (m.pairC 47 0 52 1 (by decide))⟩⟩, ⟨(m.upC 14 1 [12, 10, 46] (by decide)), ⟨(m.upC 14 1 [12, 10, 30] (by decide)), (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))⟩⟩⟩, ⟨⟨(m.upC 18 0 [19, 22, 2] (by decide)), ⟨(m.bitC 19 0 4 (by decide)), (m.bitC 0 0 0 (by decide))⟩⟩, ⟨(m.bitC 35 0 4 (by decide)), ⟨(m.pairC 41 0 47 0 (by decide)), (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 54 1 [55, 50, 38] (by decide)), ⟨(m.upC 2 1 [0, 10, 34] (by decide)), (m.bitC 19 0 1 (by decide))⟩⟩, ⟨(m.bitC 21 0 1 (by decide)), ⟨(m.lowC 35 0 [34, 33, 43, 51, 3] (by decide)), (m.upC 34 0 [35, 42, 2] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 1 0 [3, 5, 9, 17, 33] (by decide)), ⟨(m.upC 9 0 [1, 25, 41] (by decide)), (m.upC 17 0 [19, 25, 1] (by decide))⟩⟩, ⟨(m.upC 33 0 [35, 37, 1] (by decide)), ⟨(m.bitC 12 0 0 (by decide)), (m.bitC 48 0 0 (by decide))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(m.lowC 35 0 [33, 39, 43, 51, 3] (by decide)), (m.bitC 1 0 1 (by decide))⟩, ⟨(m.bitC 19 0 0 (by decide)), ⟨(m.upC 17 0 [19, 25, 49] (by decide)), (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))⟩⟩⟩, ⟨⟨(m.upC 27 1 [31, 19, 11] (by decide)), ⟨(m.upC 10 0 [2, 26, 42] (by decide)), (m.bitC 31 1 0 (by decide))⟩⟩, ⟨(m.bitC 14 1 0 (by decide)), ⟨(m.lowC 14 1 [15, 10, 6, 30, 46] (by decide)), (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 35 0 [34, 39, 43, 51, 3] (by decide)), ⟨(m.upC 34 0 [35, 38, 2] (by decide)), (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))⟩⟩, ⟨(m.upC 5 0 [1, 13, 37] (by decide)), ⟨(m.bitC 20 0 0 (by decide)), (m.upC 18 0 [19, 26, 50] (by decide))⟩⟩⟩, ⟨⟨(m.upC 34 0 [35, 50, 2] (by decide)), ⟨(m.bitC 49 0 0 (by decide)), (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))⟩⟩, ⟨(m.upC 53 0 [49, 37, 21] (by decide)), ⟨(m.upC 17 0 [19, 21, 25] (by decide)), (m.upC 23 0 [21, 19, 31] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 29 0 [31, 25, 21] (by decide)), ⟨(m.bitC 0 1 0 (by decide)), (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))⟩⟩, ⟨(m.upC 49 1 [48, 57, 33] (by decide)), ⟨(m.upC 49 1 [48, 51, 33] (by decide)), (m.upC 44 1 [45, 60, 12] (by decide))⟩⟩⟩, ⟨⟨(m.upC 27 1 [31, 11, 59] (by decide)), ⟨(m.upC 28 1 [30, 12, 60] (by decide)), (m.upC 28 1 [29, 12, 60] (by decide))⟩⟩, ⟨(m.bitC 55 1 0 (by decide)), ⟨(m.lowC 11 1 [10, 9, 15, 27, 43] (by decide)), (m.pairC 8 1 52 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 8 1 [10, 12, 0] (by decide)), ⟨(m.upC 8 1 [9, 12, 0] (by decide)), (m.upC 14 1 [12, 30, 46] (by decide))⟩⟩, ⟨(m.upC 3 1 [1, 7, 19] (by decide)), ⟨(m.upC 3 1 [2, 7, 19] (by decide)), (m.upC 15 0 [14, 11, 31] (by decide))⟩⟩⟩, ⟨⟨(m.upC 10 0 [11, 14, 2] (by decide)), ⟨(m.upC 13 1 [12, 5, 29] (by decide)), (m.upC 3 1 [1, 7, 35] (by decide))⟩⟩, ⟨(m.upC 3 1 [2, 7, 35] (by decide)), ⟨(m.lowC 41 1 [40, 43, 33, 57, 9] (by decide)), (m.bitC 11 0 3 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.conC 3 (by decide)), (m.bitC 19 0 3 (by decide))⟩, ⟨(m.upC 1 1 [0, 3, 5] (by decide)), ⟨(m.lowC 24 0 [26, 28, 16, 8, 56] (by decide)), (m.upC 10 0 [11, 14, 26] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 11 0 [10, 9, 15, 3, 27] (by decide)), ⟨(m.lowC 25 0 [24, 27, 29, 17, 9] (by decide)), (m.upC 9 0 [11, 1, 25] (by decide))⟩⟩, ⟨(m.bitC 25 0 1 (by decide)), ⟨(m.bitC 24 0 0 (by decide)), (m.bitC 35 0 3 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 3 0 [1, 11, 35] (by decide)), ⟨(m.pairC 38 0 47 0 (by decide)), (m.upC 54 1 [55, 38, 22] (by decide))⟩⟩, ⟨(m.pairC 22 0 47 0 (by decide)), ⟨(m.lowC 38 1 [39, 36, 34, 54, 6] (by decide)), (m.bitC 11 0 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 49 0 1 (by decide)), ⟨(m.pairC 35 0 47 0 (by decide)), (m.upC 39 1 [35, 55, 7] (by decide))⟩⟩, ⟨(m.upC 39 1 [38, 55, 7] (by decide)), ⟨(m.sepC 39 (by decide)), (m.upC 18 0 [19, 22, 50] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 23 0 [22, 19, 31] (by decide)), ⟨(m.upC 54 1 [55, 50, 22] (by decide)), (m.sepC 49 (by decide))⟩⟩, ⟨(m.bitC 11 0 1 (by decide)), ⟨(m.upC 31 0 [29, 23] (by decide)), (m.upC 31 0 [23, 15] (by decide))⟩⟩⟩, ⟨⟨(m.upC 10 0 [11, 14, 42] (by decide)), ⟨(m.upC 5 1 [7, 13, 21] (by decide)), (m.pairC 21 0 47 0 (by decide))⟩⟩, ⟨(m.upC 15 1 [13, 7, 31] (by decide)), ⟨(m.sepC 13 (by decide)), (m.sepC 14 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 15 1 [14, 7, 31] (by decide)), ⟨(m.bitC 0 1 2 (by decide)), (m.sepC 2 (by decide))⟩⟩, ⟨(m.lowC 22 1 [23, 18, 30, 6, 54] (by decide)), ⟨(m.bitC 22 1 1 (by decide)), (m.bitC 48 1 1 (by decide))⟩⟩⟩, ⟨⟨(m.sepC 18 (by decide)), ⟨(m.upC 53 1 [55, 49, 21] (by decide)), (m.sepC 50 (by decide))⟩⟩, ⟨(m.lowC 39 0 [38, 35, 47, 55, 7] (by decide)), ⟨(m.upC 46 0 [38, 62, 14] (by decide)), (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide)), (m.upC 57 0 [61, 49, 25] (by decide))⟩, ⟨(m.upC 49 0 [48, 57, 33] (by decide)), ⟨(m.upC 49 0 [48, 53, 57] (by decide)), (m.upC 57 0 [49, 41, 25] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 25 0 [24, 27, 29, 17, 57] (by decide)), ⟨(m.lowC 5 0 [4, 7, 1, 13, 21] (by decide)), (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))⟩⟩, ⟨(m.bitC 39 0 2 (by decide)), ⟨(m.bitC 45 0 1 (by decide)), (m.bitC 5 0 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 60 0 0 (by decide)), ⟨(m.bitC 14 0 0 (by decide)), (m.bitC 11 0 2 (by decide))⟩⟩, ⟨(m.upC 2 0 [0, 18, 34] (by decide)), ⟨(m.upC 2 0 [0, 10, 18] (by decide)), (m.upC 2 0 [0, 6, 18] (by decide))⟩⟩⟩, ⟨⟨(m.upC 31 0 [30, 23] (by decide)), ⟨(m.pinC 60 0 (by decide)), (m.upC 0 0 [1, 2] (by decide))⟩⟩, ⟨(m.lowC 25 0 [27, 29, 17, 9, 57] (by decide)), ⟨(m.upC 15 0 [13, 11, 31] (by decide)), (m.upC 9 0 [11, 13, 25] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 29 0 [31, 25, 13] (by decide)), ⟨(m.lowC 5 1 [4, 1, 13, 21, 37] (by decide)), (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))⟩⟩, ⟨(m.pairC 26 0 47 0 (by decide)), ⟨(m.upC 27 1 [26, 31, 11] (by decide)), (m.bitC 31 1 2 (by decide))⟩⟩⟩, ⟨⟨(m.lowC 11 1 [10, 9, 15, 3, 27] (by decide)), ⟨(m.lowC 17 1 [16, 19, 25, 1, 49] (by decide)), (m.upC 49 1 [48, 51, 17] (by decide))⟩⟩, ⟨(m.lowC 21 1 [23, 17, 29, 5, 53] (by decide)), ⟨(m.upC 53 1 [55, 61, 21] (by decide)), (m.bitC 21 1 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 17 1 0 (by decide)), ⟨(m.upC 29 1 [31, 21, 13] (by decide)), (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))⟩⟩, ⟨(m.sepC 17 (by decide)), ⟨(m.lowC 21 1 [20, 23, 29, 5, 53] (by decide)), (m.bitC 20 1 2 (by decide))⟩⟩⟩, ⟨⟨(m.upC 9 0 [13, 1, 25] (by decide)), ⟨(m.bitC 22 1 0 (by decide)), (m.bitC 7 1 1 (by decide))⟩⟩, ⟨(m.bitC 21 1 1 (by decide)), ⟨(m.upC 29 1 [31, 21, 61] (by decide)), (m.sepC 5 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.upC 15 1 [11, 7, 31] (by decide)), (m.pairC 11 0 47 0 (by decide))⟩, ⟨(m.upC 37 0 [33, 53, 5] (by decide)), ⟨(m.upC 5 0 [1, 21, 37] (by decide)), (m.upC 18 0 [19, 22, 26] (by decide))⟩⟩⟩, ⟨⟨(m.upC 10 1 [11, 14, 2] (by decide)), ⟨(m.bitC 2 0 0 (by decide)), (m.upC 30 1 [31, 14, 62] (by decide))⟩⟩, ⟨(m.upC 10 0 [14, 2, 26] (by decide)), ⟨(m.upC 6 0 [2, 14, 38] (by decide)), (m.upC 17 0 [19, 21, 1] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 25 0 47 0 (by decide)), ⟨(m.upC 43 1 [41, 59, 11] (by decide)), (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))⟩⟩, ⟨(m.lowC 40 0 [41, 44, 32, 56, 8] (by decide)), ⟨(m.upC 10 0 [11, 2, 26] (by decide)), (m.upC 3 0 [11, 19, 35] (by decide))⟩⟩⟩, ⟨⟨(m.upC 27 0 [25, 31, 19] (by decide)), ⟨(m.lowC 9 0 [8, 11, 13, 1, 25] (by decide)), (m.upC 13 0 [12, 9, 5] (by decide))⟩⟩, ⟨(m.upC 1 0 [0, 5, 17] (by decide)), ⟨(m.lowC 41 0 [43, 45, 33, 57, 9] (by decide)), (m.upC 57 0 [61, 49, 41] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 53 0 [49, 61, 37] (by decide)), ⟨(m.bitC 51 0 0 (by decide)), (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))⟩⟩, ⟨(m.upC 23 0 [22, 21, 31] (by decide)), ⟨(m.lowC 21 0 [20, 17, 29, 5, 53] (by decide)), (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))⟩⟩⟩, ⟨⟨(m.upC 18 1 [19, 2, 50] (by decide)), ⟨(m.bitC 50 0 0 (by decide)), (m.upC 51 1 [50, 59, 19] (by decide))⟩⟩, ⟨(m.lowC 41 1 [40, 43, 45, 33, 57] (by decide)), ⟨(m.lowC 25 1 [24, 27, 29, 9, 57] (by decide)), (m.upC 57 1 [59, 61, 25] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 26 1 [24, 30, 10] (by decide)), ⟨(m.lowC 59 1 [58, 57, 63, 43, 27] (by decide)), (m.upC 59 1 [58, 57, 51] (by decide))⟩⟩, ⟨(m.upC 59 1 [57, 51, 43] (by decide)), ⟨(m.lowC 61 1 [63, 57, 53, 45, 29] (by decide)), (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))⟩⟩⟩, ⟨⟨(m.upC 1 1 [0, 5, 17] (by decide)), ⟨(m.upC 63 1 [59, 47, 31] (by decide)), (m.upC 9 1 [11, 13, 25] (by decide))⟩⟩, ⟨(m.pairC 44 1 55 0 (by decide)), ⟨(m.pairC 28 1 55 0 (by decide)), (m.upC 51 1 [55, 59, 19] (by decide))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(m.upC 21 1 [17, 29, 5] (by decide)), (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))⟩, ⟨(m.upC 9 0 [11, 25, 41] (by decide)), ⟨(m.upC 43 0 [41, 35, 11] (by decide)), (m.sepC 34 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 41 0 55 0 (by decide)), ⟨(m.upC 45 1 [47, 41, 61] (by decide)), (m.bitC 2 1 1 (by decide))⟩⟩, ⟨(m.pairC 35 0 55 0 (by decide)), ⟨(m.pairC 11 0 55 0 (by decide)), (m.pairC 25 0 55 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 16 0 55 0 (by decide)), ⟨(m.pairC 8 0 55 0 (by decide)), (m.pairC 4 0 55 0 (by decide))⟩⟩, ⟨(m.upC 39 1 [35, 47, 7] (by decide)), ⟨(m.upC 39 1 [47, 55, 7] (by decide)), (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))⟩⟩⟩, ⟨⟨(m.upC 47 1 [45, 43, 39] (by decide)), ⟨(m.upC 17 1 [19, 25, 1] (by decide)), (m.upC 17 1 [19, 21, 25] (by decide))⟩⟩, ⟨(m.lowC 34 1 [35, 32, 38, 42, 50] (by decide)), ⟨(m.bitC 34 1 1 (by decide)), (m.upC 51 1 [55, 35, 19] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 12 1 [13, 14] (by decide)), ⟨(m.upC 63 1 [55, 47, 31] (by decide)), (m.pairC 52 1 55 0 (by decide))⟩⟩, ⟨(m.bitC 61 1 0 (by decide)), ⟨(m.bitC 59 1 0 (by decide)), (m.bitC 5 1 0 (by decide))⟩⟩⟩, ⟨⟨(m.upC 39 1 [38, 47, 7] (by decide)), ⟨(m.lowC 13 1 [15, 9, 5, 29, 45] (by decide)), (m.bitC 13 1 1 (by decide))⟩⟩, ⟨(m.lowC 53 1 [52, 55, 49, 37, 21] (by decide)), ⟨(m.upC 21 1 [17, 5, 53] (by decide)), (m.bitC 53 1 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 54 0 [50, 38, 22] (by decide)), ⟨(m.upC 55 1 [53, 51, 39] (by decide)), (m.upC 19 1 [18, 17, 51] (by decide))⟩⟩, ⟨(m.pairC 35 0 52 1 (by decide)), ⟨(m.upC 44 1 [46, 60, 12] (by decide)), (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))⟩⟩⟩, ⟨⟨(m.bitC 21 0 0 (by decide)), ⟨(m.upC 51 1 [50, 35, 19] (by decide)), (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))⟩⟩, ⟨(m.upC 50 1 [51, 48, 18] (by decide)), ⟨(m.lowC 21 1 [20, 23, 17, 29, 5] (by decide)), (m.pairC 21 0 55 0 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.lowC 54 1 [55, 52, 50, 62, 38] (by decide)), (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))⟩, ⟨(m.lowC 20 1 [21, 16, 28, 4, 52] (by decide)), ⟨(m.upC 18 1 [19, 22, 2] (by decide)), (m.upC 10 1 [11, 14, 26] (by decide))⟩⟩⟩, ⟨⟨(m.sepC 46 (by decide)), ⟨(m.upC 6 0 [2, 22, 38] (by decide)), (m.sepC 29 (by decide))⟩⟩, ⟨(m.upC 30 1 [31, 26, 14] (by decide)), ⟨(m.lowC 18 1 [16, 22, 26, 2, 50] (by decide)), (m.sepC 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 0 1 [1, 2] (by decide)), ⟨(m.upC 58 0 [50, 42, 26] (by decide)), (m.upC 43 1 [41, 47, 59] (by decide))⟩⟩, ⟨(m.upC 61 1 [60, 53, 45] (by decide)), ⟨(m.lowC 21 1 [20, 23, 17, 29, 53] (by decide)), (m.upC 31 1 [30, 29] (by decide))⟩⟩⟩, ⟨⟨(m.pairC 26 0 55 0 (by decide)), ⟨(m.pairC 22 0 55 0 (by decide)), (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))⟩⟩, ⟨(m.lowC 24 1 [26, 28, 16, 8, 56] (by decide)), ⟨(m.upC 2 1 [0, 10, 18] (by decide)), (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 61 1 [60, 57, 53] (by decide)), ⟨(m.pairC 38 0 55 0 (by decide)), (m.pairC 52 0 55 0 (by decide))⟩⟩, ⟨(m.pairC 55 0 56 0 (by decide)), ⟨(m.pairC 44 1 47 0 (by decide)), (m.bitC 24 1 3 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 54 1 1 (by decide)), ⟨(m.bitC 18 1 1 (by decide)), (m.bitC 14 1 1 (by decide))⟩⟩, ⟨(m.bitC 25 1 0 (by decide)), ⟨(m.bitC 19 1 0 (by decide)), (m.bitC 48 1 3 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 4 0 52 1 (by decide)), ⟨(m.pairC 4 0 47 0 (by decide)), (m.bitC 37 0 0 (by decide))⟩⟩, ⟨(m.lowC 41 1 [40, 45, 33, 57, 9] (by decide)), ⟨(m.upC 61 1 [60, 53, 29] (by decide)), (m.upC 45 0 [41, 37, 13] (by decide))⟩⟩⟩, ⟨⟨(m.upC 17 0 [21, 25, 49] (by decide)), ⟨(m.upC 61 1 [60, 57, 29] (by decide)), (m.upC 1 1 [0, 5, 9] (by decide))⟩⟩, ⟨(m.upC 1 1 [0, 5, 33] (by decide)), ⟨(m.bitC 40 1 3 (by decide)), (m.bitC 41 1 0 (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.upC 46 0 [42, 38, 14] (by decide)), (m.upC 6 0 [14, 22, 38] (by decide))⟩, ⟨(m.upC 17 0 [21, 25, 1] (by decide)), ⟨(m.lowC 30 1 [28, 26, 22, 14, 62] (by decide)), (m.bitC 30 1 1 (by decide))⟩⟩⟩, ⟨⟨(m.upC 16 0 [17, 0, 48] (by decide)), ⟨(m.bitC 50 0 1 (by decide)), (m.bitC 60 0 1 (by decide))⟩⟩, ⟨(m.sepC 62 (by decide)), ⟨(m.upC 53 0 [61, 37, 21] (by decide)), (m.upC 51 1 [59, 35, 19] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 41 1 [43, 45, 33, 57, 9] (by decide)), ⟨(m.sepC 10 (by decide)), (m.pairC 11 0 19 0 (by decide))⟩⟩, ⟨(m.upC 29 1 [31, 25, 21] (by decide)), ⟨(m.upC 17 0 [19, 1, 49] (by decide)), (m.upC 2 0 [0, 6, 10] (by decide))⟩⟩⟩, ⟨⟨(m.upC 49 0 [48, 53, 17] (by decide)), ⟨(m.lowC 17 0 [16, 21, 25, 1, 49] (by decide)), (m.upC 13 0 [12, 9, 45] (by decide))⟩⟩, ⟨(m.lowC 20 0 [21, 16, 28, 4, 52] (by decide)), ⟨(m.lowC 22 0 [23, 18, 30, 6, 54] (by decide)), (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 19 0 [18, 17, 23, 3, 51] (by decide)), ⟨(m.lowC 22 0 [23, 20, 18, 30, 54] (by decide)), (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))⟩⟩, ⟨(m.upC 9 0 [11, 13, 41] (by decide)), ⟨(m.pairC 7 0 41 0 (by decide)), (m.upC 27 0 [26, 31, 11] (by decide))⟩⟩⟩, ⟨⟨(m.bitC 40 0 3 (by decide)), ⟨(m.bitC 42 0 1 (by decide)), (m.bitC 0 0 3 (by decide))⟩⟩, ⟨(m.bitC 0 0 1 (by decide)), ⟨(m.lowC 13 0 [15, 9, 5, 29, 45] (by decide)), (m.upC 27 0 [31, 19, 11] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 7 0 11 0 (by decide)), ⟨(m.bitC 17 0 1 (by decide)), (m.upC 55 1 [51, 39, 23] (by decide))⟩⟩, ⟨(m.upC 27 0 [26, 31, 19] (by decide)), ⟨(m.upC 23 1 [22, 31, 7] (by decide)), (m.upC 31 1 [30, 23] (by decide))⟩⟩⟩, ⟨⟨(m.sepC 23 (by decide)), ⟨(m.upC 51 1 [49, 59, 19] (by decide)), (m.sepC 53 (by decide))⟩⟩, ⟨(m.upC 61 1 [60, 57, 45] (by decide)), ⟨(m.bitC 25 1 1 (by decide)), (m.bitC 24 1 0 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.bitC 11 1 1 (by decide)), (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))⟩, ⟨(m.lowC 58 1 [56, 62, 50, 42, 26] (by decide)), ⟨(m.upC 50 1 [51, 48, 58] (by decide)), (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))⟩⟩⟩, ⟨⟨(m.bitC 59 1 4 (by decide)), ⟨(m.bitC 5 1 1 (by decide)), (m.bitC 58 1 0 (by decide))⟩⟩, ⟨(m.bitC 26 1 0 (by decide)), ⟨(m.bitC 11 1 4 (by decide)), (m.upC 47 1 [46, 45, 39] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 9 1 [11, 1, 25] (by decide)), ⟨(m.upC 26 1 [24, 18, 58] (by decide)), (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))⟩⟩, ⟨(m.lowC 51 1 [50, 49, 55, 35, 19] (by decide)), ⟨(m.lowC 7 1 [6, 5, 3, 15, 39] (by decide)), (m.upC 49 1 [48, 51, 53] (by decide))⟩⟩⟩, ⟨⟨(m.upC 49 1 [48, 51, 57] (by decide)), ⟨(m.lowC 26 1 [27, 30, 18, 10, 58] (by decide)), (m.upC 50 1 [51, 48, 34] (by decide))⟩⟩, ⟨(m.bitC 51 1 3 (by decide)), ⟨(m.bitC 61 1 1 (by decide)), (m.bitC 53 1 1 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 34 1 0 (by decide)), ⟨(m.bitC 2 1 0 (by decide)), (m.bitC 11 1 3 (by decide))⟩⟩, ⟨(m.upC 23 1 [21, 31, 7] (by decide)), ⟨(m.upC 31 1 [29, 23] (by decide)), (m.upC 46 1 [47, 62, 14] (by decide))⟩⟩⟩, ⟨⟨(m.sepC 38 (by decide)), ⟨(m.upC 50 1 [51, 48, 54] (by decide)), (m.upC 10 1 [14, 2, 26] (by decide))⟩⟩, ⟨(m.bitC 38 1 3 (by decide)), ⟨(m.bitC 34 1 2 (by decide)), (m.bitC 36 1 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 14 1 3 (by decide)), ⟨(m.bitC 14 1 2 (by decide)), (m.pairC 7 0 26 0 (by decide))⟩⟩, ⟨(m.pairC 7 0 22 0 (by decide)), ⟨(m.upC 9 0 [11, 1, 41] (by decide)), (m.pairC 7 0 21 0 (by decide))⟩⟩⟩, ⟨⟨(m.upC 23 1 [21, 31, 55] (by decide)), ⟨(m.upC 23 1 [22, 31, 55] (by decide)), (m.pairC 7 0 25 0 (by decide))⟩⟩, ⟨(m.upC 27 0 [25, 31, 11] (by decide)), ⟨(m.upC 39 1 [38, 47, 55] (by decide)), (m.pairC 7 0 38 0 (by decide))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(m.upC 27 1 [31, 19, 59] (by decide)), (m.upC 59 1 [51, 43, 27] (by decide))⟩, ⟨(m.upC 27 1 [26, 31, 59] (by decide)), ⟨(m.pairC 11 0 38 0 (by decide)), (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))⟩⟩⟩, ⟨⟨(m.upC 10 0 [11, 26, 42] (by decide)), ⟨(m.pairC 19 0 25 0 (by decide)), (m.pairC 19 0 38 0 (by decide))⟩⟩, ⟨(m.pairC 19 0 26 0 (by decide)), ⟨(m.upC 27 1 [25, 31, 59] (by decide)), (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 38 0 [39, 36, 46, 54, 6] (by decide)), ⟨(m.lowC 6 0 [7, 4, 2, 14, 22] (by decide)), (m.bitC 54 0 0 (by decide))⟩⟩, ⟨(m.bitC 6 0 0 (by decide)), ⟨(m.pairC 11 0 44 0 (by decide)), (m.pairC 19 0 44 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 42 0 0 (by decide)), ⟨(m.lowC 42 0 [43, 40, 46, 34, 10] (by decide)), (m.pairC 26 0 44 0 (by decide))⟩⟩, ⟨(m.upC 27 1 [26, 31, 19] (by decide)), ⟨(m.pairC 38 0 44 0 (by decide)), (m.upC 60 0 [62, 44] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 44 0 [36, 60, 12] (by decide)), ⟨(m.upC 44 0 [40, 60, 12] (by decide)), (m.upC 44 0 [46, 60, 12] (by decide))⟩⟩, ⟨(m.upC 31 1 [30, 27] (by decide)), ⟨(m.upC 31 1 [27, 63] (by decide)), (m.upC 31 1 [27, 23] (by decide))⟩⟩⟩, ⟨⟨(m.sepC 27 (by decide)), ⟨(m.pairC 7 0 52 1 (by decide)), (m.sepC 45 (by decide))⟩⟩, ⟨(m.upC 11 0 [10, 9, 27] (by decide)), ⟨(m.pairC 19 0 41 0 (by decide)), (m.pairC 19 0 52 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 31 0 [29, 27] (by decide)), ⟨(m.bitC 13 0 1 (by decide)), (m.bitC 40 0 0 (by decide))⟩⟩, ⟨(m.upC 2 1 [3, 0, 10] (by decide)), ⟨(m.bitC 36 1 2 (by decide)), (m.bitC 38 1 1 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 0 1 1 (by decide)), ⟨(m.lowC 10 1 [11, 8, 2, 26, 42] (by decide)), (m.bitC 10 1 0 (by decide))⟩⟩, ⟨(m.upC 2 1 [3, 0, 34] (by decide)), ⟨(m.upC 52 1 [48, 60, 36] (by decide)), (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.bitC 3 1 0 (by decide)), (m.pairC 22 0 38 0 (by decide))⟩, ⟨(m.pairC 26 0 38 0 (by decide)), ⟨(m.pairC 38 0 52 1 (by decide)), (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 3 1 [1, 7, 11, 19, 35] (by decide)), ⟨(m.lowC 3 1 [2, 7, 11, 19, 35] (by decide)), (m.pairC 38 0 41 0 (by decide))⟩⟩, ⟨(m.pairC 21 0 38 0 (by decide)), ⟨(m.upC 1 1 [0, 3, 33] (by decide)), (m.upC 1 1 [0, 3, 9] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 25 0 38 0 (by decide)), ⟨(m.upC 19 1 [27, 3, 51] (by decide)), (m.sepC 19 (by decide))⟩⟩, ⟨(m.lowC 11 0 [10, 9, 3, 27, 43] (by decide)), ⟨(m.sepC 11 (by decide)), (m.pairC 11 0 25 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 11 0 52 1 (by decide)), ⟨(m.pairC 11 0 26 0 (by decide)), (m.pairC 11 0 22 0 (by decide))⟩⟩, ⟨(m.upC 5 0 [13, 21, 37] (by decide)), ⟨(m.bitC 22 0 0 (by decide)), (m.upC 31 0 [30, 27] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.sepC 9 (by decide)), ⟨(m.upC 11 1 [10, 3, 43] (by decide)), (m.upC 60 1 [61, 56] (by decide))⟩⟩, ⟨(m.pairC 11 0 21 0 (by decide)), ⟨(m.pairC 21 0 56 1 (by decide)), (m.pairC 16 1 21 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 21 0 32 1 (by decide)), ⟨(m.upC 30 1 [31, 26, 22] (by decide)), (m.pairC 28 1 38 0 (by decide))⟩⟩, ⟨(m.pairC 38 0 44 1 (by decide)), ⟨(m.pairC 38 0 56 1 (by decide)), (m.pairC 32 1 38 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 16 1 38 0 (by decide)), ⟨(m.pairC 8 1 38 0 (by decide)), (m.pairC 4 1 38 0 (by decide))⟩⟩, ⟨(m.pairC 4 1 21 0 (by decide)), ⟨(m.upC 29 1 [31, 25, 13] (by decide)), (m.upC 13 1 [12, 29, 45] (by decide))⟩⟩⟩, ⟨⟨(m.upC 31 1 [29, 27] (by decide)), ⟨(m.upC 15 1 [7, 31, 47] (by decide)), (m.upC 50 0 [48, 54, 18] (by decide))⟩⟩, ⟨(m.upC 50 0 [48, 34, 18] (by decide)), ⟨(m.lowC 18 0 [16, 22, 26, 2, 50] (by decide)), (m.upC 1 0 [0, 9, 17] (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.upC 14 0 [12, 10, 6] (by decide)), (m.upC 14 0 [12, 10, 46] (by decide))⟩, ⟨(m.bitC 18 0 0 (by decide)), ⟨(m.pairC 11 0 41 0 (by decide)), (m.pairC 8 1 11 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 8 1 55 0 (by decide)), ⟨(m.pairC 11 0 28 1 (by decide)), (m.pairC 11 0 44 1 (by decide))⟩⟩, ⟨(m.pairC 7 0 44 1 (by decide)), ⟨(m.pairC 7 0 28 1 (by decide)), (m.pairC 7 0 8 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 11 0 32 1 (by decide)), ⟨(m.pairC 7 0 32 1 (by decide)), (m.pairC 32 1 44 1 (by decide))⟩⟩, ⟨(m.pairC 32 1 44 0 (by decide)), ⟨(m.pairC 28 1 32 1 (by decide)), (m.pairC 8 1 32 1 (by decide))⟩⟩⟩, ⟨⟨(m.upC 32 1 [33, 48, 0] (by decide)), ⟨(m.pairC 11 0 16 1 (by decide)), (m.pairC 7 0 16 1 (by decide))⟩⟩, ⟨(m.upC 0 1 [1, 16] (by decide)), ⟨(m.pairC 16 1 44 1 (by decide)), (m.pairC 16 1 44 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 16 1 28 1 (by decide)), ⟨(m.pairC 8 1 16 1 (by decide)), (m.sepC 3 (by decide))⟩⟩, ⟨(m.lowC 37 0 [36, 33, 45, 53, 5] (by decide)), ⟨(m.upC 41 0 [45, 57, 9] (by decide)), (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))⟩⟩⟩, ⟨⟨(m.bitC 36 0 0 (by decide)), ⟨(m.upC 34 0 [35, 42, 50] (by decide)), (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))⟩⟩, ⟨(m.upC 29 0 [31, 21, 13] (by decide)), ⟨(m.bitC 20 0 2 (by decide)), (m.upC 37 0 [39, 33, 5] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 37 0 [39, 33, 53] (by decide)), ⟨(m.upC 50 0 [48, 58, 18] (by decide)), (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))⟩⟩, ⟨(m.lowC 42 0 [43, 40, 46, 34, 58] (by decide)), ⟨(m.lowC 10 0 [11, 8, 14, 2, 26] (by decide)), (m.bitC 10 0 1 (by decide))⟩⟩⟩, ⟨⟨(m.upC 54 0 [50, 62, 22] (by decide)), ⟨(m.upC 58 0 [62, 50, 42] (by decide)), (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))⟩⟩, ⟨(m.upC 31 0 [15, 63] (by decide)), ⟨(m.lowC 57 0 [56, 59, 49, 41, 25] (by decide)), (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.upC 14 0 [12, 6, 46] (by decide)), (m.upC 10 0 [14, 2, 42] (by decide))⟩, ⟨(m.bitC 61 0 1 (by decide)), ⟨(m.bitC 57 0 1 (by decide)), (m.bitC 9 0 1 (by decide))⟩⟩⟩, ⟨⟨(m.upC 35 0 [34, 33, 39] (by decide)), ⟨(m.upC 37 0 [39, 33, 45] (by decide)), (m.sepC 57 (by decide))⟩⟩, ⟨(m.bitC 59 1 2 (by decide)), ⟨(m.sepC 61 (by decide)), (m.sepC 58 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 42 0 [43, 46, 34, 58, 10] (by decide)), ⟨(m.upC 0 1 [1, 32] (by decide)), (m.bitC 60 0 2 (by decide))⟩⟩, ⟨(m.upC 35 0 [34, 39, 3] (by decide)), ⟨(m.upC 35 0 [33, 39, 3] (by decide)), (m.pairC 41 0 44 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 44 0 52 1 (by decide)), ⟨(m.pairC 28 1 44 0 (by decide)), (m.pairC 8 1 44 0 (by decide))⟩⟩, ⟨(m.sepC 44 (by decide)), ⟨(m.upC 46 0 [42, 62, 14] (by decide)), (m.upC 29 0 [31, 21, 61] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 31 0 [30, 29] (by decide)), ⟨(m.upC 31 0 [29, 15] (by decide)), (m.bitC 14 0 1 (by decide))⟩⟩, ⟨(m.bitC 48 0 1 (by decide)), ⟨(m.upC 61 0 [60, 57, 45] (by decide)), (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))⟩⟩⟩, ⟨⟨(m.upC 44 0 [45, 60, 12] (by decide)), ⟨(m.pairC 4 0 11 0 (by decide)), (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))⟩⟩, ⟨(m.pairC 4 0 38 0 (by decide)), ⟨(m.pairC 4 0 41 0 (by decide)), (m.pairC 4 0 26 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 4 0 22 0 (by decide)), ⟨(m.pairC 4 0 25 0 (by decide)), (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))⟩⟩, ⟨(m.sepC 54 (by decide)), ⟨(m.sepC 30 (by decide)), (m.upC 31 0 [30, 15] (by decide))⟩⟩⟩, ⟨⟨(m.upC 42 0 [40, 34, 10] (by decide)), ⟨(m.lowC 41 0 [40, 43, 45, 33, 57] (by decide)), (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))⟩⟩, ⟨(m.bitC 22 0 1 (by decide)), ⟨(m.bitC 57 0 0 (by decide)), (m.bitC 41 0 0 (by decide))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(m.pairC 4 0 44 1 (by decide)), (m.pairC 4 0 32 1 (by decide))⟩, ⟨(m.pairC 4 0 28 1 (by decide)), ⟨(m.pairC 4 0 16 1 (by decide)), (m.pairC 4 0 8 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 4 0 7 0 (by decide)), ⟨(m.upC 12 0 [4, 44] (by decide)), (m.upC 4 0 [0, 12, 36] (by decide))⟩⟩, ⟨(m.upC 4 0 [0, 12, 20] (by decide)), ⟨(m.upC 4 0 [6, 0, 12] (by decide)), (m.upC 4 0 [5, 0, 12] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 8 0 38 0 (by decide)), ⟨(m.pairC 8 0 52 0 (by decide)), (m.upC 8 0 [10, 12, 0] (by decide))⟩⟩, ⟨(m.upC 8 0 [9, 12, 0] (by decide)), ⟨(m.upC 0 0 [8, 32] (by decide)), (m.upC 0 0 [8, 16] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 37 0 [36, 39, 45, 53, 5] (by decide)), ⟨(m.pairC 38 0 52 0 (by decide)), (m.upC 52 0 [48, 60, 36] (by decide))⟩⟩, ⟨(m.upC 52 0 [53, 48, 60] (by decide)), ⟨(m.pairC 28 0 38 0 (by decide)), (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 45 0 0 (by decide)), ⟨(m.bitC 9 0 0 (by decide)), (m.upC 60 0 [61, 52] (by decide))⟩⟩, ⟨(m.upC 60 0 [52, 44] (by decide)), ⟨(m.upC 52 0 [48, 60, 20] (by decide)), (m.upC 52 0 [54, 48, 60] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 37 0 [36, 39, 33, 45, 5] (by decide)), ⟨(m.pairC 32 0 38 0 (by decide)), (m.pairC 32 0 44 0 (by decide))⟩⟩, ⟨(m.pairC 28 0 32 0 (by decide)), ⟨(m.upC 32 0 [36, 48, 0] (by decide)), (m.upC 32 0 [34, 48, 0] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 32 0 [33, 48, 0] (by decide)), ⟨(m.upC 16 0 [18, 0, 48] (by decide)), (m.pairC 16 0 38 0 (by decide))⟩⟩, ⟨(m.upC 16 0 [20, 0, 48] (by decide)), ⟨(m.pairC 38 0 56 0 (by decide)), (m.pairC 8 0 56 0 (by decide))⟩⟩⟩, ⟨⟨(m.upC 60 0 [56, 28] (by decide)), ⟨(m.upC 60 0 [56, 44] (by decide)), (m.upC 48 0 [56, 16] (by decide))⟩⟩, ⟨(m.upC 48 0 [56, 32] (by decide)), ⟨(m.pairC 41 0 56 0 (by decide)), (m.upC 2 0 [0, 10, 34] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.upC 27 1 [26, 25, 31] (by decide)), (m.pairC 26 0 56 0 (by decide))⟩, ⟨(m.pairC 22 0 56 0 (by decide)), ⟨(m.pairC 25 0 56 0 (by decide)), (m.pairC 52 1 56 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 8 1 56 0 (by decide)), ⟨(m.upC 56 0 [60, 48, 40] (by decide)), (m.upC 56 0 [57, 60, 48] (by decide))⟩⟩, ⟨(m.upC 28 0 [20, 12, 60] (by decide)), ⟨(m.pairC 41 0 52 0 (by decide)), (m.upC 48 0 [49, 52] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 8 1 52 0 (by decide)), ⟨(m.sepC 52 (by decide)), (m.upC 12 0 [14, 28] (by decide))⟩⟩, ⟨(m.upC 12 0 [13, 28] (by decide)), ⟨(m.upC 28 0 [29, 12, 60] (by decide)), (m.upC 60 0 [44, 28] (by decide))⟩⟩⟩, ⟨⟨(m.pairC 16 0 44 0 (by decide)), ⟨(m.pairC 16 0 28 0 (by decide)), (m.upC 62 0 [63, 60, 54] (by decide))⟩⟩, ⟨(m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide)), ⟨(m.upC 30 0 [31, 14, 62] (by decide)), (m.pairC 32 0 41 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 21 0 [17, 29, 53] (by decide)), ⟨(m.upC 14 0 [12, 10, 30] (by decide)), (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))⟩⟩, ⟨(m.upC 21 0 [17, 29, 5] (by decide)), ⟨(m.upC 21 0 [20, 17, 53] (by decide)), (m.upC 21 0 [20, 17, 5] (by decide))⟩⟩⟩, ⟨⟨(m.bitC 31 0 2 (by decide)), ⟨(m.bitC 35 0 2 (by decide)), (m.upC 48 0 [50, 32] (by decide))⟩⟩, ⟨(m.upC 0 0 [2, 32] (by decide)), ⟨(m.pairC 32 0 56 0 (by decide)), (m.pairC 32 0 52 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 32 0 52 0 (by decide)), ⟨(m.pairC 8 1 32 0 (by decide)), (m.upC 48 0 [32, 16] (by decide))⟩⟩, ⟨(m.pairC 8 0 41 0 (by decide)), ⟨(m.pairC 8 0 52 1 (by decide)), (m.sepC 8 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 28 1 56 0 (by decide)), ⟨(m.pairC 28 1 52 0 (by decide)), (m.pairC 28 1 32 0 (by decide))⟩⟩, ⟨(m.pairC 16 0 28 1 (by decide)), ⟨(m.pairC 8 0 28 1 (by decide)), (m.sepC 28 (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.pairC 44 1 56 0 (by decide)), (m.pairC 44 1 52 0 (by decide))⟩, ⟨(m.pairC 32 0 44 1 (by decide)), ⟨(m.pairC 28 0 44 1 (by decide)), (m.pairC 16 0 44 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 8 0 44 1 (by decide)), ⟨(m.sepC 35 (by decide)), (m.pairC 4 1 55 0 (by decide))⟩⟩, ⟨(m.pairC 4 1 7 0 (by decide)), ⟨(m.upC 3 1 [7, 11, 19] (by decide)), (m.upC 3 0 [2, 11, 19] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 3 0 [1, 11, 19] (by decide)), ⟨(m.upC 50 0 [51, 48, 34] (by decide)), (m.upC 50 0 [51, 48, 58] (by decide))⟩⟩, ⟨(m.bitC 41 0 1 (by decide)), ⟨(m.bitC 40 0 2 (by decide)), (m.upC 12 0 [13, 14] (by decide))⟩⟩⟩, ⟨⟨(m.upC 51 0 [50, 35, 19] (by decide)), ⟨(m.bitC 12 0 1 (by decide)), (m.bitC 18 0 1 (by decide))⟩⟩, ⟨(m.lowC 6 0 [7, 4, 14, 22, 38] (by decide)), ⟨(m.pairC 21 0 52 1 (by decide)), (m.pairC 16 1 55 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 7 0 47 0 (by decide)), ⟨(m.bitC 58 1 2 (by decide)), (m.bitC 30 1 2 (by decide))⟩⟩, ⟨(m.upC 55 1 [54, 53, 51] (by decide)), ⟨(m.lowC 6 0 [7, 4, 2, 22, 38] (by decide)), (m.upC 59 1 [57, 43, 27] (by decide))⟩⟩⟩, ⟨⟨(m.upC 43 1 [47, 35, 59] (by decide)), ⟨(m.lowC 17 1 [16, 19, 21, 1, 49] (by decide)), (m.upC 49 1 [48, 53, 17] (by decide))⟩⟩, ⟨(m.upC 51 1 [55, 59, 35] (by decide)), ⟨(m.sepC 51 (by decide)), (m.pairC 7 0 35 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 7 0 56 0 (by decide)), ⟨(m.pairC 7 0 52 0 (by decide)), (m.pairC 7 0 32 0 (by decide))⟩⟩, ⟨(m.pairC 7 0 16 0 (by decide)), ⟨(m.pairC 7 0 8 0 (by decide)), (m.upC 0 1 [2, 8] (by decide))⟩⟩⟩, ⟨⟨(m.upC 0 1 [1, 8] (by decide)), ⟨(m.upC 4 1 [5, 0, 12] (by decide)), (m.upC 43 1 [41, 47, 35] (by decide))⟩⟩, ⟨(m.lowC 26 0 [27, 30, 18, 10, 58] (by decide)), ⟨(m.upC 18 0 [22, 26, 50] (by decide)), (m.bitC 26 0 0 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.upC 11 0 [10, 9, 3] (by decide)), (m.upC 11 0 [10, 9, 15] (by decide))⟩, ⟨(m.upC 43 0 [42, 35, 11] (by decide)), ⟨(m.upC 1 1 [0, 3, 17] (by decide)), (m.pairC 35 0 41 0 (by decide))⟩⟩⟩, ⟨⟨(m.upC 43 0 [42, 41, 11] (by decide)), ⟨(m.upC 48 0 [49, 50] (by decide)), (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))⟩⟩, ⟨(m.upC 27 1 [25, 31, 11] (by decide)), ⟨(m.upC 15 1 [13, 31, 47] (by decide)), (m.upC 15 1 [14, 31, 47] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 4 0 21 0 (by decide)), ⟨(m.bitC 36 0 2 (by decide)), (m.bitC 17 0 0 (by decide))⟩⟩, ⟨(m.upC 30 0 [31, 26, 14] (by decide)), ⟨(m.upC 19 0 [18, 17, 23] (by decide)), (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))⟩⟩⟩, ⟨⟨(m.upC 37 0 [39, 45, 5] (by decide)), ⟨(m.upC 42 0 [40, 46, 34] (by decide)), (m.sepC 43 (by decide))⟩⟩, ⟨(m.pairC 55 0 56 1 (by decide)), ⟨(m.bitC 55 1 3 (by decide)), (m.bitC 55 1 1 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 52 1 [48, 60, 20] (by decide)), ⟨(m.upC 48 1 [52, 56] (by decide)), (m.pairC 22 0 56 1 (by decide))⟩⟩, ⟨(m.pairC 41 0 56 1 (by decide)), ⟨(m.upC 60 1 [56, 52] (by decide)), (m.upC 12 0 [14, 44] (by decide))⟩⟩⟩, ⟨⟨(m.pairC 44 0 56 1 (by decide)), ⟨(m.pairC 21 0 28 0 (by decide)), (m.pairC 25 0 28 0 (by decide))⟩⟩, ⟨(m.bitC 53 0 1 (by decide)), ⟨(m.upC 60 0 [61, 28] (by decide)), (m.pairC 28 0 56 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 28 0 52 1 (by decide)), ⟨(m.upC 28 0 [24, 12, 60] (by decide)), (m.pairC 8 0 56 1 (by decide))⟩⟩, ⟨(m.pairC 52 0 56 1 (by decide)), ⟨(m.upC 60 0 [52, 28] (by decide)), (m.sepC 56 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 32 0 56 1 (by decide)), ⟨(m.pairC 8 0 32 0 (by decide)), (m.pairC 16 0 56 1 (by decide))⟩⟩, ⟨(m.pairC 16 0 52 1 (by decide)), ⟨(m.upC 51 1 [49, 59, 35] (by decide)), (m.upC 51 1 [50, 59, 35] (by decide))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(m.pairC 35 0 56 1 (by decide)), (m.upC 33 0 [37, 41, 1] (by decide))⟩, ⟨(m.pairC 26 0 35 0 (by decide)), ⟨(m.pairC 25 0 35 0 (by decide)), (m.upC 59 1 [57, 51, 27] (by decide))⟩⟩⟩, ⟨⟨(m.upC 2 1 [3, 0, 18] (by decide)), ⟨(m.pairC 22 0 35 0 (by decide)), (m.bitC 46 1 1 (by decide))⟩⟩, ⟨(m.upC 57 1 [59, 41, 25] (by decide)), ⟨(m.bitC 33 1 0 (by decide)), (m.pairC 35 0 52 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 35 0 56 0 (by decide)), ⟨(m.pairC 32 0 35 0 (by decide)), (m.pairC 8 0 35 0 (by decide))⟩⟩, ⟨(m.upC 30 0 [31, 22, 14] (by decide)), ⟨(m.bitC 13 0 0 (by decide)), (m.pairC 16 0 35 0 (by decide))⟩⟩⟩, ⟨⟨(m.upC 39 1 [35, 47, 55] (by decide)), ⟨(m.upC 9 1 [13, 25, 41] (by decide)), (m.pairC 7 0 56 1 (by decide))⟩⟩, ⟨(m.pairC 8 1 35 0 (by decide)), ⟨(m.pairC 8 1 56 1 (by decide)), (m.pairC 8 1 28 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 8 1 16 0 (by decide)), ⟨(m.bitC 3 1 2 (by decide)), (m.pairC 16 1 35 0 (by decide))⟩⟩, ⟨(m.pairC 16 1 22 0 (by decide)), ⟨(m.pairC 16 1 41 0 (by decide)), (m.upC 0 1 [2, 16] (by decide))⟩⟩⟩, ⟨⟨(m.pairC 16 1 56 0 (by decide)), ⟨(m.pairC 16 1 52 1 (by decide)), (m.pairC 16 1 52 0 (by decide))⟩⟩, ⟨(m.pairC 16 1 32 0 (by decide)), ⟨(m.pairC 16 1 28 0 (by decide)), (m.pairC 8 0 16 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.sepC 16 (by decide)), ⟨(m.upC 60 1 [61, 28] (by decide)), (m.pairC 22 0 32 1 (by decide))⟩⟩, ⟨(m.upC 0 1 [2, 32] (by decide)), ⟨(m.pairC 32 1 56 0 (by decide)), (m.pairC 32 1 55 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 32 1 52 0 (by decide)), ⟨(m.pairC 28 0 32 1 (by decide)), (m.pairC 16 0 32 1 (by decide))⟩⟩, ⟨(m.pairC 8 0 32 1 (by decide)), ⟨(m.upC 32 1 [36, 48, 0] (by decide)), (m.sepC 32 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.pairC 44 1 56 1 (by decide)), (m.pairC 44 1 52 1 (by decide))⟩, ⟨(m.upC 63 1 [59, 55, 31] (by decide)), ⟨(m.pairC 32 0 47 0 (by decide)), (m.pairC 28 1 47 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 16 1 47 0 (by decide)), ⟨(m.pairC 16 0 47 0 (by decide)), (m.pairC 8 1 47 0 (by decide))⟩⟩, ⟨(m.pairC 8 0 47 0 (by decide)), ⟨(m.pairC 47 0 56 1 (by decide)), (m.pairC 47 0 56 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 47 0 52 0 (by decide)), ⟨(m.pairC 4 0 35 0 (by decide)), (m.upC 35 1 [43, 51, 3] (by decide))⟩⟩, ⟨(m.pairC 4 0 56 1 (by decide)), ⟨(m.pairC 4 0 56 0 (by decide)), (m.pairC 4 0 52 0 (by decide))⟩⟩⟩, ⟨⟨(m.upC 12 0 [4, 28] (by decide)), ⟨(m.upC 0 0 [4, 32] (by decide)), (m.upC 0 0 [4, 16] (by decide))⟩⟩, ⟨(m.upC 0 0 [4, 8] (by decide)), ⟨(m.pairC 4 1 56 1 (by decide)), (m.pairC 4 1 52 1 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 4 1 47 0 (by decide)), ⟨(m.upC 0 1 [4, 32] (by decide)), (m.upC 0 1 [4, 16] (by decide))⟩⟩, ⟨(m.upC 45 0 [41, 37, 61] (by decide)), ⟨(m.upC 58 0 [62, 42, 26] (by decide)), (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))⟩⟩⟩, ⟨⟨(m.upC 10 0 [14, 26, 42] (by decide)), ⟨(m.lowC 24 0 [25, 28, 16, 8, 56] (by decide)), (m.sepC 25 (by decide))⟩⟩, ⟨(m.upC 54 0 [62, 38, 22] (by decide)), ⟨(m.upC 31 0 [27, 15] (by decide)), (m.upC 31 0 [27, 23] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 24 1 2 (by decide)), ⟨(m.lowC 26 0 [27, 24, 30, 18, 58] (by decide)), (m.upC 11 1 [10, 9, 43] (by decide))⟩⟩, ⟨(m.lowC 46 1 [47, 44, 42, 38, 62] (by decide)), ⟨(m.upC 3 1 [7, 11, 35] (by decide)), (m.pairC 11 0 35 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 11 0 56 1 (by decide)), ⟨(m.upC 43 0 [42, 41, 35] (by decide)), (m.pairC 4 1 11 0 (by decide))⟩⟩, ⟨(m.pairC 11 0 52 0 (by decide)), ⟨(m.pairC 8 0 11 0 (by decide)), (m.pairC 11 0 28 0 (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.pairC 11 0 56 0 (by decide)), (m.pairC 11 0 32 0 (by decide))⟩, ⟨(m.pairC 11 0 16 0 (by decide)), ⟨(m.bitC 12 1 1 (by decide)), (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))⟩⟩⟩, ⟨⟨(m.pairC 8 1 44 1 (by decide)), ⟨(m.pairC 8 1 28 1 (by decide)), (m.bitC 31 1 4 (by decide))⟩⟩, ⟨(m.bitC 47 1 4 (by decide)), ⟨(m.pairC 26 0 32 1 (by decide)), (m.pairC 25 0 32 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 62 0 0 (by decide)), ⟨(m.bitC 1 0 0 (by decide)), (m.upC 31 0 [27, 63] (by decide))⟩⟩, ⟨(m.upC 26 1 [30, 10, 58] (by decide)), ⟨(m.bitC 20 1 3 (by decide)), (m.bitC 17 1 2 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 12 1 3 (by decide)), ⟨(m.upC 46 1 [47, 38, 62] (by decide)), (m.sepC 26 (by decide))⟩⟩, ⟨(m.bitC 10 0 0 (by decide)), ⟨(m.upC 57 1 [59, 61, 41] (by decide)), (m.pairC 19 0 32 1 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 48 1 [50, 32] (by decide)), ⟨(m.upC 48 1 [49, 32] (by decide)), (m.upC 48 1 [32, 16] (by decide))⟩⟩, ⟨(m.pairC 16 1 19 0 (by decide)), ⟨(m.bitC 33 1 1 (by decide)), (m.pairC 16 1 26 0 (by decide))⟩⟩⟩, ⟨⟨(m.lowC 22 1 [23, 20, 18, 30, 6] (by decide)), ⟨(m.upC 16 1 [24, 0, 48] (by decide)), (m.upC 16 1 [20, 0, 48] (by decide))⟩⟩, ⟨(m.upC 16 1 [18, 0, 48] (by decide)), ⟨(m.upC 48 1 [50, 16] (by decide)), (m.upC 16 1 [17, 0, 48] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 54 1 [52, 50, 62, 38, 22] (by decide)), ⟨(m.pairC 19 0 56 1 (by decide)), (m.pairC 19 0 35 0 (by decide))⟩⟩, ⟨(m.pairC 19 0 32 0 (by decide)), ⟨(m.pairC 16 0 19 0 (by decide)), (m.pairC 19 0 28 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 8 0 19 0 (by decide)), ⟨(m.pairC 19 0 52 0 (by decide)), (m.pairC 19 0 56 0 (by decide))⟩⟩, ⟨(m.pairC 4 0 19 0 (by decide)), ⟨(m.upC 51 1 [49, 35, 19] (by decide)), (m.upC 3 1 [7, 19, 35] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.pairC 19 0 47 0 (by decide)), (m.pairC 8 1 19 0 (by decide))⟩, ⟨(m.pairC 19 0 28 1 (by decide)), ⟨(m.pairC 19 0 44 1 (by decide)), (m.pairC 16 1 25 0 (by decide))⟩⟩⟩, ⟨⟨(m.upC 29 1 [31, 13, 61] (by decide)), ⟨(m.upC 48 1 [49, 16] (by decide)), (m.upC 48 1 [56, 16] (by decide))⟩⟩, ⟨(m.upC 48 1 [56, 32] (by decide)), ⟨(m.pairC 4 1 19 0 (by decide)), (m.upC 0 1 [16, 32] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 48 1 [49, 52] (by decide)), ⟨(m.upC 48 1 [52, 16] (by decide)), (m.upC 48 1 [52, 32] (by decide))⟩⟩, ⟨(m.lowC 26 0 [27, 24, 30, 10, 58] (by decide)), ⟨(m.upC 9 1 [11, 1, 41] (by decide)), (m.bitC 40 1 2 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 41 1 2 (by decide)), ⟨(m.lowC 41 1 [40, 43, 45, 57, 9] (by decide)), (m.bitC 24 0 3 (by decide))⟩⟩, ⟨(m.bitC 25 0 0 (by decide)), ⟨(m.lowC 9 1 [8, 13, 1, 25, 41] (by decide)), (m.bitC 10 1 1 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 9 1 0 (by decide)), ⟨(m.upC 26 0 [24, 18, 58] (by decide)), (m.upC 30 1 [31, 22, 62] (by decide))⟩⟩, ⟨(m.upC 9 1 [11, 13, 1] (by decide)), ⟨(m.upC 10 1 [11, 2, 26] (by decide)), (m.upC 30 0 [31, 26, 22] (by decide))⟩⟩⟩, ⟨⟨(m.upC 57 1 [59, 49, 41] (by decide)), ⟨(m.upC 7 1 [5, 3, 39] (by decide)), (m.upC 7 1 [3, 23, 39] (by decide))⟩⟩, ⟨(m.bitC 0 1 3 (by decide)), ⟨(m.upC 7 1 [5, 23, 39] (by decide)), (m.bitC 51 1 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 9 1 [11, 25, 41] (by decide)), ⟨(m.upC 31 1 [23, 63] (by decide)), (m.upC 27 0 [26, 25, 31] (by decide))⟩⟩, ⟨(m.upC 31 1 [27, 15] (by decide)), ⟨(m.upC 31 1 [23, 15] (by decide)), (m.upC 62 1 [60, 54, 46] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 55 1 [53, 51, 63, 39, 23] (by decide)), ⟨(m.lowC 55 1 [54, 51, 63, 39, 23] (by decide)), (m.upC 50 1 [48, 54, 18] (by decide))⟩⟩, ⟨(m.upC 17 1 [19, 1, 49] (by decide)), ⟨(m.upC 53 1 [55, 49, 61] (by decide)), (m.pairC 21 0 35 0 (by decide))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(m.lowC 59 1 [57, 63, 51, 43, 27] (by decide)), (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))⟩, ⟨(m.upC 49 1 [48, 53, 33] (by decide)), ⟨(m.lowC 35 1 [34, 39, 43, 51, 3] (by decide)), (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 33 1 [32, 37, 41, 49, 1] (by decide)), ⟨(m.upC 11 1 [9, 27, 43] (by decide)), (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))⟩⟩, ⟨(m.upC 50 1 [48, 54, 58] (by decide)), ⟨(m.upC 19 0 [18, 3, 51] (by decide)), (m.bitC 26 0 4 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 42 0 4 (by decide)), ⟨(m.upC 17 1 [19, 25, 49] (by decide)), (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))⟩⟩, ⟨(m.lowC 19 1 [18, 23, 27, 3, 51] (by decide)), ⟨(m.bitC 19 1 3 (by decide)), (m.bitC 55 1 2 (by decide))⟩⟩⟩, ⟨⟨(m.upC 2 1 [0, 18, 34] (by decide)), ⟨(m.lowC 34 1 [32, 38, 42, 50, 2] (by decide)), (m.upC 3 1 [1, 11, 35] (by decide))⟩⟩, ⟨(m.upC 3 1 [2, 11, 35] (by decide)), ⟨(m.lowC 7 1 [6, 5, 3, 23, 39] (by decide)), (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 17 1 [21, 1, 49] (by decide)), ⟨(m.sepC 21 (by decide)), (m.upC 34 0 [38, 50, 2] (by decide))⟩⟩, ⟨(m.upC 6 0 [2, 14, 22] (by decide)), ⟨(m.upC 11 1 [3, 27, 43] (by decide)), (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))⟩⟩⟩, ⟨⟨(m.upC 31 0 [23, 63] (by decide)), ⟨(m.upC 55 1 [54, 53, 39] (by decide)), (m.upC 22 1 [20, 30, 54] (by decide))⟩⟩, ⟨(m.upC 58 0 [62, 50, 26] (by decide)), ⟨(m.upC 57 1 [59, 61, 49] (by decide)), (m.upC 48 1 [49, 50] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 49 1 [48, 57, 17] (by decide)), ⟨(m.upC 1 1 [0, 9, 17] (by decide)), (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))⟩⟩, ⟨(m.upC 62 1 [60, 58, 54] (by decide)), ⟨(m.upC 58 1 [59, 62, 50] (by decide)), (m.upC 54 1 [55, 50, 62] (by decide))⟩⟩⟩, ⟨⟨(m.upC 62 1 [60, 58, 30] (by decide)), ⟨(m.bitC 21 1 2 (by decide)), (m.bitC 20 1 0 (by decide))⟩⟩, ⟨(m.lowC 62 1 [63, 58, 54, 46, 30] (by decide)), ⟨(m.bitC 62 1 0 (by decide)), (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.upC 18 1 [19, 22, 50] (by decide)), (m.upC 17 1 [19, 21, 49] (by decide))⟩, ⟨(m.upC 17 1 [19, 21, 1] (by decide)), ⟨(m.bitC 59 1 3 (by decide)), (m.upC 50 1 [48, 58, 18] (by decide))⟩⟩⟩, ⟨⟨(m.upC 58 1 [59, 50, 26] (by decide)), ⟨(m.upC 18 1 [22, 26, 50] (by decide)), (m.bitC 9 1 1 (by decide))⟩⟩, ⟨(m.bitC 59 1 1 (by decide)), ⟨(m.upC 46 0 [42, 38, 62] (by decide)), (m.bitC 31 1 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 18 1 0 (by decide)), ⟨(m.lowC 49 1 [51, 53, 57, 33, 17] (by decide)), (m.bitC 49 1 1 (by decide))⟩⟩, ⟨(m.upC 50 1 [48, 34, 18] (by decide)), ⟨(m.upC 3 1 [1, 11, 19] (by decide)), (m.upC 3 1 [2, 11, 19] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 55 1 [54, 53, 51, 63, 39] (by decide)), ⟨(m.pairC 22 0 25 0 (by decide)), (m.pairC 21 0 22 0 (by decide))⟩⟩, ⟨(m.bitC 17 1 1 (by decide)), ⟨(m.upC 62 1 [60, 58, 46] (by decide)), (m.pairC 25 0 44 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 12 0 [13, 4] (by decide)), ⟨(m.upC 0 0 [1, 4] (by decide)), (m.pairC 26 0 52 0 (by decide))⟩⟩, ⟨(m.pairC 25 0 52 0 (by decide)), ⟨(m.pairC 25 0 32 0 (by decide)), (m.pairC 8 0 26 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 8 0 25 0 (by decide)), ⟨(m.pairC 35 0 44 1 (by decide)), (m.pairC 25 0 26 0 (by decide))⟩⟩, ⟨(m.lowC 33 0 [32, 35, 41, 49, 1] (by decide)), ⟨(m.bitC 39 0 0 (by decide)), (m.bitC 33 0 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 37 0 [36, 39, 33, 53, 5] (by decide)), ⟨(m.upC 1 0 [0, 9, 33] (by decide)), (m.bitC 19 0 2 (by decide))⟩⟩, ⟨(m.bitC 33 0 1 (by decide)), ⟨(m.pairC 35 0 38 0 (by decide)), (m.upC 34 0 [38, 42, 50] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 5 1 [4, 7, 1, 21, 37] (by decide)), ⟨(m.lowC 19 1 [18, 17, 23, 27, 51] (by decide)), (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))⟩⟩, ⟨(m.bitC 6 0 1 (by decide)), ⟨(m.upC 17 0 [21, 1, 49] (by decide)), (m.bitC 38 0 1 (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.lowC 41 0 [40, 43, 33, 57, 9] (by decide)), (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))⟩, ⟨(m.bitC 46 0 1 (by decide)), ⟨(m.lowC 25 0 [24, 27, 29, 9, 57] (by decide)), (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 25 0 [24, 27, 17, 9, 57] (by decide)), ⟨(m.bitC 26 0 1 (by decide)), (m.bitC 51 0 3 (by decide))⟩⟩, ⟨(m.upC 35 0 [33, 39, 51] (by decide)), ⟨(m.upC 35 0 [34, 39, 51] (by decide)), (m.upC 35 0 [39, 51, 3] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 51 0 [50, 49, 55, 59, 35] (by decide)), ⟨(m.upC 60 0 [62, 56] (by decide)), (m.upC 48 0 [50, 56] (by decide))⟩⟩, ⟨(m.upC 48 0 [49, 56] (by decide)), ⟨(m.pairC 4 1 56 0 (by decide)), (m.upC 56 0 [60, 48, 24] (by decide))⟩⟩⟩, ⟨⟨(m.upC 56 0 [58, 60, 48] (by decide)), ⟨(m.upC 49 0 [48, 51, 57] (by decide)), (m.upC 49 0 [48, 51, 33] (by decide))⟩⟩, ⟨(m.lowC 42 0 [43, 40, 46, 58, 10] (by decide)), ⟨(m.lowC 51 0 [50, 55, 59, 35, 19] (by decide)), (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 49 0 [48, 51, 17] (by decide)), ⟨(m.upC 62 0 [60, 58, 46] (by decide)), (m.bitC 60 0 4 (by decide))⟩⟩, ⟨(m.bitC 12 0 4 (by decide)), ⟨(m.upC 2 0 [0, 6, 34] (by decide)), (m.upC 62 0 [60, 58, 30] (by decide))⟩⟩⟩, ⟨⟨(m.upC 50 0 [51, 48, 18] (by decide)), ⟨(m.lowC 37 0 [36, 39, 33, 45, 53] (by decide)), (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))⟩⟩, ⟨(m.upC 50 0 [51, 48, 54] (by decide)), ⟨(m.upC 34 0 [42, 50, 2] (by decide)), (m.bitC 36 0 3 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 2 0 1 (by decide)), ⟨(m.bitC 61 0 0 (by decide)), (m.bitC 12 0 3 (by decide))⟩⟩, ⟨(m.upC 41 0 [40, 33, 9] (by decide)), ⟨(m.upC 41 0 [40, 45, 9] (by decide)), (m.upC 61 0 [60, 57, 53] (by decide))⟩⟩⟩, ⟨⟨(m.upC 41 0 [40, 33, 57] (by decide)), ⟨(m.upC 41 0 [40, 57, 9] (by decide)), (m.upC 41 0 [40, 45, 57] (by decide))⟩⟩, ⟨(m.upC 34 0 [38, 42, 2] (by decide)), ⟨(m.upC 31 0 [29, 63] (by decide)), (m.upC 38 0 [34, 54, 6] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.lowC 34 0 [35, 32, 38, 50, 2] (by decide)), (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))⟩, ⟨(m.lowC 29 0 [28, 25, 21, 13, 61] (by decide)), ⟨(m.upC 37 0 [36, 45, 5] (by decide)), (m.upC 62 0 [60, 58, 54] (by decide))⟩⟩⟩, ⟨⟨(m.upC 62 0 [63, 60, 58] (by decide)), ⟨(m.upC 31 0 [30, 63] (by decide)), (m.upC 42 0 [40, 34, 58] (by decide))⟩⟩, ⟨(m.bitC 29 0 1 (by decide)), ⟨(m.bitC 34 0 0 (by decide)), (m.upC 49 0 [48, 51, 53] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 24 0 2 (by decide)), ⟨(m.lowC 17 0 [16, 19, 25, 1, 49] (by decide)), (m.upC 60 0 [56, 52] (by decide))⟩⟩, ⟨(m.pairC 19 0 21 0 (by decide)), ⟨(m.pairC 19 0 22 0 (by decide)), (m.pairC 21 0 44 0 (by decide))⟩⟩⟩, ⟨⟨(m.lowC 9 1 [8, 11, 1, 25, 41] (by decide)), ⟨(m.pairC 21 0 26 0 (by decide)), (m.bitC 21 0 2 (by decide))⟩⟩, ⟨(m.bitC 25 0 2 (by decide)), ⟨(m.upC 26 1 [24, 30, 58] (by decide)), (m.upC 54 1 [55, 62, 38] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 30 1 0 (by decide)), ⟨(m.upC 26 1 [30, 18, 58] (by decide)), (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))⟩⟩, ⟨(m.upC 34 1 [38, 50, 2] (by decide)), ⟨(m.upC 59 1 [58, 57, 43] (by decide)), (m.bitC 50 1 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 21 0 52 0 (by decide)), ⟨(m.pairC 26 0 41 0 (by decide)), (m.upC 48 0 [50, 52] (by decide))⟩⟩, ⟨(m.pairC 21 0 56 0 (by decide)), ⟨(m.pairC 16 0 21 0 (by decide)), (m.pairC 21 0 32 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 22 0 28 0 (by decide)), ⟨(m.upC 28 0 [30, 12, 60] (by decide)), (m.pairC 8 0 21 0 (by decide))⟩⟩, ⟨(m.lowC 5 1 [4, 7, 1, 13, 37] (by decide)), ⟨(m.upC 18 0 [22, 26, 2] (by decide)), (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))⟩⟩⟩, ⟨⟨(m.upC 38 1 [34, 46, 54] (by decide)), ⟨(m.sepC 33 (by decide)), (m.pairC 8 1 26 0 (by decide))⟩⟩, ⟨(m.pairC 8 1 41 0 (by decide)), ⟨(m.lowC 26 1 [27, 24, 18, 10, 58] (by decide)), (m.pairC 8 1 21 0 (by decide))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(m.upC 47 1 [46, 45, 43] (by decide)), (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))⟩, ⟨(m.upC 21 1 [20, 17, 5] (by decide)), ⟨(m.pairC 8 1 22 0 (by decide)), (m.pairC 8 1 25 0 (by decide))⟩⟩⟩, ⟨⟨(m.upC 30 0 [31, 26, 62] (by decide)), ⟨(m.upC 12 1 [14, 8] (by decide)), (m.upC 12 1 [13, 8] (by decide))⟩⟩, ⟨(m.upC 8 1 [12, 0, 24] (by decide)), ⟨(m.upC 3 1 [2, 19, 35] (by decide)), (m.upC 3 1 [1, 19, 35] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 35 1 [34, 33, 39, 51, 3] (by decide)), ⟨(m.bitC 35 1 0 (by decide)), (m.bitC 13 0 2 (by decide))⟩⟩, ⟨(m.bitC 41 0 2 (by decide)), ⟨(m.lowC 19 1 [18, 17, 23, 3, 51] (by decide)), (m.upC 43 1 [41, 35, 59] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 25 1 [24, 29, 17, 9, 57] (by decide)), ⟨(m.bitC 35 1 3 (by decide)), (m.upC 33 1 [35, 41, 1] (by decide))⟩⟩, ⟨(m.bitC 35 1 1 (by decide)), ⟨(m.upC 1 1 [0, 9, 33] (by decide)), (m.upC 57 1 [61, 49, 25] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 20 0 3 (by decide)), ⟨(m.sepC 22 (by decide)), (m.upC 45 0 [37, 61, 13] (by decide))⟩⟩, ⟨(m.upC 11 0 [9, 3, 43] (by decide)), ⟨(m.upC 38 0 [39, 36, 46] (by decide)), (m.upC 38 0 [39, 36, 34] (by decide))⟩⟩⟩, ⟨⟨(m.upC 35 0 [33, 51, 3] (by decide)), ⟨(m.upC 35 0 [34, 51, 3] (by decide)), (m.bitC 62 0 1 (by decide))⟩⟩, ⟨(m.lowC 9 1 [8, 11, 13, 1, 41] (by decide)), ⟨(m.bitC 53 0 0 (by decide)), (m.bitC 5 0 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 60 0 [61, 44] (by decide)), ⟨(m.upC 12 0 [13, 44] (by decide)), (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))⟩⟩, ⟨(m.pairC 28 0 41 0 (by decide)), ⟨(m.upC 60 0 [62, 28] (by decide)), (m.pairC 22 0 52 0 (by decide))⟩⟩⟩, ⟨⟨(m.upC 19 0 [27, 3, 51] (by decide)), ⟨(m.upC 12 1 [14, 4] (by decide)), (m.upC 0 1 [2, 4] (by decide))⟩⟩, ⟨(m.upC 0 1 [1, 4] (by decide)), ⟨(m.upC 29 0 [31, 25, 61] (by decide)), (m.upC 15 1 [11, 31, 47] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.upC 26 0 [24, 18, 10] (by decide)), (m.sepC 15 (by decide))⟩, ⟨(m.upC 50 1 [48, 58, 34] (by decide)), ⟨(m.sepC 4 (by decide)), (m.pairC 4 1 32 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 4 0 32 0 (by decide)), ⟨(m.pairC 16 0 41 0 (by decide)), (m.pairC 8 0 16 0 (by decide))⟩⟩, ⟨(m.pairC 4 1 16 0 (by decide)), ⟨(m.pairC 4 0 16 0 (by decide)), (m.upC 62 0 [60, 54, 46] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 57 0 [61, 41, 25] (by decide)), ⟨(m.upC 33 0 [37, 49, 1] (by decide)), (m.upC 61 0 [60, 57, 29] (by decide))⟩⟩, ⟨(m.upC 56 1 [58, 60, 48] (by decide)), ⟨(m.upC 56 1 [57, 60, 48] (by decide)), (m.upC 33 0 [37, 41, 49] (by decide))⟩⟩⟩, ⟨⟨(m.pairC 16 1 56 1 (by decide)), ⟨(m.pairC 22 0 44 1 (by decide)), (m.pairC 41 0 44 1 (by decide))⟩⟩, ⟨(m.lowC 9 1 [8, 11, 13, 1, 25] (by decide)), ⟨(m.pairC 21 0 44 1 (by decide)), (m.upC 12 1 [13, 44] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 44 1 [36, 60, 12] (by decide)), ⟨(m.upC 44 1 [40, 60, 12] (by decide)), (m.upC 12 1 [4, 44] (by decide))⟩⟩, ⟨(m.upC 12 1 [4, 28] (by decide)), ⟨(m.upC 31 1 [15, 63] (by decide)), (m.upC 37 0 [36, 33, 5] (by decide))⟩⟩⟩, ⟨⟨(m.upC 37 0 [36, 33, 53] (by decide)), ⟨(m.upC 37 0 [36, 33, 45] (by decide)), (m.bitC 48 0 3 (by decide))⟩⟩, ⟨(m.bitC 13 1 0 (by decide)), ⟨(m.upC 49 1 [48, 53, 57] (by decide)), (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 54 1 [50, 38, 22] (by decide)), ⟨(m.upC 25 1 [24, 17, 57] (by decide)), (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))⟩⟩, ⟨(m.upC 57 1 [59, 49, 25] (by decide)), ⟨(m.bitC 58 1 1 (by decide)), (m.bitC 26 1 1 (by decide))⟩⟩⟩, ⟨⟨(m.lowC 18 0 [19, 16, 22, 2, 50] (by decide)), ⟨(m.upC 0 1 [8, 32] (by decide)), (m.upC 0 1 [8, 16] (by decide))⟩⟩, ⟨(m.pairC 4 1 44 1 (by decide)), ⟨(m.bitC 19 1 1 (by decide)), (m.upC 26 1 [24, 30, 18] (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.pairC 4 1 32 1 (by decide)), (m.pairC 28 1 52 1 (by decide))⟩, ⟨(m.pairC 4 1 28 1 (by decide)), ⟨(m.pairC 4 1 52 0 (by decide)), (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))⟩⟩⟩, ⟨⟨(m.upC 47 1 [43, 39, 15] (by decide)), ⟨(m.upC 29 0 [31, 13, 61] (by decide)), (m.bitC 43 1 3 (by decide))⟩⟩, ⟨(m.bitC 43 1 0 (by decide)), ⟨(m.lowC 43 1 [42, 41, 47, 35, 11] (by decide)), (m.sepC 41 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 8 1 [12, 0, 40] (by decide)), ⟨(m.pairC 16 0 22 0 (by decide)), (m.pairC 16 0 26 0 (by decide))⟩⟩, ⟨(m.pairC 16 0 25 0 (by decide)), ⟨(m.upC 27 1 [25, 31, 19] (by decide)), (m.pairC 4 1 16 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 32 1 56 1 (by decide)), ⟨(m.lowC 25 1 [24, 27, 17, 9, 57] (by decide)), (m.bitC 25 1 2 (by decide))⟩⟩, ⟨(m.bitC 37 0 4 (by decide)), ⟨(m.bitC 21 0 4 (by decide)), (m.bitC 61 1 2 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 13 1 2 (by decide)), ⟨(m.bitC 5 1 2 (by decide)), (m.bitC 46 1 2 (by decide))⟩⟩, ⟨(m.bitC 10 1 2 (by decide)), ⟨(m.upC 30 1 [31, 26, 62] (by decide)), (m.upC 55 1 [53, 39, 23] (by decide))⟩⟩⟩, ⟨⟨(m.upC 41 1 [45, 57, 9] (by decide)), ⟨(m.upC 18 1 [19, 22, 26] (by decide)), (m.bitC 9 1 2 (by decide))⟩⟩, ⟨(m.upC 12 1 [13, 28] (by decide)), ⟨(m.upC 12 1 [14, 44] (by decide)), (m.upC 12 1 [14, 28] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 7 1 [3, 15, 39] (by decide)), ⟨(m.upC 11 0 [9, 3, 27] (by decide)), (m.upC 47 1 [43, 39, 63] (by decide))⟩⟩, ⟨(m.pinC 31 0 (by decide)), ⟨(m.upC 11 1 [10, 27, 43] (by decide)), (m.pairC 35 0 59 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 41 0 59 0 (by decide)), ⟨(m.pairC 47 0 59 0 (by decide)), (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))⟩⟩, ⟨(m.pairC 55 0 59 0 (by decide)), ⟨(m.lowC 18 1 [19, 16, 26, 2, 50] (by decide)), (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.lowC 58 1 [59, 56, 62, 50, 42] (by decide)), (m.pairC 7 0 59 0 (by decide))⟩, ⟨(m.pairC 56 1 59 0 (by decide)), ⟨(m.pairC 19 0 59 0 (by decide)), (m.pairC 28 1 56 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 38 0 59 0 (by decide)), ⟨(m.upC 54 0 [50, 62, 38] (by decide)), (m.upC 9 0 [13, 25, 41] (by decide))⟩⟩, ⟨(m.pairC 26 0 59 0 (by decide)), ⟨(m.pairC 25 0 59 0 (by decide)), (m.pairC 56 0 59 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 52 0 59 0 (by decide)), ⟨(m.pairC 32 0 59 0 (by decide)), (m.pairC 44 0 59 0 (by decide))⟩⟩, ⟨(m.pairC 28 0 59 0 (by decide)), ⟨(m.pairC 8 0 59 0 (by decide)), (m.pairC 4 0 59 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 16 0 59 0 (by decide)), ⟨(m.bitC 3 0 0 (by decide)), (m.pairC 28 1 59 0 (by decide))⟩⟩, ⟨(m.pairC 44 1 59 0 (by decide)), ⟨(m.pairC 8 1 59 0 (by decide)), (m.pairC 26 0 28 1 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 12 1 [8, 28] (by decide)), ⟨(m.pairC 11 0 59 0 (by decide)), (m.pairC 21 0 59 0 (by decide))⟩⟩, ⟨(m.lowC 43 1 [42, 41, 35, 59, 11] (by decide)), ⟨(m.bitC 43 1 2 (by decide)), (m.pairC 16 1 59 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 32 1 59 0 (by decide)), ⟨(m.bitC 51 1 2 (by decide)), (m.pairC 52 1 59 0 (by decide))⟩⟩, ⟨(m.bitC 45 0 3 (by decide)), ⟨(m.bitC 21 0 3 (by decide)), (m.pairC 4 1 59 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 3 0 [2, 1, 7, 19, 35] (by decide)), ⟨(m.upC 1 0 [0, 3, 17] (by decide)), (m.pairC 22 0 59 0 (by decide))⟩⟩, ⟨(m.upC 13 0 [12, 9, 29] (by decide)), ⟨(m.upC 42 0 [46, 34, 58] (by decide)), (m.upC 57 1 [61, 49, 41] (by decide))⟩⟩⟩, ⟨⟨(m.upC 2 0 [3, 0, 18] (by decide)), ⟨(m.upC 2 0 [3, 0, 6] (by decide)), (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))⟩⟩, ⟨(m.lowC 27 1 [26, 25, 19, 11, 59] (by decide)), ⟨(m.upC 1 1 [0, 17, 33] (by decide)), (m.bitC 27 1 2 (by decide))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, (m.pairC 47 0 55 0 (by decide))⟩

set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog :=
  (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x34100e0809ca063f0f81060080b0405c20b8102a887f8432a20b4104a880d04063502eb81758740206071f11078880c0c3c220411042880b9e1682005107f087e4405cd031b80c0808da060700910f8883c4406050317838882e0206271d0101b0805441201030f8d2881f84002203410f2882d0400a2030b87f087e44000e03078ec882d8206071d010f088104433c2085105a087a8400a21ae107f0839440ca21f9104808001c34a21d9105288094438a20c50817fc1144158102eb820882144168200510d7083f843f2202ea817dc1f041f2102f7812180f8205e70e8103c886e44060102ef85c882b0205d709010173c001c05c70391016fc76441ac102db8740836440b22030080e5c0a4405ae008f00e540b5e39020c8102408037a025f1ac100978058a05a7007b015540b3e3322018e8157c3a04055e099100c887a4405220e910165c1884058f1a41007740abe055e02c3804780afe11221c810d20832040d220481004b8037a05771cc10d4882a44364102af8e6080abc056f1a91054880a44056700330d9040abe05361cc10148801ec0556028f8e4880a3a055701a70ec040a1e342202870c4040a9e0d021961064886242054704910c4840a7e1e02008a814dc0a2c052502978d2082244011d029381c087d82051f002f0fb040a2e084205c10143c690411020891004080a0e011e1b00813fc024c0841027b804887c441e221e1102088678416821ea10688817843d820740813bc0044046e07e10480409ce0022026f812082e0204d70f810d7086704168209c102088070438220267860882e020017000b02b04098e09c21d80812fc76043e820f0107108010a04b71d010f8883c4438221e110c5081684120202530d7081c4436220b4105884095e06220b808129c74041f0218a10e88802ca049f0b410d704029e082219e105a087a841a2205e100534030e09c200c28125c144407c10247804183102043f1be103f0816843222021f01f04090e3d420810811fc2404047707e102d080042046f0dc10119c2444022101e38e80806041a8201b300f180442045f0a110480408ae184204210d20875040c220e110ec04089e348204208111c0f843c22021f80e782042043709610d8083844148202178d2081842042701730d084083e3422042100b586c82041718a1050882282040f1d01020882b84168209c10d7081b8403ae090080c1c08440305019f8e8083e0439c21c1106e0816841822090100cd86704134209c10e208067a04071d0102088678415c20b410f508270435c2081103708076c016e001080ffc048c1702034100fdc2d043fc101f78f00807ce1c0202008081c040c398101ef810080d0403d70b4107f04079e15c209c103704078e0fc200b680efc074c33c101db82d086f8417c203e080ebc37043bc20de080e9c7a840bc101cf8f5086782039700cb006f4071e1d02196104f086c04148201c38d20806fe02c21e6100ddc198434c101a78e0083004034e0ce1027086c04148200810d20822040c82188102e08000c3642016b0c708037c000101b78290806ce03020d4104d0406be03c21ee080b5c05ac398101a78e0083004034e01ab80c580002034f018b06008638401e501a3829083b82033f01c105c04066e3a020341037082d0413821ae10570824041b82017f81708738203071c0106008060c02fe01978e608062c19c204e10d80802041102188102e08000c0327026100c7c31843641018b84708057a030f0073004b4060e38020c0100b3805fe31c2000100bdc6c0402ef0a4100b9c690402df0641007b4059e00f6016680b5c318404c101678ec08000c36020701004083c04110200a102e08238402c70a21007087d8202bf013707b04056e0ec21b2080abc038c3b8101538db082d82029f036100a5c75841ac101478f0081582028706810e608658412c21b010520802043482088100b0879841cc2188102e0819840006013f8d308298404c21c6103608318408c2013b843086c82026f00230050404ce00c202a08097c68840142012b878081c02024f1c01009387e841f4207a08093c700402821ba105d080e8202471d0107c0826843b420da102d0837040165011f8cd0826840342011b8f5083a82022f06a10d504044e1242010f806b8048202171cc105208041e34820aa10081c1b04054100ff82108024c3b0100fb86108033e3b8205c1078082204014200810067403de0d021ca1065080a0201e700630077c190401bd00eb82508688201bf00df03404039e314208a08071c3c04014100df8f9083c84050100db839086c8201af00230f104030e005e0c208069c3a040d020c01059080c843a4200d306908148432421c21061081084104205c10d208008411021d4107e0802043b021a2101108030a01a70921009083084017e1e208067c288404421a208065c19041c421a410780829040c421f410d108288404421d808063c70841842042104108690400421d410fe083f043b0207c10de08030e178203c0805fc3c043b8100bb80338010a016f0dc10480400be005e05c08059c2404170200af8ce082704038100ab803d87602014f1ec107604028e0d821cc0804fc6b041581009b816082402012f06810e6083304098218c08049c69043a81008f874082304018203008045c7d040095008787a081d0201071b41003fc2d040681007b80318750200ef0d4102a0401ce32820c810037c25043601006b8300805043c820e4101004019e0c8200638d208017e14821b00802dc090438820052802bc3104088208408029c18041f02004f0100801043f020b808027c3e040f021b8105c04012e07021d808023c18041b02058101004010e0d02198104c080a02007f01810f40400ee1d0206810d4082a0406020281001bc7204190204808019c6204005f08810015c0204360100278f808008e1e0207010d804007e16020300800dc74040c021c010680814043202001784808004e0402000f80808002e3c020e008003c180418021a0105008080200071c010600810041002) (ReplayFast.packedGroup 6 0x8b06f84120e1d0203f105c882b4435821df106f8817c433e21ef104f8411fe03e2047b8f7883bc208ef04530510411ce3fc201c105a082704068219c101cb411be0f8206f08235c1a043b021f4107808388408cf1af101404118e15a218b081cbc74041202031301cb4117e15a20db0822dc10dc34820a4103108115e056204538110862c2089f04a10c584112e3f2200510f284111e0682044385a082bc2087f00510fc8410ee172218b0821bc3a040d020891032080c0405e202808219c6584080d042f8e78833c409e21ec08215c3e0438020b810c7887f84168208f08213c7c441e821e108211c74040c0200f10fb88047c36220f7103b886dc416e1041f84b883b840837052106a0807fa082f0c0100b880dc406bd00b78e8081684016d01ff80ff83e0208270601016fc75c4081e02010e2880b7a081f1d0107988358416c20d710db082402081705710cb84101e116218b08201c300412e201a300d940d7e1802035f00b840ffe3e221e110e7083d043ce2025281fdc6c8407b703bf01ed4039e1ce20671007340fde1ce20671045040fce076e090081f7c3c043e81027f8e60869c400c21d81013f8308201cf1d010d70829c412020911007340fae3c02010081f3c760407c71f4101efc3c0407b70e21006f4007e1d020271000f862c207af0fb1006f819041c4204810d2083c04190206210d0887d0439021b210ec08023c19c20f60801fc034438e21ce081b7c3e0401221f11078880ddc04f600a70570831c408e209c101b781b8417021c41001f40f4e37c207e101f04092e37c207e1012540f2e049e090081b7c74043fc201c105a082704068219c1001f824441201035f860080d7c10e2007101b783d440ea21b5104a882d44074e03770d6880edc04ee0341075082d043d420fe1072887f841022065101e580eec3f620b0101e78037a0277013b0ec040f3e3a020e810710812041e020c810fa087204063f1d81018087b4433a20007048086f840fc203b101f040eee1d62000307d880eec063e07b1001086ec43161031f8e8083e04180206b102d887844322200d1066880f440aa203ab0d2087504176206410ec087b4410c2000702e880c3c063e0b810480874440762034e81ddc3e041802008f00608224413a21a410780806c43d621a110fa0876c40d620db10ec0816c4156219b10c888634410c20b810d9087444077503cb834082b44136203cb00478030411221a4100d887ac41d6206b10d5882ac2079700df01e3c0ebc0c8103c3815886c84014203bf8780872c207770cb1025840ede1f021ae10ce082d041382034100e080ece00220111012087104170103af8d2080eae148218b081d3c104415c20b4104e086b840dc2027681b7c0dbc074700df01cfc190401d61a4104608017a073708b1056040e5e0fc20010816bc0b5c011d00eb87408190409021a41064082904390203010047803aa06df00df0710812041e020c810fa0872043b02008f01488069a068f00630ea080a440555017f8068805fa06bf1d0107c08300406be0347005887cc41e620b610ea8813443f220b410f508014435c20e510ff0820440ca208510f2880ddc35a2027701b780e3c120219d101c380c3c1702034302a8865440086039384a880c6c16a1038f87c086f8406ae0511039882e04086203e0813bc740418020f5103a886d4412a2027705a840dbe3a020f8101bf80dbc0717090101ab82e0206ff0f810ce880e1c06fe0b8106088644414a218a1062840e1e070e0e8081bbc7c441e221e1081a3c74041d020f81060080c0c00fe030b0d6880d9c068e03770199c67443662033305c080dfc070f064107108120434820f010640829043e821c810ec080c0403a20383858082b0206671d0107c082cc438020c0100a0830443c2219110e6880cc419a218a10e98834c40a620d610ea88134432621f9105a087a843c02005107f0824c41ca201310f188194403420e31031887944000e1a310628828c404621c310618810c410620de1001887f441fa207d10cd040dfe1d0206810de880a0417a2037f0d20822443a8203010ec08000c160201d1019940dfe0d22037b80018630206ef1d0107c081a0406de037385c086f4406ae09010080878041c0200070f68876043a821f410d2083c040d220e2101408000c17a218c081b7c300418221e110c888034407a20551006f80dae3ba20e21001083c041ba21f410139c760410c205d081a3c3a041f020c0101a380d8e06c60b81060880c3c3c22064107108034434820f0102a8829043e8219510ec08254403a21b01056080bcc16020b5101808060433a2027281b3c18040ac2032701a540d8e0c020f8104e8872041e020c810fa0812043b02030f0f6882e040016020081a3c30040686035702a88654412a2034701b180b9e05ce0b5081b1c010c04bf064107108120434820f010640829043e821c810ec080bcc03a21b0081a3c740418020347048082d4402021e0107008001c3da2025e81afc30041da206d1018186b4415a2007f019f40d6e3b2202d106b040d5e37c21a510f088644439a20cd10e8882d843aa204d101a9c2d043d420e51032880d3e18a20a508185c104410a202eb05a08014434a2030a81a5c74043fc2056100e082d043c0209c10ea8838043382000704808764434a20b608193c0c9c3c021d9100f940b9e030202e68187c1a04180218d1060880a043c2208d1006881542068f1d01060080d1c16821ae107f082404000e1a5101878764403020b6104a887e4432a2005102a882144068503478600810440682034302a88654412a201810e2080442068700d10fa88738200ff1d01060083d440ea21b5104a882d4405ce030f003f40cfe01be033b832080cde34820a410560401fe04e609010e2086b8400fe01108173c08dc068202e70f2840cce3182032f8ca08320412820ac08195c7a8406a103278ff08158416821e010ea8838041ac20391000340c8e32c20ac105208690402c21e6103308354204e71d0107c080c3c12021ae10ce082d041382)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x109068083fc40a02190103f886224000204cb0464810ec011204c3074080604000604eb0ea4821840c921af1026d819043ba20e210d20800841e021c89052083b243d620ac90ed886e241c9219b100a483524086504eb874083e0438021af1026d819043ba20e210f64812043482002107808220419021c890520818841d921a110fe486b2415920dd10164876c41f921c810dc486c8409d603d105a4862c409e604df027180c0400ae0b010e2080c5c3f1104e387408052409c500578e8083a0439821c01018087924379207c9048086b8418c20bc905a08015c0682020902908268209bf0e8107c087304380219d105248244406020e49058086f240f921f8903888318417920b81002b808240a4209a1012380d0404920b410708829c412521c49045080d841c1104f387408730438021fe100e082d04138203410ce0813cc33a20911018082684379207c902908082418c20bc90ca4804a209e71d0107408700408e6090107048792411c2030107a483d8208770003021d8752409e504c382598130a08b7047305c04132e051204ca8279c70043c5204db0304819043ba20e2102408690400420f010640829041d921eb10e1487d043b621c810dc48760407a204f305a4866c408be1f89071481c4408b608c901448019a08b70e8107c082cc4380201810c58812840602003b0ce883d2418520349022d818a41c1200310239868a417021ea106a08062412920a290ec4412de3a020e8107c08730438020c01025b808a43fe204c90c84824241a020ff10280864040fe218c90c448000409960f510144812cc119204df0001810ec3a9204db0320877441c421ec902408690400420f0104408320414820ec903648108438521f410e648720437121d81027983b44169218b102508088435820ad10180800ec3f1219d107a481d241852045b0da4801841c121e090e84811cc079204290ca482e04003602090414800a40a420246821dc136c0c820e210d2083c0414821a110fa086c8408761d80826fc7b44011204db0740818040d021cc10e00819043ba20e210f64812043482002107808220419021c89052083b243d621a110fe48108415920dd10164876c41f921c810dc48000c0f1204eb0cd8862c43f6204df0ea4866440c920e4900a4810cc1a9205490e848652404120d4102908268403de011e826fc6c8409de0e81030087304380204330fc4879240f921bc905e48318409be00570e20808240a4204d304d0807be3b9201ee826fc18041f021cc10e0082f2418c20761002b87824041203c9029082e0409a605610ee4807da02370dc90e604015e0f8205c88269c7404023e19a1048880f2c339104b78e0083004096e09c900e48642401ee0d090033412de0d021c010600812dc09a60f51026d819043ba20e210f64812043482002107808220419021c890520818841d921eb103648684408421ac905648374405921f410ed88732439021b89000180f440f1202bb002b833241a1207f0802bc3a041f021cc10e008139c05120d09026482424021205010c648622411920057008d8022409d619b105a48137c3a921991032481d241c9219d100a4810cc1a9200c902a487d243a121e090470865241c1202090239835040a420b8104d0870c406560ea0826fc6c84349218b10fd88137c09c704ef02194137e38021e4905808137c09c5011b8ec0813cc1d020f810e0082d2431621fb102508088415a20b910180800ec3f1219d107a481d2409e202b10da4838243c120473004882e0439e20d41012081784023609a0802bc710400ae1d810231870043f12043b027982d24031204f10c58870043f6204a10110800ec0e9203490da48782401221cf104a48110a09e70e8106248111e089e0300802bc7004011204eb0cd882d24031218b10e60870043f6200570580800ec069204ef0ea4866441a9205490e848652404120949029087624088e01b28277c3ec4364100578e8083a0438021961045887e2402921e490278839240c921b210d24873c4071205e105a087a8435c21b410750824041342011105248015c062602490704871241c2104eb874087304189208610c5880c0416020449042481b04009104e78e00830043fe20000826fc740409be0f808271c7e2409e21cf0826fc0e240bc20b410f5086b843fc20ea1048082e041222024104d04135e13620f888269c134c09ad04db8e008119c3fe218888233c119c0d0104d78033812aa04670313011980e5a09a71c01026586224111201868267c0c4c022104cb83408019c050207890263c009c371104b7824f812cc096e04c38033812fe0d021c010140803dc171206088221c0e2408861d88825dc730439220d890130412de380218890f848162209671c010684814240c11049f8e008300400021f0905a84120e0d021cc102d88662409060cc1024f8262402f502478e2080624048e09a08195c0cac362104af815087422093f0681024f869040c820466824fc658414821e890c5883a240d1104838241869040c820003024f812ae38020c010c70803dc000104a78d4482a22093f0681024f8119a0947028906a84127e0d021cc10e008130431120d09024bc01cc318104838e008300439120a410310806c434220421034883224091204830c448638411120d09004b4120e1d021c0106008120c0112049b024b8000439421f09007b87744090200210640868241e121c810001811ac19c21b010c5881d4407e2030103848202208d7046b0d904126e36120b0902194125e092e046b05f8817c43602030906f84125e3a020e8103408700408d618b10fd880fc417e21b210670866441ec21b010e8483d441a1205090c8482424021205010f04838240c121af10140877440902002106408682439020301050486744101202090e04830240a42040904d080d041d420b410f5086b841022031301f082402092708090180411ae31620e810cb080fc4001208b08241c700418021ff107f881fc40002048302354123e37e20a208241c2fc4090618b08245c67c4090f) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x57a80b9c0504003203a08109c0f840a7702430268413de38020141027b812dc1c821ba10ff48222412c20fe9029d8163c024e03a10109805cc0351021380a0872a40fd219e90df4819240425058f80a087aa40b5201a90cf4819240a9d053b80a0865840a76059f81d4876a4024e0be901f4817a43bd2059f0d208184401d201610f30819840b1d05a387c086b8433820b4104e0810440382034302cdc109c1701058f80a08163c0352013f0cf48155c035f1a6100d7829820b3f042102cf8098204af1d0107c086b843fc2025704804167e02820a0906548167c3ae2059a82cfc05040ade059b82a7806a20adf052102b78088e1bd20c710f388088a0adf019b02b7414ee0282053b00d48164c19c2058700774165e3a0200b7048081f841bc105938cb08083c348206110074805843cc2066102c7c298403c2058b87088698404e21ee080b9c05cc19c2016f02c3c69040c4208e107b0414ee0282053b0430819240bd219e9009f8160e3fe203a08109c1d8404261b2080c9c046c3181053b80a0814ec0742017380b98083a0a771cc10eb8814ec34821a1102108064a0a770e8103408050432c208910308803a402c21e610330815ec0bd2055f0cf4814ec0aff0e8102ab80c020af719510530412de099604b702b1415be3a020f810103815ba0aef194902b9c144c1841056f80eb80d0c084e00b2826fc3a0432c2030104488690439121a11026f822c20ad71cc100408159e1102188102e08064a0ac71c010c80823240512096102b14152e0cc20a610d308718408c101c78340865843602021b05208071c0a95013f8eb88157a0ac706810e608658417e205630d808290401021a410440805843cc20e610c40817040cc2013e82b1c1a04380219610ed4833a4024e04e906d487e241692054f0704875c40abe034902b18384435d2054b074087304380219610e44829040d92042106b48308404c208b10ca48792407e21bc9010481ea40a421969010380ddc3c110563874081a0432c206110d64827a403d21a41001083c0411021c89052087ba41dd206e906b4819841162053b8530869840292053a82afc00fc0ab70411042882d0400a21ae107f087e44082505578d74838420aa706810cb0803a402c21e6103308298434c20ae90f704153e0d0219610470830840456042101388152e348200e900b0879840a2f06610d30829840a771c610f704132e380204b700a1c23240512096105f88050c3b5201270f54816a41c120349047087124045504b78684814fe1f4200f280a1c70041192028900a1413de3802014101748060409ee19010dd082fc4042f0217029f4067e36421a410d084085e3802049300938120c0f4104938e00814cc09d708e10704414fe1d0206810e00865840a7e1ce902708664409d603a906748049c09d21fa106d4814cc16920e0907b08188400d200a10c74839a434820021078082204190208910474819a401d20641053483ea43ed20f69038081da404d2054302498080c0ad206890de8831a40f121b6906f882da410121ef101a480c043c121c710f24809ac08750203834080da43ad20df08249c700432c21e690504835a4041208b10290879240a6d0543874081a043802054301b880d243c121ef104f8831a40ad207090d5887d2432d2096900b48124a09d71c01027583a040d021cc10e00814cc1c1201a707b0879a40c4200690050839a4348200210780832043f5206690d34829a41f8207010e58809a431621b2100ad813bc3f620bc90f04871a43f12043301b887c441e221bc903e4804a4041209f102908080c18d21c11023480f4410d1053f8e60870040a7e02170ea48218419c2064905a480d24090607a10299816a401a21c7107048130c1ec204f30310801a4014200b70d20800841e021ae10fd483ea43b820b4103a48742408220a0903d487044041205b1029087d24033e1e088241c2ea4090604b70dd48132a042f1c01010b838240a6604eb83d082ea409060ba90275812da042f1cc1010b809c40a8f05470d20814ea0a8f0e810e608224406020547051086f24316200810440862040b82051682a3c02841e02044282a1c70040b5207a105d48136a0a771a1102108145a0a7f1c0101d4876a4024e0da9029982d241c12053f02d480d243892021787b083844042e0620829fc3e043802053f0d20818841ec209290e2480d241a821c710261814ec03c5053f874083e04380208910308835041c2209290e24809c4069203010e38879240986043b029dc06cc33820241029082704081601c104a482e020887051b0e60413de02820889027b8049c1f420e410295814cc088601a8829bc066c036504438cd48037c0c821a410310810841ec204e10610413de39820141027b8110c3fe203a10295814cc035200df0320869040c421a11021083d8409c20ce1028b414ce3a0206010297c75c43d5203b701cb80d041d421e51037082d043d42005104e083f84135201a10fc882b8409f602008295c1804028219490470832a403520d410290875c43d5209a101a0879441682005107f087e440a4f020107988148e09520b60828fc14441d51051b8e58877040a2f1b21063087422081706a90d5487a8400a20aa901548102a0a2702c702104103e3952040e8287c050432920ca90eb0812a43151050b80c487d44115200a90f3881ca20a0f0f8101708292401521f29079481ca403120f4105c0413ee1e620d6105b086d843e621b290db8824041a6204fa8281c740400af0f8100bf80d0c01a200570480413fe3ac20900827dc3e0439c219110f8882ca4048203290cd0413de02820e410221c342401e5032b81638290209a71d0100f7c24440a821d310e9487384062f1cd106b04015e3c2204e3869482e0209bf05290d9040e5e046e03968279c0edc002207e1021d4130e0dc2019b04e08168415c21ce080f3c740436621e7101cb8079c3c21043b8e808066c046e09008267c74043fc201c105a082704068219c10480808dc122204cf0c944132e38020c010264864241212) (ReplayFast.packedGroup 6 0x6ab8e008258409c208c900c08078c0926043b075083a440fc21e71063887a8401b2081101f04055e38021f5900cc816a402ae0fa10274836a4169203490fc4823843892022b04b08142c1191015787408700402820a990dd0867a417d203e90470871240bd21de9028587fa412c20c2100ab810843cb21a4102a54142e3a02060100c080edc1a8201e301a083a840dc20b410f50827041fc20d1107ac87f840bc20ae101008141c0eb2090103f08142c3ce201ff0388810ba02af0c2100ab83a420d3f0697034dc1a6c3322069f0353c023c112206a38d208108411c20c20834fc700402820a9902b986e820d371c0100a08199c1532069b0dd0415ce11c20572834dc23840a261f6101638197a0ccf196100478030411221a41033341a5e1d021c0100a08658406b20e0900d483064030202bf016d864a40aa600ef0349c690439120a41033d81a3e158204510458419ee342204ee82a9c21840c921b59027982d620cdf01410e4c816fc030203b7014880d6403521c0102f98173c3a0206010148838643ab201e301a083a8416821ea107f0820440402066f0125c6744120203b10125413ce01a21c710261813ca0c171c0100a0835640c16000302a980a6439320499033d831643fd208c90347819be058e066e8347c67441b221a19034587ec4067d068b83458106408b1068b8e80808641c32015902eb8240434a203d3029d815620cdf0e81002c82904158204510337419ee38020961033d81a1e0c861888833dc3a040376067b0341c11440ca60059052082b0414b2067f8cac805ca0cf7054b0d20801640cdf09590fcc4194e34821b9903088155c02dd01bb8740865840b320799070886b2403d20021044087ba40dd201ba82a9c050432c2055303298258433220c590ff483e840cde062386c880b6c0b22063b04488690439120a410311419be1d021a190f54819bc0ce7063b0d90819cc348200590520819de05fe1f988339c3a04398208910fe08056c060204ef03e082f2418c201590f248796408a20e59032c82b0406ee1bb10103800840a420fc102e4869620c770e810d08818ec3101066f874080524058e066b8cb08199e39120a410d088188e0c460ac08317c3ec4116106538740805040ca605178ed48049c1f420be905d087aa415321fe902f4804fc33d2051702ab4194e0ca6064300a0818bc0cc7056b0ff4418be1d0201410ff8815fe0afe03a10f54818bc0a2f1a41002c82964029202588317c05040aae05a70cf48157c0bd1057f8740815fc04c2042102e0869041102062f02a5415fe1d02057f028b8197e398206478d088063a02df0b9907084194e0282086103248190c0ca61fe90cf4817a43952013f01d0805bc34820e810cb0801640c8e0149007b8196e3ba20e21001083c041e121d9906cc8195e0cc201ae8323c3a0438b207990325803da0ca7065303234190e0c860c588323c191c08b20859009f800dc343106538e5487aa40c3202bf016d4191e1d02064702a58690400b200370fcc8193e0f3200df0325c65843ba20e21001083c043b320d9900dd4152e1d0219610448805843cc2054a8323c3a0408a2033e8321c1a04398204c107cc8025c14c206910d20879820c570a610d30807840f321ee082a5c0c040cc207990d30400de05b60037007b4154e380201410c4486e841192096102a94145e34821b990308818fc1c22014905cc4155e0d0219610308803a402c21e6102ab8145a0aa70e810e00818cc07521da90093813a41b521ea90fc482d240ade02090ca4830840456042102cc869040aa5063383408700432c2063301a4872a40ad608610d3882d24027e07a1016d80e6413a2002107808766405920d9902a5415ae1d02056b0560811440c56063f8740822440c22030102cc838420c771a4104408224401020637817f80c020c67064902bf418be010202fe82bfc3a040ad60ac10228815fc0c571a410313415fe1122061102bf4189e32c21c890d088188e09de08b08305c18043802014100c080edc0b6e0127011980d041d421e5105a087a8400a20fe10ccc80c6413321f9101008103c1e620603014c806640fd20bf103058187e374207a10f048137c0691060b83058183c0c3d04df83248364405b6059104488137c066d061f815f80b6c3d320e9902898186e32920617850487d820c171d0100a082a640a260d4103058184e0492060f02b8832a416321949034c875843ec209010d4c8147a0c1f1d010ee4812a431520ea90eb0814441201060b8e80805041842026102bb8181e0a1e1a990654824041bd2051e8301c740416c21b6102ffc053c120105fb8e008050409ee05af8c4482a6411120d0907d08061a09ef04f7014c872641932049902d7817de0b7605cb02fb816dc003205c682fbc70040b560d0902f9c0a441c1105cb8e00805040b961ba107f487fa20b971c01068480a24119105c78e008050407420d0903d0416ee380201410c80834241c8105af82d78092412c205bb02f1870040b8e05b282ddc179c0b6605bb0d808290434820641000c8700401be07a082f3c18040bce0b3082d7c1804166205af02e5817be313205e7844c802643e320f1900c08179c0bd70211038c8346436320d41010c82c6406320aa905a087a84068206a901194179e3a3204d302f1c0a441a3104d38e00805043ae203b701cb80d043ca206e105a080144138205190da087f8432321f9105708140c09a605df848c8150402321c410f0c4172e0c0205b302e58176e0b9e0419000c838640c321a19050c8086403020d4102eb80c4c022203410f2882d0400a20fe10fc88103c040105d783008174e35c2010105a0878043aa20e01010083cc43e621c1882e7c00640522192882e5c70040b7605c781488170e01e60e0882dfc0a44183105bb8e00816dc01e608c882dbc06040a6505b380a087fa40302001901d0814cc0b5505af8e0080504038e0e410dd0805cc0b5604190cf4804fc0bd205a70d208108410320c2082d3c65840b4d05ab80a080a44035105a780b0879840cc2)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1fe1027c815840e6e0b410f50878041b821d51020880e2431f20e01075c865e439c2017f0298834c43a621ec106f0804440a4201b90f5c86ae411f200f9035c87de41ac205fb027b81e4e0402003107bc868c209ef1c0100a087ce40a7204f683bfc70040282077f03bc86de43e720b79029c80de432020e41078c81b8c1a321d7103958166c0a421d7903c7c1c6c12c2057683b3c1d9c3a01072b8ca4875e40a42059a83b3c6b840632076384808170e3ac21de1058c41dfe1d02014103bf81ccc01f618b902e181d8c034f08b9005c83ce40e721b39014882384034d076383b1864e411c2076683b1c3a04028208e103b181cac0dff1d3904bc824e4052201a780d38057c348200c30ea087604019f03810067403ee1f0200110088809041702025703ec82d0408221ce083bfc70040ee618b90eb8802dc1af205790d7081aa402020b410f508780416220aa90cbc81dfc0ec600fb0d1c82ce4027203590704870e40db60513037f403ee1d020f810598805040ebe072b03c5c74e432720979049c80a44034e015f0d20824a401861d410ec081e2c01f5075f874083e0416620141045c83ce40e721b3901488069c02be1a4104948030c3a821d8103af81e2e049201790f3c839e4070200310fb082ee43b820b81078081c441e8206790d88869e413e1072b8e00805040e560767036d81e1c15321ba101488144c07c600e38fb08038c3b0107878145801ec0f07004b0fb041dfe11c205c2812dc096c38221c3101294170e02820b39009c8170c035107738e80818041f02074b02cd809040a420a7900dc87ae404f20b8103b98104433c20b410f5086b8414e20fe106888666406320af10098871e4133205e1063c811e412020571016081ddc0ef70201043c8228400f20b1883bbc2cc40d721cf10d5c83c443d821fb907dc83aa40f721bb9001882ee407721d8883b9c74040c020f810e7080ffc0edf02c104dc82404081606a90d5487a8400a21db9055480aa41b720571041c816e20b370f8106f08081c1572059a82fdc238432920c388305c182c0bf5076b8cb080e6a0ecf1c0100a081fc4055e06388395c05040e561e3883b1c7004028200b9069c83fc41c7202af051c41d7e02821b39059c80a4401f5075b8e8083e04068206e105a08270435c21fe10570802dc0de507538e70834c40ea5075781ad808020ea70d6103a3c76440e8d074f8cdc80c1a0e971d01030081d0e0e860411042882d0400a21ae107f087e441202035b00a781d1e1e62020083a1c74040c020f81021387384170202c1055c826e40686090106f086b840202052100dc87ae416821e01020580e241c020eb9016887b040402073f835c86ae20e770f8102d0831c43ce20de10f0882ae4082219e105c082d043d420711015c82044034203510d88872e407c20cb9025c41cde3a021fe100e082d04138204110ce0802dc12021e710f0841cce3a020f810eb88004402220241012b82d0408221ce103ec814c408b505c38e0080d640b8507278e00805040dee18b90eb8802dc35c206a90d5482d043d42005101a082aa405520727047080d641c1201a9059c804e401e5072787408050401a607270397c22e401721f39079c81ce436720b3901488057c034e09290061869043a820d4100d9876040a4200fb02b880924163100d3874081a04028203390e9c834e40a721939049c8034c027100cf806787d82034f19610e44829040c4204210d108058c116100d386a0806cc0a42029102b88057c125200c3058c8092401a504f78c8083904055e0d188393c7004028207270f1c838e40c720a990dd0806cc0a420513065487d840e360bc10f68813da01c7008b00718058a0e4f1c01039581c9c0fe202af0d1c41c9e3802072707f883824380201b3029080a44041201a7038fc01ec051607168393c0abc14720359039381c7a0e571c01011c80abc387107278f688022409ed071f838f81c8e11c2194900db830e20e3f02af00d9814841872071b828980f8c0e2f1f6105e0876020dcf1d01030083e0438020c0100a0812dc0e0e02d90e6c8176435a21de90fc4833640cb20bd907d082224030203b7011f80d043ca206e105a08014413820fe1021c86d043fc21f9105708140c0dce06fb8209816dc3b220d6105b080e4410720039048087f6432220fd903ec81a7e37b20c408383c7004180201410f8881bdc33b209d900ec87b641db206d90d6c8254418b21fe9046482f641f420889038380f640d3e06fb028980f8c0e271d810eec837643ec201590ca480ddc34b2052101118081a0e1f06370d80412de180206eb0f8881bdc0b9609508375c7004180201410d68877a41a121f888383c1c1c0bb206ea8383c7004180201410f8881bdc33b209d900ec87b641db206d90d6c8254418b21fe9046481bec0ab60707022c41a7e3da20089034f812da0e170e8102108170434820881044887504010203010ec08128415810707820c8144c07b61b21056c8192410b206ff0381c65240ade1a58837fc7d8407bf03df00454156e0ab603fe837dc1b8c183106f78e8083e04030203b7011f80d040dc20b4104e087f8415c206f3821381bbe39c21e1105c0879c40135023f8e8080c6c047d03fb856c80fea0dd71c0106008050405b21cd90d68877a43f120cd9032c80604076e06df0373c13640dc708e1015741b7e0b6e03970f28801443f22035a81b7c09ec0e22036e836dc7b44011205fa80a9c3cc402a506d78d0886c820da70ad1056041b3e0c0206c701ad8080407d70e0101f581b2e1fc20e0105a08780408220561028141b1e3aa21f9105a08014435c21fe104288140a0d8705f106f841afe158202210cb441aee31b21cc08177c2904342202ef0d9041a7e0c16069e835bc70040282069b01d4876a4024e0157035582a6437420be901f4817a43bd205a302b981ace12c21fe900c08078c087606e10f388270415c21e108357c0324398106ab8e0083e84011e04e906d482d243f12089101cc8168c34820021031081084359206ab0610823641c21) (ReplayFast.packedGroup 6 0x1ea107f0813441065083f87c086494124a1970841dc7f840ac2083785a0878043aa20e010419c208c1ac1082f8e80818043ac202d1010083f841c020b410f0087544020207f68415c04943c4a090080c1c38940305082780f58208e0e8e0600840fc69040cd5081b815f80b6c02f508178081809821027090103f08200a101f003700bd4202e05b61b008403c70040282062506848689210070d410ed041ffe3a0206010183c0d043ca20b41002886b841fc21f910480808043fb2030683fdc6d840426015283e9c7c440fa507ef8ff08158416821e010ea88380416c21d91003541fde16c2078f86f48240207bf1d0107c083f841c020b410f0081044020205610e708109c013506f38e8083e043aa21f9105a08014435c21fe1042881bca0137009b05c041f4e144a07d301ef80894384a0c25021282094004a072683e9c7f141f8a07c50de282f14078a072681efc74040c020f8101ef80ba40fa61d050682877140a0a19050482837143b0a05590ea887e44168200510ff0821443ca21ce1021382e040fb20de1029081e3c0b8907d38e80818041f0207d300c287a141d0a19c504e281a14350a01c50f6283b140d8a1ac506f080d041d420ac50f2881b8416821ea10f008014413820fe1021c83d643232013102f080684058a1f910570873843c2207f7002dc7314198a04b901ad808041e62005a83fbc1804380207f703e7c1f3c0eb204c50100876440fe60d610c62800e438a208c503f741fde0c020b31071480314006207f3010083cc416c204a903c787d120fe706010598876441e8a0d6103a28714400721b4503f7c67e41fb107cf830086ae411f206b906b080b44040107d38e80818041f0207d303e781f9e0452058505a280d143c2204110cf08214416821ea1002883f840bc21f9103ab8021e0eb206b9076041f3e0c020f81059881f3c010e07e70638879c43c2219e10f508178435f20ec10382835140e4d00878598875140082072683f3c74040c020b3103f381cfe1a8a078102a2865140eb60733039f837840482052100dc87ae40fbe07a70029c2d0439c21ae107f087f84120202c1002941cfe04ae1ce1021381cfa04af04110cf082d043d42025702f081c44010d07e78e8083e041662072704a281c14028a1e4503f381fae0e7e1ce1020882d0435c20fe103d5824020fcf1d0103ef82d0435c20fe1048081f8c3f2200510f28837840a42078f072241f8e3a0206010171808040eb206b9079886ae41ac205e1069887a8433c21ce083efc22143aa2038901a0804441bc21eb9029081e8c357107cf830083e0416620645064281c9a0e7f1d0103008013e1f020b3103ec814c40e6e090105c08013c35c2010103828321416821e010ea880e241c02035b010081d640e7d07d38e80818041f020b310dc286914148a0b8501c280914388a07d303e782d043aa203410ffc81e3c0fb70f85029082fe43b9201d703ebc0d6c002d07cf8e8086b841fc2090103d581f3c03271ce101bb805fc07a218a1062281114108a00450ca882b640ba20bb10d20868440d2201930d9041f3e15c209c10370837840a4207ce83d5c74040c021f8502988738410a200510fc880b8c0f5507d383f08088c0f9f078f07c240f7e1f020b3101ef81f1e0f0a1b8505c280e143b0a0d8500c081f1c047601e703e5c093c068107c78e80818041a82011101a0879440dc20b4100288270435c20fe10fc882b840ea6090083d5c08041e620d6081efc74041f02057703df80f7c082219e1042882b8416821ea100288270435c21c7902f087e440dc207ab03e1c0604047e0011011d808a40b0a052103d181d0408e20ec083d1c23e4012206b903d141eae330a07aa81efc74041f021ce10f0880ddc084e09850f3880f7a0f7f1d01030083e04030a1e85074281a14350a0a8506f08060406820ea10f2882d043d42005107f086d0403421f9103a7808040eb20f3101428016e36520b6083a7c18043b220d61001c820e40a8103df8e8083e04166207ab03ddc06040dee04cf038287214360a0c850242862140f760531048086b8402020b410f00822143aa2038901a0802141c020011029080f7c0eb2074f002d40f7e180203df0d5c81ae43fa107bb8e808044406820b410d7086d0412021d310f8241eae1e0a0b05078c81c1a07bf1d0107c082cc40fb20531048081cdc35c20b8105a081c14360a0b050ce480604060905778e80818041f021d05068281414320a090500828156403021d510fc882d0400a21fe104288794439c20427008881f64170104f78e80818041f021c0100a081c9c3c0a0e05030286814140a02050e0283014080a0805000280724321204f70eb881dfc0aee0b810ff0813e416821ea10ea881044071203410ce487fe41ff207f90f0880ddc0b6209f9070c80f8c07b6051301ef814841df2194903c781eac0f6f06f903d7c3504022103df8cb08378403661c09037c81e3c1df203df03d78070e04c21a99025c86ea41c521bf905fc80fe41ac21df903d9863040386069083d7c25843b020dd90d90837e40f5e07b30c6086ea401be05f10d5c8190411f21a4105b081b2401b2196883d9c17e432a219f900fc41ebe058e069081efc30843ec2096101ef41e3e3292078e82bbc3e041572057706f080d040dc20b4104e086d0415c21ce101bb80d0c3a221bd904fc807e43df20e19056c80f8c07b61b2106ec8760401e6056b82b58092412c20841037c415de1f020521077c865240f56011101a081b84168209c10ccc80c6415c205710e70826e40b72024902bb41eae0302078f037c41e9e33c208510f508014438f205e10fc886ae411f2009103d1c66e416c1077f838883d04084e01df0d7c413de0dc60af88393c1c9c0eb604f703bf81e5e0fc205a10638879c41bc21e1102088678416821ea1015c8204403420e3101a880f840c020f81059881e5c05f20099025c81c440f3f0ab905c041e6e39f2003083cbc72e40c020f810598830041572073b05c081c44362204b90d94833e43fa104f78e80818041662)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x70b01248222c16821d5102088224c1ac1088b8300805040a320fe10498832941046020102b2868c20ff7051103fd426fe3a0209bf0698814c4107608370445426fe3a020f810e008240435c206a9008086aa416821ea10f00801443aa204110d9282aa41c0202a90f088208c01a20d6105b080d6c043208ff048583f640ae208c904dc81f640b7202490385426ee37c20c110129426de1136046503cf826ce16821d510cb281044339209130e80818041f021ce10f888734416c21fd900a78240402021e0107008259406b6090b01008005c397209af8d9486dc4165202410194812e20f3f1ae107f08666406321fe10411821ac116604e38271815c41f021c0104a78078c1192070b01248170c0ece0597069481e7a09c71d0107c08148412ee1f910028879441bc21de1055c8138c1201070b8740830840842002f0385869040292054a84bdc1044104e097a844dc119411ce086b0c888104410a20b41002886b841fc21f91044d426ae04021b710d9480a1200ef0181003b4269e0302080284d1c0a1404921a990130413de09ee016484cfc253c0365099b84918254e1b0a018104a94265e11c201a884c9c227c129e086b00d9822fa131f0089002541a6e0d361d8084c5c1b6c02c61d8084c3c79941cca03e684c1c19941441097f835c83aa212f70411042882d0400a21ae107f087e4412ef0b610254824ca06a70377078880244082203530cf04082e3a0206010d70829c41fc209010100839c4041509738df080f8212df18b90d80425ae3ae2096780c08257a12c7052104b180c941b42086b00ff824440fed096381db814cc0022044b04974257e11ce094f04adc350412af086b008841b8e0dc61c3884a9c35040222094f81a087944168200510d7083f843f2208eb8411823aa111f0e8107c0870043f620451008f80c0434ca19d1053280ca4111d094b80c08134c10d61fe1027c8070416821ea104e080d04155219c104a3c74040b86081284a1c3a0432c200890347424fe08ca02650e3241a5e3e2207268337c19bc0d2d093b847b87302126f06010d708040416821e010ea8838040a4d092f8e8087644125d09338e8081804104602010497c2d8405c6078e8475c23ac3a01092b8ce882402124f082f06b04248e05d2064e848fc18041e22009101bb809ec082219e102d181b2c16821ea10100834440bc2075902174246e03a206d101f34245e10561d008489c239c10d506bf874081afc18ca1e590cb441afe11a606be8487c69040d87196103614052e3a0205a301ef81bcc1202082300a54242e08ca089f0435816da120f1d0107c083d043ce200b28481c300431c2009705ec801ca11ff08650032812a4105d00178e80818043e621a51000b423ee1f021fa50ff082e04129208f280a3c3804028e0b80847bc15243ec108f387d281e9211df1ba5030b423ae1ac20873027f4239e3a021fe102b08070410760b410f00827043ac21d5107008670410e609008471c3a04174a0ac08327c3a040282051301f18193c174a033f03124193e1d020141032780e943b4a1e39035287fc401be0641046fc690411b7005905208235e3f321b008361c72241482039a8327c05040c9e0da502d287904334a0e4104d280694028202ef0f5283a94117d02ef81528231e18421f61014fc25840095064f832781a940fa5064f8327876041d021961006f80a7c0c821dd107108019c118e1a41001083c040f3204890177876641b32008b0ea4819840d861f6080fdc07ec10d508d3834086a941549064f84b08193c0caf02a506104193e1d02008904b08160c0c9e00f282c1c65840b061a410074805843cc2065682c1c3a0439120a41046181daa0fa70e810cb080f8c01be06410ee88388400ce1a41001083c0414820f090ecc836640da606610ec0825840c5508bf8459822fc0282051303e98160c01be06410710869041e021a11024487d040fdf1d810768826c402820381075887d8404c20df10ca480924394a1ef1065486c8437d206cf06fc810240bd207ef056c867a40432083702ac8233c3aa20b41028c83f8412620ca50411868c400d507d380a0877a43fe207d301d04232e3ac2083b041b8233a117f081b045f86864119606e68467c7784111508cb806f819041c421a410780829043e82085e845fc144c117e08c7874080afc0656070e8461c0bfc360108bf874086584065603e30d8082b043b02079905c886b043ec200ef0d208122401be1dd10710800841e021d9906cc819840d870d51025281b0a11770c290234862941e0208a4845bc2d043aa2035a814fc037c10320e21014f87d8211671ed100448182a09ef1f11027b422be38020c0100a0800041f4200a48455c700402821f2507d086ce2114f1c0100a0818941f421a248451c1f4c1e49000b84118002c04dd089f8ff08158403820b410f00827043aa20e010ce08226e104608978e80821cc0bfd08938e6887842111f05030c8887844062e0fd88445c18041f0201410431809bc029e1d510fc881b1c110f0b410028829c40a3203190f28837840482052105c0815c4058205c30450801e40e49026f87c08734410460fe105a08104406821ce106f080b0404dd0317810c80c5a10e7087303004220e0c02087f00a980d6c04020fe1059281b2c10ef0b410f5081044364a0876843fc75443f2206c7043dc2d0400a204390428821de1fb219108439c054c0ead086f8120814840856085302b882d04107e1d5105548053c3d420b250411421ae1f02032506d082e020fef1d010ff08158403820b410f00827043aa20e010ce08208c0fed086781928368403fd069f823980d043ca206e10e92876441682005104e081ffc1fc204390da087e4415c219110209835840a060fd9041c800e43882069e8431c0604076e018101cb816dc3ca2043f01714217e0da61d80842dc19243b0108578ee483aa210a70f810ccc80c643fc20b8102b8820fa109f1d010300831c40eb200168425c79c418e20ec08423c2b64364108378ccc820dc1a4908438ffc814941682) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x9b706d2816943c8219a507208269415321ba100d286c541112070b0eb8811ca0e170ea503854280e3a920861056c876040e920b150778427fe08ca091284fdc28241be1070b84e781a940e1509df856c8067a0e1701410f52811940e16053f81d482fa407d2087f82f4877a413d6014a84e7c05041ea2031502e58257c3d490473835287a92136f1c0104db8272e1ea204b302dd8172c1a121d7102648242402120d0102808632412bd071b870c8185413e1096386048258a12bf046504af4129e004204a684dbc2fc4380209b7038d8272c36ca04730e008273c0c120589043f4273e380209cf035286222139f09cf07d08700404ca020901218190406d71a410210823ba139f09cf0179872041902048101214273e00ce0242838dc70040fca01090df2874541f4209da84e5c7004139618b90f1281c6c08e7047303b241c6e3802071b0c8a83714139e0908838dc70040e36036b0023870040a7e0243003383e840a02190104ef414fe1b02091504efc245c35c206a9008082d043d421e01068a863e41c0209de81b5c700403ca036a84efc7004104609df0304816240a7d09df83008700413be18890121819041c4200670d2083c0409d20da9021087d043f120b49061087d84118e08ef012486a6413ef08c90104827bc040209f38427812a412fd09ef828a80b4410521a308121c1a043fca0fe501404277e1f4209de838dc70040e3600478c4483e841205036b86808273c0b01071b8e0080a940a7e060884e7c3e84017509cb87528272c1f4209cf0c8a8371433ca09da84e7c273c3d8a03e504ed82452139f09cf0ef28711413b6011484e7c74041d0209cf0352816041b021e15000a816240e36014901b58240435c2010105a08780401be1d510700819043d92035b04118011c3482088104e382d841c2a1fc907e48719401b21f31015381f0432920f91030a8305206d70e8104918037c0c821dd107108690400420f01052086844084204890d0a87d0413d60a150d8082b04042a1fb104f18022410c206c301b5813bc094a03d9070c8705408320df1060a8105414121a51010c871940ab2081502688090c12e509eb836380fac10e509e78d0886c840a520dd9036141c6e0e360e8084f1c76043582081684efc240c017509cf8ce88273a13b70043024083204390202f30033411ce0d4a001484e7c3a040d4a001502c481c6a13971c01026481d9412120d0102808640431921889030481a0438021fe507f280a040c8204810d208320408421c81047780bcc0412006704bd80ea41b5209ab0e7080b841691099b87c0826e40fb2017884d5c7004075204e906d48784439c21f8905a487d44120d09b78e00828943ae209b70449c13a41b520fa102648242402120d0102808640431921f8905a481194122606c702d181b2c11d509b78e8083e04380209b70114826140fca01090df283a9432220ae104e081b8408ca07af049186612136f1d0107c0826dc112601850f4283a1417ca06850d4287b1407ca0ea502328378406820ea10f2882d043d42005107f086d0403421f91041182d84135609230542426ae0c02018103a7826aa11270b31044987794170a03850ec2871141d4a046504cd4224e1662089304a2812141bca090502f283a9408ca094f03d78248c160908938e8081804112605050c828371433ca0ea50232815643f2200510f288248c020a07af80c081eba11270ea5030082cc411260d4504f2807943dca0ee502328272c139e07e1006f8248c0c820e21024083c1434820f010640806041a8201b3000582904342204210fa08720408e603410750879440dc20b410f508014413820439032881b943f220ae104e986b941c32006705608275c15ca088f029482b4435321b210ec08664404c109d78f8881d6a13a71a510df082942139f1d0104808002c12460f0484e5c3a0433a2071b806f8190409021a410640829043902070e8451c10840b821a410440875040102085e8449c1804166208930c4c82264013203790172873943e32046504a58248c1e3108938e608224c36ca08a304c9c33943a02089f04a78652409ca052104bd8075c11160de100d9870241db209c704808140c1bd20d290c7281fec3c2219510e6880c8c124e1fb101094271e35c208b7049b4228e0d021cc1045981c2c198200e5004b81a443eca1a410010875040f621d810451822fe1362045e8385c74040c020f810385822fc0d3f1b3103f0806040b6e001101db81a7a112708930f2481f84138609c7035d8264c0e36093e84e3c003c138e0ed902328267a138f08b3043fc21fc127d09c3874081a04398204c107cc8025c0d220f650ca08690411020c810448875043cc205c104a080c043ec2007303cc82b041aa21ac1062c876043da2090a8449c1a0439820465044982394198200e5004b822cc0d221f6507b286904004208810ea081ec40b821d810fb08776408be08a28449c1aec0e15000f84b083084084205c10017869041102054b00408003a10ff00df043f81902118708c307404003e1d0202ff001741c2e117e08638e808060410c603f284dbc7004099207650484834040a0219010c6486224119609b68005c0604076d09af8ea0821fe3482079f82108185a11971b6504898232c0f3e087f03f0834a411170f81044f8253c17020ab906f0421fe0f3e07e103fd87004129e01b3011d8378432920ab90104825ec1bd21e110e688034416c2082f0ea88134410fe084305a087a841116081105b280f8406ca1d6483cfc7404380209010d708040416821e010ea88380410460d6105b0823fc3292020884dbc26dc08ca09130e80822cc137e0d6503cf8051e16821d510cb280d0433920147039980604135e053100058053a135f1d01030083e04120201010ce08780413820e0104b28070410461cb906b082d8405a2001703a5826bc003501478e8083e040fc21fd906948378416c207d900a38208a137f1d0107c087004137e1b3103f08253c03660de1046481f640ff6070b043f8220c001e08728385c086438e2) (ReplayFast.packedGroup 6 0x79f061c40b0e011202c3019f86d9417aa0c3905e08037c3ec20227032040b0e053203710eac8037c065603e306ec819041c421a410780806c40d920489004587bc41be2085f035f40cfe07ae0ad1019f40f5e0d2e04d88239c700402820473070480f543baa01a9018a8276a08e71c0100a08105c08e61ba08131c058c04c60f60820bc70040966041703b2818241baa0921000180aae0522028b003d80aac025f012f0fb04105e111208e1014880a2c3ec20417016bc057c00f600c3009787602082f0dd5000a80aba08ef1d810cc88199a03971c0106008050402aa00010f2a83954139200d5032a8695414aa1a010e2a831543a420a0106648029410e20071022a8300403960f510da881d4416a20951023b83a94082e0291016b83a0432c200ef0d2087224148206210c5882884379203d704584108e058e06210d0883d8436420ce101f34105e3a020e81060086d94014602910201825c41a820341075081b841dc20b410f50827040a421ae107f0839443f4a1b410ff0804c410221c7904cc8149406a20ae1005b8105c35aa09df056a8140c096e055102948007c011e03f7006c805a4060219d10480811ec34821d41030882a843b020c010201825c406820ea10370817541dc20d4105a087a84138205210d7083f8436821fe10098871e41332052501a882b84016e041701e1c6b5413be04b702818154410c203f70cea8384208f70f81060082904342218b10d9087ec41bf20ad901f0812c41a520b810e888252413a9001f84488274434820f010d0887d04027503f781fb8007c364208610ec0875043e821a41078081b2403aa0749023d4007e34221cb10c40869041e020881044887504014200810ec08007c056109df860083b54033205a9025881d8413bd05078285800a40a0d09df8e8083a040c02085b00478277c040203f7006c805a410ae03010288824aa07ef03f70d20875043b0206490e2480f0a07ef0621036486844056202cb823f86c8213bf0c010f68800a43b0202470ea08277c0aa1085b84488274434820f010d0887d0410b61b20823bc740418020ed1023b80a643daa0ed50fac8066406e205a900b8812c41bb202cb01a3c6d9412e2041f0770835040806052101a083a840dc20b410f508270435c20fe10498834441eb21b410ff0804c438f205e1029280d4415c200b70003800a406be090101a386b44048e0551056c86c843422029701fb4091e1662082901238310403fe06d5021140d1e0a0e1ec1042540d7e1ce208790d184141e3a02082901238141c03fe0907048081c4418e21cf08165c0b5c0596048e823bc0b5c08ee1b65020f813dc016e035f0d6a819941bb20346827bc6b8416820341020140d1e16620c0103738002e074e000b06a081ebc06820ea104b882d043d420ee107f0839443f4a03190ff0804c438f2052501a881484000e0ad50281800a40aa203f70d90837e415b204b1016a8735402f2099b01d1c335403fe0423801881354084503f78c408220401020462820fc30041b420325020f426ee3a021be104dd82404122203f6823bc0a4408ed00e78e808039c120101db86388076a08ef00ef0d20829040c42047680e5c3a94039618b901d180d1a039701cb0db28105c0cca03a3015f80f8c09ed01cb80e580a44058602d280e5c0224039504f7804780aaa136f1c010600805041ab21ea904db8280c09ee18e100008395434aa02550e2a8748412370cc9048d8029209ef1c0100a082f643cca0e650f1c86ce41c720939031c82a6411171ba10d8a80f9a14070c0100a08189417b200d484dbc3a0438020c0100a0826dc31aa08d50312803543eaa1a2507aa8201c114e008381958238a136f1d010300870041802014104db81d5436aa0b550f0283814340a0355010287014180a040504028001413921d5500e4864241aaa055507d0822241a120ea50041862e43ae200bb04aa4020e01061b6505018222c09ee09548501c0a9432920955028983be40fa60521037c81ebc03020341075082d043d421b4100d08268c00ed09eb84b086982111700430caa8019a010706a5006f825540c820e210232869041e0204210fa083084118e0249037c801dc010607ae84dbc70041802014104db8055431c200010f2a839540caa1a55052a8095434021c55062a8748414020cc90052822bc1116053b87a886d440ea20b5104a8875c412bd088b86008222c1802053b07528119418021961020b811541c32032b01f180f6c01be06410ee8838843d921a41001083c04110206c90ecc836643992066104a781ebc12a209eb077081854140509eb8600825ec0a42064f06f0815443812195106a84280e140605510068804fc13d604b100a586b440a52085f032486c8214070a0304618279a11171d71029dc1a9416a109b78e0080504136e0f390c9c821540fe20055031c822241a120513025d426de1d0206810e0080504136e1f95019c82c841f2a07950e9c86e54172a0d39029c80e543b2a0d9504bc8165412720889068483e84021e053b046fc6d94054a194906908237c3241053b83528236e11b60d20846fc258c12f61ed9046f866540c9f09ff044f8271c0a0508df8ca88128c11be1e60846dc119413fe094f03d78236c3db1010f8c5c875c41a4202a50087426de39820995074087004028209b700ca87a5411720e95034a87ce4352a0a950f9280a540e721c950d9c822ac11120d090327875c40a75064f832786d94129e08e70ca48222a12c7018104b14281e0e1604a507d8835220e170eb10c604193e0c9e0465029dc1a943129064f84a78193a11170c9504bd8271c3a020ea503528140c312a0495029081ebc111601d706f08076412021c090ca8837a41a5203230f0881fec3f621cd1041780f840a760d608327c3a940d4a096b8c4a81ebc03b208db846d869043a8208c70ee0817041e020881044a8020411ad09b78e0080504136e1dc5004a87c54138a1b7900a287a4404720245078a878e411120d0907d081a940e2a1d710232825ac0c9e09d884dbc70040282))))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x49f0d2a808e43e120987038a429ce1d021c0106008050431aa08d505d28189401aa1a2505018201c02ee0ac0824fc127c130e04e6824fc127c17e21c0100a0829cc3b2a0a6a8539c29cc02821f090c4a8299c3d490a738f848348214df1d8101f78388214d71ba105ec812cc03050a6785ec812cc10350a438e008300408aa0bf100004261e3802014104c381d9404721f250eca863243742046f05ec87e841485098780a08296c3c721b39071c824e40c721b1504c34298e028209b701d04261e130e1ff10527c26dc0b8d098784c38293a14bf1c01060080504311218e1052d82a6214a70c0105294296e17b20d0905274295e1802014100aa8342413490a4f80018293a14a709b7003a4293e38020c0100a08248c0eca1d950c44800043742046f0fd08060a12470c0100a087fc4136e0c75023a821d407421e990f9a8049c00ea09b5025a811940656096f049186864054e0a4b874c8291e0a4204be8153c6524054d04bf84a78269a03071c0100a08689404721f2507f881fc431921ba105118060c1c1204bf0db28290e003204838241828fe05b61c810640828ee0902046681afc6b841fc2093104cc87e440c1e02010168800a43152035f03c7412fe380204bf03048006408ca0483016d8224413a21a410780810843e821f6101c08285c3b01048387528120a097f0a250fda8019c1f6a04be8305c182c096a09b70519c0a441671060b80078020c136a07b50dda82ed4076a1db506da816d43a321a1901578289c13b61d010cda8060408320e19030c828641a820465010c8175c0626060b0385c253c106e1da103f0818be10de0900850bc730431b20a168079c26d4010709b70041803ca0dc7014101d0826dc0dc50a278079864a2142f0e81034080504142e0a27051b87e5416420f950c5a820140f2a1b9505ca814e4072a0d9504bc822d4016a0939013f866443fe21f3504db804e414260dd506908279c143f082102e0818d4004208810640829a401021a35050f409fe184204210410817040c6a1a4100108220419021e610730829a401020f650d1a827ac04fe1b210cb0818bc1581027f8cb0809fc10c20ac100da81c2c11610a37874081a0402821961051b830840842082102e08144c348200210440806543d6a06b50d5a830143d2a06950d4a80a540e720eb50d9c832540c220bb10074805843cc20a6903d8802040cc21ff1051980f6e3a920ac1045883ac41a910a33825a826dc16720a1306ea808ac056a1c49024a872d40b160a3300ec428de0282199104b081384146e1b3901ed428de1d02068101ed806540d6a1ab5055a830143d2a06950d4a80a540e720c9500ec819ac34820bb1033480ad410d204950e5a87fc4146704b504db828be0b520b390509837543172189500c08148417aa0d410ed0813cc145701fb01a040f6e0a2603db05074289e380201410f928765437420a270cc88288c1186064102334288e380207a1023781b8e0dc600f28513c7004144d0a178e0080504142e02a70f9286e8414460a278610810840b82028b0d20822041c12089100408202c08dd046785d48119a08df1c0102374288e33220a090fb0820840b82063500108220419020a690040868d436020a1f82778250a08df09b703d04283e141e1f608153c3a0414120f350fb081084104205130d20800840d4a07390fe0832d41f8202a702374286e0a261ff1025a4230e34820a410461819aa142f0e8103408700402821f95019c82c84064218b5040281e54372a0b95029c80e543b2a0d9504bc822d4016a0939050b87fc43e690a178cac826dc01e6011306908279c1042002107e0828241e6a06f08509c030c02bd0a0f81678730213cf1f61061086a6404920291075280bdc3db2018100a581e7c3da219910e748138402be0d410c5c828243242093b029082f54036606e7040fc0d04168207350da080c64103e1d010e60869a409de07a90e58862041e020881033c83d9413e218c10f3c811a40bf201790d9a831043a520db880a5c7304326a1f5901b8878d40f3e199100ad839e40a9207a90504872c4310219210780822040a420bd5033c83d94036609f10c6080d043cf205f905a081e6a0f3f079f0ec040bde3a020f810e6080ba40cde0961059a8760401161d41019a826bc1e021a4104408648412761d35033c829043d621a110348834d40a420bd50c60839e40f520c6102fc8654413e21b210d8082b040d8619950cd8822ec3cf20df9029a862e43f6200d106a483a440b620ab1006c86b5405ee00a90f0880b84326a079b05a0824d433921ff907fc80f841ee209010dfc804041862014a83cdc2cc40262013503cd40bde33c202f701034044e1baa01128451c02241146029100674228e1baa0d21045180a6406e205a90f1a838d41bb21bf1050587d8418421ac104f38042c15810a0b8410877040c6a00210780832041f5200a10d1a80b2e05960e9084f3c19bc1d2202930410818d400420c8107d4868d40595014b825c8780412ca1cb88451c0a4c1042002107e083a9411460381034b82f54324102d384d886c820d2f1bc101e04228e11460697016c4020e398218d90371c7004028206e303128020c344906e3800180504131e06e3019fc28d41c7202910143c0a1c0575098f80a0808d40c72028b025d41b8e380201410371878e4131e1ba08337c1884014203d78d2083c043a821dc1046341a6e1d0200590310870d40b320e9084c7c2384052200df028980f8c0ae606410fb0869040c42026304c781a6a0dc706e3016180aaa0f3f0c35001086854020502ab847080aaa0587008f04488274434820f01021087d0411c202910fb083084070204768371c70040dc602388079c7004028204350704868e41472013901ea820d4006a1fd507ea81f541a321bd50e1c806a415f20889023983424144a0ea50079862e40586079f006f819041c421a4107808722414821a110fa0876043da203d7014c80dc40b521d5905ac819243642052904a140f5e07ae07d3033741e7e36ca00df032082f543482) (ReplayFast.packedGroup 6 0x1ff1006f81a940c821a4102108108c115e0a528211c185c0a260a4f0cd4834241fd204230513403be028200ef06ac815cc09b60f51052b8144c3fe206a505298171c1a1205bb02e583fa408e60da502d287904334a01a501028122c1951057380a080ea4024e08a7045783e8417d203e906d2816943c8219a5072082694034a02050654817a40ae61de88283c350417aa086700d980d041d4206e104eb82d043d4209c10fac8066435c20d1107ac87f840bc20ae1005b8141a0ae701410752866a401be06a502b9819041c421ea50124869041e0205210310810843e820bd504c58231c31721fe90383806040f5e0d410fac8066406e2034107508142c16821ea10da0804c438f2052501a88091a01df0141007783e8417420a6300d4403be09b61ff105298293c144d051386008201c01a9048b85ea8122a084704230289873043322006101508685400421dd1006f4108e08460bc10de083a0401de1a41031087f241442069b006f839643d9203c104408288a058f0e81034086584084208210ee08690400420f010fe0832d41f8200a103e080f0416ea0a21072c80a8a0847042301638248e12461a4102108020e14121d088491c7f040f820a09079a8110c16ea0f0101ba40b1e3cd202c701fdc3a040c421fc907488288409c2069b0ec0839643e8203c10780875d40f81042386ba8144c3cd200ef0d20838543f920f350cb08037c3e421ec90c48822040de20a2387e481f020a270a09028987422091708e100a080a441d4a00df04c4819043ba20e210d20800841e0206210d0881084191204890d0a87d0409160a230ec081b6c3172042301b881d8437d1042387d881b9a091701410d908122c3b020423032482184317219e902f4816a409e5048b80a080224091609f1015780fec06e21ef10df440abe39820a210070804cc3a110a2380a083764144602ab81b886fa214470089039080fec144100f387f08380416821e0101a0804040ac2086b011f40fee31720ea501fd40f8e1a820029016a805e207f7060100a0812dc076e023f01a083a840dc20b410f508270414e20fe1072887e94333203190ff0804c438f20651029280d4415c2050302f480fec37d203e30ec083b44136202010163829be1f0201410d0886c8415b219e90073826ec3c921e110c8881a6c19a21d11006c86f04170207310e18832a207f71ad5029482b5407ce060100a083b4404020d41001480e8c07f619e881d1c2cc401ce0565016a81f841632057502b882524074504ab8e0083004028218890c7083424153104db8340870041802014105338239432ea09750faa87a44311201750c7082a6411120bd9004b81a443482089103208136c3d3209b70445c0d64011e00728533c300402820a6705018222c1caa1a55012a871543a420cc900528294c095601d10368829ba11171c0100a082f643cca0e650f1c86ce41c720939031c8222a14cf0a670529803cc144602ab044480abc124600b9069c8020c08e9092380a08248c0dc61d390503824e212470141045c8281c367106e3804181b8c10ea0a068157c3ce432720083063a4281e1d020a0706ac80abc3cea1c950491805dc12420dd501538285c0532060a8153c0a9c022f0cb1005580a4c08421dc102e0869041e0208810dcc8028401021a2101108045a055f0e81034080abc3f2a0339059080c84100a07950dca82e540a72039506ca825e4116a00b50f9a8044c1a42081b04708228c01fe09e6840dc2384103502af849180abc124201768503c281c144e09b70f9a8248c02ee0043024083204390202f3052d4294e14a601ca852dc03cc144602ab051382224136e1f350491802ec02ed0a07825a826dc167102ab815583a02054f0e8106ac8072c1446088900c180aae31aa08d50041839d214471c0105114072e1802025500e54288e3e4a0a2280c1c02ac11c200ce80bbc6254010619b48079c1a040cea1a7500794299e38020a670ff88765214cf0e810e008050414ce18d50312805dc34490a678e0080504000604e7053387fc437410a678e608636414ce018280bbc3d5402ee08e28533c248c14cd01cb80e5801d214471c0103b2876541445081b81488285a0c171ed100448182a14cf1f09038a8625414cd092385128248c3e2a0e9504078020c3b6909238491827140d2a081b0041816d2124709230ee287a541036008301da4248e1d0206810491806543d6a1ab5055a83014117200b90f9c83ce4352a0295039c829d405561b6501538281c0fa60a17026b8296c14371a41051b4296e15420a5b0195c7d841782032a852dc658410420021065a86244018e0b39052d87aa4143500c780818031c06550a0783e98285c11661d810ea0869043d6206910503422ce15a209b107c487ac40f621a41001082a8410420103061040a9e0fa602a6852dc296c167107d38232828ca054f0a1701538127e3b0209af019540a9e32c20a370d20875043f8208c7041080084196a0fc10c4887fc4096a09b7034bc1a5c1671032b85ea832520d2f07c105ea80e040d2e0c94851bc29040842009f0fb040aae3fe204b504db82ce4052208e1050b80aac3ec20a370393c0e0409af1d81048787502146f093b051b40aae084208210d20800843a8207b107d483da43b0202ab05688135a05571cd90f8880aac023606af0fa483a9438ea0371039340aae1d4a072701c0809d406e20df10f78871d2142f0089050b428de07020fb10504828dc057f0d490ec08024c3d6109238491870141036008303da4248e3fe200830dda82ed41b6a1d19063a811d410ea09230db280abc08ca0a268491c248c057e008f01554248e144e0923014c83b543eb2019903f48144c07c6032b050c80a9c1d320ea5006f819043ba20e210d20800841e0201b1036481224342a049f00338231c317205f103e9822cc3b020dd9035f8121a093f1a19024f8261e31720a5e824fc68840db609e2852fc74040c02052104d380d041d421e5105a087a8400a2035e8539c700414e618890f848297c0b110a738e008300414e6)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x609044882744082e05a901b8869041e021ed501a4878240c4206c90d08810843e8203af0123c113c0412018102908091c10b61bf106ec80b2a10b70761042d4091e380204e906d487e240a0e0b488383c1c1c048d0a678e00805040eca04230d8a4091e3802014101238119e01de1ba08123c7004084618c90704811bc3f4204db025981194090507078e00835640a160423026481d9432120909008487c941a0205010eca8640431920707004483b4413160f5102e581424051204b307528091c3f4204670320877443482002103108684408421a15051080abc01b502478300870040b8e041702d480dc406921e09024783764075e00f38050808241e0205210e588350417aa09a1007980d041d42020105a087a8400521b410098871e40a4a0351012382d241b5208468383c70040e0e0a6706748049c3f42041702d480d2409961d810ea087d040d6e1a410780818240c4209d1051081b9c1ec104cb8e248132c1ec202e90310801a431d20e690d208008411020c810448823a401d2064107d481da404d2024302a141c1e1ea205cb028480a24096607070d20818841442021707b041b9e1d021c010cac81b9a042f0e810e0083a94042e1d810fa083c0413a20e2102338171c0dcf020b051dc16a406e203490f04833d402d20300810bc3a0438021ed10e24809c4042e034905ea8082403ea0d750f0480c0433ea1c81020b83204147607a08383c70043a8206410ec087b441d4a0467010b8171c041603710f0480ebc17aa0208820bc700432b2020b03048105c09660dd504fa872640d6e07070d2081904048507078310810840e0d06b78fa083c041c4202428105c28941d4a020a8227c70040b9608c704644082e3802020b0f048199417e21c0101d7808240a42044f0c5c82304011e089101cc82744348200210780818843d6206c90d08810843eea1f410ed882f540d6e00890df8837641d2206a1023f86c8409d21af5046381b9a0d6f1d810f6881adc05a702890d7a82bd405a604b68227c74041d021c0102278260c1ec2048f006c805a412520bd5036d876043a821f410d2083c0439120a410d0882744060219d1067a80d240e3604e902948136c0a8f1b210c5883d440b960df90fd88350403660341075082d043d421ae1072887e94102200b7048082b5407c2057506948252403fd071b8e00865843f1208b104eb81c6c1ad1044f8310801a401421a41001083c043a821a8905ea81b6c3b021bf106ec8298c09b60a0782e5806cc13ae06eb05688022c15110a638e0080ea409d20da90fc482d2413ae0a63038dc06cc0b9503af8340807d40c2a03af0047828840c4200690c74839a4348200210440832043f820fc103b4809a40e3503af8340822440dea1a41044087f243dea0c8907e481c6e0e360c6902b48324405f5020b8d6a82fc40522020b01d78281c09b602a7814480a9c37820a210310801a401421a41001083c043f820cb507e081c040f82044f011740a9e054e054707b08188400d200a10d20800841e021fc1053483f040e021cb10ee0815cc010505478e608138404e20ce102a340a9e39821d810ea0830d4348200210210868540d8208fb81508020a140f1c0101d4833a409d20da90fc482d241e2209d705038129e094e1d810ea0869040c420f610494823ea094f1bc105e082884058e1f61003483bd4094d08fb87408700432c21d810ea087d0434820f010e44829040c4209d10510835d4060208b1067a835a406920f5102e5871c439ea0d410e088104416821ae1047d802dc04821e808503c70043da20a07048fc24a4389203490e38873d43822041105a086b8411f600b703888247a140f06810cb083d8400d200210fb483da41e6a09fb0eb481a22075f18b900608023c112209d1037a869041e020881031087ac434220e150fe4810843e821db107e481f04045e1d8101d7805de35ea061681d7c136c0d370f5102e582bd41a82069a8117c658437820bc105ba80f0405ea1890834dc7b440d360ce102708110a0d371d010e0080b4c3f1209d7034d80ddc06de05a3048f87a0408221cf5038881f841682022f047d40b4e398204ef0ea482184332219b10e84815241b61020b8e00808240a420a23026d83d440b960289010580d2417aa01b301a081b8413ae0b4104e081bac35c21fe10570802dc0a060b49056c80b4c0cf7008f0448869040cf502d3874081b6c0c4f0627016983d8414420cf5018082c0409ea1d8101d78750205a706210050869041e021d410e5880b4c3b01020b8d9a81b8c0dd6020b036bc62e41182008f044880e6413a21a41001083c040c421a11021087dd4342a1f410e0082f5409e60b49036b8760410c204ee836bc0224136206a10d9083a4431ea00e102574082e0c020bd506a081b6c04b701b3007980d041d4206e105a087a8413821ae1018c8194415c200b7012d83b44041602010df082f8407c61e110c888334411ea0a50812dc3a043b021d41061a86904004200f5031087dd414420f6107ba805240d4106e38f8883c440dc600b702d086b8416820411012d4189e112206270d20826c40dad06e38e808275c06de05a30371871c412020c7105f08087a14471c0101d4813a41b521f8905a483c44012209d705118740414c6017705ea8281c03660737039d8166c120218b90d7086aa414420b410028803640eea1b7501a7405de3a021c710e088104433c20b410f5086b84102201db04808281e17aa01d68371c3d440b9609110f404288e1ea2050702e541a6e1ec20e910c5c8036406a50a638e00819bc1192018102834142e380201410d9c838e412720639054c86e84362a08890148803ba0e0f026306104262e091600a1078081c043b821f610d60835a209170a2100b1808840b8208810040835a20c4f0e8104488274434820f010520818843e820a2107b08760419c218b10de48189a08e71c0100a0808e408461e3882b9c730432c21e690cc881f04364204ef0c5882f2411620d7505ba4108e1f420d09026d4037e114e0807026d403be01de) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb2e85a3c0a6c05220b438145830843ec20b3f0047801ec166d0b3f8e608224413a21a410780868443e821d81016742cee39820c6103d483bc2056f0e81015b8264403221e91014883a440c4200a10734869041e020c8103208743404d20abe815bc0adc011e08910e408690419020691064481204012e0291055f40ade398202b7014d873040522007b014782cde03561d80809bc3a0413220875010883894026e0a208599c02841e021dc10e868119a054706810cb087d8410420021065a83f0416ea03c1015142cbe05161f608595c3a040e1a1b0d018042c9e1f0204110cf082d043d421fe100d082e04048219a08591c3a0439820c0100a0837540e1a1b0d005280c0411221a41021081a4408cd0b1f80108685405410b1b811382242136f1d110ec442c0e16061d810ea0869040842069104db8308216070681013881384184204210ee08170434820f010440803a40c821e2107b282c0a136f1cc10ec0830d43e8200210780868541c420bf5056b826da16070c0d05fa82b5c16050b1784a08320432810b138100807ae03d6041084f3c1a0417ea09e701fa42c3e38c208088585c3ac407e90b078e38873d41e510b038e3082c3215ff0fe101004121e398200730d8080fd40a920081024387d82042f08210ee08170400420f010440832d43c42008107b28085c38190afb85868718417e90af78d208224215671a110559872c2144f1ee1018687434144e050c8579c7c041e021d0c8577c75043e821a41078083b2413a20e21055142bae02d20b090158863a411020d0d0c8642b9e3a821d808571c3c443821016781088059a15bf0f7501584074e03a61cf080efc73c403bd0a5b84708296a15b71a41055080a8215af0a4f034042b4e09ea02b0854bc143415460a96852dc300402821b0100524032e01960a5a80d5c7004180201ab0670813843602008104a0822041902188102e08650400061b2100b58000415971cc100c5c372407e901ab8e00830040356018b056542b3e00e61b0101fa80204032e08810c4042b2e180218e100318190400060ac78d8081c0412820f01064082b0e0cf21941055fc0fd40db60bf480cbc730433220dc90d904059e38020c0100b38065c31c200010d8082ade00060ab680b3c70041802000300b38638400020abb8d8082ade148207010559c69041e021f01021142abe0c021ae1008082d043c021ff9070083dc43b9202008211c14340846190c8555c29040e020aa78d2083c04112206410f8082a8e1d02068102868643415021a81014081fd406010a9f8740812840442030101588224415371a41031042a5e18920c288549c243405010a8f8d90804ca15170a81014042a1e1f020b310354867043d4209c10554807040b720a4505c042a0e39820bf50efa80a8400c60aa0853fc159414f70179018c80434168209c101a08783413421da1070681e9214ef1a21052086ec4348200210ea086a2415121d808535c3d641682041080e5c30040396060b0e904121e110205c080e5c30040c16025501488018c0c820a5b81fa82fd40db600238011819e20db70681036d8730213cf08d10451c3fd4050105738440817040ae5081b85a080c620c171b01050bc290401021a410440875040b821d8102b9c0e0404c106db87fa80a040c1a00c90d064036e141a00da8077c03bc071102178d1083a040d02196103e480834081a03f482a1c7034181a040d0e3080a02147f0c0105a880a440a420ee104b88017c34821d410fe0876040f821bc10510801a401420021078083f040e020a3f01e0402fe11c2080d0610819e4017d024380648003201671d0107c081b9c0a42024103f083e141c8a00b28373c740438ca19b50ffa83054102a1f11004883c440d6f09010e7886b8409970b4101c440b2e0a92026081d7c1a4432821a4106408750412821d81051fc6b043441020b8e608142e14a602608241c13c433f104e783008079406f20200848dc180438020d010c808080208df0bc10fb04024e0d2200928513c3c043e0100ef85a083d6207cf060105ca814e4040104178ce08240214e71ac10ec04119e3ec20a5382a480fd2149f03f505fa83fd403c202808533c18043dca02e50100411ce0c020f05078c8080208470e810340822440c820423018080fc40fea1a2101408250437ea04db86408650417e90423834080bc43602028104a086a941902194101fa426de3bea02a0806fc3a04189203010d808224434820a408383c05040e0e0df504fa8049c115e00df0cac826dc132e1c010383837d413ea012704578037c32b209b70211813aa0e0f0707026d812ac0a260473014c817d4193200df0db28299c149e0a528533c300414ce02110233827240caa0a550d008315414020a7304384119e380205bb02338108c082e0e088233c050414ce0da502d287904334a02050539806a208e71c0106008050408e60467005286e8407ce00ef0ff881c1c149f0a4f05134119e0e0e047302338294c07ce04230237803ba08cf0467053381c1c08e6091b0273411ce180204730d2a41c1e18020707012a4299e18020a67072a4139e148600df0db28139c380204670c648120a09cf04230273411be08de0a2784708289a0e0f1c0100a087c9408461b388077c2fc401bd03e780a08119c17b20a99048d4119e180204670e904246e38020141048d8299c17b21e65073286ce41c72063901f386e8212371c0106008050400020e55012a87154123500df8e008300401be18e100008395434aa02550e2a87484199208af05298006401dd00df8e008037c08e60a67023381c1c05321c99026d812ac0b76050b021181fc40415050b80a08142c0352067f05274082e3802042302598132432120909008487c941a020ff1028086324082e0e0901088082c0f410417800c811ba08cf1c0100a087654084609388383c7004028207070d9c838e40c720a99023341c1e38020423026486424121201090f92834041fe205010c8081fc43192188903838105c1c120a3f02374105e38020e2506ea8023c0f42) (ReplayFast.packedGroup 6 0x1c710e708087c0796041081ddc1a04180203bb04db82b441362037f01c986904371a064105b780a0405d60f01033c80dea05d70b8d0e58836c405d61b2081c9c1a44191203c681bfc2f4406fd02eb8c7a866c206ff1cc106008119417aa0871077086f04074e0a2100478224434821a11064486c84071a198c81d3c1a040c420e690d20832040c820269014083634331909b78600826dc074d031b833c86632136f0e810600826dc348208910ea08023c3b020eb1018d82dae14420f61013880c0417aa0d75077040c6e01420e690780832043a1a026901e342dbe3b1a0d8d0e4686634070f1d0d01cfc3c040cf109b78348832241d6203c78e60866340b1a1c8c81ddc300408ca087101dd80c7c027603c68187c39a419020268818fc3ec41d620e81034080c7c348208910ea081904079e008f0ec080a0416020301013883d8401420e690780832043a1a02690e46818343319031f807a8188403621eb1034883224063e03f5000681ac41e6a0b01057a83dd414410b5b813880c0207770ad101dd80f3c3482062100d887ac4063e0eb105ad40c7e1d020ab1063282634144103cf860082244011e03cf000683cd4078d03bb85e880eec34820891004783a34001a03cf833c83c040e0218b081ddc1a043d620c8905ad806340019013b834087a3417a202f50006832240cf21a410780839843a1a03f50e46804ec0ea201b4809dc3ec41d1a000d0644819e434820f010ea0872c40275037b800680bd4078f0bd50770409de34820bb081d3c119410e10303860082d9c10e20071018183d440ea21b5104a882d44074e03770d6880edc04ee0341075082d043d420fe1072887f8415e20131009a820440ca203c701bd8154407761fb1058080f3c0522031f0d20811541d620fb1018740c7e3a020e81044887504063d030f87c082cc418021a11034886c8415b204b10e46817e4061e0e7905c0800c43882068d04db40dee01a21e110df08066a078f060107c0830041da20ad104d880804078e008f00608224413a21a410780806c43d621a110348876c400060eb10358836c40b620ab10cd88644431a20b810e4687444351a037a81e3c3e041662000301e380e7c0bf20a8d018782e0431621bb1001081ec40d620e7902d8800c43c22191107e883d14051a09b90e7c40e7e073e19410640825043161039f87588723204bf0e81011081284169602b08181c0c0c04be008900018032c073e038700398300416de0b0b0d6842dbe3a0200910f8883c4406ee04110cf082d043d421ae102f08240418e21cf10dd480fd2070f008f06468224434820691064482afa04bf1961012f8023c018208910d2087224148206910001803ae1616039a81bdc12c419621b208181c67440606037b00758097a06f7037b0075c023c11221a4103488000c17e9037b81bd86904162d037b852081a4434420b630dd480dea162f0e81044880c04000604a105fa82c5c3441030387c0830040bf203030768803ac070e037700bf80c3c35a2055105688654412a20b6f05c087f8416820341018d82d441baa1a2104a08320432820b6a81c3c18041f02068106008104416820a7107f083d643fc2020101c380a0431a20b81016080dfc12a2195102a8803440a2a048d079440dfe1ce2188d01a5c21e41141038786008234403c2055104a88034405c20a49028a83ca206070c0101818104433c20ae105a087a8413820fe1068883d643fc205e1037080e1c35a200910f8883c4406960e21024083c0419021f410e4087604011e038f8148806aa0697060107c081a041802034b05c0863440e22028103a0873c403c21ec103ac8254405c20a490794814540401034b86008097c011e0dd501a582d443752031106f0804443d721cf0812fc018c3a820291059b40e1e1d020681044680e1c0e52025f014082f4406960301004780e3c1602008d01bf4097e180208d100f08154412a200d10170829243e19030387c08300406ee1ad1018180e1c061e0b810ff082d040682017f02a88234432a20951018d8097c16a1038f81c783a02070f0e8103208120434820c81052087204071f0301004780a0e16021a208181c300437a20343016081544322205b101818190409021a41064082904390202828181c3a040d02028105e880c0c0602008f05808688406ff0a410dd88690400421d4103d882cdc07b206b08181c22443482069105b542d9e3a020f81060082d9c060600b10f9883cc416c21d51026887e4416821ea1002886b841ca21fe104088194410a21e5101bb86b4404ee037f01c78240433a20387018782e0437a2034302a88654405d6039281bfc74041f02037f013980e2a06071d01074083e0418020303003f80c2c35a2036701b180ccc3a020f81034080dcc04e70c01060887844322200d101e88154408aa0bf50348869043a820bb1013940d8e1d020f81060080d8c18021bd101a180d5c0aa2195104a880cec33a202e7012fc097c05d70e81034080a0417a202eb058080c04069708910d2081a44069502eb817580d2e000603f48175c1a4432821a41064082244128202f3078640cee3a0209010080878041c0200070f68876043a821f410d2083c040d220e2105b542d9e3a020f81060083b440da203030d6882b4400fe0b67019d80bac0696030b018782e0406ae09010d708040416821e010ea883804000e035a8175c74040c020f810d9880bac061e0b6f05c081584064d0b6f83408300437a202c101a180a043222055105e8816c416b607b1001087d9416d7000304f342d9e0006032f05fa42d7e01220b5e85b1c30043f620ad10d68802443e220f1100ef8784216bf0f110e7842d6e136206b082a1c150c0d010b578e8080e240bc20b410f5086b841fc204d100038764416c20d610d2880e4412010297826887a840ca100cb81488032c0d22029700394032e16a6008f006542d4e11221c810d208320419120481055f42d1e168e0b4f811a82cba168f0b4707408264403220b33014883a4216670b330e6042d2e19ea03008597c73043922)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xbe8601c300c041e1a4105134300e19c205870513c3a0432c200e900b0879840c820661053082b5c34c201e105134159e1d0201410cb08159c10c2064902f4867a4027e03a1060186904029a01610f30819040cc20a61056b8698403c21d0d078087c040a66050c8601c73040a17042103488142a17ff0559021f821420ac707610d90868443102043b8d20822040c820f65056b4159e3982020f0d208190415ae056707b24050e0286043b02b142fee10b2055f022c42fde3292049385db830820a4f1cc105c7c6c040102088102e080b2c171d01438e008050c08770889068483e8417350ba38e008050405d2018105d18640437420bf10e00810ec0a4e0ed500cc8124c024e07a1030087004329208e10104838241a8205210e5481fa4134203490f0480d041d42064905a087a8406160fe104cc87e240402075905dfc772409520ea88293c1804380219490470808241c120d4102908268406821e5105a08014435c20fe10fc880c4c0a4d04c38d2083b2417a7190d0286824341612003a829bc793400fe00210584829a40865050f8726873e20a67030d0724410ee1d021c010cb0810ec1c120533009381e84173e0be70644819340cf20c4d0d20800841e020881053481c041a1a18b10c868143407e204370426822c217cf1cc10cc682f9c0019052b8d2083c041d920c8907108663417be000c85e7c066c0c9a06790626800841e020881053481c0439620d0d05e74066e0336000c85e7c11ac32190b9f8cc882fac1d0219610326819e4189a002107808220414d207010e5883434316204ef0c8680fc411610beb8e608663417d6000c821dc1a043802043b027082f0c1ec203a90093836a40c420e6905a48690419020641013486634001a0e8d0f7883cd405021e0901048093406e2052105cf80d220877043b028d80034179e019b8e6081ea417921d090d90818d419021a34828dc2f3c0a35043b8740870040752012706d482d2408760c8901348690419020891073483d84144202710e2480c0406921e4906ba816a40336052a821dc73043802000d0d3c81ea43de20f350e8487824041208210ee080dc40a42002107808693401420a21006c83dd4155e1e49021d414ae036e020885d1c73040282088905d180ea4024e0fa105f4839040bd2052b0299806a40a1e05370d2082f4a0a6f0891032081a040a6e000d026180e2e1d1a0280829bc3a0402820679013483c0419021dc10734874241ec20a09013887124195203010cf4814843c9205a9029b4130e0282198d0006809341e6a19e90654816a438e205210261806ca0a1f068100a0813841ec2062107348690419020641013486634001a0e8d0f7883cd405021be906548093406e205210cf482e7e03661c71026142e8e02820ba305cf8143c0742052b0299806a417860bcf01c582efc34820669032082fda177f1cc10d0883224177d038b828d83a340019051b828d8730217ef060103408050405020bf700d4875c43d5203b701cb80d041d421e51037082d043d42005104e083f843fc209a900d087e4415c202010207813ec1e6219e9043083584149a024d01c542fde39820bcf05f98146e0a36067885f9c1a043982198d000681834179200c90d90872343102051f844083d92179f1cc1067083d8401420e690780832043b82026905e74143e3a02060100a082f5c03520bdb0ca4832a41a82052104d080d041d421e5105a087a8400a21ae107f0826643f2203130100877241e6204a9028782d8412020199028f42f6e0d021cc105ed832240cf20c4d0d2083c04110208910308819041cc21cb10ee0874341a1a190d028682fcc3a120bf7014086fd40a921c8c85fbc3a040d021e8d03fa86a9406021c8d062483d24036a1a71070842fce1d0206810e60873a433221b2106e48723437ea028100da81fd41892030085edc7304331a000d05ed8664417d70bef05ef87c041e021cb105f542fbe398206410d208684417d70bc90d9042f6e39820be785f38690408420bda85f3c73040c820bdf0f8083c043b820bdb83d48742217bf06810c8682f7c0a190be383408188431d20e690d20822041902064105f142f5e0d0208e105e182f5c34820891032082f6c31d20e6904408320417c70d0d0134864340a1a198d000682f7e389a018d014042f6e1d021cc107b08288419c20271018082634321a1f01028dc3c040a350bd78e6082f4e08420c8905e7c7424179707a9000642f1e0d02062107348690419020641013480a0405ea000c85e1c730409c2199107b0802841cd20f010640872c404d20bbf8d9082eee1792000c85dbc10843b8205c105d9c69041e020881032082ebe0cf20f65055f42a9e08420aa70ee042eae187219490061808aa09f71d0103008140c36b204fa811dc740404760237048080edc3ae201b30290830e43292048685d3c017c34820641021187c041a1a0f01044087434189a0abe85d1c05041c820b9f868482e6e36020ac3852081c0412821a410780832040c820ac285cbc188431d20b938d208220411220641068682a8a171f0d0905bf42e2e0c4218e90d20822041a1a190d028681134109a043685c3c1a043982058d0306806d2170707f5002680a0216ff007301fa42dee3772003085bbc6b841201012b809587c0216e71a31010040c9e08121c188173c70040fd21e0906ec8022c3de20df0819dc0d8c06010aeb8e2482baa06e704490fc642bfe16820afe8199c79440ab2043e81b1c0fc43161030b829486c243642007f8d08872c434820f01044887c0405b6190c81c5c24a416d102738e8087f840ac201c105a0878041382038901a083ae433821da104888240418e2042e81bdc148403fd02eb85a08754216df0c0100b880dc40605039381348003203470e810600828841ec202710180835041aea01a3009142d6e14420f610de0835d416b61d8081bfc1a043a82064107c687604050203a706c683d8409c2078c8181c30040606017085b3c300416ce017084dbc6c84077e031a81f7c0c6c3b0203ee810fc740401a2) (ReplayFast.packedGroup 6 0x9d1038741b7e18e21e710053878420ab7055b02ec81b7a0ab71c010600805043e2206f70cec8276403b21ed9076c81b6435b20951062c87fa41192055702ad81c0c08b1065f8f68802240cbe01428381c1064176e0bb30d9082b640c9208590381873043ec2008b0197c3c040cf20bca85d9c684439620bb30c404155e0d260c188125c730415b21b2104db868441e9a0ada836fc700418020141016c8736435a21de90fc4833640cb2018101db81b7c0be704d90349c2384056d04fb8f68802240bed06b3801081ec20d1f1e59054442a3e3982069107b28690411020aa10c4082a3a0a3f051f034781a441eca1a4104408750431021d81013a86c820d1f068f0d90868443c9a18810d208008411021d4103a683ea401021d81076881aca0d1f0e810cb0809d41f621d810ea08690439120a4103474147e3a92051f0353c760403bf1d410fa0869041e020691064483884157d051f87688055c34820a4100d881b240d2206b3874082b043f620451011082b440d66195105fa41ace398206b3055280fd40a3e1ba9006486d6409b219690068875641e22009100ef80dda0a3f1cc101fa86ea401921969036786d3404f60b4c8359c3fd407e90157874081a0432c2089100b0879840c82066101c08055c0602079906a88078405020ff5056b87d9400420f690355c3a341be1015787408796408a20a890d448008437620ac0832fc16dc0cbd06678e00805040cce03a90ed48049c02ae06ab054c86e8417d203e902f4877a40b4606b30351c1a0411c20c210210877040b821a410780822040c820679018d83d94001a06af01a681834071506678e608700402820667054c86e840d4604930cc882d4c070e03a101b886fa411c20bb70fb08056c0a921881028f80fd20d47065f04b08124a070f038707404199e011e06670448866440d45065f82a98197c332206a70e0080504153204930dd04197e1d021c0100a08199c15321ba10ff480604076e0b53032f80e84070f1d4d06a680c02092708e102494197e3982014100f180d040dc208e105db82d0413821f610ff082b840a0605e9032f869040c8207a904f380e1c00190553874081804380201410cb080d641c1201a9060c80604076e0b53016d864a40aa601e301a083a843ca206e105a087a8400a209c107f087f84135201a10fc882b84040204fb034983a0432c2064104f387d941eca194100108220419020a690c408250409de068e82dfc050405321c99064c816fc030203b70148806a4380205f302e7874040c020291070c8756403c60341075081b8416821ea104e083f8410220ae1010080ddc09b2024b07408155c34820891075880c0407ea04510197416de1d021c0100a0835640b6e0003031980a643932049902b7831643fd208c903458155c34820891032080c0405b604510d0c82b0412820c8105fd41a2e33a20d910d0c81a2c3f620ac105208250434820c81032082fee32820419022c8157c13ce08588339c3cc416c1055787408658439120a41034882b0408a206838585822c20adf1c0104b081a1c1d0201bb02b781a0c1d02054b02ab80c020adf0e810e00805043742056f022882b041482065282b7c152c0ade06238d20801620adf00190fcc418ce028219610319815bc12c204e10cc8831643fd20fa1031183a0434321ea9033983a0402920215033586904371a0bb10fd4819a40c820bfb0d90872c431020f01044082eba17f7076107d8871a408920869015a82fea0adf0e8100a08145c0ade064302f14300e0a9a1ee080b7c71a410d105e380a08198c087605e301304191e112205578e40869041902069100c5c120415ad05e38e608178c031605570d208191a0bc705e3031f4062e1d02014900c5869043732061100b74062e39821a1103488062c3641056f80a0821840c92064302b787fa40876026106018178e348205e28601c3a040d021cc10cb0805843cc2064102a5819840b670c65072c8298415ae07a902a4807843eca0281001086534129905e383488179e14a61cc082b7c05cc3982056f022c82164027e1a19016d8142e0a16089080b9c72a43d52061905a980b6a0adf1cc102b78152c0a171a410285415be1d020451056182b020c671c0100a086224374208c904b0870040c6603a90093813a41b521ea90fc482d24027e056f01048652402e60c210f048770401220377078883c04082219e1033c82d043d42000d07288194434f20c510118405ce3292061506108184e3b820f01030fc19e4001905b78300870040282018101db816dc024e023301a083a843ca20b410f50801441fc21999018c826643f220201020783cc40c06029900cc81fa417e2061f03098183c16a602db0f4c83a640c0f0bb7030d42d4e11221a4103488025c16a506138e808050415320bb706a08184c3a02014106108098417ee060682fbc7004028205af05d1c2e8c05321c99064c812640bee017301248258439d205e702f1870040b6605cf02df801cc36020181052080a4434820e0903208398408320e1906a082d643ab209e705fa8300c36b201b5005b8034438e21bd101354179e0bce05b302c782eac030200190e0081e8408320e1906a08186414320487010c8175c32920313074c804440812033280b9c18041662017302ed817ba175700190d0c4176e0c0205b302ed870040b1e05bf00c08350405220e09020c80a4416b20c03005b86b841682034100d98148417550c03808881b8413820ae101ff813640ac7007305854163e380205b704648106408b2013f042c86c04148209410d20832040c82194104f3405ce3802014100e3839043742017302d58106433d2013f02f4865440b4e1a41034882fd20b3f07e1063886944085205590109410ee0842043b02e042e8e3802014105d18050c1c821ba10ff48222412c20fe902cf8163c024e03a102b18300c0351056380a0872a40fd219e90df4819240ac5059f80a0865840b3e014102b3806a40b260ce10d38819240b0e06810cb0805843cc206410d348198414c201e10140811a41d1a)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1e0107f080ae403420e310318872e40fa201530e808180403ef0c0101008764416c209cd06f480734050a0e290fe841cfe3a02060107c087384084e073f048080b041a6202e305c0835840ac20f3100fb41cfe0c021c0106008050435c2010105a0878043d9a19c907668380412ca07d10e5c81d5c0f57060103ac83cc416c21b29025481b34050907e7870c81064359907f380a0808d40c720acd025d81f3e084205c10d20822041122008103e3c0bcc3601005b85128016c0f8e02250e1283094084a082500128034a00b71fc507e281f14378a0bc501e28034a0f8f1d01030083e040f8e02e90111874141a0a1dc5028286414120a0dc50ec2815643aa21f9105a0801443fc208510f288738406ee0427016682e043a2207d90e6683784008a0521022d8171204471d01030083e04044601850f4283a14338a09c5034286a14038a1ec5076281b14358a0de101a083a84158a1e51037082d043d421e010028827041fc2043907ac86464026205e100d080b143f220ae10e708784406ee0ccd002d81804380207cf030082cc41c5200c5001881fcc04020f3105b0812a43e8a0e19022d4088e3a02060107c08088c0fce060107c082cc40f5607eb039f831c43ce21e110cf087a840bc21af9076081c141a8a00d283f5c2cc43a8a0041006941cfe3a020601059881cfc3a020f8105988034c128a070500a2879140fd61d0103ef82d0435c20fe1048081f8c3f22005104288794439c2037706f086284099a05210c668011408b60e4483d5c18041f020b3103228321401a502238e80818041f020b310dc286914148a0b8501c280914388a022303d582d043aa2041101a087fe406ee0c45070c8116c0fb507ab8e8086b841fc2090103d58064c10a20ae10028827043f2206e1020983784108a0521020c815de08b60f848111c1f843ce202230f0883e140822085105a08014435c20fe10fc88104c108a0419022d41f1e1f020b3103e3874041f02057703df81eec082219e1042882b8416821ea100288270435c21c7902f087e440dc207c30cc28156a0f771d0107c0873843c2203770213826143ce21d0107c082cc40f76055b878282c141e32055a83adc74040c020f810e008050401a61e05070281814340a0a05010287014180a0405040280014039219090466803340eb61d7103bf81dcc17021fe1027c82d043d421d51020880d0433921ff907fc81fe406ee09f9070c8077c17660bb700e1814841df21949022d816ac0f6d01c38cb08378403661c09037c8116c1df201c304b0876041bb21b2106fc801bc17ea07b28037c1a4432821a4106408055c00dd045b8ca48116a0ee70f81055c81dcc1bc20341037082d0413821b4105708738406ee03430e8886f6413f201f90f7c8386415b201df05d986c841bb21d8105cd815aa0ee70f81029083be4329205ab008880d040dc20b4104e08666406320ae102b88738406ee09b904fc816e41c32024905fb416ae030201b9037c81e9c06ee09f9070c8116a0eb70693057c4034e01a6075b02d581dcc0f2d05ab8e808180416621fe1027c815840e6e0b410f50878041b821d51020880e2431f20e01075c865e439c2017f0298834c43a621ec106f0804440a4201b90f5c86ae411f200f9035c87de41ac205fb03c98700402821f39029c816aa0ee706010598870040282077303bc8626411321b790f9c82de40a7203790c80839041e320693068c875c40e56059b0290875e40ece0b41020880ddc07fe1f4d0d8c8011408b7071704b082fda0ee70e8100a081dcc0e6600fb0c5c8116c034e073b0c9c823840e95073b87408050411c2073b037d81bfa08b71c0100a0868e414720b39009c80d641c1201a90e1c8116c09f6023b0d708040416821e01020880e241d720253038b8136a0ee71c0103b9862e43ae200b706bc815e435c206a9008082d043d421e01020880e2416220aa9075c865e403ae073b03af868e41672013901ac83824387204fb012982edc03be078283afc3a041f020b3100a081d7c0f1606fb8e00805040df6074b027d81e1c15321ba1014882edc03be00e280ebc238403ad05f78fa882e0203af0141059c804e403ae01a882dbc16dc0bed074b8e00805040fe202b7031c41bee028206fb0f1c41cee38020141005c834e41fe20e39015b828e208b71d0103008116c03ae1d71039d81d2c3fc20561039b82d043c021d510208838040ea5073b830081f8418e21e710f088104433c2085105a087a8400a20fe1040887e4407c21b6103ab4075e3a021c0101ac8382400ce1949061c8148403ae0737039d82404040e1ae1008082d043c020389075c8094c158d023b8e80802dc12021de100884116e1f021949026d875c4002201110120877841572045a826dc3e040d021c0101ac8382418320c3900338148413420011055c802dc338209c100e082e0431a21b0101408250403c204da8069c700402820181037b862e43ae200b70d7081aa4355219c105a087a8400a209c1020880d04155202a900e08034c11c20e09011d806a201a70e8100a08034c15c6072e82d5c64041c8202b7068c42b8e380201410571878e41c720639054c86e840b5601b3029082edc19521f61038b82f043da20ba28571c70040df60ae303f880adc34710ae38e0082b8c1fe20e090e00806cc0a4202910104806ac0e3d0ae3815b828e406b20ae3039141bee38020239015b870e215c71ed1004482e8a04a70419070c82d643ab20f1100488704438e202530f6081c440e810723839183e04056e01b301208148417020c39038b810641c320b590eac8744415c5071785db8077c0e2d05f38e80818041f021c01060080504096e055b016c873640bb21ad10ef487e2419b2065905ec83e841112018101db808fc06821e51037082d0400a209c107f0810e436821fe10fc882b840a0605f3037d4156e38020c0100a087c440dee19d904ec807643db20ed9036c86b6412a20c590ff48232417b20fa104448156c07b2065f02ab82edc03be07128381c3a043a821f410d2083c041482) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x26d066a871b434620f2d0628808b4158e1b310e98839c43e5a07d10e5c87c44146201cc8563c74040282090101f0831c406ca0c6d0236821b40e8a00d10652415de3a020b310e00805e4104e04d506d6800c41e8a1a310656801b410521fad0e7c83eb4051a0731079682b543e5a057507ec4209e3a021c010600805041ee20de9048081eb4105707d10e5c82ab215ff0b310e00830040282002907bc81f4439720031026a82ab20faf060107c082cc438020c0100a081f5c375a0bad01d6815643aa204d10c9882d043d421e0107f080ae406321fe10098806840c62020105c086494124a0179001483de40fa21cb90018876b4155907d78e8083e0416621c010600805040fae0d6102ac80d6c0f721df9047c873441046040906f4836b40b5a0fe1059283804335a04ad05a087a843c02005104e086594082219c90766823c4135a01ad03e681fe41552010102b087ab4315a090105c083ab4324a06ad0156805e411421aad0f9682ca415fe0031072681f443972072505568331411510aff871486ee20faf1d01030083e0416621d51026882d043d421ae1053883f8406321fe100988149404020b810c9280ab4124a0179003c83de4114200310480813541bd2081507b8418ee3642003303c8818ea09b71d01030083e04166204db0c9281f5c3aa204d105a087a8435c20fe1049880c643fc2013102928208c04020b810d9682cb417f20aff026a8240400621cad0456868c4195a0b1883ebc74041f020b310e00835840ab21cd10411837a41fc20b250700812b416821ea10f008270408221ff9047882aa4020205610c568240417021b2d005682cb417f204d50018822b416320f2d029887cb209b71d0107c087004168e0d6102ac8734410460de907f082c941c020b410f5087804082208f10554804040ac219710480824940a620b81005687cb41e590b47830083e0416621d51026882d043d420fe1018c87f84026205250100865c40e5a092507bc82e0400621b2d05968135417f1078b87c082cc438020c0100a086e143bca1a450196829143a5a0b8501c2835541a5a0245014a80f141b2a00250e22814b4325a092d026487954034a088905ec83e841a12078b008a82d1c01c61d010e0080a94174e012d0dda823c4345a0b41002886b841fc21f91026d81f5c105504db8e6082d4c176e02f30fb0801cc14a50b47801a82484168d078b83c5800d405220b4280b3c389402cd0b43847082d4c176e0b3305a18023c02c5078b83a98038e3d520ba70dda41d4e0ea601810f16838b40c5a0d8500718754409a21f9105a087a8400a21ae107f080c640a4a1a2d03c5870041c3204190c788311409b6084483c5c74040c02045b05db83e140f16002d0480812a4040203910cb84038e01c60827057f815da104f1d0106008209c164a0e010f50878041552042d00808240405c6082d02e14209e0c02082305b08116c1f0a04a903ab4038e3a021c0103eb83f84164a0e0105a087a843c0208f105168040431e20419070c82114188a00e30413824020faf0419070c82114150e0c4483a9c7404174e1bb50eb881d4c08320e1904228311409b60827054382c941c021ea10f00828b4020200e3048042a1e0c02082305b0835843e621c5101004209e37c21a51011682d840eea0826826dc74043aa204d105a087a8435c21fa503288038c12021be10d28808b201c70d710c50870b20ea70bb703c581d4c1b0a00e3026d87404150e090104888053c11f2082307f082c9416821ea103ba82aa4185a08650cb841d4e3a020c0101748116c1f0a052103a981f5c3b2208230592838043d421e010554810b40202082d03b141f5e3a02060105b0812a40fad07538e80875443f220b41002886b843ca209010ef08768201c70d8500718136e3aa20b410d7083f84104604da8071c7404150e090104888053c1e62082307f082d04110a03410ed08148433721d6102ac42a1e0c0201010f008380410460b6101ad8080409520f8505fb809241a820a8683c5c1f8415fe061b07c242bfe1bd2002d029287a8409a201530300837a416c2002d0ec882bfc3ff1078385fb86524159e071685d3c006416a602db05d341f5e029e07d683afc740435c20fe104808180405c601d785b087cc4040104db8e80824041222014f0eb087544103619708129c0b443831023b86a081bfe04320b1900148175a102f0a4100408690411021d410550817043b020bc1040b41bee3a02060103ac831c412021ae103548040416821ea10f00875443f9a0e010100876441ac20839001c804620e9703f503488650434820c810448825041015073b834887434034f1a410780822443e0202db021141d9e1d0206810f5a81ad41799059b8cb080e0404ea0a890d9080f3405b60a968395c33c419a21af882b5c7d0400f60f0104e880b6a0f6f1d010300816ae1f021fd907e682e043fc2056105a0878043aa20e0100a982d843b22020080e1c7c4400b507738fd882b020eff060100a081f3409a21bcd0ec8800e41ac1055b8d1882d04126107c38f50813e20f770e81055183194179907bf81e682a220827068100c9c6fd417e907db8340806c40d921b49077880634154907ab830081eac07be0756839fc6c841bb21d8083d5c74040c020759035c83cc41ac20b610f9886ca4095207ab039f8104416821ae1027f41f8e00420fa8839fc74041f020b310e7080ffc1a6209010d7081aa402021aa902d182d043d421e01002880e24364a0aa9075c865e405520fd90f60815c43b9a09b90d5c816e41c520e4d001841eae02820dcd0d2c8276418b21fe900ac86e940f5603ff022c8011417ee071705a980bcc159d07ab8e0083004028204110cf08673416821ea10f0080ae40b9a01a10318872e40fa20305038881eaa0fbf1d0103008700418020141017481f7c0e7e04110cf08673416821ea10f0086b841fc202b902f081734034206310480872e40fa202e3010081d640d7207ab038883d0439e107df8e008300402820c710f3887844082219e10ce682d043d42) (ReplayFast.packedGroup 6 0x1df022d8760419520521032fc09d40abf19610d908157c3a020e8103408166c0bde0bf501fa8690432a201e100d883b240d920c8903578683411760f6d047681434179a0c6502d886a9406021df10ce883bc401b20a97048086b840cbe0100854bc31c407c20935040882d043d420fe10268821ca0b370e810340865840d221f650e868690400420f010076805843cc2064105348693435121f01033080e040b360a970286864341546030105c1830a20b370e8103478166c0601068f8740811440d1d059b874081a0402920799010a8166c1aa20bcd01b680784152508cf830086b8402020b410f00875441c02035b04118080416c20d610f98808640fcd055f8fb682cd417ea06910d20805843cc206610530402fe174e00bf0d0c817cc0c66055f00ef8217a0abf1d01030083e0416620141070c8106402b20459010c8157c10760837045b8233c12021a510df0815643aa204d10fc882d043d420051028c83f841262013104088194410a20ca5041180f4c3c220357028880cc419a20b810100868c40e620f790418800c2017f043b005f809840e1e0ac300ef829ca075f02d1042741c3e1d0203d9038780524075d070f82f381a443482051e805fc3a04166a00bf038780f640a3e1a41002c829040cee1b00828fc3a0411221d4102f780c043b021f650ca08128407020021064086a2412820a890f2c86c020e1f0e8105a982b0c0e1d00bf874086744029200bf022d82b0c176601df028f83a6436020ac10ec0814840fee1fb105c883b4415a202210d90815b402ae006f0d2081b2419120f8105fa80fd432a201e10dd481abc1ada1a0d0278822ec366a0f6d0778828640812009102ab831440ffe0de1055c82e0407920a510e7881db43c021b6c83ffc3a840ffe01d2805fc7404093203d9070c81064017e0a19030c80864116e090102cf815b415cf0b0b031981a4415821a41056882b9a116f1ae102eb822da017f00bf0107869040d21020f858582fd40386195105b68157c369900bf874087504371a0bb103208760415ae0ed10fb28650407020021064087d84349a1a8904a08652406da0a890d8081b3c15a2021500e181124056a1b4c81d7c098407961b0101d78164e14821a4102f740f2e1d02079902a58192c34820691056b429ce14e60ac0828fc2b0c0a3e1b0082c3c7b44011205b68199c7c440eb507b780e183c920f1f1a41044880b6a0fc707e30da4407ae3a021f8502988358439a2082300f587382156702db05594004e35c2010105a0878043aa20e0104118053a082f09c103f08105a034f042100d387702037f196100df417be0c820ad682c7c070c3ad905e381358178c3172058f05d3817ba02e71d81058dc2b0402060b1a82f7c3004076a0bb5003a874640f6a0a1902f7874040c020f8105a982edc03be0bb305618119402e600130f688186c1d32052102b7808041fc20b25070081e3c16821ea10f00824d43aa20a2d0080805b415aa1d610427824041bd203e105b081edc3bf2192501568159c13aa061883c7c74041d020fe1070082d043c021d510080815640f1e09010ce8818da0f1f0de9030d83a6200271d010740876041da20dd90d90837e400260ac10fd88114435820301013087d8433a202490ca483a640a42078f0e808208c0666058701e54004e3ac20ac1038fc74040c020f8100a087ec435821f610ca483a64043202d10290820bc0c3202010e688219415b20fe10592838040e3e0d6d05a087a843c02093501a081f340202090101f08004c0f6d01738e8083a040c020f8100a087b541daa1f5900b982b043f6204510180867440ace1d8107688376435821b21013087d8415b202490ca4835b41d32052102c981a6405a2020107f082c941c020b410f5087804126a034103e681fe40202090101f0802b408560013835680ab4124a0f290ed080604379905938e80818040b0e090102c98004a0b0f0f8106f4862a43aa204d105a087a840632081101f0802b4085619250492805e20b271d01048086b840d52010105a087a843c02196501c4863e41d72068b0217868c43752082901fa801bc3431056783248056a0bdf056d0319814a416a601df05d986c8408ca05ef00b98192410bd05ef8e8083a040c020ac10fd882b4416021d81018087b44332206490ce882fdc0c320e9900a1808640402078f87f08380416821e010ea8804040f1e055881e5c0f2c3aa105db8592838043d421e010516805b415aa1cd48359c1acc3ec9033383ab818020c4703010fcc8188c1121058f85d3838641431026b8340873041982074b0f4c4178e174e0a19070c82e6a16370e81025086b0406020b1b013041e2e1f020b3103c2865b40f150baf830080804109e085685fdc0c4c35c205d705a0876443aa21c188345c3e04015a096c82b7c1d6402870f3102548050a0c670941064081c8a0e271d6101688213c0e2604a9038983cc402871dc905b083aa409a21ea104cc41c4e0c02082f0100873441fc204cb0d5c4155e1ca2016d032fc2d043c021d51070082e8a0e471941058541c7e1eb207f905a087a843aa20b2505d1c208c16c1048382788120c01de1ab88397c00cc108d0297820481564052e0c2c8415c6e941412082a8571c2e043fc20b410478804b216f706910ca0869041902089104a081f1a158f03f500cb8040a0c770ad9031d420ae0f9e1f608413c3e04166204db03eb82994365a1e6d005682cb415fe0d6102ac81ee411f208230204836b41fc20b250700866b4095a0b410f508780400a209c10ce483b343ff209ad0554804043d5a18ad0413820ac377200310726805e419aa07e682bbc6904112202f2857fc74040c020b310ea88134432621f9105a087a843c0200510d70814641fc20931021c839443f4a0e6d015c86d0406320131009a820443c6206510336806840a4a04790162818c410a21a2d04118080415fe05770d3682b1c1ee20de90480820ac1ce21a31007c829b41e8a0b7a8415c700418020141041542b1e3a020b310e0083004028204d506d6800c41e8a)))))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1f40806bc035c02390b1785fa81a4434821d41058b876020fb706810e3086c04148205a70d20803a416190283831980a0a0d0719610ec08750434821c89052081a440d061a2083a9c3a040d02014103a98073e3d6a06b50d9c82f643f6a0027068e41d4e028207530f1c82f643f6a01ce8389c00340f521f608111c15c40e5904cb8d2083c041d92069107108132a0ea70753046bc79941cca05f50ec0875043e821a41078083b240d2209d1071080fd411ae059a83a9c073c016608d68373c7304023605490d9080984332201028059c006416a501cf8e608073c054a00190fb082f2c03e70c89033c8313434820f010440819043a1a075786868132e0b3603f483e1c74040c021ff9028e82d043c021ae107f0864741202020104118144410ad06ab8d2083c04123a0691071081dfe07ea054305fa40cde1cf2003082b7c18040ade055902ed808043aa2082302adc00a41052055a82b9c102404321c1880e7c10843b8205c10d2083c04110206410f80802041eca03f502cd86c040cfd059b834081434321a04130d5280a02035f0921059982c0e02c60b0307b041b3e12c21d808339c1a0432c20e15048e81a44023a0c0d01fa81034374a020c846bc3a043c3a0e1d01804163e0722020081cdc658407350ba383ba8194416821ea107f081344174503838ec0801cc12c2038302a54195e1d020141021d8055c0cae0ba5031282b040b4f0a4104a086904190206410ca082b5a0caf0e8100a08195c3b8a099100c881874012a1f1504e286de4028a024501d287694343a0a1d0f1c8169c32c20b0b031981a443eca1d0d07b28690400420f01044082ec40cd200ed0074805843cc2064107d483da4112a1f01033c862040cc20a8b043a8163c3ec202a5046b4163e0b1e0499070c81064383a1bed010c819cc16620e79050481fb4081205590ea882d043f4a0131001883354043a07a48339c0f4438e20c1d0ca8817420b1f1cc1050481fb40f520b3b000687074054a001d020481c540af6089f02c7830740d8e0673036742a2e398200190545806bc0f5202a5000642a2e0d021f61013082cd41f620eb106f882a2c1d1a1951014082b04009a0bcd020e82072035f1cc103d480034003a01ae82d3c7fb40b4e00190561865840ffe039b82f7869043912039a83ffc65840ffd0a8b834086c841852032f067683a3415160fec8197c1a041be21a0d07fa8179e049a028083ffc7d9400420a6901cd4169e10ea1f1102d381c540fbe02a50fb082824398207ed01e981ffc0bce032f0e8641ffe08320827010c86fb20b4f089f02c78070a0caf0141032b836940b4a1e410cd283904134a01a502d3877a40ffe03a10f888050405de1ea502afc227c0cbf01410f528163c01a507ff80a08006416a60bb3022d832a407a607ff032f8258402d5065f80a0876043bb21f61015287a940a42065e83ffc050436420df903ff876040abe0bed029087a94054a0c210fb082cd40116059b078082fd43c4203ed0ef641ffe02821ed104308192400d605e90cf4808640bb503d3835c815ba0bb71d0107f08380416821e010ea8804040ab2040906f48176c1bda0900832fc197c3b0105a7874081a04028202ef0f52802fc161606910fb28743434820021078082244371a06410e76829a4351207b107b487c04113e058f01d0800640b4e1d8104d880f4a0b4f1cc10cb08022412c205a70130866c41f62054906a4836c4089a05ec832bc2e9c0cae067701528308412c20ae6832bc195c3b020ed103ff8073c04c21ac102b980cdc0bdd058f83c5821aa039f0b3507408164c0a3e1a41002c82904036206c90d0881a4419120ac101fa82fd43f62045105c886b0404421ba90357817e432a201e10fcc87d8433a21949046981c7c039e058f03bf82f940d0a06aa83bfc74040c02077f035581414320a03b50c8a824143b0a19ed02ac8070c3aa201fa83bfc180416620d4504f6819140f021b8102c0876d415ca01ed02418070c0efe07c304354163e350a00410fc0836043a321d6d0fa68163c3e2200910788821ac39e204cb0ff041aae0c0206ab02da87bb4199a1f11004883c4439e2038902f082d043d420fe1026881d5a039f1d0107c0808a4130a058506da83bb40e561f1102f08073c3e5906ab835583e04166201f3005981b9c348a032d0522874b40a5a192d049686ed40ea601c3037641b9e0dce02228059c3e0416620c850d7680bb4176a0e450266802cc0e25071f870c865a20e271d010204802441e220a970389822dc120106e78373821ac36421a0d06fc822ec0e3e0f6d03ed407ce0c020561041d8780405a201f2838fc74040ada0a19038f822dc0b3e09008373c74041c3204190467824040dce086b02b6818641432021902cf41b9e107607f7010c82bb20d5719b5008a878543fea1f1103ef874041d020593028f8690400b20a410d0881a4419120ac101fa82fd43f62045105c886b0404421ba903578654403c21f990fb08674432921c65035586c84341a08bb07b681f6c182a06e7020483c4401220a97035b41aae08320827010c810520fbf06f303ef4147e1d0206810cb0805843cc2064102f7819843eca027501c0800840a3e0f6903cc8354403c2028107fa81aaa0b27007302c986c020fff02a501494195e12c20583032b4055e3a821f410d2083c040d220e21056b4160e1d02008904b08160c029203cb00e386c0409320ac28111c02fc05da0bb50f888088a0cef07ef0387c3a0432c20b0b031981a4400e61a410074805843cc2066103698760412c201bf03cc806ba0fdf1d4105c1c69040d220b0a805fc05040b0e00bf05c187fa20ae7057307b242e0e1d02068100a0810ec170607ef01d08006416a601df0585876040d221f650e86826c43482002107808190439da1a8907b487c0407a70381075887d841be20ced074680a0403c20a93018081a3c089a190c8549c0bc409da18ec83f7c2c2c0d221f6507b286904004208810ea083da4310207ee85c1c05043bd20b8300e180e8217070141000c82d4c1766) (ReplayFast.packedGroup 6 0x1ed1034181fdc32921c6483fbc1fdc1c3202d1019383052177f06010427808040d72194905df871920ce70601033987b44109e0201048381ae400ca1b290254873c40ae20f410366812e433421c9d064e82c620ce70601034183b440ce602010e3282e6c08320e19020a8305438a203268583c6d94093a090705cd810641c320415060a83c44012207410f60820a4160d0907830082cc4109e0201035c86ae439e20ea90f608241c3532189d044e86f443ec200310210818a434820e6100da409ce04e61b650605811943fe90c0b8f888119418161ed1030082e6c08320e19020a830541e220091048582c4c16820fe10411808043e62021901284302e0d060ed105cd810641c320415060a83c440122090b03398719408120c0b0565c1804104602010e28809420ce7081705e0868843ec204a101108108405461a410fe081f0204e70b570ffa87c4417360b63820c83864082a0c1507888024412160a870605c3f84335a0b410028810440712009d06054242e3aa204d10fc882d043d42005106888178410a20c0b83a087cb438e21ec083d5c1bcc06b607aa83fbc730415860bb70d1086b0404c21df5015082a84342a1a410010832243ba206da8341c3a040e060149034142c4e082203890f96873c43142084e83d5c18040de607ab0f388054c16261e1082c7c180407a6058f03fb4083e1d02041300a48083a07971c0106008050402aa18e1000087954139200d5032a8695414aa1a01062a82804014a063702fa807440da206a6831bc30040c6e0089076880f2c05320c0b043887aa412150c0b86008059c00ea0c0b05cd40f2e39820c0101e5821c402ce007505b18158c35a2027305a8819cc094204f50d10825041902194101fa82b2c0a920a768139c289400e60c0101fa8164c3752095100c0809cc016e1ae10ce082d041382034100e0821ac01961b650201409ce04e6066505cd409ce1802017107888024404e61b650065409ce0606086b013982fb4147d0b638600862e4011e0dd50060822440dea0b510d2082204148201b1036481a44399203f5058586ea435a206af046987c4415821fb105c88088403a6017105af82d8c03f6038881e5c30041ab203cb0141828941216195905b38158c0b26046505ab42d9e08ca0b6706ec80d9c16ae0633036942d5e0be6091281b3c3a040d02196102d380d9c0d221f650d20800843f5201610f308190435120fa907b48198416ae062303cc82b041aa21ac100f080a041fea1f1d06f842d5e1d021cc10632879640d1e07a900e940d9e07ea0b0b02f786904036206c90357838640d7d0b678600805c416ce036704354188e0c460e808141c300416a20c0f003a80a0c372202f3044880e640dea1c8103238690400420881064082904036206c903488322405921cc9024080fd417ea0b0b04f386ea40d5e08d30d6882e1c3e220ac10fd882e44044201d300b882d7c16ae1b65040640a0e1d020c010339805243c920283025082c5c35a21a210f88829040e02094102d3869041e020c8104a8819043c4206790ca080fd40a861b65053540f2e3a020e81030083e040d021cc10600862e407960b510607801d40ce61e25009280524050604a1048082c5c35a21a21035480404338205f90f88829040e02094102d387a843c0209c10d2083c041902095103fc83804038206410f1086504040209e701fa815440a2a0829079487d44170218d1008d80a0438c20549008e83c7414ed03cb8600875c4121506378600818dc12170ba7003a4303e1802075305a8418de1d020c010cac818dc02920c0f0c5c823040f220c0b043882d44121e1d810f6881194121608e704a8821ac07960b6f0cc8838641766015a8487c75040fde090e81c7c38640c2a000c8607c30040d061ed102c986c0412a20a410d2087504181e038f03ed875c4182d07db86008242c182f067305a840e3e1802038f0438418de18020637014c87aa418160c170438418de18020637043880a440fb60c1780d581c0a0c6f1d0107408180418020637038187b440b260951060b875c43c4a012505a8824040ce61ae1008080a0c16821e010d6880e241c021f1104278080415f606b90075869040c820c07034080fd437521cf1048386f4411450c1787408300412160b51033982bec01d61a410fe081f04182e1b650132830341dc2071d0f1086c7400420f0107e081c043a1a1a2101fa86f240d5e0f90860bc3a041802090b05a8819cc3c9202830d6887c4415f600eb0d20814cc180e0a6b85fa817e414d505338740819e4189a0f01044081c04163a05328535c74041802064104f381544157e04190467838640962090100b8871c439ea0a49078887cb414d60f288075c3a041482091d0299418de180218b9031b8254401d61ed10381403ae18021961048582d4405e61b9104488690439120a410348803aa18270f3504064303e180202990f548302c166e087080e9c0c7403a619688381c1c0c3b01063787408169c0c8e06368605c300405321ea9043881f6e16a6008e857dc1a0436020a4104a08169c34820c8100748650415f5020f810782dee16f607db05fa4301e3a1a19410780832043c4209410299c0474144f07c90d104083e36020701078087884054a0c0c80e9c01140e910b0f8788802440e610b778e8081dd417460b410f128049416ed0673803980fd417ea0063032086c040d021bb10380800841e020cb50f108150c0ce6011d0e308228a0ce706810cb0810343a3a020c8209c3a040d020413018082244073206470d20800840d220673078482bea082706810e6086c041482008104a08169c348208810640823a415420641073081704328203f505fa8279c0d6e05270270877d4036a0413058741ade39820103016541d4e0d020c0100a0865640ea6059f84ba87a4431c20a9905ec809aa0ea70c0100a08132c0ea60a35005c871541c720bd90fda86c0400320ab68265c300402820f390664818e417b207f283a9c3004028207530d2a80954014a1fb505d3817d403a206d10ec0875040996)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1d5900ef82b0c0bf6070f8d8081c3c0b061d8106ec8147c3482006f00d881b2407ea06af035f417ee1832018102fd862e4073a00b703c186b8418720b41029083504068209a080d5c11cc035505fb80d58306416b21d5905db82d4c03be0bb30561817ec0acf1f61056086b040ace1d8082fdc17ec1a8205210ed080d041d420b410f5086b840bc21b010495814a4364206490573424ae09b20ac102b3824ac3b021ba906ec86b0407ea0a8f0130406ae0356008f044880e64348200210d08810840d221a150105c2b1c041501ab80d5801cc039501c3834983f520fd71d01030083e041ab21ea904a3875c40f5607eb01d9c1414320a090500828156403021d510fc882d0400a21fe10f28821ac076507eb87c082cc40fd607050e4286c14090a0de505828060403850b63803981bee127603f480e1c070c05da06fb021081704176e1a410440838640832064107b281334319a03f505fa82d8c012209e70ca4876741c8a1cf5010c810240add06fb830d839140a4203d3031f807340df6091104a7876820c7f19c900d082d043d421ae107f081344126501c383198134c1a82094f0ed0814841c8a19490fb08308435320249043686d0415820b410fd886724060907eb830082cc40fd60d4504f281914328a0ee506ce83c14030201c30446818cc0ac60b830269818fc111e086b0ff0865241682059d01a08034a111f03b7011f80d041d421e51037082d043d42005104e08146408721b410ff0864640dca1f9105708140c1a82088f0ca481672111f1d01074083e043802014102908223c35320261012482b0408a203010ce88240412320de9062082d843c321cd10dec873820c7f1f610d4c828240b3a052106a08768406820ea10f2881b8416821ea100288270435c204390ff081b943f220ae1043583504111f0ac104474105e082e1d0080e1c740415ca01c30f88821ac064a0da10ff080704168209c101c481dd41ff219c1042582404122201ff029081674333a07f70d72838640c0d07f78788808c2128f05810c8a836043c2a02728107c083c16371b9101798224413a2064705c182c6a08e7064700478164a0fd706010598809cc05f21899044c80264133a1ce500ce87c640fd60693068c41fae1ab207eb023283604105602650ebc4134e0b82088107b282c2a0fd71c0100a081fac111a05630c5c82e0c05e60d8103d583c64030204d30435836843fc20b410f4e867241d3a1a65055680c140fc20a3085c1c2e0c112107eb8eb687c440fd6020f0dc880bcc112209d1032382c6e34820f010fa08241c16361d8083f5c36040fd61d71043587f8409f2056100e082d043d421e0104e081eac06820aa907008670408e6018104a342d5e0b82088107b280fd416c60bf48069c35040a421da08139c09cc0d221f650e8683d9432821a41001083c0411020c81044887504371a1fa90d34829a4349a074d03d883ea41ed206790c4081704128200d306ac82d5c00e608c70c5c86d940f550b5785ab87d8418421a990039862e405e607f704a1c250c14e5058f87008163a0fef085f03fb824de1412093e83fbc74041d020f810e6087b440fee1ce90cc882b0409de0a0903d48114411ce1c650180824dc33a2090106f4820541c320419040683054082a0469010c86f4410860b810e1883dc216af1b650d80862e405e60b57042f802240c7d0b07858383a020c7f1949031f8007433220eb107d886c84394a0df0831fc3a04398202610360831840a9207a9031f82c1e08a20c650358418fe0d02069d031f8126410c206490d06866c40e92046906a482cec3d1a0ab085abc2d5c0c020f8106e687fd411ce1f11058381f7c0e220e2905c0865240d5a19250e3280f4c0a1e020101ad80b440fae0b468287c2cc41fc20b25025682d043d4209c10ea886a74315a0927001881ee43bf2050e8069c01cc1d0218b9004780bcc3baa00d302df80224070602ff03ff416fe0a3e1d808069c3064030200d30fb0829cc1d021ed1004482b0414120d410228830e406020bd50ce8816fc064a05528069c6d9401a6085f0f6880224083500d3826c87c4401a5027381fa82fd4375205f90349809ca03970a8300e5409ce04e6037b0044819cc183208d302b18083c09b21f11019386d9401a508d3846980c9a0aa71d0102df8105e10d60da100e08105c03fd08d38db282c2c11a5041b820d816fe0b7e05528469c13643e2200d3017986e4411221a4104834034e3baa0181020d8034a0ce70e8102d38164c0bde0b0b0d2082b0408a206c281bdc0dec0b4e064702c9817bc32a20b0b033980bcc34821b59026c86d943baa01b103648034401a606af043587f8402ae0b410ec080e2415820e810fd88114404420b9105af8234c0e3e1d5881bdc3064064e1b6501bd862e40ac6020f026c877543e220181006982efe064a0da1054e80a7403fd037b874080dec177e07030ec080524121d037b82b18083c06f61dd4820dc0c941b42041b02fd42efe16361dd5057380dee1a82018102f980c941b42037b02fd42c6e05e60791044880e6434820021052086854163502738139862e4177e0c0b817986e440f22089101cc827440c8e1a41001083c0414821a150fa082c2c173701730483c02240d850bbf85df86d940ce6032785b1824ea0ce71cc1021d823da16c704210ee0869041e0206410730819e413ce06af05c382032177f0bbf03fb81eac15ce0b5683fbc244c0b0d0bbf85df81fdc12760b6305db4148e0a46020085b1c2d8c0ce507f78f8883ac43fe90bbf8583819ce16161ff48583c18043e220b6303ef8652415860b530e3280f4c160e020107f08380416821e010ea880e2402020927047c82b0412571d01074087ec408a21cf10180879c412550b0787c080b4406b604db03eb829941e820b2d0d9682bfa0f5702e9032b41f7e0fbe07aa8139c158c0b26020f0139875c43c4a0125048b837343fea1ae103548040435521f1105a087a843c0200510ea88345407121ecd0ce481fe415520e01075c865e4055208230583819cc177e) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x34502d282f64041e1d15034982d0c36ca046503c141a4e3d520693021a42d0e0c020b430470810d43ae207ab0cc28652414ba052104d380d043ca20b41002883f843f22082301ad8148a16870b4303c1c0adc08690b4386ac875c40f56198505ab87d840c020b4304d380d043ca20b41002883f843f22082301ad82d84040204a9030b829721687052105048297200ef1d0107c080504030a1e8507428097438ba0be504e281a14350a19a505ec8083c122a0601003b82d0c0f0608e10ca4820d43e8a1d7103d582a14030209a701a0879441682005107f086d043f22082303a78148a0f070b5703c18267a168702990f5482d0c1069099f83008267c1ab21d7103d582a1403021da101a083a843ca20b410f50801441fc21b4100d087e441046074f014282d8436e20200803bc6d9408ca099f815b820d209271d0103008050409260755062e878141c0a06050d0280d54040a1c050eaa8355417b2020f04aa8267c00ee0465003b875c416ae1f610610809240ced0077815b82be20cef0677037c806041a8200770da087f3416821ea101a0813e412ad0677833b8169c02ae058305394267e36ca099f047082be43ae21949077c814840666086b0ff0813e416821ea101c480d040ff209a7037c8169c0cee015702c18059436021d810f8881ecc0d221a41028f41ece07ea0bf50dd481ecc01f21ab88199c0ccc09a60677037c806041a8201b301a083a8416821ea10da0806840a8209a28199c0ccc02c9099f8f548238415f104938598805040eb60b8501c2834b43b0a024500d282f64041e0115024986d940f16099f00718254a133f099f04a9c23840069099f86ac875c40f56194906c283e140a42099e8249c124c1ab21ea90eb8811940f1607ab04a94124e056e003483adc05040a4e0da50f1c879041c8209a5031281d6c05321ea900d487e7411c20bb305db8077c0926029f0fb041d6e0282075b0ef481fbc170604d300d7879941cca1d8080d7c06bc36ca02a500a087a9432920ca902908265c1ab21d71044f8253c10d601b3005f406be02821f610610806bc035201cb016780f6412ce0141070c8106405de1be90cf4823bc19520409058380864009609170d708175c16821d910ea88223a00971d01030081a04398208cf02ac8754416820fe1002587b44040206fb00588050c0d221d0d0288869041e0209010074878840cf219d103d483034101a045d058642c1e317208cf010c815643aa20b4107f08012c3a020e81030087b44040206fb049d802c43eca01430010814440f6209010583867440601096780a08259a059f014101678259e3d4a1d7104b340b3e176602ef01674259e02821ea503d58259c3fd101af8148806ba0eb7088d0f8881d6c10ba08f9005786d9403850b23874081a0432c2040d072c862420387014105ab8186c035201cb8132832a408ca08ef0f524186e0282061b06548072c038500af80a0802bc16ae1f61061082c8c0cbe05610f0083804104601a901488077c035f0bb3014fc0a7c059d0b2380a082c8c0352082307f08380416821e010ea8810440eea0101048b81eac11de0ca900d782ecc059f1cc101678041a035f0141070c8106437d219e90788810243e5a0a51002e8156216470b2300d7402be028200ae83adc05040eb60ca9003786d9417ee00af847080a9403521ea500578157a00df0bf70599801bc10ae01c300a08072c04ca01a880e5c0504164601ca842bc050410ae01a905df80a4416ae0c2107b08058c09c206a685dfc2c8c0cbe1fe102b082d043c020b570148834541c021f6106108077c3532004b0f6881384177e006a8493c0c6c0a6a06a0842bc0f4c1076065f051282d5c3ec208570493820bc104e06f2842bc1804124e1d5105a08215a10770561041d878040b1d085787f08077c070202010f688760200df18b900e1802bc0efe1f6100378245c3c4a1ae1008082d043c021d51068a83804111e01df01c0876043da2084f0035812a40d7208568129c02440812025305d74223e02820e19020c86fa40ae619e88037c050400dd00af80a087a940cbe00af005b4070e02820b5700e18072e17aa1ea480e1c050404ca006f80d4806be052201ae83adc1d6c36ca0bf7003742d5e08760b568355c3d94110205c104774212e3a021fe102b08070416821e0104e08104407120eb90ce087cb438e218a10f608212c1201075b8ca481d6c0d560bf782fa81fae3cca0e65035341aae02820b3303558197c0fd60bf700d481eac16ae08ee82b3c69040e2f0691037d42fde05220b53059541aae0c021fe102b082d043c020d15070081aac05220bb705fb81c5c3ec21ed1027086a6404020bbf874881ae40eb200d9075441aae028208e700d441d6e028218b903ad81aac0fd61ea50f1682efa0eb701410c5c81d6c374a1c210f52875c40351075b80a081aac0fd6075b0f5241fae11de077f8210877040b821a410780822040c821e2107b281dfa0d5701410fce879941cca01a90ec0875c43a821f41035587a920a4f0bd9029381fac3b8a1f150dbc80514143a027306ac87aa40ace01c28547c1d64313a0ea88495c15940ae907838d4c87d820d7f04110f084026e3a020f810d7087f84013505fb8598803e41f3a1a3107e8800c2038701c302fd801be00de0b57030b42b8e1f021c010571401be0876061682fdc09940fd901ab841182b2c0162085680e1c070c0b4e07ab04b74070e16ae0c210083c73040df6010703484159e36ca02a50ca481c540fda1d7102908239c129e07ab0435806cc13b102738349870e20a4f0e8103ce86e74173a08e3052081c040102094102d3869041e020881064082a840c820e61044a819e40b82194101fa82fd40d5e09e705c3824ec0a4e08e10dea4149e1ab2080d015287e640206052683f5c083c0fd61b65013987aa408ca09468139c09cc056e0fd48139c0adc04e6029901b8816a43ab20b5905db8077c17660ac302b341fae0fd601c300d581a4c04e71fd503ea8346404e501ab814c87b540332037102d4806ac3baa) (ReplayFast.packedGroup 6 0x1c01045b8140432020609048b86b840d52010105a087a843c021d51068a863e41c0208230e0082f2c00f6005f0d2082a8413ee057303eb427de12960c210fb08231c077d05738e008386408321e0902b980d22077f1cc1036087304054207a9063086644001a1b2101df819e2179706010e008726409d20da904a587e2416920c210fb08092435320bcb03c5869043a8208ef0463827da0f170681048e832240f150bcb8e608190434820c8905e5420be380201e502938340216ef1c010152821ce116e06088293c3e840d2508b787d0822da04cf1c0101338149c07521c990274836a41f421f8905a4813240eca0909068081404320218c90c4481824054a1c0104a5821cc09b71d0104bd80f4c138e04db0480837a4102a1e71054b4136e1f021d6101708136a1297068102108770434820f010448819043c420679017981e2e181a1c0d0006866340922045d01404149e3802052703c58252c0eca0d0102808640431921889030480a9416ee1c010473820bc05e6007b002f86904371a0bb1007482bfc0faf0209040dc00bc11dd0aff8e8083a040d021c0104bd8271c120219d10eb080c0410860aff04638206c0ab207d7020480f44314202e1031d8782406920b49029982b64161a1c61039780dca10371d51040d82b8a15ff0e810ee0817041e0208810f1080204144e1c0c8571c3e0438020c210fb08231c04921a99046481eb402f20b190c9282b8c3cda00ad05968757415fe04a907b8420be3a021cc10e008224413a21a4107808108419121f41061087d84118e08ef0124823240412097b04e3824043ac207ad031d81f5c3aa20b41018c805e43cf207a9040641f5e1f02055906b0812a439a204db826d87cb4015a07d685bbc740438021b3105bb80bcc11221a4102108322418421f610477809243532020906f482054138e082f05b081564125e08f9010c81f0c06920f71020c869e400190b778e00800bc18421f61012486a6416ee087384778082216ef0de9040a8271c16ee05570439820be1f020b310ea88134416821ea107f080c6410220525063c8208c1ee20b2d057182494324a0179041781444028609730cae86fe210e70f8105b08156410e6092f047c808641fc207c3062882d041ee209d307fc82cb41cf21bf884a5c1a04398208b706ae815740f8e0014845bc1a4c0b120903045b80bca0a4f1c0106e28149c12110267813383e8412961ec501f281a4a1297094b04a381afc116e02f3048181a4a116f08910d2081a44012e0692835fc1a0439820d5d02ae81f1a004702a50011820320f8f02a50406832240cf21a410780822440e0207c684a3c00540b1209468133c7004099207650484834040a0219010c648622404ce06088397c14a4008a072e8133c0a943a021c0104738099c0d7e02d1010c80d24083207e70104825ec138e08ff045b8140c1356090105a48205415b207cf0fb086a6406ae1e09048d82d8411f21cd1036f815da12370f8105988754409a20b410f5083f8408720525063c8246c1fb20f7102888299437f2195d00a140d5e06ae1be1044141f9e07be0bff879a80032116f1d0104bd8271c39c2191104808734419a2077100a1820ba133703df01c741afe3a021c01041b81afc3aa204d10fc881b1c16821ea1002882d2435c20fe1021c839443f4a031900988194406a2085106d4824040f9e0c2101248266c116e0bff0e7087824069207e70f8882b640aef05770fc44266e1f02099b05c083f641a521e11066881fec34a20a510398823d43862022283fdc70043c120ad5070c818041f020b310e00874441702095d069481fec0402092b0f3c83354331a003101ef803c404121f710d8841afe3a020d6102ac80d6c39a20f3104118006c1fc21fd905a081afa17ff1d510fc882d0400a20e510fd28214415aa1ce1019887352116f1d01045b8240437c21a5105ff8644204cf1d010e0086cc43ac208370133808240ae203df01c787824116e083305a4836a40136063b00f580d22106706c70365820ca03d70f8100f58252417020c110c888104410a20b41002883f843f220a8680f5c07ac3aa21f9105a0801443f4a085103d280cc439c101eb80f582a1c32e20b250f5082aa201370681020c82b6417df000d0cc680bd417dd063b87c081a04380202e10c5080b041692034905c08106415b218d100068663417df024d05f780a0207bf067907808770411dd02678e00825ec02fe0b4906d48099c1ac205590e688208c08121ce101ef8782431421f89070c814a40c7603488133c70043aa204d105a087a841ca21fa5018c82bc4026206510133862840136034906288109c08320ad90fc481cbc349205290f048102418220a508133c700439c219110f8880cc419a21f89013380d2418a20419056c80a5c3c120577829481cbe3642072f02bb86842052f0f81059880a5c1822015d05c0800c41d5a0bb900bc879743b11026787c0873540f4a0ad504a48099a11271c010512875c411261c01046581f9402121be503494232e1196089b0f6280f9400ed089b844d8252e3bca1c4503494226e1136094502f281a4a1137089b06e28149e33ca0692844dc226c10d61fe102b08070416821e0104e0875441c0219c102328180406b60527044bc1514133a0f31044b4149e09ce0a6702934226e113601e50f7281a4a1137060105988226c31320899004c80de405ca1ce50f8c81194129607ab078c4226e3982089b0db28264c0d021cc102c38218c198200e5004b81a443eca1a410010875040f621d8103db822fa10c71d01030083e0410c600bf034f4226e11361e4904e181aec0d25089b83408730408ca089b04728330401ca009702c381a443eca0f650d208008411021d4103d8817043b021f610eec8117c0f6d089b835d8218e017e08628465c7004099207650484834040a0219010c64862241196089b02328244c3a02058704df8359409c60146844dc226c08ca09b30271c6b841fc21999018c87f841046086b02c38138a0d270141003b8124c1cba065d0d2e80254168a)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6f50e408690400420881064081b740d921a1103488322405921cc90240813dc083e029102fdc6634170f000d03408730401920e8d0e4680a0411a20b868181c6634001a0b87035787232083f1b65020f80c0a09ef066506ec86fc4364204f705444001e36ca041e8005c07c4167504f78e6082cec0f52074907b686832077703bb0db28107c09ee00b7018186b540cca0dd90598830040be6000a81ddc30040776086b0ff0813e40ac21add00e080a4416821ea10f00801441382041103ba80d04035a18f90d4e8380432f21b750ce08001c016e05fb0593805c20bf70c0102fd83144061e04630d6840c3e01220f1103fb8294434f200d9000680c3c144104638e808300415a20463006c86f041dc2052101e7808b437c20901048882f543b4105fb8600815941376084b02fd86b4210971f1100488212a0bf70c0105688118c01b21bc10770814840bf603cf8d3c8003419121a4101e78269a0bf70b310398808b419a208f907d683e743e5a0031002e823d41fa205fb0e7c87eb431621da1052086904079d04638510802841e020701023140eee052203bb0593c123c07d70e690640809a406df1ef1000640eee18020171060080eec016e1ae105a080d0406de0ee10de0828840b470e690640809a417fd036f829082f54036503bb8e8083004060603bb0d688275c06de037702d180fac082219e1000382d043d4208290da082044164e0ee1029087a041222090100ed42c9e37820a2106a0800a4178e1e8102a086f4415ba02dd0e6e82c9a11271c010600805041ab21ea90449833740bea0df505018273c02aa18e10000879541caa09c9032a8695414aa02550d008715418aa1d21050083324014a01d103688760403be0c01029d4273e3802014105ec879941cca0da50f1c8169436721e41071c8669412720e41031c8269415321ba100d286c54040a1d8100ef80c543d4a1d7104e74224e1d021c0106008224c31aa08d5026e8637401aa1f550d1283d54100e08a7044481a4a11271c0106008050411260205060281014100a000504e480724321205550293425ee11120d0903494224e38020c0100a08224c02aa00010f2a839540caa0a55012a8680438aa0c550e9082804199200a50457825ec0a7509638e5883c040cf2038e8591c75040eff1a41064480e3a0fe70fa9001081934071d097b822a80f2a11271cc10e0080504112607790e488362411ba00dd0112808d4384a0f3906128109432720825042a81fc4004a00550fae818e411120d0907d0812ec084208210ee0817043482002107808220411221e61032086934196a0fc1033c802041eca097b0eb881fca12f7068104bd81dfc159a0bf501fa82c8c36ba0c0904b181b640af601e105ae80a0401a20bd107ae8016c1076086a8591c3a04071e0b2303ae86f243cb21a208591c3a04078202a305918289a0eff02f303bf425ee36ca02a50ca482b3436ba096304bd81b640c9e057b05ae4224e1d0206810e008050411261f95019c82c841f2a07950e9c86e54172a0d39029c80e543b2a0d9504bc8165412720889068483e84021e08df046d822ae3bda1e210780877043a1a06fa8449c7304132a0e810340870040282089300ca87ad40d6a1ab5055a87a5411720e95034a87ce4352a1f25014a80d740e721c95053a83ad4367208ab044483424133618b90eb886254054a1cc103558085c16c5099b84cd86d9411ce02a50ca486254192a096304ff825ec138e01d902818125432a20bf5040e809dc0d21099b8e608266c08ca02650c4a81aac1929099b84a78239c13360c9504bd8271c07a605c1044083d9417ea04db0c4a827fc0a0607af024a8654403b104db85128136a07a71f610610809240ace06010ea082ec4154208c700ec80efc093203d9070c8106438ea1cb50204808640ab21d5105a083f841262082301e98080413de02b5024a40f4e07a6093b037d873640d660d48826dc6584084208210ee0817043482002107808220401d20cb50f1083d94041a03f505fa877b4161a1951024a83ac401a20503026d8736213371cc104cd821ac312a06ab835580f7c07ea093b05ff8108408321a410d3481b0408d20c1284cdc266c38ea096b035580f7c07ea1ba905ff81064119e1cb5010c820cc04f60eb10e6c4266e13360615070c862540f5e01d9009f869043a8206130463404fe32c200590e44829040d9204210fcc868843e921f610d60814a4116108938e008050411261e91011c83c543c7205278444834240a4d08938e008050411260da502d287904334a0e4104d282a64374201a50d8a82224027e1d710f128245c3d4a1ae1035480404062a0b410f50878043aa20d150c7c83804104602a502498726417d203e902f4877a40fce014101328094c37d20863018d83c043e821dc1046387d8418421fe90d4c8092413de09f300354218e39821ef10006832240cf21a410780875041cc21dc10e868231c3ec2054905c380d32027f013f043180504139e049301d48726417d203e902f4877a413fe01410f5281f9c09b70265026d4218e02821b650473821ac054a1ea4809fc0504027e1be904e78218c054a014104cd8124c195203a905f480fa404ca087e8431c05043d4a04650431814fa027f0141009f87a94062a02a502498726417d203e902f4877a40d8e037702d1867840d961ea104cc80d4c0fcf07e7065440d4e08120353056581d640355013f8512804fc0ebe018104af41d7e0b9604650431404fe02820be901f4817a43bd206c701bb8168c082206cb05a08208c027e03530d28811940ebd013f8232804fa11271c0104498272a16ef041907f64224e17e206810e608700411260b77013386d9410e60d5d02ae81d94002a0fa103e3421ce380208730e00823bc116e18888477c7004116e02650104823bc05e6036b0448423be11de1c99040d423be129608ee85bbc70040fca01090df28149a04cf06810e608700404ce18b90f1282ddc1aba055d03b2800541f42002285bbc700416ee0dc502938242216ef1c0105bb820bc008e) (ReplayFast.packedGroup 6 0x76b8cb0824343612076b03448022405cd009f84bb81a04013e001d059a825843b0219dd013a86c8418060bcd042180a041d1a1aa506f84210e10860c29012682ddc341a09dd0e344210e03ba0ac1040e82b4408910c0383408300c0502003b0026830a2180706810f4683a34341a08ed02344027e0d0202610d4c8027c179a0c0304214027e0d02009f0f4687b84108709eb00454027e1f0206810e0080a0437a20b81004f80d241086058700454210e1f020b2d04214027e3982024d03d48683210871c01010c8210c1ee204090f0486c24013e076a806fc3a040d021c010cb0801ec36020a4103808020415561a41078082204069208910076805843cc206410d3487c040cf218810e54808640cc2190d02868037c0e1608c902b780c040fea02810dfa815343db9056f874080c3434c1070b8740870040e160437018082434109a0c490f04815bc3f1100df834087304380200df046481c2c086e1e8d00c6868341e9a04688385c1a043802044d03fa82c243f1202810f04801340adf0409004882d2417f61cf502b74037e0d020b3504b08760404ea1b2106148013401be07f50140416de121a0b09021b425de3fc2056100e082d043c0209c10ea883804338208230189825da005f0019001780b6c112209d10d2083c0408421f410fb080e043b021ed10139400be00f6005f0d2082a84005e0a338fb083084118e03bf800c80efa001f000f025a8224c1465000f800781d6c136a07b50dda82ed4076a1db506da816d43a321a19015b809fc041e1d010cda8060408320e19030c828641a820465010c8175c062605b70385409ce398218d90139425ee136a075b844981d6c12f50753851281d4a067f014101d08224c067d027f84bd864a204e70e810340805040c2e0273033587e5406720b2107ca862d4100a07950dca82e540a72039506ca825e4116a00b5049c8648404fe199104b087b640f3e1f350449804e414260dd5069080bdc143d079f830081e7c11560acf009c83484127e18b902908269c06820ea10f288253c16821ea1002883b5403321ae107f0826643f22060f0100419ae1d02068100a0865840cd60c210210820843b8205c105db8690400420f010440806543d6a06b50d5a830143d2a06950d4a80a540e720eb50d9c832540c220bb10074805843cc20a6903d887c040102066103b380f6c096a0893059c8284c1baa022b015a87124092a1cb502c5828bc03b1066b80a08664412c21ce90270819ac36720a0e8335c3a040d020a0f00ca81ad4356a0ab5060287a540d2a1a95014a81ce41d6a0c9500ec819ac34820bb1033483984056a0869024a806d4396a0a2f03b382bcc17e90a2f825a8224c145d0a0f85db82ecc141d02738e00805043e4a1d950dd0809cc332202c30461822440d2502c38e0081e840486033f819f825ea0d2702db05cf409ce38020c2102108170405161a410440838241122008104058090e3802089303d04207e0ace0c20830bc185c0acf1dc10780819e417fd079f87128284a05ef1f61061086a6404920291017b821ac3fc201c105a082704068219c1005b81e7c3db209610ec08159c3a81079f8504864840297052105ea8269a05ef02f70f6c806040296079f0f688664439d204e100af8350431720a090c90824ec0a420bd500d9817cc103d0b73830083f8412620b728149c0a44398202930ee0817041e020881033c83d94048603f483adc730431b2033f8e0080cfc18ba04dd0c6e8197438ba1a250696822240eb5033f800180504131e033f0e008050404e606930dd041efe32c2068f03df409ce04e602c3059bc2384166d02738e00809cc0471097b8e00805041c121a39051c804e407aa097b00d44100e380204b3020181d940c120dd504908000c166f02910145801ec166e012e8201c222411c20291014587d8405ae0dd5000a80ada07771c0106008050402aa00010f2a83954139200d5032a8695414aa1a010e2a831543a420a0106648029410e20071022a8300407960f510da881d4416a2095101dd8100c10d603250ff08070405220b4104e080d04338200b7000382dac02e20371020f42dae0bf6008f005181d8407ed041f820f817ec011e0b6b04ef8760403460a9b8310869040c820e61023d42dae13be1d8105b582a6c078d0403820180a44003e1a4901bf804ec16df1d8104efc7504186a1f410d20800841e02069106448277a02771ed10051804ec1f020c0107d881d8435a2017105b787c4406e20f11005b8370435c20101039b8213c16821e01020880e241d721c1105af83b040e2205f70f60404ee1d020c010cb082f541dc203c70d2087224148206210c5882884379201f50458804ec063d03c78448819041cc2047b05b5c3a0418020b6a81bfc023c0bf7089101cc8720434820021064081a44191202c90240817ea003f06810e608007c07ee03ef0d90826dc34221cb10c408163434820f01044080dfc0cf20f6501e383b74001903ef8e60869c4071a03ee800fc023c11220399000f8690400420691064480b24060503f781fb869043a8206410730869a43b02047b07b08338438921b2104db811a43962039f05f9411ee01420e690780832043a1a026902fd40fde0c421a110348832241ec21b21067087604186a1f41001083c0413bf02c9071082e1c063504038e8083a0418021b65005180a440806097106a080d041d4206e1077082d043d4209c1029086b841fc20e510fd286d043fc201310408871e41332052501a882b84016e0b6f0d6a8277c15aa0503025b815440a52001f004780fdc01b201690180867441202047b0d20875040c220aa10ec0830040806097101a083a840dc205d507708350416821ea104e08148435c20fe10da087f8402621c7904cc8149406a20ae1005b82dbc078503bb8e80830041da203bb014c87b541daa1f5900cc80dc40b520171025883764068e04f702478188401420e690d2083c0419020e610e588743404d21b21056c80c0a09ef008f0448869041912036e81ddc0eec3172008f057a822440732)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2430fd0800ba09770c0100a0812ec11260c75023a821d41cea03a10f4c87cd4024e007504da812d4376a04650525810641c320619050c81eac31720313010c82fec0bae04090f6883a6432920b57023781a0a0f571d0103d582eac03020d4104a7812fc043208cf008881f84106e062e8525c2b0c12de07ab0d0c8185c149504bb85d081a0439820141025d802cc0cea1a7506ae815741eaa0f150d8a80064341a0c89033c869041e02089103808202a016701410059810f4146a00b9069c820f41c720019015d8684415ee0ab28059c1a04028200b30cba825d43eaa06368059c3a040d021cc106008050401660b2107ca862d4007a1d390e908365412f20595045a802d412720019023281dac05d209af0c90814840da604210410877040b8206350d20800841e020881064087504371a00ed0f3081ec41ed21f01033c802041eca1a3504f580fd417ea1d810ca887db41da20549013a86c8436020df90c5c8271c0d8608ff012486982069f03e707bc800c20da706d3034887d943a1a0f650ca08690400420f010440832043a821b8d0076879840f620f690f80819e43102094104f586984118e1d81012480074166a0ed1013a86c841bf21b010c5c8271c0d8608ff0ca88128a11ff1d010cca866c418521b35047f837c4117e1ef1016c878d40812034f021482dcc120108ff8e6083ac4019202d9047f868320da71cc101fa82fd4375219510fb6866540da618b9018986b8402020b410f008754433920e0104b28208c3972063f04b080b2a0c7f1cc1031f80f9c05a21c19006c810243c6a093306ec86c0414821bb103808020434820021078082204029a0fa90f80862040a1a1b210064839243fba0ef08499c65843b021d410d208722414820ec90d10864341d1208b0831fc3b443b921d81025c875043f621a410520868820da71cc104e381b4c34821d4100768798434d209eb0d308760404920dc90758803241da202d9031f81b0c12661cb902ab82b040e0200810780822043e0206790c4086834364208ff02344155e3a021fb10110812e40ec6055705d180bac36420df9036782dcc1fba0901001082a5c08520fa902d8822ea05d71d010f26872c400420f0107d4819e4341a1e79023480bac366a05b1062881c7c3c6a00910214830b412021bad02e141b3e3a020df90614823fc341a064d001083ea416e60901054b816c4085208bb838f878d216e71d6102ac8754416820fe1041180f9c091a0b7283b1c74041bd20dad03b1424ce05721ead05a0801443aa219ad0499423fe3a021e79047682f340b6202eb06f4823fc12021de100bc41b0e06320aa905a087a843aa20b25049940bae3a020a970480875843bc202ea81a7c10240122055705d180d3a0da70a4100d883b240d921a11064481b4c1d6209068369c1b4c1d6206c28369c1b4c023606af0d9086834117608ed07b682b04179a02210778877c2135f194902b3826bc3ec20c2105e081b3a01670e8100a0802cc31aa02e70312402ce1d020c0100a0802cc37ba0191030e86954074a1da50d0e828743c72001905db82b0c17660657023281daa0caf19610174811940cae18b900f986884103e06910fb28743434820021078082ec40cd200ed0074805843cc20641053483da43e0206610545822c201671d01074083e040d021cc106008050432c200b3055a80954052a1c95075a86ce400320767076483f743e020d0d0d20800841e0208810ea0803b401d201610f3083ea40e021cb10ee087434189a066101fa82fd40df61b650ca481dac3dc20c9500df865443eda09eb04bb809243b021b010560837241d6200c90c5c8088436421cd90d0683bc4138e0c290f3c871d4366a040900488155c17460c51052880f2408520b81048082ae43ac202eb80bc8156405d603188059c18040282046503b580ba40876001905d3802cc176603cb00d28116c0cae0ca90c5c80c4c03e61ae103548040435520b410f508780400a21d5105168380436ea0823039f8207e398205ef01fa82fd4348219510fb683b2415ae050d0357877441b9205490d0680084364202610e148664411da0c28825dc3004028207dd011a83ce432720cc9042a801540c7204bb000c8069a0ed70e8100a081dac31aa08d5031287d541eaa02e78471800641585076b8e6081dac31b2068100a080b9c32ea0975031bc7a44013e0a988173c006405cd0607841b821ba05cf0c010173874840c2e19208173c3a04180202e70dee869540c0e07ec8173c3004028202e70f2a809540c6e00a48173c0b9c0ece0c950764865243482081f02b382a84077e1f608173c0504174e003b86548185e32920616836dc19040db5076b8300830040282052103b5878e436720939005282a64034a1b150ff4802cc00320bb705d9812fc3172031300f986b840d5201010d5482d043d421e01002887544145a0e010dba8208c0076073f83488743434820f01032087c041546050d0cf480f4404321c190204812a415aa020102b287352007703f502cd869040c820abe82cdc3b240b361dd10010868540dcd076b874081dac37ba0bdd0f4883c5413b200190561800ec3601076b8e608006431b20c0103b5809540ece0ec90f80869041e020aa10e58877043a1a020a83b5c3004013e1d210f6c81dac007718b9025f41dae36020a4100408250434820881064082a84310205c10ca08082a06bf09ef01ee87352013f06810e6082e9c1982074a806fc169c0c8e080a8017c7004028204c90c848689412120239008487c941a020ff10280864040fe218c90dd080b0c02ce0e09001786d9400321d0103008700432c219490152808240c120521006f862e405b6059106c882244073209d1037a872043482002107808220419021c89052083b24342204210f448322409121f7506e88777438520f090ecc837743e821db106cc8732409020661004f82324134e0341075087944129e0b410f50801441daa1f5900cc80d7a013f1c01004f81fa439521e0901a481dac179a003b0540817743dc21a0d04f5823b40e7d) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x27e8561c2b0c1ab205cf05a98023c166d0ac3813f812ec05320ed50fac806640fd201df0561828640c2e0e9902908178c0e1e1a19052f806cc0f9603128525c74041f0219590525808a4130a0585004a8709401be094f077682adc01de073b839d8069c0b36074a8077c34f40e32053d0c9e80244360202db04488720434820c8103488120407ea00ef05fa42ade14820941055b8690419020d3d038c819043282053d0c9e80fd417ea00910077c6ea40bf209e7049e813c439ea07410077822a214970a4b0db282e9c026e04650e1c4292e14961b7905d34292e14960ba682cdc166c157602db044886904342206e682cdc2a84342a1a410010868440b360399016d4292e1d02099100c881874027a014501d28687414961c3901088389400e602b10310863a434820881032081d5a14970d59052580a641daa1f5900cc81fa439521c1d0df682b0c05460683058580e6a0d0706910fb287434348200210780819041f520f69033c87bc416760761019740a8e13b21b010c5c8297c0fda194903f982cec0545035f874087004028218d5031287d54344a0a0305618238a104706810e0083004028208230cba87d54311218e1054c822241a12075301af8162210470e810e008300402820823006b82f7434aa02390f1c822241a120753034181c5210470e810e0083004028218d5046a82e9431ba0625006a86894173a0a03040382224158207af85208020412821a410440832041542064102e0865040d6f03f5056b81ada01af1c0106008050401ae0a25034180554000202550e2a87484199200a503d783d440ea2095104118006414860b93025882a8c001a1a790f78805c41e6a0ee1029081024097e0bfb018980b44155d07af852583374079500d786008035c3a42000306074035e17e21c0100a08035c3b2a07ae806bc050401ae0607025980c543d49060780a081d4c312a089f0f5242e6e156e1b0102b5c15ac173500d7874081a04028203390590824e41a420d0905ec87ed401ad07af8dd082f640966002e84a7c158c170602da85cdc0b6c0b220d91044880e6417061a410010868541735089f85ec812cc174d0c0f8e008300402820001005282d4436a20c0e8411c74041f020d41010c8208c097e089f04a781ebc048207e102908181c1702090104a48102a1047060107c082cc40626015101b086b840d5201010d548670416821ea10f0080144138208850ea880d04339218f90d92828b415520e010cbc86dd4055201c10411824ac3832040b02b88252419aa023b05c0800c4337202410c4e803c436e219a085c9c18041f020c01025882e4c3c7a0d4102eb862e406260151057782aac35c206a9008086aa416821ea10f00801441a2a196503ba80d041ff20aa9070086dd4055208230628815c4106e0201076882a3c3b02024103248074403660537005682cb402e21f310116420de005202d1058c42a3e18020ed10ec08192403a2053700b887cc401620a510616870f4151e199c829bc0c2c0a6e015a82ebc74041f020b31025f8227c129e024103f081ebc170206070c92824040d5201010d5487a843c0200510554865e40552057102dc83934066d06078eb08181a17270c010770814841c7a04bf031e868f431720b928341c18041f021c0100a081a0c0eca02390f9283fc43b2a07f10c6486e8404860bd90fd0865640bae0f5102e58006417e208370c5c80c4c02a203610d7081aa402021aa905a087a843c0200510ea88345432ca077501a087fe41ff218f90d92828b415520e010dba80aa410460a470ca4808241a82052104958268406920c5101298782417a60ec90f80869041e021d410e58827bc04020ed10254877243b020f71032482cb437f2030b051e82a3c3f1109ef8e0087b4400521d8104f783764108e0b488523c291c38020d410495808240ae205b7037f878221257052104954291e38020349062882a8c001a1ef10f0483cd4041205210129420de106e1c010ca48291c041108378e00820dc06920aa30006812fc0a42086f879a8082215470c890626869041102089103208343405b60aa2841bc74041f020d4104a780864097e07af041b809040fc205210437810ac12021925020541a0e028208890341878e436720e39049c818e4134a1b1503f54233e0282089301d041fae0fd60f5102e583fa40c5e1959033f82e84119e00b305ab879941cca023d05b7402ce0166056100e08780413820e010ce0823aa016700b30080878041c02082305b08036400260141025f80d6c138e0bed000b832a437d21949030a80e3c1912064d0d20800843f820fc1017d402ce0166023301a082d041fc208ea8059c74041f0208eb07f082c941c020b410f508780406820aa90692802cc120209110ed0809040a420bab05c0402ce0fc204be8467c75443f220b41002886b84333203190ff087944062608ce8317c224c0b8d07eb82eb817d41bea07ea8467c74041f0201810119812fc048207e1029082e0412020bab82b887584107d035f8e0083004028218890c7081a0c153107ab860081eaa0d070bd906848175a16af01410c5c80c4c02a203610d7081aa402021aa905a087a843c0200510ea88345432ca077501a0863e4364a0a2d05548380436ea02a9041182d5c0a4206830cf4824ae0c020f8100d98086438320409025482b540402092b001481594324a035e8341c0504366a0c51012986fa417a60ec907ee87c041a1a1a41001083c041102064107b4872c4189a07610553c6c840c92008b0f7880cba04a70601012981024383202d1010082abc01621c310e1e8294216af060100a0832a40ae2194902db86fa417b60b57057782a9c3b020ed105e0808043a120249013a8092c13de05e885abc0504047619e882dbc0e3c19120c4d0d20822041a1a190d02db814320baf1c0106008050414960945061e80514352a03950c648179402aa09a507d082224174e05d6855bc29040f1e0ab682ebc224c17690a4b80018292a0f570893003a4292e38020c0100a0812ec0eca1d950c44800043742) (ReplayFast.packedGroup 6 0x18380c18045a056f0e81034080adc3f2a03390590820140f2a1b9505ca814e4072a0d9504bc822d4016a1f3500898348412de08e10149803fc05ed096f8470825ba056f0a4b015b824840f5d00cf8067809fc11261f3505258083c0f5d07ab83d580eea019f04b5044982ce2069f034f07404060e1d020d5901dd80b0c1112018301a7c635411aa075b073a40b0e380202c281ddc300404aa03ba8161c7c94058507af8c4a81d6c3369097b8340819d434ea097a85cdc3a040d021c0106008050432b20b9b0fca82c841f2a18b50402800f40f2a1d390dca82e541a7205390c9c87484072a1d9506ca80cf412f20939044481ebc069e0e250470809cc019e09330ec08024c07e9034f809c8035c3daa0ed50c9a87d64033207e90e54878d41c6a034f001381434005608810c408313416fe011b035786c8411da1a0c81a7c62e43f6a0d2101a781a443eca1d0d07b28690400420f010440875043cc20aa107d483da43e0206790c4081704146619490c908297c3db209eb0d3087604003a0dd90f78837c4375203af02fc8128a069f03f505fa86ea40bf2034f076483f743e021a41001083c043a821e6107d481c043b8206fb0ca48648414be05210f6c827ac0e3e1a610ec0816c436120249076880b6415821fb101f3873c2069f034f013981d8c3b0205670c908148414be1ed9049d8089c0ee5056782b3811ba0ec71d410d20810840df5034f8ca4864840a420a5f0f6c81dcc348200f5036486844191203af034e8046c39821b210064868341eda0ef081d7c3b441bb21b210e60839e401920eb10d0680b643cf203af05a080d3a0ee71cc10ea087ea43cc209eb0ec0839e401920275075883b4405b20773078081c0439621b210d308092415821fb1011080f9c39e205b105e68074c11da0fa90d06800840c9903e781c4817841e7a0b410f508270435c20fe1015c80c6409a2073d01f3872e4097202d103b1862a20ee71b3d033c868343cf2034f05a080e24075e1b210c40822040102071f02d881dcc39e103af847683db4179a0ef102d880364075d034f859883f840262034f03cd40ebe3aa203890c54873c43ac203ae83d7c0a6404220823009c42e6e1d021c01060080504173618d50c6e8189401aa1a2507aa82e7411c6088903d742e6e38020141000182e6c113e0da50f1c8169436721e41071c866941c82063904d286e84034a1b15010281d4c3d4a04bb00ef8082c070e0e8100f982edc0db606910e86869041e0200a10f8081434321a043704c682384144106db81fa82fd40db61a4105208108414b606fa85dbc2edc34820641055f83a043a1a194107808320401421f0104a081434321a07f5018083d2414b60f6085dbc1a041d9206910c8686a9407e9020b844880e64348200210d08810840d221a1503238082a03bf014100d48035c3daa0ed50c9a87d64033207e90e548077c176e0bb305a986fa433d2002f0c5c82a4c3fd20a5f001d42a4e1d020a9302ee824340f761a4102f787d943a1a0021078083ea4112a1f01033c80afa0f770e81002c83b240d920c89015fc2f34341a021504b4871643cb20b3c8549c3a0402820a930d2081b740d920691064480fd417ea0b0b0dd4817e4057e06af0ef48046c04c21a0d073c86c84049209610f3c83db43b02079b0fa483bc40d1e0b4102d88036406021d5101c4862a433a203af0e7842a4e0d0206410e76817bc05021d0d054080784049a0f010549822543e0207bb0e2c400be03e60bd3076487c0434820f01032087434157d04bb80a080a64042204bb00d44227e398218d9044f800ba17370c01072a8095438aa0167866480f2a174f0e810e008050436ca0ba700b382e6c3cea1d3d0f9280d7436720889044f42e6e38020b9b03b28765417e2002e85cdc3a040d020141044482e6c06720b21001e874e41a721939049c8131c11560d208263c131c08ca01388263c08441c4a04c685cdc05041736062504718020412820881064081704328206fa85cdc050417361e39071c818e4362a07530f52811940352021105db8186a17371cc10c6c8227e1496089e80b3c300402820e55006a8695404aa1c550e9083324014a016704388290c08ca0c0e85d3c3004174e0b9b03d580eee0776007485cdc05040586088905cd800f43a720d390c9c8127c12710b9b80a081d6c07420e7505cd40b0e380207650eca80b0a093f0e81034082e6c3f2a03390590820140f2a1b9505ca814e4072a0d95019e825e4116a00b50f9a8224c0272029300898348405ee04210d20875043b02096f8148809ca1737075b04da8292c17350ba7874087004180201410f3a874f4117200b9079c809543e4a035d0d9c812d411120a4b04498625416720dd501488131e04e604c68007c7b440112000e85cdc1d6c18ea04750cda821d4041d089f83a981c54312a089e8525c289414961fc50f8a83a54184a0b9b03ad876d2173700df000c82e6a14970a4b04e281a54174e075b02da4292e14961dc50f4a82e9c0eb603b48525c3a040d020a4b00ca87ad40d6a1ab50602822e401721f39079c86a540e721c95053a83ad412de1b65024f822cc0fa60273026b8286c1542032b0cb08208400420cb50c488031c16720c0902b383252116707d30139822cc3b021d410d20810840e2d049f83e9809cc093e1961051b869043a821fc10463820843b8200210780832d41f821f010c4881d9c096a0893034b425be12de04b5044982ce4052208e1013982b0c3ec20727049d819aa15871dc102e083c041102067907b280fd40d5e000c815fc1524398102738f688022404e5066b81c083ec41412066b015f4131e019e00aa84b7c25bc04220e250263425be32c20b39025d80a641daa1f5900cc81fa438ea0767076483f743e021a41001083c043a8200e900b0879841f5207010ee0874340cc206fb0ca4832543dc2071f00ec825bc14bd071f84f5876043de207610560808840e3d0a4b852587014174e075b03da4292e1496075b0dda82ed41b6a1d19063a811d410ea0ac30db280adc08ca))))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1de9035183fa40a0e000d064480f5c0cf1050783408730401920e8d03d487d84084205c10d20822040c820f65014080784069906a380a087fa40d460f51018a87a940a4205068351c73040d4600a304678035c34821d410ec08138416560f610050839a41e020c810ee0809a40e250b2b8c5c80504119e00d70d20822443a820b2b0ec087a943da2052105ea8269c14560666806bc730408420c8903894233e011202a1055080e04348204210fb04303e02820c0f07d082e84119e01a88607c027c0a2601410607816ec0b960d09018a83fa41b4a05a50f2086694034a02050f52832a4035208cf06048656401ae0ed50fac806640fd21be904db829ec130e0bda8607c300402821e5504e48195414aa1a01062a82804014a07ab060783b8410e2195901b74258e180201410ea4876a4013e0f51052b8258c3caa09c9006a8195414aa1a01062a82804014a07ab060783b840ea2195902fd80b6c17c6012b043880dbe181200d703f4872a402e204b1055180dba02570e81051083d8419c20b6f0110813d406020f490c58804ac0a19096380a0816ec100e05cb068480c541fd20da502d287904334a01a5010287a9419520963030983564026603ef01fb817ec070e0a7e8099c022401c20132853fc171c17aa0a7e8099c1a04398201330d20810840d220c890e8486634001a0061074680324391a060d014082c7c3ba101338550819041cc201330e84877040b820f010440819e4170e031a8099c04cc3981061380a0806a4119e0c090cac8035c0fd21ca90df4867a40c920cbd05b787bc40c26000d056d8322212c701410cb08258c035208cf06048656401ae07e90e5486fa433d2064905b780e043de2000d064481934348200210fd4829a435120fa900e982a2416121b0901e64184e07021ef103094258e12c6019f004483a0415360a210748816641646008b0780812f4124d0b23874087424164608210d208008411221a89034780c02033f09df00cf4258e1d021cc10f348664400c20a9b051083a440b320b6f056d82c8e1d0206dd0347817ec0601019b80a08066c0b5203710cf486fa403ea0b23030a8258c0fe609230ea483bc4153601f107484248e36420dd90ec082a6c38920e9080cdc066c124603fb850483cd40c2706130e844067e3b020ce1054d83a4212471cc10cc88018405420f350550869041912000c80cdc066c01120bc10de080b1c3a1209230150809d4033e0aa08491c73041e9a1df5018d83c043a1a09230d2083224331909238fe081f04331a1c8d032681abc00420fc105ba4066e033609230f3480fec34821d410320839843b0204e1023d83a4203370141006c835d403ea1be900cd8212c34820c8905ff4212e1d020141044887504371a0bb10fd4819a406021d810e34867443da2027105e1826dc3172021507d8821a40dd604490cf483c441096084f015a821ac043e05e880cdc28243a121dc10780819e403350a7f847080a440bf600a304ef82a6c0c3e00890768829fc136e07e3025b812ba0fc70e8100a0816a406e219e90df48123c37e20e9102cc807c40a6a03010cc6831940fc6064c853fc05041bb20a7f01554187e1d02068100a0876040c3e04f30ea482eec33d21c4907b083a440ec21e5901808085402de1a41007a8322417de0f7480b7c7ea40cd2016e85ddc050417760679078081d8408860fb10df482f0c0dd618b90f8883c440dee084b043542eee17761cc08279c3a04028203f70c5c826dc0c9208610670867a40bd20e91027987964064a03010ce883504082d09b78d90826dc34221cb10c40869041e02088103208398401cd061f80a0816a406e219e90df4819240ec21b210e5883c043de2061e853fc02240e4204b70510412be1d0201410257879e415360a2107b086f0409ea0929065480c040a420cf50cf48350414fe006b07f08380416821e0101a080404016e09a6853fc00a414fd04af818d83c04317a1dc10045812ba096f060100a0862e4096e086b019287f8409f205610d6e82d043d421e01002881dd4035a0aa90700865e436ea0a6f0df4829ec16de0ed10df88080407461b3501a580f8c0f7d0393864080e4a0f7f031b04db866341e020c89045e802f4314a008b0d20830a40f7e0641075880e2a0697014101f1826dc31ea034a81f1c79e407c50a7b86ec82dba14df0a6f0d2083224331a000d0f3c869e414f61a4903fb80f8c00d60ed105b741fde18a207f704ef81bac13621d80853dc1804028209df0ec083b44040203e301d1c0e8c33d10a6f830082cc402821d410ec083b4404020a6f0cf4839e400620fd1053d40e2e0d021d0d0f9e872341be208d101c5429ee1a8202d5066a805e2137700d10e3887cb201cf067905c3c3d94170d0a6f813a80504074703a301a5c17a410520d41020b80b84069503a3856c826dc1a8200290f3c8105c10f20178825bc18040d020141025b80edc047e0341075081b8416821ea104e0829c41fc20e510fd28666406321fe10098871e40ca2052501a882b840a0605e901d186fa413be1d810768826c404020a6f0d20822440c821ced0073867a415b21b2104db879343962024d001083c0405020f69033c83a340702032e8073c3a041f02068100738159413761e4903f086444060203d10e8881e64170218d101408234431da1e7906a0800a405aa0a7a81d1c6b540a520ad505b78180402820ed10df8808041a82002901d1867a404960a0b01c087422013f06810e008300402820ba70472865d412ea1f550f488622431c20a99044482f64012e06910d2082244013e1e9904498222a174f0c0105d3833740bea0a0303538395404aa1c550e908059a0d4f1c0100a082f643cca0e650f1c86ce41c720939031c86e84362a06a685d3c2e9c173607ab04bd80b0c069e0889015b8292c01720d3903ad811d214970141052580cfc3a7200cf049c4292e028208b9006786ce2067f075b019f821d4019d02b7879c864e40eb60c748067c3a04019e0d59015b879d4392a0a4b03d7824841baa0183013980a64001d) (ReplayFast.packedGroup 6 0x1f01001083c0414d21a8907d4872c415d60dd9012f86fc436420a89000580ac215d70b9f0ec08192415d6030b02194090e0486027f8470809fa14471c0100a087c94100e1b3884fdc2fc4114d0b6f80a082e7c19ba05f506fa82f64013e0a99011e813ea173f0c0105cf8748209f71c0100a0813ec0a5605cb05ec879941cca02e90d9c838e40c720b6f0dd0413ee38020c0100a0800041caa02550e2a83324014a075100e881b4416dd08a78e0083004114e18e100008395434aa02550e2a87484199208af03d58006412c508a78e008229c0796052b05cf813ec05321c99004f812ac0b7609fb040381fc4144509fb80a0827ec0352067f03174288e3802080702598132432120909008487c941a020ff102808632408060e0901088288c0f410403800c8090a173f1c0100a087654100e0938827dc7004028204fb0d9c838e40c720a9905cf413ee38020807026486424121201090f92834041fe205010c8081fc431921889027d8100c1c1202430cac87e8405b61fb50e40818241902048106074100e38020d59071283754011e07a103048224413a2040302d480dc434820f010f6a80d243c12062103648684408421f4103bf8091a09f704fb02f3414ae3802014103b28201c362905e78e00805040bce0b9f84b186e820bcf1c01040381324321209090084834040a02190107048090c32b21fa1004f812cc0bce0b9f0ec0875040a561f4085cfc7004173e0bcf032480d2439520be70411819e418120f01010487704010505e7804483a04380205e70d20829041d921a110210832240a1a190d00068663417be1dd102408008419021c290e4080d7c06020b090351878220bcf06410607c303c0d021c0103f4872a43c120349055180034331a05dd02f3413ee38020d5904fd8201c099207650c848242402121f250680814043b2a19010c64813ec01120ed104c583d440b960289025982f8c0b8e048f0201821ac073a03710ff0878241682077f01a08052c04110be38fd082f8c14420f61011080eac34820891055080aba091f06010e008171c080605a901b880d243c12048f06ec81dfc01e504fb8e00813ec174e01270201816a406e203490f048035c3b021c4901f583d8201af1d410d208035a09f71c0107a88172c0a1204b3027d869040c420ec9051083d8417ae1d810fa083c0413a20a3b00938295c0f410a3b87408700414460a3a827dc75043b020bd78e008350417ae0a2301b8878240efe0209029082f5410ce04fa85ebc7004024e0bd703d04100e39821c01051181824080604b306ea827d43932078b04a587d8418420263073481ea40725078b8ea087d0434820f01071081e2a14471c0105128288c10d60bf10ff08070405220b4104e0810440eea03410ce0802dc089e008f058780224058e020900a58172c1192066f024540b1e0d020bc10de080b1c14421f61031082f1c05121a410f4682a84074e08fa8587c730438020b0f004f8172c0512014b010482f0c3b021d41061a8690400420621021083224342a0a210cc68003411f602bd07a68742217870bc3028d82ffa161f1c010ed4813a41b521f8905a482c3c34821d410ec08153c0296020903bf8168c3c121c490788826ec0691054f8e008172c1192096102a742c3e38020621064482884001a00d90d3c82c3c3c12038f01048035c029605ca8227c7004112209d10d2083c0408420c890fa080034089e014b04374288e38020a230f048199417e21c0103bf808240a420a630c5c82304011e089101cc82744348200210780818843d6206c90d08810843eea1f410ed882f540cce00890df8837641d2206a1023f86c8409d21af50463817ca0ccf1d810f688199c05a50a638e8083a0438020a6304c183d84091e00d900b4824a417aa04fb0ec0875043e821a4107808722414821a1104e880c0433a20cf501a481c6c09d20529004f8151a14c706210034802843482002107808750435120bd5027d8760437e20dd905318027c140d077f80fa81dfc011e0a2107348320404d2038e83bfc1dfc11210a238d6a82fc405220a2301178275c013e02a684ebc700407520ce90274836a43f120b4907888275c094e1c010f688247c0b4705a307b0408be317200c100478224413a206f50d2083c04110206210f58868441c2a1fc9021087d043b620fc903e0808bc3b020177004f81a6a14471c010104814841446009f07a88172c051206e301a482f540366034103708275c168209c1037586b843fc20ae1005b8140c16920ad9033d83a0409f606268371c6cd40dc606eb036b8180417aa0d41027d8096a13f71c0100a086ce41c720939031c82a6437421b15044480a4412c502af83908295c3e020d0d07808220439621dc10c7480abc3641035f8e6086a04189218b105c886b0436421d090030830a214af0e810286864341e92098d018040f2e38020141011c878e4100f0fa106848027a114f08a704038027a12c7096301e58295c114e080701af4295e14ae0ce9079a82824001a064d033c800841e020f690ee0827ec397a1f60852bc0504013e0a570684816ec1fd2031506d2816943c8219a500d2808143d4a05fb0e6081b041e6a0a0904ef800341912064d033c8690400420f010fe082a8407f61a4d07e0872c4070e0089015040e1e1d021d810cc881f0402b60b75037883c740eba0bc301c38066c0b8d03cb8600805043caa09c9006a8195414aa1a01062a82804014a08af01e581d4436a207ab02fd82d4432b202db02db82f8c02e209df05ad821c40d4707e90607c119410450b5b85ad83a0212c709630607835640d46009f07a88295c0a260c0100a082a6c014a07ab03a883894136e05fb05f183d841442072107408277c17d61d81033c809c41e02030103808187e379218b0854dc05041a1205cb018a83fa41b4a05a50f2086694034a0205065487a94136e05fb05ea87304028206c1013a8277c1536061f0ec080e84070e0bda8351c0504075201270453822bc1f420be901f4836940b4a1e410cd283904134a01a50102832a40bd2)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xe8103408730436020e110dd881c04010209410ea48192400420f010440832040e921a4d07d480284310205c10ca080ac404c20549045381ea431821a6100f087b84050201490d5887d241ee9062f800182e7a0f5700730e0083004000607ab0c70814ac000107ab8e0081eac3112062e83d5c2224012e052a8317c12ac1112052b8d8082e7e148207010289c69041e0206410f808108a09571c0103de4027e0d020bf506a8863043ad21b690dde4108e01ee04228085c6c04021504eb86008182c1779080782068324407e90997860082ef2112703bd0290876f20147008f044880e6413a21a41001083c04342202c903408730404c20c2106468028c01160549063080fd431821b21057482184036908a78340873043b0206c102a48318407ea18c10574806d410c21b2106de8384208cf00430233422be0d0208af0f708078436d20bf48457c65840cc206810d308293c0d0209610ec0809d407020d51025282ba41be2036901404288e02820a2306fa827d4024e08af045386564112609970e008288c1bea09f50093822bc114e195904498201c09d50a2385118027c0956051305cf80a640bea0c99045386d940a56062f03d5414ae1802052b0cac8084407961e5504e48195414aa1a01062a828041046087081e5c70040b7603cb04038100c1c1103cb80a0814ac1b4a05a50f2086694034a02050411806a2173f1c01060080504173e052b051180f2c14860da502d2879041c7219a50720818e4014a1ba100d28081416de05cb04fd80c54337a1b650f52809fc32b208e100d48208c1daa1f5900cc81fa4395219490df4867a419520a5f0c5c80c4c06c209bd05e982bbc35c20101076483f743e020d0d05a087804348200210780822041a2a0e01032083da439620c4d0553837640a521d81037587b44175d027f8511818be0c5e027e8521c288c07960a4303d582dbc100e024304fd4290e38020c0105cf814ac144603cb0cac8290c19ba0bd90038807440da201bd027d8000436ca09ee81e5c300407961a548511c3004144602548295c30040a560e548521c3004173e0a43045386d9412c618b90fda8389405b6089104e88720434820f01064081b2434220c89024487d04090202bb05518201c3caa09c9032a8295434020c5505008332410e2082303f4872a402e204b1042d876041bb2032e842dc022410b50aa38e0083004099219090484804241a0205010c80800041c12060904118172c32920ed50fac8066414be020884b1c700418020b9f04b182a8c09861ebd075e82aac099219090484804241a0205010c80800041c12001b04118172c09661949079887d64033207e90e54808243c1203490ee4812a414be0649018980c2c35c206eb05a081d641a2a097e8555c3004173e08070f2a827240caa0a550d008315414020871041181fa439520171025882aac0c9205368261c7004173e08a70db282a8c13de04c90c848242402120d0107f881404320207f107048208c3b0207e90e54875043c1204c301a4427be18020b9f04038795413920655052a8680438aa0c5505008332410e208230ec0872a415de04b08551c3004173e06bd0fae83b44003608070f2a827240caa0a550d008315414020871041181fa43952017102588376415460bd3076483f743e021a41001083c040c820fa907b4872c4065f1b210f7886834065e0f6d007082cea00371c01060082e7c099219090484804241a0205010c80800041c12082302e5812cc32920ed50fac806640fd21ca901048782406920a5f05e980c4c06c20151076487c040d52001b0d2083c043d421d410e58863e413dd09638e008300412c600010470827ea12c70c0105cf8201c0ea21c5506648290c12c60971022382244073209d10e408690400420f01064087224148200f5031083b24342206910fba870a405921f410240864340a1a025f01b18303c3b0103638cb08022406c6046b015883dd4361204068235c338408d5036381b183a02088f0e8105cf8111c01120b8b01808187c1482070100408250434820f010440832040c8200a10f80819e4310219410c86826340fea02b10670819fa0c3f061f0740801fc056218e904408343406c6190c833fc19fc3641007f874087304173e0ce10c5880fc40f92190d003f83b241fba1f01068686c84348200210780822040c82194d0e86831340cfe0ff505e4825320c3f061f0740419fe0d021cc105cf80a0402360bc90e468183434190b8b874082e7c0292027105c580ac40cfe0aef05758192435020f7500b78690401e90b8b85cf801a401420b8b001083c0414d207010219419fe0cfe1bb10380800841e021a4d0f808002c1ee9067f8c58819fc0a1a0ec907ee8690400421fa90534869341f520749021983dd4093605290f7887d220cff0b9f033f864341d920fdd0d20800843f5204370534869341f520749021983dd40a5205dd0fa4419fe32c20b9f033f86904086e090d042683dd411621abd0780822f20cff1c89007a8126c1ee90447874082e7c088e1d810ea0830d415de1a410010803d40c420ec90fba864340a1a000b033f805241e920ade833fc3a04173e03010350819fa088f0b9f022380cec0c4200a10c7482e5c34820f01044086e6401da07010e58834340a1a0c0f860781a84153e18b08607c312431620b91060786c8206770e8105cf80cec14820701004082aac34820f01044086e6401da1f010c408143415a60f49062480ac4181e00da8569c3a04173e0301035082b4a0677033b0229814341d921f010d2083c04371a0bb100768190439620456819dc3a04173e033a8223c3a04173e190d003f83b243e020d0d0d2083c0411021b8d05d8803b40c8207010c748111c08af0b9f02298115c19ea18b1056886b04172204490d908303c103a0a8d01c54303e398206c106144114e1d02045307a480ac20cff098d01584002e32c20b9f0c8681434121a1b090584810dc34821c8905208101a04bf06810e6082e7c15020abd014086a94391a06c100da42bae173e0aab05e98000c1fba) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x127011980d043ca20b41002883f843f220201020783cc40c06029903f48048c114e067d073e831f409bd05af8e00805040b5e0033014c872641932049901ec8071c38020b2f04534071e038e024904b0817ac171e195901bb417ae0bd6015f0053417ae0c0205eb05984071e0c020b3100e38133c313205eb844c802643e320f1900c0817ac3a3201ef00618346203df1c0100a0875c4076e039701a0879440dc20b410028827040a321b410ff0864643f220ae1002b807bc0bbd04cf826782e3c014f0601013e831f403020d41069e81c641cfa067d010c8174c0626011101a0879441682005107f087e44081e020082e9c18040b7a05d285c7c2e3c11f904cf8cac8057c06ef00c3047e4057e04fa052f80c0814ba038f01c704534030e0cca00c2811bc1084046e05c08019c00cc02be08a681a1c3e0435c219c105a082704082201c101a1813be084e0b8080adc0d0c170102df831e8108405bd02378d20822040c820f6505274057e0c0205bd0e608057c09560889068483e840f56023704b0873a433221b01060c83c640102062f04408686431021d7100ad813bc36420159032c869241b921f1101bb83c44099e0411044e82d04014e0fe10411408de36020701004083c0411020cfd02e080b7e184202610504813f2007f1d71001f8104410a20b41002886b841fc21f91016f4057e380207bd02de834241f4207ab047e87aa43602062f063e400ce05d201810255822240065052f8e80818040b7a052e8207c16f4081d00578e80816f400ad00338cbe800ca03df1d0102de807ba0f5707ab00af400ce02820033011b821f41a120fa10295874040c0205bd00af831f411fa1d7101db80e5c06820ea10f2881b8416821ea10028827041fc209a900d087e4415c2020107988358416c21b610f9886ca436e209010cd0834c40482191100f382ca2046f05bd00a0821f41a120fa102958057c18fa1ea9047e400ce02821ba90019876a410c21a71043e8133e0d020d090d808290412821a41064083984328203f50c6082ba40369003380a0821f41a120fa10019863f40e22052b00f3c74040b7a0f81063e8057c3e2208fd0f54875c4076e01e702678240417020237016081b8439c209c10570400ce006604ee80bdc05ec0d021cc106008330431c20d0904448019c092d042f8217816f2092f06810e60803dc1a1204c1024b42cbe1a1207bc8091c7004111207bc8213c16f4084d02df8300816f405bd003f801f816f207ff05bd01ff4294e14a60122859fc119411f9017f82de805fa06ef05bd01bb40d0e0b7a03428061c32c401850b4f85a783df414a60b3e808fc3a0439821961008f82cbc13220191007e87a44074a1a1d0df682cec19621ad50748804dc0c42006900508656434820021078086e3414d2074d03d881c0439621dc10e8687d84031e1d49056c866c415820549045883524030e0ab080c7c063c39810b2f87408730414a60b2f059f86a4415221f7d065886c8434221cb10c40869041e0208810448802840102008f0d10828841ec21bc905a542cfe02460e2500478224413a21a410780810843e820c210fb082cfc0112008a859fc7604167e199101ec832c408cd0123856780a6c167e049901ec832c40245011f8d9a8047c1676028f0529c73040cca028b061083624132a029b059fc0a2c18421f61059f8023c00f60a52859dc3a0413220191030e870740cca0e9100348028400420f0107d4877043ec20b3a808fc6b541efa028f8e6080a3c1baa008f04488274434820f010210830843ec20d89008f802240d7a008a8147c7304051e1a91054881af4148602b28147c0a6c39820a43003d8294c051d0a43824c80f640422077d02334294e159e015f0ec040f2e1c4a03ca8403c1a0432c208070c484047e317208c1008f4119e380200c30c5c832340f7a1cc10233863640282011f0460821f2023f08a700608023c1122039904e8872043482002107808320439120a41021081a4409120f090ecc87d041b320481004b83004177a1cc10fb086a64023e0ea505294047e02fa1cc104ca81a0439821961045782b041cf20549050487ec4116218c101fa8223415d202810c68876f43802027d01de8224c03020d4105ea80044023e0ea10d3287a840dc904678740873041802014106ea81c34361a00a5054c86c54060208910e40869041902042103488120408cd00c38dbe8048a030f068105e880fd435620d488091c7004028201230c448061c153101238e0081ef408fa08a70091836f418020bbd0061802aa049f090105be8093a02470c0101be831f43afa0d7d02be865f4177a097d00be879f41cfa067d00918290c3b7a0921005d8121a14870a250521818041f020b310db287084080603bd0449869043a821d810f688086c04fa0d4100d980d041d420b410f5083f843fc20af100988149404021a7d0ee483dc402ba1c31001882e0419aa1d11053e8762202470f8107528121c00be1b6504908708434821dbd0449875041b4203250ec082e0404361fe1013e82d0403020d4101a08048a148700ab010d83a040d021cc1024386c0414821bb103808020412821a41001083c0411020c81030880534371a0bb10730869340f6200a102e0865041c221aa10fb0873a40a920a090c6083dd415d201b500a486f24131a0fbd035881124056904038520805aa10470759010040f2e398201410d4882a4438fa0e39023a80844364205138d088144c39610b8f80a0831f408fa087d0567c08440f550a4f8340803dc149d08a780a0821f202d701410d80821f202bf0c0100448057c19c204e10d80802041102188102e08000c3642016b05de4057e3802007b03de8265c1112005f00af8708412421a41030880534371a0bb10fd4819a401d201610f30819041cc21a6900c38730432c20661045382b3c171d08a7874081a04398208a700398664412c21ce90d8086ec40e020081001083c0411021a4d00508620405621b2100ad83ec41b921c6907ba81124318201490574801f4036a1fbd07de80ad2114f) (ReplayFast.packedGroup 6 0x7230d804200e3f6a052a8391c25040c5e0c8102b681c8a090705bd0241407de1a7a052a8225c666408960d2480bdc7f840ac2044b85a0878043aa20e0103a383582159f0e25056741cce0a56018b816d872041902018a83a3c18040e8e05bc80ebc740435c20fe100eb82402149f042305274075e0c0202e300eb41cae132e0c7d0395812ac02821efd043e822241a12047d07be81ccc089606810e60865d412ea0cc100bd81d2a089702fd0e7e814aa0e670719069e819f41cfa197d013e806dc0ae20d41039941cae0b7a1c0100a082a743dfa0f7d043e865f404fa047d0e7e80bf40f7a1afd0091834240a560719069e819f41cfa072b0ec8871443832040902b88112a0e57021902e94112e0e320d3d033e839f40e670219058c800a40ba5081386be805f4060f1e7d03a1c74041f021c0100a0863f410fa057d0cbe809f40f7a0fa100c081d0c060e0c7d01928368417021fe100e082d04138203410ce08204a060f1d01030080c1c0eb20c71039941d0e3a0203b703a18240418e203078cac80c1a0e87054b063e40c1e31fa1c01060080504060e1ba90f7e83df410fa047d05de873f405fa07bd0d7e8048c1a12074b04074108e0d221d0d0d2083c04112206410f8080b6c084503078183815f43a020f81059881d0c08961b05064281214160a0181039580e240bc20efd079e82d043d42005104e086b841fc204d1037e81cf403ee09008395c16f40e55044b8e808180432fa027d00c08112c0e6709010d708040416821e010ea881cca089707e1022582d04068208028225c18041fc20d1101008112c3d4204d101ad4112e0b7a0c0104088178403420e3101f0810bc33420de90fbc87f420e871d0102de83e04166206b903a1873c419e204f1064287b041a220eb905a0878043aa2010102d541d0e3a02038902f082d043d421ae10268816ae02a609008183c18040b7a030702a2826741e621d0107c0879f402fa027d00c0816ac14ca1c4103a182d0435c2090103f08054c08961da083a1c754432ca015305b087cc412d905ab8e8083e040b5607428183c74041f0203070f3e815f432fa017d013e816ac03020743848080edc015a042a8399c38040ca50307813e806043882057d0e80818040b7a0f810cbe80c1c3b42011103f081ab412021ae103548040416821ea10f00875443f9a0e010100876441ac20839001c83102060f1d010300816f4060d02138db08084c02a505ab8e80818040b7a05aa839bc16f43e2207368343c1a1c0d010193834081e240325015380a9816f2010f0e7d0022819f203ef1d010300816f403ed07378512835f412fa1d01030083e043cfa0737011481614168a03450f088104433c2085105a087a8400a20fe102f087e440ca605bd004341cde0c020f81059881cdc0e6607430638879c43c2219e10f508178435f20ec1038283514047d07338598875140082023e83a1c74040c020b3103a1835140f0205450ca281bbc0e66025706f0809040a4201b90f5c81e8c0f4e0052812bc095c39c20427002741d0e02fa023e83d1c22143aa2038901a0804441bc21eb9029081e8c35710737830083e04166206450642808fa009f1d010300816f4009d07a382de81e8a0f4f05bd03d3408fe047e06ef039b81d0c0f2d07378e80818040b7a0b310ff0813e40ac2073705a087a843c020dc10ea881044071218f9070083ae432f21ce100bf814c41a621d310f60837840222052100dc87ae4357208f9007c81ae43ef20d6102d781e4c380201410f9c814e40cc507438cbe81d0c0e6600fb0c5c802dc35c2010105a087804339209650e5c823f439fa077d0031815fc0c85006387c08700402821c210449809f405fa1b7d07be821f435fa07bd04d08019c03760ab900398018c17021d41038886904039a0a410fd8868820e8707430c5c875c400f6057f047e873f40c8702fd00a08190c007e01bb043e81e1a00f71c0100a0809f405fa1cfd03be86df41efa087d0d7e81ef4037600670039801ec00c71d8100318285e0d02196100b08798436020661056b86ec40e020a17001083c04003a0f69057e809d40406028100f08027a0e871d01030083e040e86020701208148414f201b90f5c809e4170203ff02088678416821ea10d70829c41fc20d110ccc80c6415e201310e3c826640bc20c79023c824040ae202c103bd816f40eed03ff8e80818041f021ce101ff81dba040f0f8106f08081c157204ee82d7c23f4384203bc8093c049c0b5d02e38171816f2007f1c0100a081fc4023e06388321c05040c861e3882bfc7004028200b9069c83fc41c72011f051c41bbe3a020f8101a081b84168209c10d7087f8415c200b703774194e06b6020083a1c74040c0205bd03a1408fe047e1d71005b86b8416820341017e873f40ca506638c8083904023e0d188329c050410fa065302554190e38020239008f870e20ca706530315c047c11f90653847e87084112601b282a5c63f40b7a1f11013e808fe3a020f8100c080edc047e0341037082d0413821fe1057081bbe084e06ee80ddc7b44011205ae8343c630415d203f4802bc3f841c020b410f00810440ac2005681adc0d6c0b7905178ea887e44168200510d7087f8410a200568233c32c40cca021102334049e1ab2012700018145c39320499013e8700412c206870740806ec0956054b02288194c14820ac104534152e1d02054b018086904390200590348832043f32048104ac82b5a0a2f04ab028b8258404f905178740816f40282051703158190c028206630740816f40282057f045380b6c006e06468315c16f40282086103248190c0c561fe90cf4817a43952003f01d0808dc04c205b30d208192a0b670e8103408730432c201610f30819040a960661007b816ca0c970e810cb0801640d22064b00a48293c0cb5064b87408730438b2079902a48192c01ee03f48315c18ac398202df022c82164007e1a19016d800dc0a15062b82de872a40cf902df87408658405be1a410074805843cc2066103154049e0c0205bd00c080edc0a5e)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1d410534817041282059306ac82dec00e608c70c5c86d940b4d0b7b85bd87d8400e618b901798250c10be043b049b42dee36ca1b010c5c80bcc16f6085f021dc10ec3b79059380398023c11f9011b808d8047c36ca09210e108164c011e00c1044880e640c8e0b0b0d208008408421a1504838040c0145059382b18164c047e1dbc8541c2a0c09d5023f82de8224c31fa1f11011f4224e064a0da1013e8224c1a82018100ff4064e01120192808dc23f4023618b9060581abc3b7a043b02d382b9c0a95043b86038049a0b4f05a7021d8191c0bdd06538329874020237056302c98104c02361d710ede4046e16f606af8232876f216f7054b0ede4104e1d02041300a482dea0a97054b0603c05ec10d50193823381eaa0a5f046502ff821ac0a5d0467824c80f6408cd0b7b85bd83a04032603f506034064e1d0206810e6086c0414821bb103808020412821a41001083c0411020c810fd4819a41542064107d487ff43c42188102e086504181a011d05fa824840f92040d07fe83c74050201e100c981834132a1cc103578046c0dce0549024c8098414ee04e10265801140e92031c8265c1ff438d21bfc82cfc1a04180201410cac87c240b3e04cb0dbe8265c1d02068100a08073c1efa08d700a08202c16061fb5043e42c0e02820b0300b582ccc10fa0803038c834f4105608fd00398730407ea0bf50dd4817e400be1a4104f386d9411ed09e78e80816f40c8209e707588120c3cfa0d7d02be80df412fa017d0cbe839f40cfa18fd013e80ef433fa00910204813c404321cf500a1813fc19aa033705a08754407121c190ec881d1c0ba6084f059280ff417fa1ea103fc83ca2066f0b31009880cda0287060100a1815640bb602010ea881d1c0ab504ff87c0813fc38321d51012782d0438621fa50ff082e0411e504ff8e80816f43b22074702e983f84164a0b410f5080e24145a084f01fe81e92049f1d010ea88134416821ea10fd2819440f4a073101fe810a4049d04838e80818040b7a1e0507028181402ca09f90f7c807e401221cf50241405ae0b8208810040805aa1607029900a08200c10f9080b82d38191c10150b33849082ccc0422092105814202e0282080b043e4194e1ac20653027f405ee3a021fe102b08070402f60b410f00827043ac21d510700867040ca6090082f7c17bc16160633034880984348209610ea083df410bd05ef87be817bc101607ff04be863f418fa0d7d02be80df402fa197d039b876f20fff1b910d80417be1d0206810cb080c0415821b01017981e640bde06910fb2874340ffe1a41001083c0435820b9100b0879840c820f69067e87d840cc204fd02518078405020ff50efe837c20bdf196102f780fd434821c89070a87f240c7a08b1040381abc358202210fb0813f40b9207c107e4822043d920ad68319c18cc161606910d208750411c6038107be80e0a0e6f05ff039b879f410d5074b80938229c0e96027d00c58021c03c6080f063e4078e03c61d6100bd8112c04dd0087830086b8402020b410f00875441c02035b03a38080416c20d610f9880864010d018b80c58690411221d4102f78760432820c8104a086c04158202db05688056a03170a41034882c2c02b6018b0d80409be3bc2026e80adc056c18f901278f6880224024d0233839b83c920bff1fe102b08070416821e0104e0875441c0219c103a3817fc3a0105978f3e81d2a0bff065302ff41d2e36fa02e28289c0b6c0a2502e38f7e865f405c6074b00a0821f43bc21d6100bd8112c0b2e026f063e8108c0e66027d00c0808cc06821e5105a0801441fc21f91034341cce101e07328137c18041f02014101db809bc029e1d510fc88145c110d026f82de809ba0b2f1ae1008082d043c021d51070081a1e0e8e014e83a5c18040282087d03a58656402b601e30d708040433820b410f00827043aa2041107008070406b60201029783b4404fa01270ec08750434821ef5034882c2c1d62068680f1c7404120207e100f182ae40b2e03410f2882d0400a20fe10fc88194a03c705bd07c08078c0ca60fe1070082d043c02041102b082e041a5201530f0880c5a03c7060102de83e0402821d51026887e440a2e0b410f508014433fa051907f0824c41ca21fa50ff08204410a21e5103a382e040b2e01e306948702404fa0ca5043d8784432a20219019880c8c3f6203e101098694404020ad50d18837f40ae9074b83a5831f20ca7065303004054e0c02087b00a980d6c04020fe105928015c10ed087b8ea887e440a2e087a83a5c203c0e9502e3875280b8c0b55065380a98194a0b571d0103008050410fa074b063e821ac3fc2056100e0805ec16821e0104e080b443aa20e010ce0816ac0401074b821181d2c0e660eb103a140b8e3a0201410d98821f43bc21d6100bd8112c10d60c7d0211810ac05c601810399809f2085702410290810ac10a6057105a0820fc3aa20aa900a787a84164a07468171c18043b4203410f2882d0400a20fe10fc881d1c16c202e300eb808040bfa026b043340e5e0c0203bd04498768406821e5105a0801441fc21f9103a382d8405c604a9010040ede030203b700c080e5c0a5e1e51021f80b8a02b707370c7e41a1e1f0206870c6086ef432a218d100ad867f204d70c01013581a2c149e0c7d06c880b6c0e960423044880e6413a21c810d20800841e020c8105208684408421a150fa08120415ae0bbd0e60805cc032e02ca8345c65f40d1607230527c31f41a7a0e7c8345c22343afa068b052780ed403ee02cc8345c2ed403ee04cc8527c31f4149e0151018986b8402020b410f008659407120eb90345839f41a7a074b05cf86ea434421fb102174293e149e029902954293e1cfa0d3d03a582e7c37521a210fd88293c167e07a301834293e00ce0a4e83d1c7404366207a305a083f841a22074700a7813443d4209a902f081a2c085d07a382de8754432ca03890345873c439a2014e812bc2b3c11f9084f8e8082404109e09fd0e784093e3a0201410127807f20287075902de8050a0e47) (ReplayFast.packedGroup 5 0x1b0082e9c7b44037605d301898204c134e044b021541cae05fa0f7d04cb873f40e5618b902cb41cae3cfa072b017140e5e02821e3d043e83df4072d09a783298269a072f047d0d7e80bf439fa1e7d013e80604101e039702b180c1c0e5703130d7081aa435520b410f50801443aa20341055480aa40e5503978c5c80b6c17060307818382444072d00df84078037a02470c7d00918263c11f9059f85128167a09670123063e4263e398218d90f7e8000c0282098f0259828d40d7a0e39023380a1a096708a707be812cc144a008f02558019c03260a530039802aa011f08c1004782244073209d10e408690400420f010640810840d220489078487664342a1f4106cc81204095608af00518040c01120467023b412ce3802014102598382407aa1dd500d482224062a09da8259c050410fa04b302558222400be028b014d8119a0517028b0fb080b5c1baa0015008f4017e12421dbc8039c01cc00be1a41050b8042c0c15012382de830041ab21ea9009182ef40b770bd904534048e3dfa1d7d04cb81df405fa1cc104ca873f41efa08a70e008048c1ea204b302dd8172c1a121d7102648242402120d0102808632408ca017a8091c048c07e604ab07d0876f408fa009701798240c00ce0042804bc224439021a41064081a44090200970021c010c036509db80d98276a07e71c010512875c407e604e906d483e84099209090084834040a0219010c6487e241692046506038145c0686005703a340fce06fa04ab04be879f402fa0d7d01f983a9410d61fe102b08070416821e0104e0875441c0219c10232818040b7a035b044b8139c14ce041281f9c15f432fa03f30db2811f40d021cc1009380edc198200e5004b81a443eca1a410010875040f621d810119822fa076f1d010300816f41f0203b703a581a7a07e703f30f2481f840a5e06bb059f817fa0a5f0e8103408730409820f99004b81a441eca19410d2082204190208910ea0879840b820941018087d8400e6079905608354435820c590ec087b440a5d03f383408730408ca03f304728330401ca0097009381a443eca0f650d208008411021d4103d8817043b021f610eec8117c046503f3835d80ede0e961d0100c080edc07e501b384be80df43afa1e7d02098229a0bff05ff0329821ac0366074a8209c2f643dfa0f7d0209405ee02f6065304ad4104e0b7a041302d386d940c561ea902328046a0b4f05a706be811cc02fa059305bd411ce053208fd023981eac011e089101cc8690400421a11021081a44342a0ac7005141eae0f56007305414169e3a02060102de83e041ab21ea9008d875c40b4e03b300be82c6a0ca703410f2882d0400a21ae107f087e440e8f0747032942c6e0afa0b7a808dc1604322a0d810f0a8046a08270413058d4164e0b7a1fd502c982b943e220473078282d3c0b020dd5020942d3e144a0b4f0e108224c0b3a06ef00db42dee32fa011a82c9c158c011e0b82808dc046c0d221f6507b286504348200210440832041122)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x42303c780aec0e670733001b403de1482008104a08690411020c810550819040b821941007b81ada0b3f059f0ede400de3602003702b5418be17b20d090259c05f40965078f852081e3c0c5d04b38001812ac0966195905d081df408fa1b7d01cb40aee05761a11057b8144a072f1afd017e87bf41efa1cfd023280e5c028200df043e40e5e3dfa1cc101cb8636435fa068100a081cac1d4a0ca10e508265c1efa02fd0e7e879f410fa0281001b819043ba20e2100dd8690400420f01052081084342a1f4104f1868820e570c0100a081cac1a7a0719013e83df405fa0bbd0e7e879f410fa03bd073e819f403020d41010c8158c317202db04d38194c0222044b05c1810ac1025056382b18174c102e) (ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x304cb8229c398218d9025582b3c0b3d01238e7e8265c05fa01228567c28940afa097d06be873f43afa01230e8083e0432b20acf0114826140b0a00950e128037c101e094f077682adc0e7605bd007742ade0b7a0ab68567c1df4159e0a3505bc80f2c147204b3014c80aea159f197d07be82b3c0846029903178095a0847042303c781cca0577) (ReplayFast.packedGroup 1 0x265e132e1c01045381ef41f420d090d7e8048c0b7609968091c048c05fa0e810e0083004028200030c6a863740c4a00d50d1283d54173a08e30444803da0007)))))))

private def bank4 : ReplayFast.Store4 := ReplayFast.fromStore2 bank
private def certifiedSet : List Nat := [0x2200020000400002000000000800400001000000008020020000000000000000, 0x2200010000400002000000000800400001000000008020020000000000000000, 0x10000000000000000, 0x2100000000400002000000000800400001000000008020000000000000000000]
private def outputSlots : List Nat := [899, 1297, 734, 1227]

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem checkOutputs :
    List.map (ReplayFast.get4 (ReplayFast.runProg 8 (ReplayFast.evenMask 8)
      (bank4, ReplayFast.get4 bank4 0) pr).1) outputSlots = certifiedSet := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem certifiedValid {f : Nat → Bool} (m : CertH5.Model f) (extraU0 : Valid f (neg 56)) (extraU1 : Valid f (neg 48)) (extraU2 : Valid f (pos 38)) (extraU3 : Valid f (neg 8)) :
    ∀ c ∈ certifiedSet, Valid f c := by
  intro c hc
  have hg : ReplayFast.Good4 f bank4 :=
    ReplayFast.good4_fromStore2 (Replay.init (bankLink m extraU0 extraU1 extraU2 extraU3))
  have hs := (ReplayFast.runProg_sound (st := (bank4, ReplayFast.get4 bank4 0))
    8 8 hg (hg 0) pr).1
  rw [← checkOutputs] at hc
  rcases List.mem_map.mp hc with ⟨i, hi, rfl⟩
  exact hs i
end Packed313Bank.Shared0


namespace Packed313Bank.L0Data
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 32 ||| neg 38 ||| neg 43 ||| pos 60 ||| pos 71 ||| neg 77 ||| neg 96 ||| pos 107 ||| neg 116 ||| neg 124 ||| neg 126)) (b32 : f 32 = true) (b38 : f 38 = true) (b43 : f 43 = true) (b60 : f 60 = false) (b71 : f 71 = false) (b77 : f 77 = true) (b96 : f 96 = true) (b107 : f 107 = false) (b116 : f 116 = true) (b124 : f 124 = true) (b126 : f 126 = true) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [65, 77, 87, 120, 142, 155, 193, 214, 233, 249, 253] := by
    by_contra hno
    have : (neg 32 ||| neg 38 ||| neg 43 ||| pos 60 ||| pos 71 ||| neg 77 ||| neg 96 ||| pos 107 ||| neg 116 ||| neg 124 ||| neg 126).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 65 : Nat) ||| 2 ^ 77 ||| 2 ^ 87 ||| 2 ^ 120 ||| 2 ^ 142 ||| 2 ^ 155 ||| 2 ^ 193 ||| 2 ^ 214 ||| 2 ^ 233 ||| 2 ^ 249 ||| 2 ^ 253).testBit k = false
      have h65 : (2 ^ 65 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h77 : (2 ^ 77 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h87 : (2 ^ 87 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h120 : (2 ^ 120 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h142 : (2 ^ 142 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h155 : (2 ^ 155 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h193 : (2 ^ 193 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h214 : (2 ^ 214 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h233 : (2 ^ 233 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h249 : (2 ^ 249 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h253 : (2 ^ 253 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h65, h77, h87, h120, h142, h155, h193, h214, h233, h249, h253]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 77/2=38 by decide, show 77%2=1 by decide] at ek; simp [b38] at ek
  · rw [show 87/2=43 by decide, show 87%2=1 by decide] at ek; simp [b43] at ek
  · rw [show 120/2=60 by decide, show 120%2=0 by decide] at ek; simp [b60] at ek
  · rw [show 142/2=71 by decide, show 142%2=0 by decide] at ek; simp [b71] at ek
  · rw [show 155/2=77 by decide, show 155%2=1 by decide] at ek; simp [b77] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
  · rw [show 214/2=107 by decide, show 214%2=0 by decide] at ek; simp [b107] at ek
  · rw [show 233/2=116 by decide, show 233%2=1 by decide] at ek; simp [b116] at ek
  · rw [show 249/2=124 by decide, show 249%2=1 by decide] at ek; simp [b124] at ek
  · rw [show 253/2=126 by decide, show 253%2=1 by decide] at ek; simp [b126] at ek

end Packed313Bank.L0Data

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
theorem Packed313Bank.L0Proof : Packed313Bank.R2.H1 := by
  intro s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 u2 u3 jall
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
  have extraU0 : Valid (assign p) (neg 56) := by
    apply CertH5.negOk
    rw [show (56 : Nat) = CertH5.slot 55 0 by decide]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    exact u0.mp ⟨i, (coord (q i) 55 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
  have extraU1 : Valid (assign p) (neg 48) := by
    apply CertH5.negOk
    rw [show (48 : Nat) = CertH5.slot 47 0 by decide]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    exact u1.mp ⟨i, (coord (q i) 47 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
  have extraU2 : Valid (assign p) (pos 38) := by
    apply CertH5.posOk
    rw [show (38 : Nat) = CertH5.slot 37 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := u2.mpr trivial
    exact ⟨i, (coord (q i) 37 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p, hs]⟩
  have extraU3 : Valid (assign p) (neg 8) := by
    apply CertH5.negOk
    rw [show (8 : Nat) = CertH5.slot 7 0 by decide]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    exact u3.mp ⟨i, (coord (q i) 7 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
  have result : Valid (assign p) (neg 32 ||| neg 38 ||| neg 43 ||| pos 60 ||| pos 71 ||| neg 77 ||| neg 96 ||| pos 107 ||| neg 116 ||| neg 124 ||| neg 126) :=
    Packed313Bank.Shared0.certifiedValid m extraU0 extraU1 extraU2 extraU3 _ (by decide +kernel)
  have b32 : assign p 32 = true := by
    rw [show (32 : Nat) = CertH5.slot 31 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b38 : assign p 38 = true := by
    rw [show (38 : Nat) = CertH5.slot 37 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (37, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 37 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b43 : assign p 43 = true := by
    rw [show (43 : Nat) = CertH5.slot 42 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (42, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 42 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b60 : assign p 60 = false := by
    rw [show (60 : Nat) = CertH5.slot 59 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (59, true, false) (by decide)).mp ⟨i, (coord (q i) 59 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b71 : assign p 71 = false := by
    rw [show (71 : Nat) = CertH5.slot 6 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (6, false, false) (by decide)).mp ⟨i, (coord (q i) 6 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b77 : assign p 77 = true := by
    rw [show (77 : Nat) = CertH5.slot 12 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (12, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 12 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b96 : assign p 96 = true := by
    rw [show (96 : Nat) = CertH5.slot 31 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b107 : assign p 107 = false := by
    rw [show (107 : Nat) = CertH5.slot 42 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (42, false, false) (by decide)).mp ⟨i, (coord (q i) 42 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b116 : assign p 116 = true := by
    rw [show (116 : Nat) = CertH5.slot 51 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (51, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 51 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b124 : assign p 124 = true := by
    rw [show (124 : Nat) = CertH5.slot 59 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (59, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 59 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b126 : assign p 126 = true := by
    rw [show (126 : Nat) = CertH5.slot 61 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (61, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 61 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  exact Packed313Bank.L0Data.block (assign p) result b32 b38 b43 b60 b71 b77 b96 b107 b116 b124 b126


namespace Packed313Bank.L1Data
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 32 ||| neg 38 ||| neg 43 ||| pos 60 ||| pos 71 ||| neg 77 ||| neg 96 ||| pos 107 ||| pos 116 ||| neg 124 ||| neg 126)) (b32 : f 32 = true) (b38 : f 38 = true) (b43 : f 43 = true) (b60 : f 60 = false) (b71 : f 71 = false) (b77 : f 77 = true) (b96 : f 96 = true) (b107 : f 107 = false) (b116 : f 116 = false) (b124 : f 124 = true) (b126 : f 126 = true) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [65, 77, 87, 120, 142, 155, 193, 214, 232, 249, 253] := by
    by_contra hno
    have : (neg 32 ||| neg 38 ||| neg 43 ||| pos 60 ||| pos 71 ||| neg 77 ||| neg 96 ||| pos 107 ||| pos 116 ||| neg 124 ||| neg 126).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 65 : Nat) ||| 2 ^ 77 ||| 2 ^ 87 ||| 2 ^ 120 ||| 2 ^ 142 ||| 2 ^ 155 ||| 2 ^ 193 ||| 2 ^ 214 ||| 2 ^ 232 ||| 2 ^ 249 ||| 2 ^ 253).testBit k = false
      have h65 : (2 ^ 65 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h77 : (2 ^ 77 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h87 : (2 ^ 87 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h120 : (2 ^ 120 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h142 : (2 ^ 142 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h155 : (2 ^ 155 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h193 : (2 ^ 193 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h214 : (2 ^ 214 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h232 : (2 ^ 232 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h249 : (2 ^ 249 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h253 : (2 ^ 253 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h65, h77, h87, h120, h142, h155, h193, h214, h232, h249, h253]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 77/2=38 by decide, show 77%2=1 by decide] at ek; simp [b38] at ek
  · rw [show 87/2=43 by decide, show 87%2=1 by decide] at ek; simp [b43] at ek
  · rw [show 120/2=60 by decide, show 120%2=0 by decide] at ek; simp [b60] at ek
  · rw [show 142/2=71 by decide, show 142%2=0 by decide] at ek; simp [b71] at ek
  · rw [show 155/2=77 by decide, show 155%2=1 by decide] at ek; simp [b77] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
  · rw [show 214/2=107 by decide, show 214%2=0 by decide] at ek; simp [b107] at ek
  · rw [show 232/2=116 by decide, show 232%2=0 by decide] at ek; simp [b116] at ek
  · rw [show 249/2=124 by decide, show 249%2=1 by decide] at ek; simp [b124] at ek
  · rw [show 253/2=126 by decide, show 253%2=1 by decide] at ek; simp [b126] at ek

end Packed313Bank.L1Data

set_option maxHeartbeats 1500000 in
open Wedge Q7.OrbitH5 CertH5 in
theorem Packed313Bank.L1Proof : Packed313Bank.R2.H2 := by
  intro s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 u2 u3 jall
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
  have extraU0 : Valid (assign p) (neg 56) := by
    apply CertH5.negOk
    rw [show (56 : Nat) = CertH5.slot 55 0 by decide]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    exact u0.mp ⟨i, (coord (q i) 55 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
  have extraU1 : Valid (assign p) (neg 48) := by
    apply CertH5.negOk
    rw [show (48 : Nat) = CertH5.slot 47 0 by decide]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    exact u1.mp ⟨i, (coord (q i) 47 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
  have extraU2 : Valid (assign p) (pos 38) := by
    apply CertH5.posOk
    rw [show (38 : Nat) = CertH5.slot 37 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := u2.mpr trivial
    exact ⟨i, (coord (q i) 37 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p, hs]⟩
  have extraU3 : Valid (assign p) (neg 8) := by
    apply CertH5.negOk
    rw [show (8 : Nat) = CertH5.slot 7 0 by decide]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    exact u3.mp ⟨i, (coord (q i) 7 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
  have result : Valid (assign p) (neg 32 ||| neg 38 ||| neg 43 ||| pos 60 ||| pos 71 ||| neg 77 ||| neg 96 ||| pos 107 ||| pos 116 ||| neg 124 ||| neg 126) :=
    Packed313Bank.Shared0.certifiedValid m extraU0 extraU1 extraU2 extraU3 _ (by decide +kernel)
  have b32 : assign p 32 = true := by
    rw [show (32 : Nat) = CertH5.slot 31 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b38 : assign p 38 = true := by
    rw [show (38 : Nat) = CertH5.slot 37 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (37, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 37 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b43 : assign p 43 = true := by
    rw [show (43 : Nat) = CertH5.slot 42 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (42, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 42 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b60 : assign p 60 = false := by
    rw [show (60 : Nat) = CertH5.slot 59 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (59, true, false) (by decide)).mp ⟨i, (coord (q i) 59 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b71 : assign p 71 = false := by
    rw [show (71 : Nat) = CertH5.slot 6 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (6, false, false) (by decide)).mp ⟨i, (coord (q i) 6 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b77 : assign p 77 = true := by
    rw [show (77 : Nat) = CertH5.slot 12 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (12, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 12 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b96 : assign p 96 = true := by
    rw [show (96 : Nat) = CertH5.slot 31 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b107 : assign p 107 = false := by
    rw [show (107 : Nat) = CertH5.slot 42 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (42, false, false) (by decide)).mp ⟨i, (coord (q i) 42 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b116 : assign p 116 = false := by
    rw [show (116 : Nat) = CertH5.slot 51 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (51, false, false) (by decide)).mp ⟨i, (coord (q i) 51 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b124 : assign p 124 = true := by
    rw [show (124 : Nat) = CertH5.slot 59 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (59, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 59 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b126 : assign p 126 = true := by
    rw [show (126 : Nat) = CertH5.slot 61 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (61, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 61 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  exact Packed313Bank.L1Data.block (assign p) result b32 b38 b43 b60 b71 b77 b96 b107 b116 b124 b126


namespace Packed313Bank.L2Data
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (pos 32)) (b32 : f 32 = false) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [64] := by
    by_contra hno
    have : (pos 32).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change (2 ^ 64).testBit k = false
      exact Nat.testBit_two_pow_of_ne (by omega)
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl
  · rw [show 64/2=32 by decide, show 64%2=0 by decide] at ek; simp [b32] at ek

end Packed313Bank.L2Data

set_option maxHeartbeats 1500000 in
open Wedge Q7.OrbitH5 CertH5 in
theorem Packed313Bank.L2Proof : Packed313Bank.R1.H2 := by
  intro s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 u2 u3 jall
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
  have extraU0 : Valid (assign p) (neg 56) := by
    apply CertH5.negOk
    rw [show (56 : Nat) = CertH5.slot 55 0 by decide]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    exact u0.mp ⟨i, (coord (q i) 55 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
  have extraU1 : Valid (assign p) (neg 48) := by
    apply CertH5.negOk
    rw [show (48 : Nat) = CertH5.slot 47 0 by decide]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    exact u1.mp ⟨i, (coord (q i) 47 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
  have extraU2 : Valid (assign p) (pos 38) := by
    apply CertH5.posOk
    rw [show (38 : Nat) = CertH5.slot 37 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := u2.mpr trivial
    exact ⟨i, (coord (q i) 37 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p, hs]⟩
  have extraU3 : Valid (assign p) (neg 8) := by
    apply CertH5.negOk
    rw [show (8 : Nat) = CertH5.slot 7 0 by decide]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    exact u3.mp ⟨i, (coord (q i) 7 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
  have result : Valid (assign p) (pos 32) :=
    Packed313Bank.Shared0.certifiedValid m extraU0 extraU1 extraU2 extraU3 _ (by decide +kernel)
  have b32 : assign p 32 = false := by
    rw [show (32 : Nat) = CertH5.slot 31 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (31, true, false) (by decide)).mp ⟨i, (coord (q i) 31 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  exact Packed313Bank.L2Data.block (assign p) result b32


namespace Packed313Bank.L3Data
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 38 ||| neg 43 ||| pos 60 ||| pos 71 ||| neg 77 ||| neg 96 ||| pos 107 ||| pos 124 ||| neg 126)) (b38 : f 38 = true) (b43 : f 43 = true) (b60 : f 60 = false) (b71 : f 71 = false) (b77 : f 77 = true) (b96 : f 96 = true) (b107 : f 107 = false) (b124 : f 124 = false) (b126 : f 126 = true) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [77, 87, 120, 142, 155, 193, 214, 248, 253] := by
    by_contra hno
    have : (neg 38 ||| neg 43 ||| pos 60 ||| pos 71 ||| neg 77 ||| neg 96 ||| pos 107 ||| pos 124 ||| neg 126).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 77 : Nat) ||| 2 ^ 87 ||| 2 ^ 120 ||| 2 ^ 142 ||| 2 ^ 155 ||| 2 ^ 193 ||| 2 ^ 214 ||| 2 ^ 248 ||| 2 ^ 253).testBit k = false
      have h77 : (2 ^ 77 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h87 : (2 ^ 87 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h120 : (2 ^ 120 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h142 : (2 ^ 142 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h155 : (2 ^ 155 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h193 : (2 ^ 193 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h214 : (2 ^ 214 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h248 : (2 ^ 248 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h253 : (2 ^ 253 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h77, h87, h120, h142, h155, h193, h214, h248, h253]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 77/2=38 by decide, show 77%2=1 by decide] at ek; simp [b38] at ek
  · rw [show 87/2=43 by decide, show 87%2=1 by decide] at ek; simp [b43] at ek
  · rw [show 120/2=60 by decide, show 120%2=0 by decide] at ek; simp [b60] at ek
  · rw [show 142/2=71 by decide, show 142%2=0 by decide] at ek; simp [b71] at ek
  · rw [show 155/2=77 by decide, show 155%2=1 by decide] at ek; simp [b77] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
  · rw [show 214/2=107 by decide, show 214%2=0 by decide] at ek; simp [b107] at ek
  · rw [show 248/2=124 by decide, show 248%2=0 by decide] at ek; simp [b124] at ek
  · rw [show 253/2=126 by decide, show 253%2=1 by decide] at ek; simp [b126] at ek

end Packed313Bank.L3Data

set_option maxHeartbeats 1500000 in
open Wedge Q7.OrbitH5 CertH5 in
theorem Packed313Bank.L3Proof : Packed313Bank.R0.H2 := by
  intro s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 u2 u3 jall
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
  have extraU0 : Valid (assign p) (neg 56) := by
    apply CertH5.negOk
    rw [show (56 : Nat) = CertH5.slot 55 0 by decide]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    exact u0.mp ⟨i, (coord (q i) 55 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
  have extraU1 : Valid (assign p) (neg 48) := by
    apply CertH5.negOk
    rw [show (48 : Nat) = CertH5.slot 47 0 by decide]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    exact u1.mp ⟨i, (coord (q i) 47 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
  have extraU2 : Valid (assign p) (pos 38) := by
    apply CertH5.posOk
    rw [show (38 : Nat) = CertH5.slot 37 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := u2.mpr trivial
    exact ⟨i, (coord (q i) 37 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p, hs]⟩
  have extraU3 : Valid (assign p) (neg 8) := by
    apply CertH5.negOk
    rw [show (8 : Nat) = CertH5.slot 7 0 by decide]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    exact u3.mp ⟨i, (coord (q i) 7 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
  have result : Valid (assign p) (neg 38 ||| neg 43 ||| pos 60 ||| pos 71 ||| neg 77 ||| neg 96 ||| pos 107 ||| pos 124 ||| neg 126) :=
    Packed313Bank.Shared0.certifiedValid m extraU0 extraU1 extraU2 extraU3 _ (by decide +kernel)
  have b38 : assign p 38 = true := by
    rw [show (38 : Nat) = CertH5.slot 37 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (37, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 37 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b43 : assign p 43 = true := by
    rw [show (43 : Nat) = CertH5.slot 42 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (42, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 42 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b60 : assign p 60 = false := by
    rw [show (60 : Nat) = CertH5.slot 59 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (59, true, false) (by decide)).mp ⟨i, (coord (q i) 59 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b71 : assign p 71 = false := by
    rw [show (71 : Nat) = CertH5.slot 6 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (6, false, false) (by decide)).mp ⟨i, (coord (q i) 6 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b77 : assign p 77 = true := by
    rw [show (77 : Nat) = CertH5.slot 12 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (12, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 12 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b96 : assign p 96 = true := by
    rw [show (96 : Nat) = CertH5.slot 31 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b107 : assign p 107 = false := by
    rw [show (107 : Nat) = CertH5.slot 42 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (42, false, false) (by decide)).mp ⟨i, (coord (q i) 42 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b124 : assign p 124 = false := by
    rw [show (124 : Nat) = CertH5.slot 59 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (59, false, false) (by decide)).mp ⟨i, (coord (q i) 59 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b126 : assign p 126 = true := by
    rw [show (126 : Nat) = CertH5.slot 61 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (61, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 61 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  exact Packed313Bank.L3Data.block (assign p) result b38 b43 b60 b71 b77 b96 b107 b124 b126


theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H1 :=
  (Packed313Bank.R0.main (Packed313Bank.R1.main (Packed313Bank.R2.main Packed313Bank.L0Proof Packed313Bank.L1Proof) Packed313Bank.L2Proof) Packed313Bank.L3Proof)
