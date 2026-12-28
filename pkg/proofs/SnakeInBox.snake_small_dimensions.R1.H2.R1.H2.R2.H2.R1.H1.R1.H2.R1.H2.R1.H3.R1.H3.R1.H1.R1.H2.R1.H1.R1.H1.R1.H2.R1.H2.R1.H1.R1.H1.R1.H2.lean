import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1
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
  (∀ z ∈ ([(35,true,true),(7,false,false),(3,true,true),(55,true,true),(44,true,false),(41,false,false),(19,true,true),(42,true,true),(19,false,false),(38,false,true)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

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
  (∀ z ∈ ([(35,true,false),(7,false,false),(3,true,true),(55,true,true),(44,true,false),(41,false,false),(19,true,true),(42,true,true),(19,false,false),(38,false,true)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

theorem main : H1 → H2 → OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.H2 := by
  intro A B s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 jall
  by_cases en : ∃ i, q i = (fun h : Fin 6 => (35 : Nat).testBit h.val) ∧ (s i == s 0) = true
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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 1275109379) (.fork (leaf 2348851203) (leaf 4496384003)))) (.fork (.fork (leaf 2348965891) (leaf 4496449539)) (.fork (leaf 638797008801739530532833755139) (.fork (leaf 9060786307) (leaf 10939834499))))) (.fork (.fork (.fork (leaf 13087318147) (leaf 10939850883)) (.fork (leaf 13087563907) (.fork (leaf 955748349207967563039883952259) (leaf 11545476112387)))) (.fork (.fork (leaf 20341569134595) (.fork (leaf 37933755179011) (leaf 81923079708803))) (.fork (leaf 90719172731011) (.fork (leaf 90719709601923) (leaf 108311895646339)))))) (.fork (.fork (.fork (.fork (leaf 117273036364967636236304517) (leaf 1105927)) (.fork (leaf 83022725570691) (.fork (leaf 91819355463811) (leaf 109411541508227)))) (.fork (.fork (leaf 117877573070759544562450567) (.fork (leaf 1122313) (leaf 13745036271623))) (.fork (leaf 22541129293831) (.fork (leaf 40133315338247) (leaf 22541666164743))))) (.fork (.fork (.fork (leaf 40134925950983) (leaf 13745036271621)) (.fork (leaf 22541129293829) (.fork (leaf 40133315338245) (leaf 22541666164741)))) (.fork (.fork (leaf 40134925950981) (.fork (leaf 22541666230281) (leaf 40133852274697))) (.fork (leaf 40134926016521) (.fork (leaf 40134926082057) (leaf 118482109776547054372307076))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1138699) (leaf 14844279480323)) (.fork (leaf 14844413698051) (.fork (leaf 41233498071043) (leaf 1155085)))) (.fork (.fork (leaf 80999653353768227677749252) (.fork (leaf 81000834017453136196747268) (leaf 95118293049477))) (.fork (leaf 112710479093893) (.fork (leaf 112711552966797) (leaf 119691183188128672001376388))))) (.fork (.fork (.fork (leaf 25840603766799) (leaf 113811198697607)) (.fork (leaf 113811198828687) (.fork (leaf 120294539230241169366663302) (leaf 82209907429036952849072140)))) (.fork (.fork (leaf 1204243) (.fork (leaf 14844816416771) (leaf 14844950634499))) (.fork (leaf 28039358603267) (.fork (leaf 45631544647683) (leaf 85222151577731)))))) (.fork (.fork (.fork (.fork (leaf 85222285795459) (leaf 1220629)) (.fork (leaf 83417800140907063963435012) (.fork (leaf 86321931657349) (leaf 99516339658901)))) (.fork (.fork (leaf 99516071190661) (.fork (leaf 99516339626117) (leaf 122109330011298504329281668))) (.fork (leaf 1237015) (.fork (leaf 47832447049751) (leaf 87421443301511))))) (.fork (.fork (.fork (leaf 100615985504407) (leaf 118208171548823)) (.fork (leaf 100615582834823) (.fork (leaf 118207768879239) (leaf 122713866609000723063652486)))) (.fork (.fork (leaf 122713866717090412655427718) (.fork (leaf 1253401) (leaf 123318403422882320981606548))) (.fork (leaf 123318403422882320981606536) (.fork (leaf 123318403422882320981590152) (leaf 26)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 154) (leaf 3959660571)) (.fork (leaf 3959676955) (.fork (leaf 1812094987) (leaf 3959644179)))) (.fork (.fork (leaf 3959644171) (leaf 698225385127853240133640929290)) (.fork (leaf 10671595675) (.fork (leaf 12550627475) (leaf 14698111123))))) (.fork (.fork (.fork (leaf 1015176725534081272640691126410) (leaf 1286173)) (.fork (leaf 51129237069837) (.fork (leaf 86322065875085) (leaf 103914386186389)))) (.fork (.fork (leaf 121506572230805) (.fork (leaf 121506572230797) (leaf 121508719730843))) (.fork (leaf 124527476834463938610626700) (.fork (leaf 52229017165851) (leaf 17044242358287)))))) (.fork (.fork (.fork (.fork (leaf 52228882915343) (leaf 87421577519247)) (.fork (leaf 105014032031895) (.fork (leaf 122606218076311) (leaf 122608365592731)))) (.fork (.fork (leaf 35736342749201) (.fork (leaf 35736342732817) (leaf 87046200935750735069642768))) (.fork (leaf 123708011454623) (.fork (leaf 123708011454621) (leaf 123708011454617))))) (.fork (.fork (.fork (leaf 1335331) (leaf 54428308889603)) (.fork (leaf 54428443107331) (.fork (leaf 54428711542787) (leaf 54429248413699)))) (.fork (.fork (leaf 124805644050563) (.fork (leaf 124805778268291) (leaf 124806046703747))) (.fork (leaf 124806583574659) (.fork (leaf 1351717) (leaf 29140078370853))))))) (.fork (.fork (.fork (.fork (.fork (leaf 55528357437477) (leaf 55528894308389)) (.fork (leaf 55528357404677) (.fork (leaf 99517413499013) (leaf 125906229436549)))) (.fork (.fork (leaf 126945623549545180858433668) (.fork (leaf 126945623585573977877397636) (leaf 30239724216359))) (.fork (leaf 56628540153895) (.fork (leaf 56628540203047) (leaf 127005338427527))))) (.fork (.fork (.fork (leaf 127005875298439) (leaf 127550160291364786691915910)) (.fork (leaf 22542605918217) (.fork (leaf 89464347826477860678582308) (leaf 90068884532267569981440010)))) (.fork (.fork (leaf 128759233702948603344208010) (.fork (leaf 128759233702949702855835786) (leaf 1417261))) (.fork (leaf 90671650296583557193433100) (.fork (leaf 90673421238059478307651620) (leaf 90673421184014633310388236)))))) (.fork (.fork (.fork (.fork (leaf 130304007577765) (leaf 130303739076749)) (.fork (leaf 129361999467265690067828876) (.fork (leaf 129363770354696766184784012) (leaf 129363770408741611182047372)))) (.fork (.fork (leaf 129363770408739961713229964) (.fork (leaf 129363770408741611181998220) (leaf 1433647))) (.fork (leaf 91276186993368266130636814) (.fork (leaf 91277957943850287122169894) (leaf 129968307114532419996565670))))) (.fork (.fork (.fork (leaf 129968307051481475121987726) (leaf 129968307114532419996565646)) (.fork (leaf 129968307114532419996532878) (.fork (leaf 129968307114531869905174670) (leaf 62126769446957)))) (.fork (.fork (leaf 62126769446953) (.fork (leaf 62126769446929) (leaf 106114751783085))) (.fork (leaf 130572843752768134553338000) (.fork (leaf 92487031319405306755432466) (leaf 92487031319406406267060242))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 131177380490087439629828242) (leaf 131177380490088539141456018)) (.fork (leaf 1482805) (.fork (leaf 93089501971846011145191444) (leaf 93091568025198314593337380)))) (.fork (.fork (leaf 93091568025198314593337364) (leaf 93091568007182266614972436)) (.fork (leaf 93091568025198314593222676) (.fork (leaf 134702322573477) (leaf 134702859460757))))) (.fork (.fork (.fork (leaf 131779851142528144019587220) (leaf 131781917195880447467733156)) (.fork (leaf 131781917195880447467733140) (.fork (leaf 131781917195880447467618452) (leaf 1499191)))) (.fork (.fork (leaf 93694038668630720082395158) (.fork (leaf 93696104730989123407855654) (leaf 93696104730989123407855638))) (.fork (leaf 93696104730989123407757334) (.fork (leaf 135802505322647) (leaf 132384387839312852956790934)))))) (.fork (.fork (.fork (.fork (leaf 132386453901671256282251430) (leaf 132386453901671256282251414)) (.fork (leaf 132386453874649108426571926) (.fork (leaf 132386453901671256282153110) (leaf 1515577)))) (.fork (.fork (leaf 35737953558581) (.fork (leaf 35737953558569) (leaf 66524816023607))) (.fork (leaf 35737953542185) (.fork (leaf 66524816023605) (leaf 35737953443865))))) (.fork (.fork (.fork (leaf 66524816023593) (leaf 66524816023577)) (.fork (leaf 106115288719513) (.fork (leaf 106115288703129) (leaf 136902151184537)))) (.fork (.fork (leaf 67624059232283) (.fork (leaf 67624193450011) (leaf 67623924949019))) (.fork (leaf 67623924883483) (.fork (leaf 35738221977645) (leaf 35738221977629))))))) (.fork (.fork (.fork (.fork (.fork (leaf 68723839311925) (leaf 68723839311917)) (.fork (leaf 95509714816837451367415836) (.fork (leaf 106115557138605) (leaf 106115557138589)))) (.fork (.fork (leaf 139101174472885) (.fork (leaf 106115557073053) (leaf 139101174472877))) (.fork (leaf 139101174472861) (.fork (leaf 134200063987519584241811612) (leaf 1564735))))) (.fork (.fork (.fork (leaf 35738356211759) (leaf 35738356211743)) (.fork (leaf 69823350956087) (.fork (leaf 69823350956079) (leaf 69823350956063)))) (.fork (.fork (leaf 106115691372719) (.fork (leaf 106115691372703) (leaf 140200686117047))) (.fork (leaf 106115691307167) (.fork (leaf 140200686117039) (leaf 134804600693310393056346270)))))) (.fork (.fork (.fork (.fork (leaf 64) (leaf 192)) (.fork (leaf 4362575921) (.fork (leaf 8657575997) (leaf 4362543153)))) (.fork (.fork (leaf 8657575993) (.fork (leaf 8657575985) (leaf 8657575969))) (.fork (leaf 792320313167227029817276104736) (.fork (leaf 12953575613) (leaf 12953575601))))) (.fork (.fork (.fork (leaf 12953559217) (leaf 12953526433)) (.fork (leaf 1109271653573455062324326301856) (.fork (leaf 1597507) (leaf 54430456635395)))) (.fork (.fork (leaf 54430590853123) (.fork (leaf 54430859288579) (leaf 54431396159491))) (.fork (leaf 124807791796355) (.fork (leaf 124807926014083) (leaf 124808194449539)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 46734412161093) (leaf 55530505183301)) (.fork (leaf 55531042054213) (.fork (leaf 97926681115943859833552900) (leaf 136617030286625992909299906)))) (.fork (.fork (leaf 136617030286625992707948676) (leaf 47834058006599)) (.fork (leaf 56630687899719) (.fork (leaf 127007486173319) (leaf 1646665))))) (.fork (.fork (.fork (leaf 44535120453641) (leaf 99135754527527676485877828)) (.fork (leaf 137825513366366805143617672) (.fork (leaf 137826103698209809360273544) (leaf 99740291233317385788735498)))) (.fork (.fork (leaf 138430640403998419151503498) (.fork (leaf 51132727140421) (leaf 59929625468997))) (.fork (leaf 100344827939109294114947140) (.fork (leaf 100344827885064449117683724) (leaf 100344827939109294114897932)))))) (.fork (.fork (.fork (.fork (leaf 130306155323533) (leaf 139035177109791426989342916)) (.fork (leaf 139034586759936223286427788) (.fork (leaf 1695823) (leaf 131406606508239)))) (.fork (.fork (leaf 122609573945487) (.fork (leaf 139639713815582235803861190) (leaf 139639123456720932223631502))) (.fork (leaf 139639713752531290929283214) (.fork (leaf 139639713815582235803828366) (leaf 139639713815581685712470158))))) (.fork (.fork (.fork (leaf 1712209) (leaf 62127843434569)) (.fork (leaf 62127843418185) (.fork (leaf 62127843418129) (leaf 62127843385361)))) (.fork (.fork (leaf 123709085573325) (.fork (leaf 123709085573321) (leaf 123709085556937))) (.fork (leaf 140848787191137255437123730) (.fork (leaf 102762974726248130400632852) (leaf 102762974708232082422267924))))))) (.fork (.fork (.fork (.fork (.fork (leaf 102762974726248130400518164) (leaf 1761367)) (.fork (leaf 103367511432038939215151174) (.fork (leaf 103366625961301253300994070) (leaf 103367511432038939215151126)))) (.fork (.fork (leaf 103367511432038939215052822) (.fork (leaf 135804653068439) (leaf 142057860602721072089546950))) (.fork (leaf 1777753) (.fork (leaf 48934106603593) (leaf 66526426882133))))) (.fork (.fork (.fork (leaf 48934106603545) (leaf 66526426882121)) (.fork (leaf 66526426865737) (.fork (leaf 66526426865689) (leaf 136904298930377)))) (.fork (.fork (leaf 123709622395033) (.fork (leaf 136904298930329) (leaf 138003542139035))) (.fork (leaf 138003676356763) (.fork (leaf 138003407790235) (leaf 1810525)))))) (.fork (.fork (.fork (.fork (leaf 105181121531399715726983196) (leaf 105181121531399715726917660)) (.fork (leaf 139103322218701) (.fork (leaf 123709890863261) (leaf 139103322218653)))) (.fork (.fork (leaf 139103053652125) (.fork (leaf 143871470688569400049107100) (leaf 1826911))) (.fork (leaf 69825364418591) (.fork (leaf 105785658228184424664121374) (leaf 123710025162959))))) (.fork (.fork (.fork (leaf 140202833862871) (leaf 140202833862863)) (.fork (leaf 123710025097375) (.fork (leaf 140202833862815) (leaf 123710025212113)))) (.fork (.fork (leaf 145080544100153216969933008) (.fork (leaf 145079400388508748315492512) (leaf 145080544100153216969932960))) (.fork (leaf 145080544100153216701431968) (.fork (leaf 145080544100152117189804192) (leaf 98)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 226) (leaf 6913040483)) (.fork (leaf 7181459523) (.fork (leaf 7181459491) (leaf 7718330435)))) (.fork (.fork (leaf 7718330403) (leaf 876496006111077417330701516834)) (.fork (leaf 15504023779) (.fork (leaf 15369789635) (leaf 15369789603))))) (.fork (.fork (.fork (leaf 15504007363) (leaf 15504007331)) (.fork (leaf 16309379299) (.fork (leaf 15772442787) (leaf 1193447346517305449837751713954)))) (.fork (.fork (leaf 1876069) (.fork (leaf 64328745918563) (leaf 59930162520133))) (.fork (leaf 64328209031237) (.fork (leaf 64328209031205) (leaf 107598678076773038304034852)))))) (.fork (.fork (.fork (.fork (leaf 130307766132963) (leaf 134705812644067)) (.fork (leaf 128108474425541) (.fork (leaf 128108474425509) (leaf 134706081079523)))) (.fork (.fork (leaf 130307497681061) (.fork (leaf 1892455) (leaf 65428391780451))) (.fork (leaf 61029808365639) (.fork (leaf 56631493189671) (leaf 131407277777123))))) (.fork (.fork (.fork (leaf 135805324288227) (leaf 128108608643271)) (.fork (leaf 128108608643239) (.fork (leaf 135805726941411) (leaf 135805190037671)))) (.fork (.fork (leaf 146893563953245979992965286) (.fork (leaf 1908841) (leaf 66528037642343))) (.fork (leaf 62129454243913) (.fork (leaf 62129454243881) (leaf 66528037642341))))))) (.fork (.fork (.fork (.fork (.fork (leaf 62129454227529) (leaf 62129454227497)) (.fork (leaf 66528037642313) (.fork (leaf 66528037642281) (leaf 62129453998121)))) (.fork (.fork (leaf 136904835915977) (.fork (leaf 136904835899593) (leaf 147497805479605312215908520))) (.fork (leaf 147498100659037338227769512) (.fork (leaf 1925227) (leaf 67627280851043))))) (.fork (.fork (.fork (leaf 67627415068771) (leaf 1941613)) (.fork (leaf 68727060930661) (.fork (leaf 62129722662989) (leaf 62129722662957)))) (.fork (.fork (leaf 68727060930637) (.fork (leaf 68727060930605) (leaf 62129722466349))) (.fork (leaf 139104127590573) (.fork (leaf 139104127393965) (leaf 148707174052606756505026764)))))) (.fork (.fork (.fork (.fork (leaf 148706731317236538923385004) (leaf 1957999)) (.fork (leaf 69826572574823) (.fork (leaf 62129856897103) (leaf 62129856897071)))) (.fork (.fork (leaf 69826572574799) (.fork (leaf 69826572574767) (leaf 110621361574202983892762670))) (.fork (leaf 140203773452495) (.fork (leaf 131407143362735) (leaf 140203773255855))))) (.fork (.fork (.fork (leaf 1974385) (leaf 70926084202605)) (.fork (leaf 111225898279995991999184944) (.fork (leaf 111225344864161882050265136) (leaf 111225898279995991730552880)))) (.fork (.fork (leaf 111225898279994892218925104) (.fork (leaf 1990771) (leaf 67627817787491))) (.fork (leaf 67627952005219) (.fork (leaf 67627683438675) (leaf 67627683438643)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 138005152948451) (leaf 138005287166179)) (.fork (leaf 2007157) (.fork (leaf 68727597867109) (leaf 68727597867093)))) (.fork (.fork (leaf 68727597867061) (leaf 66528306045013)) (.fork (leaf 66528306044981) (.fork (leaf 66528305913909) (leaf 64328208916533))))) (.fork (.fork (.fork (leaf 139104933028069) (leaf 139104933028021)) (.fork (leaf 136905641205941) (.fork (leaf 151124878140404171691163828) (leaf 151125025714356761367576756)))) (.fork (.fork (leaf 2023543) (.fork (leaf 69827109511271) (leaf 69827109511255))) (.fork (leaf 66528440279127) (.fork (leaf 66528440279095) (leaf 66528440148023)))))) (.fork (.fork (.fork (.fork (leaf 69826975031351) (leaf 65427854778423)) (.fork (leaf 140204444672231) (.fork (leaf 140204444672183) (leaf 136905775440055)))) (.fork (.fork (leaf 136905775308983) (.fork (leaf 151729562424653919393857718) (leaf 151729562420147570182111414))) (.fork (leaf 2039929) (.fork (leaf 113643749955258445950943320) (leaf 113643491687329514818043960))))) (.fork (.fork (.fork (leaf 113643749955258445145505848) (leaf 113643749955257345633878072)) (.fork (leaf 152334099125940578825339064) (.fork (leaf 152334099125940578825207992) (leaf 152334099125940578019901624)))) (.fork (.fork (leaf 152334099125939478508273848) (.fork (leaf 122) (leaf 250))) (.fork (leaf 8523849851) (.fork (leaf 8389615731) (leaf 8255332411))))))) (.fork (.fork (.fork (.fork (.fork (leaf 935920755438411884356153589818) (leaf 17114833147)) (.fork (leaf 16846315739) (.fork (leaf 16846315707) (leaf 16846119099)))) (.fork (.fork (leaf 1252872095844639916863203786938) (.fork (leaf 2072701) (leaf 68727732084845))) (.fork (leaf 68727732019293) (.fork (leaf 114852675792886373586534460) (leaf 139105067245805))))) (.fork (.fork (.fork (leaf 139105067245789) (leaf 139105067245757)) (.fork (leaf 139105067180253) (.fork (leaf 139105067049149) (leaf 153543024963568506460930236)))) (.fork (.fork (leaf 2089087) (.fork (leaf 69827243729007) (leaf 69827243663455))) (.fork (leaf 69827243532351) (.fork (leaf 140204578889967) (leaf 140204578889951)))))) (.fork (.fork (.fork (.fork (leaf 140204578889919) (leaf 140204578824383)) (.fork (leaf 140204578693311) (.fork (leaf 154147487882384119948886206) (leaf 2105473)))) (.fork (.fork (leaf 70927023743041) (.fork (leaf 70926889525313) (leaf 70926621089857))) (.fork (leaf 141304358772929) (.fork (leaf 141304224555201) (leaf 141303956119745))))) (.fork (.fork (.fork (leaf 4210947) (leaf 4235779)) (.fork (leaf 4243715) (.fork (leaf 4268551) (leaf 4276483)))) (.fork (.fork (leaf 4301323) (.fork (leaf 4309251) (leaf 4334095))) (.fork (leaf 4342019) (.fork (leaf 4366867) (leaf 4227341))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4243725) (leaf 4227345)) (.fork (leaf 4342033) (.fork (leaf 4227349) (leaf 4210971)))) (.fork (.fork (leaf 4292891) (leaf 4342043)) (.fork (leaf 4292897) (.fork (leaf 4227369) (leaf 4276521))))) (.fork (.fork (.fork (leaf 4309289) (leaf 4210987)) (.fork (leaf 4227373) (.fork (leaf 4243757) (leaf 4210991)))) (.fork (.fork (leaf 4260143) (.fork (leaf 4210995) (leaf 4276531))) (.fork (leaf 4325683) (.fork (leaf 4227381) (leaf 4243765)))))) (.fork (.fork (.fork (.fork (leaf 4276533) (leaf 4358453)) (.fork (leaf 4210999) (.fork (leaf 4260151) (leaf 4243773)))) (.fork (.fork (leaf 4227393) (.fork (leaf 4292929) (leaf 4243781))) (.fork (leaf 4227401) (.fork (leaf 4276553) (leaf 4309321))))) (.fork (.fork (.fork (leaf 4211019) (leaf 4292939)) (.fork (leaf 4227405) (.fork (leaf 4243789) (leaf 4227413)))) (.fork (.fork (leaf 4243797) (.fork (leaf 4342101) (leaf 4211031))) (.fork (leaf 4260183) (.fork (leaf 4227421) (leaf 4243805))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4292957) (leaf 4260191)) (.fork (leaf 4211043) (.fork (leaf 4276579) (leaf 4358499)))) (.fork (.fork (leaf 4227429) (.fork (leaf 4243813) (leaf 4260207))) (.fork (leaf 4227441) (.fork (leaf 4260209) (leaf 4292977))))) (.fork (.fork (.fork (leaf 4358513) (leaf 4227449)) (.fork (leaf 4260217) (.fork (leaf 4276601) (leaf 4325753)))) (.fork (.fork (leaf 4211067) (.fork (leaf 4243835) (leaf 4292987))) (.fork (leaf 4358523) (.fork (leaf 4243837) (leaf 4407683)))))) (.fork (.fork (.fork (.fork (leaf 4432411) (leaf 4440451)) (.fork (leaf 4465183) (.fork (leaf 4473219) (leaf 4497955)))) (.fork (.fork (leaf 4530727) (.fork (leaf 4538755) (leaf 4563499))) (.fork (leaf 4473221) (.fork (leaf 4407687) (leaf 4473225))))) (.fork (.fork (.fork (leaf 4440461) (leaf 4407695)) (.fork (leaf 4473237) (.fork (leaf 4407703) (leaf 4456855)))) (.fork (.fork (leaf 4473239) (.fork (leaf 4424089) (leaf 4456857))) (.fork (leaf 4473241) (.fork (leaf 4522393) (leaf 4538777)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4407707) (leaf 4440475)) (.fork (leaf 4489627) (.fork (leaf 4522395) (leaf 4538779)))) (.fork (.fork (leaf 4424093) (.fork (leaf 4440477) (leaf 4489629))) (.fork (leaf 4538781) (.fork (leaf 4424101) (leaf 4440485))))) (.fork (.fork (.fork (leaf 4473253) (leaf 4407719)) (.fork (leaf 4473255) (.fork (leaf 4407723) (leaf 4489643)))) (.fork (.fork (leaf 4506027) (.fork (leaf 4424109) (leaf 4440493))) (.fork (leaf 4489645) (.fork (leaf 4407727) (leaf 4456879)))))) (.fork (.fork (.fork (.fork (leaf 4489647) (leaf 4489649)) (.fork (leaf 4506033) (.fork (leaf 4407731) (leaf 4473267)))) (.fork (.fork (leaf 4424117) (.fork (leaf 4440501) (leaf 4473269))) (.fork (leaf 4407735) (.fork (leaf 4456887) (leaf 4473271))))) (.fork (.fork (.fork (leaf 4424125) (leaf 4440509)) (.fork (leaf 4407743) (.fork (leaf 4456895) (leaf 4489663)))) (.fork (.fork (leaf 4424129) (.fork (leaf 4456897) (leaf 4489665))) (.fork (leaf 4555201) (.fork (leaf 4473285) (leaf 4424137))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4473289) (leaf 4506057)) (.fork (leaf 4407755) (.fork (leaf 4440525) (leaf 4407759)))) (.fork (.fork (leaf 4456911) (.fork (leaf 4473299) (leaf 4473303))) (.fork (leaf 4424157) (.fork (leaf 4424161) (leaf 4456929))))) (.fork (.fork (.fork (leaf 4489697) (leaf 4522465)) (.fork (leaf 4538849) (.fork (leaf 4407779) (leaf 4440547)))) (.fork (.fork (leaf 4473315) (.fork (leaf 4555235) (leaf 4473319))) (.fork (leaf 4424169) (.fork (leaf 4473321) (leaf 4506089)))))) (.fork (.fork (.fork (.fork (leaf 4440557) (leaf 4489709)) (.fork (leaf 4424181) (.fork (leaf 4440565) (leaf 4473333)))) (.fork (.fork (leaf 4407799) (.fork (leaf 4456951) (leaf 4473335))) (.fork (leaf 4424185) (.fork (leaf 4456953) (leaf 4473337))))) (.fork (.fork (.fork (leaf 4555257) (leaf 4407803)) (.fork (leaf 4440571) (.fork (leaf 4489723) (leaf 4555259)))) (.fork (.fork (leaf 4424189) (.fork (leaf 4440573) (leaf 4489725))) (.fork (leaf 4555261) (.fork (leaf 4407807) (leaf 4489727))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 9663807499) (leaf 9664815120)) (.fork (leaf 1204235) (.fork (leaf 1138707) (leaf 10200743947)))) (.fork (.fork (leaf 10201686040) (leaf 286731)) (.fork (leaf 1335307) (.fork (leaf 1138723) (leaf 1335435))))) (.fork (.fork (.fork (leaf 11543085067) (leaf 12080021515)) (.fork (leaf 483339) (.fork (leaf 1531915) (leaf 548875)))) (.fork (.fork (leaf 1597451) (.fork (leaf 1794059) (leaf 15033171979))) (.fork (leaf 876555) (.fork (leaf 1925131) (leaf 942091)))))) (.fork (.fork (.fork (.fork (leaf 1990667) (leaf 16643981323)) (.fork (leaf 9663832080) (.fork (leaf 9866182672) (leaf 83572547584016)))) (.fork (.fork (leaf 9663963152) (.fork (leaf 10939924496) (leaf 94567664025616))) (.fork (leaf 95667175669776) (.fork (leaf 98965710602256) (leaf 100065222246416))))) (.fork (.fork (.fork (leaf 9664159760) (leaf 12550537232)) (.fork (leaf 9664225296) (.fork (leaf 13087408144) (leaf 112159850332176)))) (.fork (.fork (leaf 116557896908816) (.fork (leaf 14698020880) (leaf 123154966773776))) (.fork (leaf 9664552976) (.fork (leaf 15771762704) (leaf 9664618512))))))) (.fork (.fork (.fork (.fork (.fork (leaf 16308633616) (leaf 136349106503696)) (.fork (leaf 10200743955) (.fork (leaf 10201751576) (leaf 286739)))) (.fork (.fork (leaf 1335315) (.fork (leaf 1204259) (leaf 1335443))) (.fork (leaf 11543085075) (.fork (leaf 12080021523) (leaf 12214255635))))) (.fork (.fork (.fork (leaf 483347) (leaf 1531923)) (.fork (leaf 1204283) (.fork (leaf 1597459) (leaf 1204291)))) (.fork (.fork (leaf 13691412556) (.fork (leaf 14227767315) (leaf 14228283476))) (.fork (leaf 1794067) (.fork (leaf 15033171987) (leaf 15033589856)))))) (.fork (.fork (.fork (.fork (leaf 876563) (leaf 1925139)) (.fork (leaf 1204331) (.fork (leaf 1925267) (leaf 942099)))) (.fork (.fork (leaf 1990675) (.fork (leaf 1204339) (leaf 1990803))) (.fork (leaf 16643981331) (.fork (leaf 16644202616) (leaf 10939990040))))) (.fork (.fork (.fork (leaf 10201030680) (leaf 13087473688)) (.fork (leaf 14698086424) (.fork (leaf 15771828248) (leaf 10201489432)))) (.fork (.fork (leaf 16308699160) (.fork (leaf 136349643374616) (leaf 11543085091))) (.fork (leaf 11544059948) (.fork (leaf 11677319203) (leaf 11678277678)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 12080021539) (leaf 12080930868)) (.fork (leaf 12214255651) (.fork (leaf 12215148598) (leaf 483363)))) (.fork (.fork (leaf 1335355) (leaf 1532067)) (.fork (leaf 1597475) (.fork (leaf 1335363) (leaf 13690830883))))) (.fork (.fork (.fork (leaf 13691543628) (leaf 14227767331)) (.fork (leaf 14228414548) (.fork (leaf 1794211) (leaf 15033172003)))) (.fork (.fork (leaf 15033720928) (.fork (leaf 876579) (leaf 1925155))) (.fork (leaf 1335403) (.fork (leaf 1925283) (leaf 942115)))))) (.fork (.fork (.fork (.fork (leaf 1990691) (leaf 1335411)) (.fork (leaf 1990819) (.fork (leaf 16643981347) (leaf 16644333688)))) (.fork (.fork (leaf 95669054717996) (.fork (leaf 100067101294636) (leaf 11543207980))) (.fork (leaf 11543273516) (.fork (leaf 13087637548) (leaf 123156845821996))))) (.fork (.fork (.fork (leaf 11543601196) (leaf 11543666732)) (.fork (leaf 16308863020) (.fork (leaf 136350985551916) (leaf 100067235512366)))) (.fork (.fork (leaf 123156980039726) (.fork (leaf 100067638165556) (leaf 12080078900))) (.fork (leaf 12080144436) (.fork (leaf 112162266251316) (leaf 123157382692916))))))) (.fork (.fork (.fork (.fork (.fork (leaf 12080472116) (leaf 12080537652)) (.fork (leaf 12214296630) (.fork (leaf 12214362166) (leaf 112162400469046)))) (.fork (.fork (leaf 116560447045686) (.fork (leaf 123157516910646) (leaf 548923))) (.fork (leaf 1597499) (.fork (leaf 13690830907) (leaf 14227767355))))) (.fork (.fork (.fork (leaf 15033172027) (leaf 876603)) (.fork (leaf 1925179) (.fork (leaf 1532011) (leaf 1990715)))) (.fork (.fork (leaf 1532019) (.fork (leaf 16643981371) (leaf 16644530296))) (.fork (leaf 13690830915) (.fork (leaf 13691805772) (leaf 14227767363)))))) (.fork (.fork (.fork (.fork (leaf 1794115) (leaf 1794243)) (.fork (leaf 15033172035) (.fork (leaf 876611) (leaf 1925187)))) (.fork (.fork (leaf 1597547) (.fork (leaf 942147) (leaf 1990723))) (.fork (leaf 1597555) (.fork (leaf 1990851) (leaf 16643981379))))) (.fork (.fork (.fork (leaf 16644595832) (leaf 14698512460)) (.fork (leaf 123158993305676) (.fork (leaf 13691150412) (leaf 16309125196)))) (.fork (.fork (leaf 136353133035596) (.fork (leaf 123159530176596) (leaf 14227955796))) (.fork (leaf 15772319828) (.fork (leaf 14228021332) (leaf 16309190740))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 136353669906516) (leaf 1794155)) (.fork (leaf 1794163) (.fork (leaf 1990875) (leaf 16644792440)))) (.fork (.fork (leaf 15033262176) (leaf 15772418144)) (.fork (leaf 15033327712) (.fork (leaf 16309289056) (leaf 136354475212896))))) (.fork (.fork (.fork (leaf 1990763) (leaf 1925235)) (.fork (leaf 16643981419) (.fork (leaf 16644923512) (leaf 16643981427)))) (.fork (.fork (leaf 16644989048) (.fork (leaf 97) (leaf 738238467))) (.fork (leaf 738254851) (.fork (leaf 1275125763) (leaf 4496351235)))))) (.fork (.fork (.fork (.fork (leaf 1275158531) (leaf 2348900355)) (.fork (leaf 4496580611) (.fork (leaf 13087334531) (leaf 9866141827)))) (.fork (.fork (leaf 10939883651) (.fork (leaf 13087367299) (leaf 10939949187))) (.fork (leaf 13087432835) (.fork (leaf 1089541) (leaf 7147429601283))))) (.fork (.fork (.fork (leaf 11545744547843) (leaf 20342374440963)) (.fork (leaf 37935634227203) (.fork (leaf 77524764762243) (leaf 81922811273347)))) (.fork (.fork (leaf 108311090339971) (.fork (leaf 108311358775427) (leaf 8246941245443))) (.fork (leaf 12644987756547) (.fork (leaf 21441080778755) (leaf 21441483431939))))))) (.fork (.fork (.fork (.fork (.fork (leaf 39033669476355) (leaf 78624276406403)) (.fork (leaf 91818415939715) (.fork (leaf 79791760533807327459983364) (leaf 110511187370119)))) (.fork (.fork (leaf 110511187370117) (.fork (leaf 118480929112868742923075716) (leaf 23641312026627))) (.fork (leaf 15944059559941) (.fork (leaf 24740957921293) (leaf 42333143965709))))) (.fork (.fork (.fork (leaf 42334217707533) (leaf 42334217805837)) (.fork (leaf 112711552835717) (.fork (leaf 119691183116071077963448452) (leaf 1171471)))) (.fork (.fork (leaf 17043571204103) (.fork (leaf 25839664226311) (leaf 43433863553039))) (.fork (leaf 81605370651179753903570950) (.fork (leaf 81605370723245044522893318) (leaf 96217938911367)))))) (.fork (.fork (.fork (.fork (leaf 113810124955783) (leaf 9346855575561)) (.fork (leaf 18143082831881) (.fork (leaf 44531361898505) (leaf 44531361882121)))) (.fork (.fork (leaf 44532435656713) (.fork (leaf 46731190542357) (leaf 46732801155093))) (.fork (leaf 46732801187861) (.fork (leaf 46732801122309) (leaf 83418980732527781374738436))))) (.fork (.fork (.fork (leaf 30238650343447) (leaf 47832447000599)) (.fork (leaf 47832446984199) (.fork (leaf 84022336846697872777953286) (leaf 118209782161559)))) (.fork (.fork (leaf 18143619751945) (.fork (leaf 84628054252200188107210772) (leaf 119307280507017))) (.fork (leaf 123317222723171364021371016) (.fork (leaf 123318403314792081432674440) (leaf 123318403422878472489566344)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2080612379) (leaf 1946378259)) (.fork (leaf 1946378251) (.fork (leaf 2080595987) (leaf 2080595979)))) (.fork (.fork (leaf 12550660251) (.fork (leaf 10403078283) (leaf 12550627467))) (.fork (leaf 14698111115) (.fork (leaf 14698373275) (leaf 33537051025421))))) (.fork (.fork (.fork (leaf 85837127663781805736230924) (leaf 103914386186381)) (.fork (leaf 1302559) (.fork (leaf 18144022454295) (leaf 18144022454287)))) (.fork (.fork (leaf 34636696870935) (.fork (leaf 52228882915351) (leaf 34636696870927))) (.fork (leaf 52231030431771) (.fork (leaf 86441664369572614550765582) (leaf 125132013540254747425161358)))))) (.fork (.fork (.fork (.fork (leaf 1318945) (leaf 35736342749209)) (.fork (leaf 35736342732825) (.fork (leaf 35736342700049) (leaf 106113677910169)))) (.fork (.fork (leaf 106113677893785) (.fork (leaf 29139809902597) (leaf 55528894341157))) (.fork (leaf 55528894275589) (.fork (leaf 88255274414894044026257412) (leaf 125906229502117))))) (.fork (.fork (.fork (leaf 1368103) (leaf 56628003282983)) (.fork (leaf 30239321546759) (.fork (leaf 56628003266567) (leaf 56628540137479)))) (.fork (.fork (leaf 88859811120685952352403462) (.fork (leaf 127550160255335989672951942) (leaf 31338833158153))) (.fork (leaf 90068884532266470469812234) (.fork (leaf 33538124898317) (leaf 90673421238059478307651596))))))) (.fork (.fork (.fork (.fork (.fork (leaf 90673421238059478307602444) (leaf 130304812884139)) (.fork (leaf 129363770408741611182047396) (.fork (leaf 61027123585039) (leaf 91277957880799342247591950)))) (.fork (.fork (leaf 91277957943850287122169870) (.fork (leaf 91277957943850287122137102) (leaf 131404458746027))) (.fork (leaf 131404458745999) (.fork (leaf 129966536164050399005032590) (leaf 1450033))))) (.fork (.fork (.fork (leaf 62126769446959) (leaf 29140480991253)) (.fork (leaf 64324987412517) (.fork (leaf 64325524299797) (leaf 93091568025196665124454420)))) (.fork (.fork (leaf 103915996995733) (.fork (leaf 134702322458773) (leaf 34638307680279))) (.fork (leaf 65425170161715) (.fork (leaf 30239992635415) (leaf 65424633258023)))))) (.fork (.fork (.fork (.fork (leaf 65424633159703) (leaf 93696104703966975552176150)) (.fork (leaf 93696104730988573316399126) (.fork (leaf 135802505322675) (leaf 135801968320663)))) (.fork (.fork (leaf 35737953558553) (.fork (leaf 106115288719541) (leaf 136902151184567))) (.fork (leaf 136902151184565) (.fork (leaf 1531963) (leaf 138001394393243))))) (.fork (.fork (.fork (leaf 138001528610971) (leaf 138001260109979)) (.fork (leaf 138001260044443) (.fork (leaf 1548349) (leaf 35738221912093)))) (.fork (.fork (leaf 68723839311901) (.fork (leaf 35738356146207) (leaf 140200686117023))) (.fork (leaf 4362592317) (.fork (leaf 4362592313) (leaf 4362592289)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 8657575999) (leaf 4362575929)) (.fork (leaf 4362575905) (.fork (leaf 4362543137) (leaf 12953575609)))) (.fork (.fork (leaf 17248559295) (leaf 12953559225)) (.fork (leaf 17248559293) (.fork (leaf 12953526449) (leaf 17248559289))))) (.fork (.fork (.fork (leaf 12953460897) (leaf 17248559281)) (.fork (leaf 17248559265) (.fork (leaf 1613893) (leaf 55531042086981)))) (.fork (.fork (leaf 55531042021381) (.fork (leaf 97926681079912863791333380) (leaf 97926681115941660810297348))) (.fork (leaf 125907840344261) (.fork (leaf 112713432342661) (leaf 125907571875973)))))) (.fork (.fork (.fork (.fork (leaf 136617030286623793684693124) (leaf 1630279)) (.fork (leaf 56630687948871) (.fork (leaf 56630687883271) (leaf 98531217785703672605851654)))) (.fork (.fork (leaf 118211393167559) (.fork (leaf 127007486189767) (leaf 113812943986823))) (.fork (leaf 127008023060679) (.fork (leaf 118210990497927) (leaf 127007083520135))))) (.fork (.fork (.fork (leaf 127008023044231) (leaf 137826103698209809360273604)) (.fork (leaf 137826103698205960868233352) (.fork (leaf 137826103698209809360257160) (leaf 99740291233316286277107722)))) (.fork (.fork (leaf 1679437) (.fork (leaf 59928820162629) (leaf 59929625501773))) (.fork (leaf 100344237589254090412032012) (.fork (leaf 100344827939109294114947084) (leaf 121509793849541))))))) (.fork (.fork (.fork (.fork (.fork (leaf 130305886871749) (leaf 112713566560397)) (.fork (leaf 130306960629963) (.fork (leaf 121509793849485) (leaf 114912724033677)))) (.fork (.fork (leaf 139035177055746581992079500) (.fork (leaf 139035177109791426989342860) (leaf 139035177109791426989293708))) (.fork (leaf 52232238784583) (.fork (leaf 61028331806791) (leaf 61029271347279))))) (.fork (.fork (.fork (leaf 100949364581849158054887438) (leaf 100949364644899552838074382)) (.fork (leaf 122609439695047) (.fork (leaf 131405532717255) (leaf 131406606491851)))) (.fork (.fork (leaf 122609439694991) (.fork (leaf 139639713815582235803861134) (leaf 62127843434573))) (.fork (leaf 62127843434513) (.fork (leaf 101553310987325458780586000) (leaf 114912858317001)))))) (.fork (.fork (.fork (.fork (leaf 64327403610195) (leaf 46734814781461)) (.fork (leaf 102762974726248130400632900) (.fork (leaf 102762089264516544363790356) (leaf 102762974726246480931749908)))) (.fork (.fork (leaf 65426915254355) (.fork (leaf 52232775720983) (leaf 103367511405016791359471638))) (.fork (leaf 103367511432038389123694614) (.fork (leaf 122609976533143) (leaf 135804116066455))))) (.fork (.fork (.fork (leaf 142057860575698924233867414) (leaf 142057860602721072089448598)) (.fork (leaf 66526426882073) (.fork (leaf 136904298930391) (leaf 123709622509721)))) (.fork (.fork (leaf 136903761928345) (.fork (leaf 68725718556749) (leaf 51132995575837))) (.fork (leaf 68725718556701) (.fork (leaf 68725718491165) (leaf 105181121531399715726983244)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 143871470702081848601378972) (leaf 144476007398866557538582686)) (.fork (leaf 141302345490653) (.fork (leaf 141302345490649) (leaf 141302345474265)))) (.fork (.fork (leaf 141302345441489) (leaf 145080544100153216969867424)) (.fork (leaf 6778806339) (.fork (leaf 6778806307) (leaf 7718396003))))) (.fork (.fork (.fork (leaf 6644326435) (leaf 15772459235)) (.fork (leaf 16309330147) (.fork (leaf 15772475619) (leaf 16309346531)))) (.fork (.fork (leaf 15772442819) (.fork (leaf 16309313731) (leaf 16309313699))) (.fork (leaf 59930162520101) (.fork (leaf 55531981545509) (leaf 130307497681093)))))) (.fork (.fork (.fork (.fork (leaf 134705544192197) (leaf 134705544192165)) (.fork (leaf 61029808365607) (.fork (leaf 65427854876743) (leaf 65427854876711)))) (.fork (.fork (leaf 108203214782563847118569510) (.fork (leaf 131407143526567) (leaf 135805190037703))) (.fork (leaf 127008828350631) (.fork (leaf 147498100659037338362216616) (leaf 67627146567723))))) (.fork (.fork (.fork (leaf 138004616012003) (leaf 138004750229731)) (.fork (leaf 138004481728715) (.fork (leaf 138004481728683) (leaf 110016824868412175078228012)))) (.fork (.fork (leaf 139104127590605) (.fork (leaf 130307497500845) (leaf 148707174052606756505026732))) (.fork (leaf 62129856700463) (.fork (leaf 149311710749391465442230446) (leaf 62129856946257))))))) (.fork (.fork (.fork (.fork (.fork (leaf 62129856913489) (leaf 62129722695761)) (.fork (leaf 111225898279995991999184976) (.fork (leaf 111225898279995991998988336) (leaf 68727329169461)))) (.fork (.fork (leaf 112434676557187077582389332) (.fork (leaf 151125025727869210456785108) (leaf 69827109511223))) (.fork (leaf 69826975162455) (.fork (leaf 69826975162423) (leaf 113039213253971786519593014))))) (.fork (.fork (.fork (leaf 140204444672215) (leaf 136905775440087)) (.fork (leaf 151729562424653919393988822) (.fork (leaf 151729341059218685667492022) (leaf 113643749955258445950943288)))) (.fork (.fork (leaf 113643749955258445950812216) (.fork (leaf 136905775554793) (leaf 152334099125940578825339096))) (.fork (leaf 16980599019) (.fork (leaf 16980598971) (leaf 17114816747)))))) (.fork (.fork (.fork (.fork (leaf 17114816699) (leaf 16846250203)) (.fork (leaf 16846250171) (.fork (leaf 68727732084797) (leaf 68727732019261)))) (.fork (.fork (leaf 139105067180221) (.fork (leaf 69827243728991) (leaf 69827243728959))) (.fork (leaf 69827243663423) (.fork (leaf 115457138711701987074490430) (leaf 141304358969537))))) (.fork (.fork (.fork (leaf 141304224751809) (leaf 4309257)) (.fork (leaf 4210959) (.fork (leaf 4260111) (leaf 4292881)))) (.fork (.fork (leaf 4309265) (.fork (leaf 4243733) (leaf 4260119))) (.fork (leaf 4227353) (.fork (leaf 4276505) (leaf 4342041))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4243739) (leaf 4227357)) (.fork (leaf 4210975) (.fork (leaf 4260127) (leaf 4227365)))) (.fork (.fork (leaf 4243749) (leaf 4210983)) (.fork (leaf 4292907) (.fork (leaf 4292911) (leaf 4276535))))) (.fork (.fork (.fork (leaf 4227389) (leaf 4260161)) (.fork (leaf 4325697) (.fork (leaf 4227397) (leaf 4211015)))) (.fork (.fork (leaf 4260167) (.fork (leaf 4292941) (leaf 4211023))) (.fork (leaf 4260175) (.fork (leaf 4227409) (leaf 4292945)))))) (.fork (.fork (.fork (.fork (leaf 4276565) (leaf 4211039)) (.fork (leaf 4243811) (.fork (leaf 4211047) (leaf 4260199)))) (.fork (.fork (leaf 4227437) (.fork (leaf 4243821) (leaf 4309361))) (.fork (leaf 4227445) (.fork (leaf 4260215) (leaf 4358521))))) (.fork (.fork (.fork (leaf 4227453) (leaf 4211071)) (.fork (leaf 4260223) (.fork (leaf 4505987) (leaf 4440453)))) (.fork (.fork (leaf 4424077) (.fork (leaf 4424085) (leaf 4407711))) (.fork (leaf 4456863) (.fork (leaf 4489631) (leaf 4555173))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4456871) (leaf 4424133)) (.fork (leaf 4440517) (.fork (leaf 4538821) (leaf 4456905)))) (.fork (.fork (leaf 4489675) (.fork (leaf 4506059) (leaf 4424141))) (.fork (leaf 4489677) (.fork (leaf 4506061) (leaf 4489679))))) (.fork (.fork (.fork (leaf 4407763) (leaf 4522451)) (.fork (leaf 4407767) (.fork (leaf 4456919) (leaf 4440541)))) (.fork (.fork (leaf 4489693) (.fork (leaf 4522461) (leaf 4407775))) (.fork (leaf 4456927) (.fork (leaf 4489695) (leaf 4424173)))))) (.fork (.fork (.fork (.fork (leaf 4489711) (leaf 4522489)) (.fork (leaf 4522491) (.fork (leaf 11677319179) (leaf 12080734260)))) (.fork (.fork (leaf 12214255627) (.fork (leaf 12214951990) (leaf 1138747))) (.fork (leaf 1532043) (.fork (leaf 1138755) (leaf 1597579))))) (.fork (.fork (.fork (leaf 13422362635) (leaf 13422911560)) (.fork (leaf 13690830859) (.fork (leaf 13691347020) (leaf 14227767307)))) (.fork (.fork (leaf 14228217940) (.fork (leaf 1794187) (leaf 15033524320))) (.fork (leaf 1138795) (.fork (leaf 1925259) (leaf 1138803)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1990795) (leaf 16644137080)) (.fork (leaf 109960827043856) (.fork (leaf 11677319187) (leaf 12080799796)))) (.fork (.fork (leaf 12215017526) (.fork (leaf 1532051) (leaf 548883))) (.fork (leaf 1597587) (.fork (leaf 13422362643) (leaf 13422977096))))) (.fork (.fork (.fork (leaf 13690830867) (leaf 1794195)) (.fork (leaf 10200834072) (.fork (leaf 94568200896536) (leaf 95667712540696)))) (.fork (.fork (leaf 98966247473176) (.fork (leaf 100065759117336) (leaf 12550602776))) (.fork (leaf 10201096216) (.fork (leaf 109961363914776) (leaf 112160387203096)))))) (.fork (.fork (.fork (.fork (leaf 116558433779736) (leaf 123155503644696)) (.fork (leaf 10201423896) (.fork (leaf 1531939) (leaf 13422362659)))) (.fork (.fork (leaf 13423108168) (.fork (leaf 1794083) (leaf 98967589650476))) (.fork (leaf 12550766636) (.fork (leaf 109962706092076) (leaf 112161729380396))))) (.fork (.fork (.fork (leaf 15771992108) (leaf 98967723868206)) (.fork (leaf 11677425710) (.fork (leaf 12550783022) (leaf 11677491246)))) (.fork (.fork (leaf 13087653934) (.fork (leaf 109962840309806) (leaf 112161863598126))) (.fork (leaf 116559910174766) (.fork (leaf 15772008494) (leaf 136351119769646))))))) (.fork (.fork (.fork (.fork (.fork (leaf 12550832180) (leaf 109963242962996)) (.fork (leaf 116560312827956) (.fork (leaf 14698315828) (leaf 15772057652)))) (.fork (.fork (leaf 136351522422836) (.fork (leaf 12550848566) (leaf 109963377180726))) (.fork (leaf 14698332214) (.fork (leaf 12214689846) (leaf 15772074038))))) (.fork (.fork (.fork (leaf 16308944950) (leaf 136351656640566)) (.fork (leaf 1531971) (.fork (leaf 1597627) (leaf 13422362683)))) (.fork (.fork (leaf 13423304776) (.fork (leaf 13691740236) (leaf 14228611156))) (.fork (leaf 1794107) (.fork (leaf 15033917536) (leaf 1925307)))))) (.fork (.fork (.fork (.fork (leaf 942139) (leaf 1990843)) (.fork (leaf 13422362691) (.fork (leaf 13423370312) (leaf 14228676692)))) (.fork (.fork (leaf 15033983072) (.fork (leaf 1925315) (leaf 112163608428616))) (.fork (leaf 116561655005256) (.fork (leaf 14698479688) (leaf 123158724870216))))) (.fork (.fork (.fork (leaf 13422649416) (leaf 15772221512)) (.fork (leaf 13422714952) (.fork (leaf 16309092424) (leaf 136352864600136)))) (.fork (.fork (leaf 116561923440716) (.fork (leaf 13691084876) (leaf 15772254284))) (.fork (leaf 14698578004) (.fork (leaf 15034179680) (leaf 1925339))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem bankLink {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) bank :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.pinC 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [8, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 16] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [1, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [16, 32] (by decide))), ⟨(sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 9, 33] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))), (sz.lift (by decide) (m.sepC 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))), ⟨(sz.lift (by decide) (m.sepC 3 (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 7, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 11, 19] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 3 0 [2, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 7, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 11, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 0 [1, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [7, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [7, 11, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [7, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [11, 19, 35] (by decide))), (sz.lift (by decide) (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 4 (by decide))), (sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 36] (by decide))), (sz.lift (by decide) (m.sepC 5 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))), ⟨(sz.lift (by decide) (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [1, 13, 21] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [1, 13, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [13, 21, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 6 0 [7, 14, 22] (by decide))), (sz.lift (by decide) (m.upC 6 1 [2, 22, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 1 [14, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 8 (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 24] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 40] (by decide))), (sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide))), (sz.lift (by decide) (m.sepC 9 (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 1] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 13, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [13, 1, 25] (by decide))), (sz.lift (by decide) (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 10 (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [14, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 2] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 26] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.sepC 11 (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.pinC 12 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 12 1 (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [14, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [8, 4] (by decide))), (sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide))), (sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [8, 44] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide))), (sz.lift (by decide) (m.sepC 13 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 5, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 29, 45] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [15, 12, 46] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 30, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 15 0 [14, 7, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 0 [13, 7, 31] (by decide))), (sz.lift (by decide) (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [14, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [13, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 1 [11, 31, 47] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 16 (by decide))), (sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [24, 0, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.sepC 17 (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 21, 25] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 25, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [21, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [21, 25, 1] (by decide))), (sz.lift (by decide) (m.upC 17 1 [25, 1, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [22, 26, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [22, 2, 50] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 18 1 [26, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 19 0 [18, 17, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))), (sz.lift (by decide) (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))), ⟨(sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.sepC 21 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 21 1 [23, 17, 53] (by decide))), (sz.lift (by decide) (m.upC 21 1 [17, 5, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.sepC 22 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.upC 23 0 [21, 31, 55] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 23 0 [19, 31, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 0 [31, 7, 55] (by decide))), (sz.lift (by decide) (m.upC 23 1 [22, 21, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 25 (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 1 [24, 17, 57] (by decide))), (sz.lift (by decide) (m.upC 25 1 [29, 9, 57] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.sepC 26 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 1 [30, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.sepC 27 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 0 [26, 25, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 31, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 0 [31, 19, 11] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 59] (by decide))), (sz.lift (by decide) (m.upC 27 0 [31, 11, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 1 [31, 11, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [24, 12, 60] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 28 0 [20, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 21] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 21, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 13, 61] (by decide))), ⟨(sz.lift (by decide) (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))), (sz.lift (by decide) (m.sepC 30 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 14, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide))), (sz.lift (by decide) (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 31 0 (by decide))), (sz.lift (by decide) (m.pinC 31 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [29, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [29, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [27, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [23, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [15, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 23] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [29, 23] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))), ⟨(sz.lift (by decide) (m.sepC 32 (by decide))), (sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [36, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [40, 48, 0] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [36, 48, 0] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 41] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 37, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [35, 41, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 38, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [35, 42, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [38, 50, 2] (by decide))), (sz.lift (by decide) (m.sepC 35 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 35 0 [34, 39, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 0 [39, 33, 45] (by decide))), (sz.lift (by decide) (m.upC 37 0 [33, 45, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 37 1 [39, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))), ⟨(sz.lift (by decide) (m.sepC 38 (by decide))), (sz.lift (by decide) (m.upC 38 1 [39, 46, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 38 1 [39, 46, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 39 (by decide))), (sz.lift (by decide) (m.upC 39 0 [38, 35, 55] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 0 [37, 35, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 0 [37, 55, 7] (by decide))), (sz.lift (by decide) (m.upC 39 0 [35, 55, 7] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 39 1 [38, 37, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [38, 35, 47] (by decide))), (sz.lift (by decide) (m.upC 39 1 [37, 35, 47] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.sepC 42 (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 1 [46, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 43 (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [42, 41, 35] (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 41, 59] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 43 0 [42, 41, 11] (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 35, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [41, 35, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [41, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [47, 35, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 1 [47, 35, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [47, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 1 [36, 60, 12] (by decide))), (sz.lift (by decide) (m.sepC 45 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))), (sz.lift (by decide) (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 1 [47, 37, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [47, 37, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 61, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 45 1 [37, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))), (sz.lift (by decide) (m.sepC 46 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 46 0 [42, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 42, 38] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 46 1 [47, 42, 62] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 38, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 46 1 [47, 38, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [47, 62, 14] (by decide))), (sz.lift (by decide) (m.upC 47 1 [46, 45, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.pinC 48 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 48 1 (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [52, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [52, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [56, 16] (by decide))), (sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 16] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [50, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [52, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [52, 16] (by decide))), (sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 49 (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 57] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide))), (sz.lift (by decide) (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 53] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 17] (by decide))), ⟨(sz.lift (by decide) (m.sepC 50 (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 54] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 58] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 58] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))), ⟨(sz.lift (by decide) (m.sepC 51 (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 55, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 19] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 55, 59] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 35] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 55, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [55, 59, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [55, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 51 0 [55, 35, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 1 [50, 59, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [49, 59, 35] (by decide))), (sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.sepC 52 (by decide))), (sz.lift (by decide) (m.upC 52 0 [53, 48, 60] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 52 0 [54, 48, 60] (by decide))), (sz.lift (by decide) (m.sepC 53 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 37] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 49, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 53 0 [55, 61, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [55, 61, 21] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 37, 21] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 53 1 [49, 61, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [61, 37, 21] (by decide))), (sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))), (sz.lift (by decide) (m.sepC 54 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 38] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 50, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 54 0 [55, 62, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [55, 62, 22] (by decide))), (sz.lift (by decide) (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 54 1 [50, 62, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 1 [50, 38, 22] (by decide))), (sz.lift (by decide) (m.upC 54 1 [62, 38, 22] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 55 (by decide))), (sz.lift (by decide) (m.upC 55 0 [54, 53, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.sepC 56 (by decide))), (sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 40] (by decide))), (sz.lift (by decide) (m.upC 56 0 [60, 48, 24] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 57 (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 49] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 61, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 25] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 49, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [59, 49, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 0 [49, 41, 25] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 58 (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 50] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 62, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [59, 50, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 50, 26] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 42, 26] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 58 0 [62, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 0 [50, 42, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 50, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 59 (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.pinC 60 0 (by decide))), (sz.lift (by decide) (m.pinC 60 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [61, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [61, 56] (by decide))), (sz.lift (by decide) (m.upC 60 0 [56, 28] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [56, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [56, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [44, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide))), ⟨(sz.lift (by decide) (m.sepC 61 (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 57, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 45] (by decide))), ⟨(sz.lift (by decide) (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 57, 53] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 45] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 57, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 53, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 45, 29] (by decide))), (sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 62 (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 54] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 54, 46] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [60, 46, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 54] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 58, 46] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 30] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 54, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [60, 46, 30] (by decide))), ⟨(sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))), (sz.lift (by decide) (m.sepC 63 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 63 0 [62, 55, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 0 [61, 55, 31] (by decide))), (sz.lift (by decide) (m.upC 63 0 [59, 55, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 63 1 [62, 47, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [61, 47, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [59, 47, 31] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 0 0 0 (by decide))), (sz.lift (by decide) (m.conC 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 0 1 (by decide))), ⟨(sz.lift (by decide) (m.conC 1 (by decide))), (sz.lift (by decide) (m.bitC 0 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 3 (by decide))), (sz.lift (by decide) (m.conC 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 0 0 4 (by decide))), ⟨(sz.lift (by decide) (m.conC 4 (by decide))), (sz.lift (by decide) (m.bitC 5 0 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 5 0 1 (by decide))), (sz.lift (by decide) (m.bitC 7 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 7 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 0 0 (by decide))), (sz.lift (by decide) (m.bitC 12 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 12 0 2 (by decide))), (sz.lift (by decide) (m.bitC 12 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 15 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 0 (by decide))), (sz.lift (by decide) (m.bitC 19 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 19 0 3 (by decide))), (sz.lift (by decide) (m.bitC 20 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 21 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 0 1 (by decide))), (sz.lift (by decide) (m.bitC 22 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 22 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 0 0 (by decide))), (sz.lift (by decide) (m.bitC 24 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 24 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 0 0 (by decide))), (sz.lift (by decide) (m.bitC 25 0 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 25 0 2 (by decide))), (sz.lift (by decide) (m.bitC 25 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 26 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 0 1 (by decide))), (sz.lift (by decide) (m.bitC 29 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 31 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 2 (by decide))), (sz.lift (by decide) (m.bitC 33 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 35 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 2 (by decide))), (sz.lift (by decide) (m.bitC 35 0 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 36 0 0 (by decide))), (sz.lift (by decide) (m.bitC 36 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 37 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 0 1 (by decide))), (sz.lift (by decide) (m.bitC 41 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 41 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 0 4 (by decide))), (sz.lift (by decide) (m.bitC 42 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 42 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 0 0 (by decide))), (sz.lift (by decide) (m.bitC 45 0 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 45 0 2 (by decide))), (sz.lift (by decide) (m.bitC 46 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 2 (by decide))), (sz.lift (by decide) (m.bitC 48 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 49 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 49 0 1 (by decide))), (sz.lift (by decide) (m.bitC 54 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 55 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 0 1 (by decide))), (sz.lift (by decide) (m.bitC 55 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 55 0 4 (by decide))), (sz.lift (by decide) (m.bitC 59 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 2 (by decide))), (sz.lift (by decide) (m.bitC 59 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 60 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 1 (by decide))), (sz.lift (by decide) (m.bitC 60 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 60 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 0 1 (by decide))), (sz.lift (by decide) (m.bitC 0 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.conC 6 (by decide))), (sz.lift (by decide) (m.bitC 0 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 7 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 2 (by decide))), (sz.lift (by decide) (m.conC 8 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 9 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 4 (by decide))), (sz.lift (by decide) (m.conC 10 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 1 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 2 1 0 (by decide))), (sz.lift (by decide) (m.bitC 3 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 5 1 1 (by decide))), (sz.lift (by decide) (m.bitC 6 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 9 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 1 0 (by decide))), (sz.lift (by decide) (m.bitC 10 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 10 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 0 (by decide))), (sz.lift (by decide) (m.bitC 11 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 11 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 3 (by decide))), (sz.lift (by decide) (m.bitC 11 1 4 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 12 1 0 (by decide))), (sz.lift (by decide) (m.bitC 12 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 3 (by decide))), (sz.lift (by decide) (m.bitC 12 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 13 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 1 1 (by decide))), (sz.lift (by decide) (m.bitC 13 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 13 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 1 0 (by decide))), (sz.lift (by decide) (m.bitC 17 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 17 1 2 (by decide))), (sz.lift (by decide) (m.bitC 18 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 18 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 1 0 (by decide))), (sz.lift (by decide) (m.bitC 20 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 20 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 1 0 (by decide))), (sz.lift (by decide) (m.bitC 21 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 21 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 1 0 (by decide))), (sz.lift (by decide) (m.bitC 22 1 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 22 1 2 (by decide))), (sz.lift (by decide) (m.bitC 23 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 23 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 1 0 (by decide))), (sz.lift (by decide) (m.bitC 24 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 25 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 1 1 (by decide))), (sz.lift (by decide) (m.bitC 25 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 26 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 1 1 (by decide))), (sz.lift (by decide) (m.bitC 26 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 29 1 0 (by decide))), (sz.lift (by decide) (m.bitC 29 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 30 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 30 1 1 (by decide))), (sz.lift (by decide) (m.bitC 30 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 31 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 1 (by decide))), (sz.lift (by decide) (m.bitC 31 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 31 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 1 2 (by decide))), (sz.lift (by decide) (m.bitC 35 1 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 35 1 2 (by decide))), (sz.lift (by decide) (m.bitC 35 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 36 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 1 1 (by decide))), (sz.lift (by decide) (m.bitC 38 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 38 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 1 2 (by decide))), (sz.lift (by decide) (m.bitC 42 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 45 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 1 0 (by decide))), (sz.lift (by decide) (m.bitC 47 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 47 1 2 (by decide))), (sz.lift (by decide) (m.bitC 47 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 47 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 0 (by decide))), (sz.lift (by decide) (m.bitC 48 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 4 (by decide))), (sz.lift (by decide) (m.bitC 50 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 51 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 51 1 2 (by decide))), (sz.lift (by decide) (m.bitC 51 1 3 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 53 1 1 (by decide))), (sz.lift (by decide) (m.bitC 53 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 57 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 1 1 (by decide))), (sz.lift (by decide) (m.bitC 57 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 58 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 58 1 1 (by decide))), (sz.lift (by decide) (m.bitC 58 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 59 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 1 (by decide))), (sz.lift (by decide) (m.bitC 59 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 59 1 4 (by decide))), (sz.lift (by decide) (m.bitC 60 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 2 (by decide))), (sz.lift (by decide) (m.bitC 60 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 61 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 1 1 (by decide))), (sz.lift (by decide) (m.bitC 61 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 61 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 1 0 (by decide))), (sz.lift (by decide) (m.bitC 62 1 2 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 7 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 7 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 8 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 8 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 11 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 11 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 16 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 16 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 16 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 25 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 47 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 56 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 8 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 8 1 (by decide))), (sz.lift (by decide) (m.pairC 7 0 11 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 7 0 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 7 0 21 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 26 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 7 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 7 0 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 7 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 7 0 47 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 7 0 56 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 7 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 7 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 11 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 11 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 16 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 16 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 16 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 26 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 41 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 47 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 16 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 21 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 22 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 25 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 26 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 28 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 37 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 41 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 47 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 56 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 28 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 47 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 26 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 28 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 47 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 32 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 41 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 41 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 59 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 32 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 37 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 41 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 56 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 41 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 44 1 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 47 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 47 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 47 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 47 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 47 0 59 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 52 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 52 1 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 52 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 56 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 56 1 59 0 (by decide))), ⟨extraU1, (sz.lift (by decide) (m.upC 0 0 [1, 4] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [2, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [2, 8] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 32] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [4, 8] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [16, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [2, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [4, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [4, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [4, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [8, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [8, 32] (by decide))), ⟨(sz.lift (by decide) (m.sepC 1 (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 5] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 9] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 5] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 3, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 33] (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 18] (by decide))), ⟨(sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 11, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 1 [1, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [7, 13, 21] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 13, 37] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 5 0 [7, 21, 37] (by decide))), (sz.lift (by decide) (m.upC 5 0 [13, 21, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [1, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))), (sz.lift (by decide) (m.sepC 6 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 22] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 22, 38] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))), ⟨(sz.lift (by decide) (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [2, 14, 22] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 6 1 [2, 14, 38] (by decide))), (sz.lift (by decide) (m.upC 7 0 [6, 5, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 7 0 [6, 3, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 7 0 [6, 3, 39] (by decide))), (sz.lift (by decide) (m.upC 7 0 [5, 3, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 7 0 [3, 15, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 41] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 25, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [13, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [1, 25, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 26] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 26, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [2, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 26, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 11 0 [9, 15, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))), (sz.lift (by decide) (m.upC 11 1 [10, 3, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [13, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [14, 8] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 4] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 1 [14, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [8, 4] (by decide))), (sz.lift (by decide) (m.upC 12 1 [4, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [4, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [28, 44] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 5, 29] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 5, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 14 (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [15, 12, 10] (by decide))), (sz.lift (by decide) (m.upC 14 0 [15, 12, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 46] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 6, 30] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [12, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))), (sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 15 (by decide))), (sz.lift (by decide) (m.upC 15 0 [14, 11, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 0 [13, 11, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 0 [11, 7, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [14, 11, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 15 1 [13, 11, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 1] (by decide))), (sz.lift (by decide) (m.upC 17 0 [21, 25, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [21, 25, 49] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 18 (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [22, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [26, 2, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 19 0 [17, 27, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 0 [20, 29, 5] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.upC 21 1 [20, 29, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 0 [30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.upC 22 1 [20, 30, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 22 1 [30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))), (sz.lift (by decide) (m.sepC 23 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 23 0 [22, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 25 0 [24, 17, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 25 0 [24, 17, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 0 [29, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 25 1 [24, 29, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 1 [17, 9, 57] (by decide))), (sz.lift (by decide) (m.upC 26 0 [24, 30, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 26 0 [24, 30, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [24, 18, 10] (by decide))), (sz.lift (by decide) (m.upC 26 0 [24, 18, 58] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 26 0 [18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 1 [24, 30, 58] (by decide))), (sz.lift (by decide) (m.upC 26 1 [18, 10, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [26, 25, 31] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 31, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 59] (by decide))), ⟨(sz.lift (by decide) (m.sepC 28 (by decide))), (sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [24, 12, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 28 1 [20, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.sepC 29 (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 21, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 13, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 15] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [30, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [29, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 63] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide))), ⟨(sz.lift (by decide) (m.sepC 33 (by decide))), (sz.lift (by decide) (m.upC 33 0 [37, 41, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 0 [41, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 49, 1] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))), (sz.lift (by decide) (m.sepC 34 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [38, 42, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [42, 50, 2] (by decide))), (sz.lift (by decide) (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 50] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 38, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 50, 2] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 34 1 [42, 50, 2] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 37 (by decide))), ⟨(sz.lift (by decide) (m.upC 37 0 [39, 33, 53] (by decide))), (sz.lift (by decide) (m.upC 37 0 [39, 45, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.upC 37 1 [36, 33, 45] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 37 1 [36, 33, 53] (by decide))), (sz.lift (by decide) (m.upC 37 1 [36, 33, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 37 1 [36, 45, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 1 [36, 45, 5] (by decide))), (sz.lift (by decide) (m.upC 37 1 [39, 33, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 38 0 [39, 34, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 0 [39, 34, 54] (by decide))), (sz.lift (by decide) (m.upC 38 0 [39, 46, 54] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 38 1 [36, 34, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 1 [36, 34, 54] (by decide))), (sz.lift (by decide) (m.upC 38 1 [36, 46, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 38 1 [36, 46, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.upC 39 0 [38, 37, 55] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 39 0 [38, 55, 7] (by decide))), ⟨(sz.lift (by decide) (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))), (sz.lift (by decide) (m.upC 39 1 [38, 37, 35] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 41 0 [40, 43, 57] (by decide))), (sz.lift (by decide) (m.upC 41 0 [40, 33, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 42 0 [43, 40, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 0 [43, 46, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 1 [46, 34, 10] (by decide))), (sz.lift (by decide) (m.upC 42 1 [34, 58, 10] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [42, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 47, 59] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 47, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 1 [35, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 0 [41, 37, 61] (by decide))), (sz.lift (by decide) (m.upC 45 0 [41, 37, 13] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 45 0 [41, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 0 [37, 61, 13] (by decide))), (sz.lift (by decide) (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))), (sz.lift (by decide) (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 47 1 [46, 45, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 47 1 [46, 43, 63] (by decide))), (sz.lift (by decide) (m.upC 47 1 [45, 43, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 47 1 [43, 39, 63] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [49, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [52, 56] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [32, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [49, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [50, 52] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 56] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [52, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [56, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [56, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 33] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 33] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 57, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 34] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 58, 34] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 34, 18] (by decide))), ⟨(sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 52 0 [48, 60, 20] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 52 1 [53, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 36] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 20] (by decide))), (sz.lift (by decide) (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 53 1 [49, 61, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [49, 37, 21] (by decide))), (sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 54 0 [55, 38, 22] (by decide))), ⟨(sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))), (sz.lift (by decide) (m.upC 55 0 [54, 53, 39] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 55 0 [54, 51, 39] (by decide))), (sz.lift (by decide) (m.upC 55 0 [53, 51, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.upC 57 0 [61, 41, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 62, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [62, 50, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [62, 50, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 42] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 50, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 59 1 [58, 57, 51] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [61, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [61, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [62, 52] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 60 1 [62, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [52, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [52, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 29] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 53, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 61 1 [60, 53, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 46] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 30] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [60, 54, 30] (by decide))), ⟨(sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))), (sz.lift (by decide) (m.upC 63 1 [62, 59, 31] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 63 1 [61, 59, 31] (by decide))), (sz.lift (by decide) (m.bitC 3 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 6 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 6 0 1 (by decide))), (sz.lift (by decide) (m.bitC 7 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 7 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 0 1 (by decide))), (sz.lift (by decide) (m.bitC 10 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 11 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 2 (by decide))), (sz.lift (by decide) (m.bitC 11 0 4 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 12 0 1 (by decide))), (sz.lift (by decide) (m.bitC 13 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 14 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 0 1 (by decide))), (sz.lift (by decide) (m.bitC 17 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 17 0 1 (by decide))), (sz.lift (by decide) (m.bitC 18 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 20 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 0 2 (by decide))), (sz.lift (by decide) (m.bitC 26 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 29 0 0 (by decide))), (sz.lift (by decide) (m.bitC 31 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 0 0 (by decide))), (sz.lift (by decide) (m.bitC 34 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 34 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 0 2 (by decide))), (sz.lift (by decide) (m.bitC 38 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 38 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 39 0 0 (by decide))), (sz.lift (by decide) (m.bitC 39 0 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 41 0 2 (by decide))), (sz.lift (by decide) (m.bitC 46 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 50 0 0 (by decide))), (sz.lift (by decide) (m.bitC 50 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 53 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 0 1 (by decide))), (sz.lift (by decide) (m.bitC 55 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 57 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 58 0 1 (by decide))), (sz.lift (by decide) (m.bitC 59 0 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 61 0 0 (by decide))), (sz.lift (by decide) (m.bitC 62 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 62 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 3 (by decide))), (sz.lift (by decide) (m.bitC 1 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 5 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 1 0 (by decide))), (sz.lift (by decide) (m.bitC 14 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 14 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 1 2 (by decide))), (sz.lift (by decide) (m.bitC 17 1 4 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 18 1 1 (by decide))), (sz.lift (by decide) (m.bitC 33 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 33 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 1 4 (by decide))), (sz.lift (by decide) (m.bitC 35 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 36 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 1 3 (by decide))), (sz.lift (by decide) (m.bitC 37 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 37 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 1 3 (by decide))), (sz.lift (by decide) (m.bitC 38 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 40 1 0 (by decide))), (sz.lift (by decide) (m.bitC 40 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 42 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 1 1 (by decide))), (sz.lift (by decide) (m.bitC 45 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 45 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 1 3 (by decide))), (sz.lift (by decide) (m.bitC 46 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 46 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 46 1 2 (by decide))), (sz.lift (by decide) (m.bitC 53 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 54 1 2 (by decide))), (sz.lift (by decide) (m.bitC 59 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 3 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 25 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 26 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 28 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 32 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 41 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 47 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 56 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 25 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 32 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 35 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 22 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 28 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 37 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 25 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 37 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 25 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 37 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 59 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 52 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 41 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 52 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 41 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 37 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 47 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 35 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 37 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 41 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 52 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
end Packed33Bank.Shared0


namespace Packed33Bank.L0Data
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def s0 : Replay.Store :=
  C5SharedInput.rootMap (Replay.get Packed33Bank.Shared0.bank) (C5SharedInput.unpackIndex 32 0x2c500c543a281a2b028a048a804561e140e15030a050ac0428382a0c15c0828102a00141fe583f901f9437cb05f201f287790379605e409e500f2f0f72077281b906b960ae402e50e72c19c809ca08e400e587d903d940ecb86d902d9406c83acb06b202b28259601641e6507320332c34c814ca0265f0e32063281190219600641fa507d2c0f48374a0ba403a58769036940b4b8269006943d481d4b03520d5282a9602a41ca506520252c1148014a1f25e0f2407250d920592c06483a4a0d2581490249402483c4b071203128289701120e12830901096082400250fe2c1f880f8a1bc505e201e287717e0dc405c504e200e2c3d881d8a06c586b102b140588398b066202628231700620fa283d101d161b440b4501a2c3a881a8a054409458051079141c8bc0c88348a0a440245871103114088b0422002287e103e1607841b8505c2e03841d8506c202c2c1308030a1e8583a101a143508150b01420e4283217c0908110a00841f0583c101c14360b05820182874103416050409050082e1e040e0503020502c0408380a0c0581010201400083ff307fc03fc86fe782fe00fe43bf01bf302fc04fc807e61ef80ef9037c0d7cc15f005f21cf9c19f009f208f800f987de03de40ef30dbc05bc80de43af01af20579fc12f002f21e780e79819e069e414f3013c0e3c831e011e6087800790fdce0fb807b90ddc05dcc07703b720db9816e026e403703d73075c035c86ae782ae00ae439701973025c045c802e61f380f39039c0d9cc167006721d39c1a700a7209380139878e038e40c730d1c051c808e070e60c380439041cf800e07f641fb00fb30dec05ec80f661dd80dd902ec04ecc03b03db20ed9c0db035b20ad802d987360336409b3046c006c87d603d6607581b5905acf01ac0eac835601566095801590f2cc1cb00cb21a580a5980960716418b381160216400b03f3307cc03cc86e660b9803990ecc8366016641333f00cc0f4c83a601a661a980a99014cc3930193204980899802607c641e3381c606c64163006330e8c068c81466091801190f0c070cc0c3014320219e1c180c19020c040cc00303fd20fe981fa06fa417d007d30ef406f4817a704f400f487ba03ba606e81ae90574c05d039d20ce804e9823a003a43ed3e0f6807690db405b4c06d03ad20d69815a025a402d03cd307340334869a705340134871a031a6046808690034c3f501f5207a81ba982ea00ea43b53c1b500b5209a801a987aa03aa40d530d54055480aa072a60ca804a90454e00a81f2907940394c365016520329874a034a40a52092801290f14ff07140314828a008a61c280c290214c105000521fc80fc981f206f24179380f2077241b900b9304e400e487b260ec806c90d640564c059039920cc9e04c808c900640fa4c1e900e921b4982d200d243a901a9302a404a4805270f2407248192069260a4802490e24c189008920848004987e203e240f13e1b880b8901c40ec4c1b100b120989806207a241d100d130d44054480a270e44064481220222600881f090784c0e1036120b0803098742034240a13c121002121e080e0981820282404130e04060481020202600081ff107f8e07f01bf105f801f8c3be01be205f1827c007c43de20ef006f10d78fc15e005e21cf00cf1813c023c401e30fb807b881dc06dc60b7003710eb8e0d70057104b800b8c3ce01ce20671869c029c404e038e306380238821c7801c07ec41f600f630dd805d880ec61db00db102d804d8c03603d620eb1c0d6035620ab002b1872c032c409630458005887cc03cc607301b310598f80cc074c41a600a6304980098878c60e30063105180118c386018620431c106000621fd00fd181f406f4417a301e80ee883740174609d001d10f68f0768036886b402b4602d01cd10668c09a011a200d01f5183d401d4436a382d400d443aa01aa302a804a8805461e500e51032886940294404a3f87140314408a010a300280fc883e4607901b9105c801c8c3b201b220591c132003221e900e9181a406a44152301480e48832401246089000910f88f0788038886c402c4603101d110688c0a20122201101e118384018441423808407044182008230408000887f860fe007e10df005f0c07c03bc20de1f02f004f0807807b860ee006e10d70c15c005c21ce00ce181380238401c387d803d840ec036c305b001b0875860d60056104b000b0c3cc01cc20661e1a600a6101300e30c18c008c20861801807e841f400f430dd005d080e870ed006d081680268601a01ea10750c0d4035420aa101500e5083287e04a008a100500f90c1e400e421b2182c800c843a401a4302900490804870f10071081880288602201c210610c0840104200201fc183f001f043783c178007821dc00dc181700270403830f60076081b006b060ac002c10e60e0cc004c104600060c3e801e82074186d002d0406803a8306a002a082507c02803c820e40064186900290404830e20062081100210600401f8107c0e07801b8105c001c0c3b001b0205818260006043d001d0303400d4082a0780a007204190009030440004087c060f0007010d800580c06003a020d01c0a00120201001e01838001804140301000e0083004080010020001ff).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4ab0755834ac158e0b1b07ed82fec08820b8d07288689415e114d5849182b5426aa0fc302118380c28a91355872682af41286191507168380c140e0a2305958121c133914558dca83aac17f609c70b0882e32372b0e4d0491813ac127604fb057d8141c260209d5071682bb409da0d3906e883cd4161a0ba3056382cac13f614248c8ac393412460e4304a182e8c1c5a09c707558141a302b0e4d0766837340a0619e507e18390c32f210e48cf2c28041a8e0b470595812ac1a560fdb022083944250910e585008393412460a230a5082eb420ca044107288136417b6043b059583aac158e04270df84419612460d2b055582cac1d560bc704e386fc2334b0a0106988248c157a09f507b8837d41d1a0ba304ee8714416d20423076484c841a8d15258595864961476159906a1828e22c4b097105b446896168204d90e12c380c2c211425828682e32304b04d506a74409609d6093b021c828e41a860dd08ee2c28041a620e4d0a628292412921639021a83f443f3114c58500839342c8a0ea504d282734179a0d970f22836841bed1145868e82b323c8b19a90f744591614020d310cfc8390c360a09f507b882dc4390a050307e187264168e0b2b0255834ac1fb604410942c272409b11c85884283aac21b118858c8c83ef2210b0e4d028387f641c591b05872686584089a0eab04fd813ac1276050707a384c0416560fc302118389c0a060e2d0576871441a720b0d06e8467e6124613b90cbc86584089a1f390755827ec1bf6050307a382cac095614a1056383f1c37e1197987268248c1bea0ba305638271c16560eab05ed8351c0a0e0e2d028185d6227730d3107268248c1d9a09430f9c827d41ee20df505b882e8c3fb20eab04e347ce612461961022683aac13f6166105958380c158e0ba28b1cc3bdc08a20e310f4c86c841dd5183984e38436417451fd985008393415560fab049d83eec1e8e166102208108c15da0a9d051c839941cb20ac0886cc2fec32111f59872182e8a2eb30a0106988393412460df505b88136413920bad022082f0c15560e4307558271c17451f998acc82cac17b609fb0b4087a622b330b6b051d8374408711e998500839340892094906ac472661a620e4d05ed827ec1a8e044d051182dc4175a04d88a8cc37d42c21191986a28388c1e2615208b0cc2cac16f60b94890cc2d1412460feb048d82cac17560ebb04fd8371c124a0f8d0202847a6161a0ba28f74c34c41cea1a69085482af415d609eb06f582fac2a820b2b0755826ac17560ac70cb083a1c098e15a88d34c2af41fd6091b059582eac13f6048706a38371c1f1a044d0ad4c26742f9119a98698829d413ca047b073d82cac13560feb06f5842a61c620a31022885d223653165107c644ca6164209a10ef8454a6168a12290492844241fb20e0307e1448a6168a092302028256417460e4307e145f2612460a2302118358c2b93041305d14672616420a8088e4c372c13851ec9850083cac1fb6044105a0835041ab118c9849483d941f811f4986fa82e8a2e9304d1023846d2608020a4d079282a9408be0eaf071a813741aaa048b0db883ef228930aad07258252c1f260a5307e583d2c23a11d898498835140a120e0904d847a261a62130107558286c17f609c7023887004091a0f8c8b84c29341c460f9d022e826f22a1304630be8464261e1a0f8c8884c34c4168a092307c28111408e20ba3048d82eac1b8d1ff187ae8128a2fe31981055946fc615c60ba289f8c3a0c13851df1820086684150119f1869582aac16560eab04fd8271c24811cf18cd88128a29e30dc305568272c14a6094a8bb8c294c1c151b7187c982d2a26e30a4d079682cb41b86117189a883ef23ce309fd0251459c61c460b93072983e4c12a60ecb0bd8828ac27a117b1852682d2c1d9609bd07368270a33630f9307e5446c61c460b4b026583e4c12a60fcb06e58128c150609c28f98c388c17260e5307c98254c16960ecb0515826f42c6309c30d18c278c094512318595812ac1f36095b0830440c61b861fd1869682b322fa30e83025146f46130609c289e8c270c1b860a830ce8c118c094511d184de824f4094516d1857e8128a35a30401051083c84150114d1870c8351231a30f550fa844346093a1f518910858822ea30acd07c983e2a26a3111106e5475461dfa0dc28aa8c45441395195187c983b2a22a30a530585479461dba0ae28b28c11341dea16108928c3aac13d51c51872683db416da0d128828c2d1412460feb048d82cac17560ebb04fd8371c124a044d07c683bd435c11c91869882d14141212e1049283bd41776044d05d58101a2a230acd04ae83ef222230953026547846230204708b08c3c3417451a11869882d1412460a1b06dd82fec138e1961023883e3414120a8d04928478609c60ba28f70c36ec124916e1872282e8a35c3091305d144b861a620b45049182a3414120ba3049282b1c16560eba8eb0c3aac17f51561854682e8a32c30bfb04e3870040899166187268141c1e8e0e2d0a30c3f0c1eda0a228830c3aa41cd11fa184fc8398a2f430fa5048a46e8612a60a2a89d0c2cac13f51da1878682cf408a919a185268388c1726122107c983e7408ba10808a50c39341d5a0fad051147c86130a0ee88b90c2ad41d7d1b21825583f6a26430b2b0695811022a430493025146486149a0e23022e873022c43040105508710224430d4505268388c17260e5307a983e4c12a604d305a5828ac1496138102518124c3f020bbd0e60c28f4159914c187c6811342183048d04fa811c22e830d3105a283c24091204708aa0c2bac13d60b2b075582b1c17f612418e0083e323883092105404510612620e2305588128a3f030d450249839741f79138186a283c4c127a0bbc8cc0c294c1e951181859583faa3d03095d070a45a0616e2044c8d40c2804155609eb022083b441461108185a5836f23e030d45077c83ce417891301850082aac13d60a31071883b442c030a510220468061a8a0a1906d447006168a092307498264c1745) (ReplayFast.packedGroup 6 0x1f9b85268137423160fbd025685d441695199b8af582ef223370d4505268388c14fa0e7d06ff83b0c15261170884dc35141526169307de46c6e1c9a0aed06944746e09560f2a8a8dc3c0c1f85191b87a182d1412460e4507f18104c13d20f8d09d082d6a20370a4d0b15838741fda0acc89f5c2d140a0a182a8af5c29341c461f6b025183f2c14560f9304a983b2c08961e9304e147dae149a0e2307ee8278c159a186b04e1465ae32c60dc288b5c100412620b11024883e6224d70dc30ed983e6228d714490711461ae32a20f8a8835c24c41c460fff06bc82cc41e620b090cc1466ae12620e2305bc812622d570a4d071183e2c1f96112a8a55c3a84150118ab8200824c41622049106cc46cae149a0e23023182bf43d2609bc8895c5b4415991e2b86c2826c22c570a4d06e18270c17fa0a830566460ae1bea0ae28815c388c16960ecb06e18270c09fa09e305718297413791ecb8d258253a2d971e11075d46b2e1c460fd3051983e4c09a60b4b0765838ac2c620bbc89a5c7c2c1c451d4b869882d1420a2047105228724433451a4b86a28388c3b1604dd04fc83ef416960f93075983f2c3d651d8b826e8462a2b171b7105de4662e33660fca88c5c3ef42fe20ba88b45c3fac12360b2b05d5827ec1b8e108b8d948248a3e170b4b076583ef408c60dc28e85c271c2a171f490cb04642e12620b45078283f143966103304d84702e29a211b308054602e09e209248805c3ca41c460933069982ccc1f26095305a983f2c09960bcb05de83ef41b8609c304f18674221e70d4507c882bc41ec209e107708253c0a1e04f90d00813741566198107de471ce1a8a0d91022882a3c13720ffd0dd9c370c08b21db384e58294c14e519b387c9811ca23670f55070b47ace356604a28b59c3e841c2d1ab386a2824f43e411cb386a28388c1fc20e09057483acc13660f93052982b4c13a60b4b0215824441f7a1381025183d7416ba0ae08819c388c1fa60a3307c98134c16960e2b07de84e0414ba04a307ae82d740a1e094f06f0835a221a70bb505a747d4e14020a31071883d442c011d5385dc835122aa70ae707db8744c2e111e53852683a0c1fba1fd105614714e099616930c29c254c1d0611c88fc9c29341c4619ad0b898128c1dfa1f81056187a4e1cda0acc8b49c388c169604cb07c98254c1f960dcb0ea88128a2e270a2b04a98394c2c411d138eb182d2a2a270a4d09b18270c1b86098306fe866b415991c1387d083d5a28270d5709b182b0a20271be3024b8658c3ec51be38af1835bc26c61f628af1c3514137218e309b187d8c1386041f0241813441c7118e387fe8438e26c60dc28fb1c351415720b8304e144d8e1d961d6387c982e4c2c41196387658458e1f260b930c214598e29421a6387818598224c70b7305298114c39051863869882d1434220eab04f5828c408120ff10cd1c3e34124a040705d582eea35470a01069882af420460b4107a0838c415d60eeb0595812ac1fd60f9b058d8256c130e0471075482bc413ea09dd06b44408e14020d310961811c41fd60e1b0595826ac15d60e5b052d8510c1c6112c3877083e441c620aeb091883baa3e870d31069582aac16560eab0575827ec14360e310eee811323487046d04ee4490e1c6212510cb04510e1a8210608c21c1004134219c88fc1c270c1d960f9306d9835cc1e3209d88cc1c24c41a8a0e2304bc82e7c15260bc48e41c10041c4204a105404420e2cba0fa10b7e45c0e1d320d588d81c2bac13d60beb059583aac17560a07056382fec098e149c8e01c28ac323114038d1882ef230070b93072983d4c1f260953026982d2c14560a4b0c8c854423dfb045d06de45bf608c212fc8d7ec3d24175112fd8cde828041a620e4d04918112412920ef7073a858e408e20feb020d8246c165604ab05d582bac17b609fb07b58371c14620b5907c682f441c0611e88cdec64f41a620923050b839d43a3a1add0575855042e7a0b2b0f6e45cf61fd60b2b0575874742dd9153d86e483562327b0a01050b839d4247a09170220448f61a620d2b055582cac1d560aeb050d865841c621ddd85b8811c22bbb0b45068b83464162d1edd85638546408e11add869886584089a0eab04fd837ec1bb60b2b025583a641fd60b1b0f64811c41ca20af08b2ec28041a62101d023883fac08360a1b048d82cac09560eab05d582bac17b60e3b05558371c323a04410e8e877b2293b0e4d023a811341f1a17c9054e83a741c591d1d873a829441c61191d8500839341246044905248252416b20a39070187d62203b116d0ff6c39d43bd917ed823083bda37db0df1069a44fb61aba0acc8ef6c3e842dd915ed852682874228911ed826987bb614960acc8b76c1184142d1aed857a83f5225db1f510e76c66b4149a091d020e82b323edb09d306e983e4c09a60fcb05658621232db0e030571445b63b8a0e550a68828041c9a1e0d048f82b7c1bbe0d8104e682f34355a16ad06fb456b6336209f28cd6c292c09a60f530b1045ab61b420d968d56c2d1412460abd0228838c415d60eeb04f5837ac17d60b2b025583aac13560bab05638389c1cd60b1b07ed8261c1f8e0dbb07438131c124a18cd0d6682e8c1c860423056a82672359b0e0306fa82b8c08d204d88c66c248c157a09af0b268390c17460e0306fa82b8c15e20b1506ee4593612460abd07e18108c09fa0e0305f682e8c1dc6198d057882f841daa099c8cc6c35141c460f7504fa83a3414be0d13026e82f741b7a0b4b07a583e4c14a60fcb0495864643f4204a28f06c34c4168a0923055e860542d6a09f507b8837d416e20e8d0bda86454210a0eab022d8356c15b60dbb06c38271c124e092504ee82e8c1a261575055e812f416311575850082d141c9a0d1907548669416d20e2d076482c1c08820bab06d545ed614020e4d0524825242c721e9907e88549417b516b5850083934124612350224829241292163907e8840941d560bfb04e382e34324a0b2b05ed8709416b1123585008248c29aa0d4705a383d1c1656)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x9c106f44ba861a620eeb04f5812ac1d56095b05fd835a41ee20b8c9a50c28041b820bd09c50c34c41c62095907e18351c16560d2b07f587d4c08e12b21877582fac09560bab07c38131c2a352521822383d1c2a3529218500834c41d7609bb06dd82cac09560eab069583fac1f0e09eb07a3838c414620fc31e60811041ea20471022883c0a6f830e3119e0828c277831f530228811c267830d3114a086a027b830fff0e418295a6b831c8307ab4970609ca26009ce0cf5041f420d270c2148706168a092306dd82fec138e09250d7082e3265830e3118a0828c279830a5107814b30614020d31023882f441f220f6b0e8d811027e830ed1024b4bd061c9a0aeb05f582cac17560a0702638ae027a830a4d07a9877bc09a60e6d0f764a50609a2324098a0c28041a6209d11d204b90615aa0d310d81881027483044105688c9061f2204709120c5afc1db13c4186a282ae413720a370980810da5083258107114c10613a204409020c38c432c20b710d084de061c9a050707a38ae061c5a042304d683f0a7b030e2d05958281a6b030fa107f3496063afe0d2316004a60616ca0ee498c0c92043afe13f1071183b2c1b960f9304a98122c09960bbd06f18278c1269248185268388c129a1f8f1b0082d7408c60a6306e18272c1b960bcb05298254c16a60ef305858132c17e60dd505de8299412da0ee49b00c513c1f79260186a28a00412ce0e9f07cf82a4c68012c0188c78293268031d530f3b83a5a7003109b0ee74a0063bb6197e9800c293417260e5307a983e4c12a604d30765828ac14961b77056645bfe149a0e2305c98394c3bde0f9304a9839b41fba0ecb051585dda3aff160f0847455fe145604a28cbfc29341c46147f07ce811741b7a116305a5451fe1a8a163f054987f7c24b618bf05268388c357e10be8cdfc3514137216710c2145afe150a09b08d5fc39b41fba04a30231844fa317f1f3f085fc77bc30851f3f8f1f829341c460e5d06968128c13c6113f8cb182b0a3c7f101f0526458fe13fe0bff06df8707c125a0465096f87f7e308617df85c98394c1f26095305a586b7a33bf162107298744c12a61adf8e0183ef225bf0b4505268388c12460fff072e825741a5a0d5d059f829bc1eae1621055082e8417260e53070783e4c12a60bd3028583a2c145604a3077181354356e0a7106f08281413ea0af507ea8364417220af104cc8346c1e36049b059583aac17560ac702238289c343f0ba3058187942383f0a4d0d9784fbc203f0acd05258134c1ea6184289f7c2d9433dd1def85c9858bc1ca519ef8d5782cfc12620a4d0711862bc1eae0aa10b1082e843a260b9302298394c1c1e0bbd07c98294c12a60fdd073682b4c13a60a8b0219828ac3b1204a3026a83d74296e0a7104d882b84122209f10df646abe16ba0ba5077286fdc285d18af8c8c828ac12a60e530f1746cbe3a5e125b0c8c474be1f7a0b4b07c982e4c3c5f162107ab458be1f26095305a5828ac279d142f84f9837cc1f26095307e58132c279f191905de4773e08020d45052682a4c2f1e094d0fc78713c12da0e6d04e18272c1b960bcb05298254c16a60ef3026582fcc1f7a0ee505ae8250414c91c4f85de8513e0996095306e586f423f1f11b10ccd45e3e149a0e230b078423c1a461a8f08c7c2b342bd6158b07c546a3e149a148f0696865aa291f0fbd0c298132a211f0a4d07118128c26960f9307c585aac159a0dc309a887e022c1f0a4d07e5828ac1f26095305a583b2c0896103107de46fde149a0e2304b683f741dca15ad025147bde1c4609f305f983e4c16a60fcb05e58128c13c60ac28bbbc674415851b7785268388c1cba0d2d025183a0c15851e7785268388c26c61d1306e183ef4177a04630696857aa2f6f0ecb06e583e4c12a60f8b07e58132c216e0bbc8b5bc36741bd91ab785a2852dc1b261c128a5bc64dc1cea1c12885bc29341c460e3d021e8128c3f020acc8a9bc458c13e51937869883514168a0e4d04918679c08de0d1704d782c3c0a1e0a6f05d783abc1f5e0fd7023382abc12320e790e43868441d560aab04f58251c14620e310acb83e3413f60dfb0595812ac1fd60b3b02388618c09a20ad10fa982c1415460b6307e18288c1eda0f428acbc34c4168a09230204811c41fd6091b059582eac1a760ebb04fd8371c089a17c905f6863441e5e1817048982e1417460d6307e182cd42bf5181785a28248c124a04e30582854a412b212190afd4679e14020d3105a28393438ce09a506d282f7c139a0bcd021f839e434220eab04f5828c434d20471020482fc41f1a161904fd4719e168a1067073c8704a20cf0a010698835141c9a0abd0e438771c1d120a4907248369c13ae0f8f072782f3c1c5e092f06e683f34122e0b2f0d08824641eaa0eab04f582a1c128e0a310868869a4133a048f02388108c09a20ad10c8d4771e38261a870d0883aac15560d6b04f58251c14620e310500834c4328e04710fa98618c12a20d4108434651e168a092307f582cac1d760efb04fd811341f1a11870828824941fea0d6307e182cd41fb215fa88c3c2d1417f215db084346a1e1c9a177b04914721e1a620d4709bd87842210f0d3105a28393412460fc5070282fe439f6047107f58246c16560bab077d827ec1a8e0dc7022683fd43bf6177b0845477ee17fe108a8afdc393412460a2307e183db41efa041307a1473ee26f61c1307268248c38f6177b85be83df41f85137b869883d1c098e0eab05d582fec17d60f8d0204828c238f70a0106988393412461a110755835ac13d60b9b022383d1c2cc60a31071883d44081204d105f8825441f1a0f4104fd837ec165604ab07cd82d6c158e095b05d1825a41d521fdb0a1dc3f0c084609ad078147f6e12460a4307f1834a41fd11ddb87d08349a2bb70a0106a08254223b71681071847b6e1a62097107b8838c4089a1d6104f54636e09820494886dc24c41c460ee504f983e4c1fa6048b07e5826c409460b5107c1834d224b70a2b04a98394c3085185b859283c941dc9) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xba31ffc82b1c138e0ecd059583aac170e1a629ffcc280412460ba3056383b1c138e0b2b025583aac15d60e47055586a046f020a31182083d0a7df30fff177cc3e8414ad36f985a28a4a41c620aeb0775827ac165604ab0755834ac1f3609db056382c6c12b60fdb04c383f1c1b76092507828d5e43aa60d2f188c4d5e608020a4d133c826241b120b8f04e7810bc38160d2e933cc3ffc623229d9073f835fc09ce0db7078f82d7c29a229c904988293412460fff123482bbc64720ba307d18b2443596094d09b8826c43afe3cb91fec82fd41ac6096f079f838fc09b20dfd04ae8352428d53cb98200828041ffe0af1081583d841f260b93079983fcc61320e3f06f08278414ae0daf0220876241aba0ec107de87db415020f4b048882b2414a60fe10559812a41f51323985a283ffc1dc604450722875fc143e096f06c1828a43f053fd985a28248c1c8a0b8505d183a641ac60f5891ecc393412460abd06b4839a41ec61a4294ecc35146c220e55070c81004149a34d9059283c94094a0e1f07af83b7c503134d985268388c4cb20a7d06be83c8c13ce097705918466c1b860a5d07658272c1f260a5305c983dcc42b204dd026a824fa42b30faf1fb48355c1bf23b28932cc982412620e2304bc83de41cce0e37024f8c66415e221c11dcc8347c162a0a970571813f421c53b9993348370c09fa3669057182dbc09b20d4905348762c155d319985a28248c1bea09f505d18347c088a0e451334837bc1d520dc304e18360c64321f9b05574c2660802093107ff825741f7a2ee907a582d8417ca0a530bdb8382c13160dc3068a837f409e9311987ff813dc173e0dff07bf83f7c6c220e5515284c8661a620e4d055e837d41ee235690d21839a25033092311748117c5bd20df505d18397c1dc6109b052e813746ad20eae96f4c2bc443820f6117748297415c604fd1d748370a5dd30fbd048a85dc41e953ae985e582d4c17e60ee49174c27d415e221c1077282c541f4613eb0a17813f43ded3f698200828046ad20af10770811041d820a8105208390437653569869882d1412460df507b882e8c1ad20e4507544d9a61ffa0b1e9334c3b2c1b960f9304a982e4c1c660af30b10841aa48d30d4507ff839fc1afe0db7078f82d7c72520a4d049183ffc5e520ecb06e583e4c12a60f8b026583ef4177a34a904a6825741aba1d7f071f836bc1dc60de105d182fd415e134a985a28248c1ffe2c910c9083e8c2dc2096e9794c370c13860bfd1ce04eca61a8a0ecb06e583e4c12a60fd305798762417893929848c8295a52530d3106a283ffc1b220f91022882dc469920e7f06bf8139c1b6e0acf078f82d7c1efe0aef079f826e41ffa0dc307658272c1b960f9305298254c1f160b0b04c58132c439229c987ff83d5414ad21c987ff8cb2429a20fbd09b887e0412ba1aec9964c3514149a0acd070c866fa6993040106a28293452a221891cc4826e44f1235491d4482c94154a0e5f07fe8370c2aa20bd49aa4c3514149a0e2307ff829f412fa0d7d059183afc1b8609cb06e58294c12a60a7305858262c09960f9905ea837541e8a0af5020a828541f79278986a2812fc1ffa0dc306e58254c09961709048c8395a731309ef077783dbc7511218982008293413120f890e3982d3a751333b106a282a5471e204d5056a8fc24158a09b905b7810dc14ce197e9f84c3514149a24091d048982412320f1707cb82e5c1ffa0ba506e183b2c17960f9305a983e2c17e629810566498266b0225c09d04c24c41c46097905bc82c7c16de0ffd0935490260802093115f889fc41e220a91055883804630127f194008399c6f612bf182008351414320919069383c5c1f2e0b9705fe8119412ba0dc30a78839041d9609cb07c98294c1fe60ed3070582f9409c217a09c78c2804168a32e10fa18113432c209250220827ec1bf60eab1b0882cac09560fbb053d8141c088e1a81051883e6c16b60f3b05bd82b1c1f8e09c105e089d4440e20d45056282ae478820def1300481c677620e67071b8dec6152e1513058f4eec629a2358113004cec608020a01049883514168a0e23072a8cb843e86044d0cb082494088209fb06fd83aac1e0a36110595812ac1f760a7b028383c1c150e044704a386a0414620f9b05ad83cec16f60ac707e38354413a20dc104e082f0468623751055c82e0c3ec60ecb07c9835cc1bb20b790248853444fa134318726824b41c5a2751055e87684128a0b43079e85ada4fa32bd107aa8349a57a3093106a2829341c463751055c82e0c3ec60ecb06e583e4c12a60fd306d9835cc09160f8b07e582bcc13620dd905ec82b341e320d6d069a883461de20a0d0f808128a6ea30f551fa049d46168a0e4d0491827941bca219106d68259415523a5107544a54609ee0b9f06ff834bc1fbe2a511328c3d541ead3a5187228687a54a30d4512e0824641ead3c51869882d141ae20a05071882aa415d60b2b07cd4fe46572204711be087d4c1d32101295c8c248c1fd6091b059582eac13f60dc707c6811341e1a11e090c8c393413ca0de506d6838b43b420b6d1e884ca4608e6229187c982e4c39052c918fc78a1026923099d0211492461a620b45049182e3409e20b7106fa824945d420f0305d183724088a17029e88c28041da20dc106f48251272230a01069582dac08820ed11ad0825126c2309230575827ac2a820b2b07558244c158e150a9a08c28041a620e4d0491838c414620f91022882dc40882044d0cb083b4413f60eab0595813ac088e0f471bc083fac16b60f3b02118818416da35a105518251265c30d3106dd82eec1d560bab04f58101c23b528e1850088d8434220eab06b5827ac7cc20e311c5083a0412a123618698835c409e212429ab0c34c44a420eab10e082dc456420e309f30c28041c9a09230555827ac088e0f471bc0811041c620fc3076682d8c79812861826e85f7c39052061872689e841f860ecd078149e861a62378117a083aac1c620b7110e04b6863a260bbc9ad0c28041c620a3118a08b3046942) (ReplayFast.packedGroup 6 0x4ab075582eac12d60f9b04ed825ec16f60ac7074d83f6c130e0f8707e3836ec17f604c7154e813f4773a29551c2e8f974612a19189f2ec1004149a0fcb051583e4c12a609f307298610c164a0f25100683b9270bb040105268388c13120f8905c782a3c405a0b989dcec2804168a0923055e83fe41c060503049288704174609f507468ff645cea09dd075483a0449212a9d87268248c5e2a0fc307168cf3429422e0d09f582e8a613b09310698829341c9a0e2306c883e4408a20b7106b88a8941c5a0a6d12b68887416f20b8f070f82dbc163e321d020182b34335a0a96990ecff341f31221d850082d141c46092312b68128c1f96042b051583e4c14a60953023982d2c1a960e5305d98fdb44eda04fd0b308bc541d560d47055d836ec084e21c105958249415460ae306958f03414ba0441054a836f41da20d3d0274825127edb0a8f07b785c4c1e2d276d82008293414b20f9904c4866ac15b23c2d0c21495b6149a0e2307ff829f412fa0d7d04f783afc2e420f990739825cc12a604d306c583c2c1baa0bd505d282bd260db0a4d071183534169a0f9d022e82b9c575b0fb706de82d2c1f260b930b108395a4b5b0a01069882d1412460a0707038141c160e3d0d0595812ac1d560bab057582a6c1cb60ebb04fd8351c1eb604bb07238116c1b560e31051883e4408a20b7106b8825c408822a2505c688704124a0ed104e08244c2bf60963074a8f44415520bc907b44f0b608020a4d059283c941c3e200d180a82fba405b198b02514ff3608e60f9305c983f2c32321621054b4cf361a620b450491813c40a0a15c905c64e73646c22bf494e6c3ffc5d9931cd87ff83954719a2ecd873f835fc09ce0db7056783c7c16be191905158254c1ca63dc09c66c8d8457ea26509866c34c4168a09231f8683f141ae204f107fc828140a0a3c51071882bac1dd609eb05f582cac09560eab05d58366c16b60ac707c382fec098e0ba30771835141ffe308d073f835fc09ce0db7056783c7c16be0daf05778286453920fff11068248c1ffe228d07bf8823414860fe3072184ca412de0be904f4810441a51228d86a28293413721d7f04a68e0041eba2c909846c3c341719208d8a1d839327e1b280d17fa4bc361b6a0ab506df49c3615d60a309d86c37fc176a0ebe9986c2e7c176a0b1e9e86c281c0a0e0b07059583aac17560aeb050d836ac65812e0d85a28248c13d62f4107558284c3dc1220d855a83cfa781b0e4d05188cf947b020aea9c06c600c1499280d87d08c036156a0f969006c2ad41cbd3ff5855a82ada5feb0d451b7c8fbe41c3225f495fac2d1465c22245049283e446c220e3092fac2804168a37d5074083e441c620aeb0775827ac17d60b2b025583aac1756096b06cd83e6c16b609db051d83cec12f60b7b050382b1c16360fdb04c383f1c1b760bfb0263824946c220e551d9a8b9d452aa3fb4973ac2d141c9a0923055188d14148609130709839144382042304fa813b41fca0e11052a4fed61c9a0923055e82e8c1bea0b8d05788103413c20ee105548f2d41c5a0ddd0cb682a64132a0e951b12892d47e6a0d510da48776c69693cb585018528415c534b5853688652496b0e4d04a2837a413da1b1b02114fcd61c9a0943021182bb412713b35820082804149a092304c48362417120b8f04e7810bc646a0ba306fa82bc421e60b4105478380c09b1323585a28393412460aa311a28391443820ecd0d5183c3c13ea1ecb02874df561a620b450491889141caa2a2515aa82a8c468a0a4314908d584124a04510222839141c620aeb0775827ac165604ab075583e6c13b60e9b04ad83f6c130e21c1075483a641ee209f511ec854f256ab2ca505368cf941aa2255502178c3924aab1ddb18aa8a5561f420d5698aac28041a620b4504918fa5435020ed107558110408b60d5b06dd82fec138e0d2b049282e8c16560b8506fa82bac15360ea905c6838c4081a045104b88135417920e691b1286d24432b35811b0a4fa56149a2b15190283e8c712a0d4d07db85c24792b0b4b07c982e4c39060e569c4acd604412a309587d082a5a412b36151a0a82fba5e2b146107264dc561a8a04b9075c835ba562b09230228838c415d60eeb0595812ac13b60ac707ed83a6417460e0307ac4d8561f4204d505cb8458c149a0b4b07de8ef9430853415820082934164a0f25180ac388c1dca10db04f9850bc1bc61cf09df2c257423da0f5299f2c2804168a0923051882bac13d60b2b0755834ac08d60f3b0563836ec17f6044105d1824941bea0b8d07b2826541f8218c907148251261cb040106a282d14149a0e230491826241b120b8907c48269c1dae0b8f04e781404674a098f17528354414620aeb04f582cac1d560ac706dd82e8c124a0fa30782812e41e520933069983e4c12a60d7307e58132c280609d899d2c2d1435020eab022d8356c1b76092505c283aa41e1e190b070b4ba9612620d45025c83ca412660f9307e9835cc44812ca5850083934157a0e2d05038381c0a0e0b070595812ac1d560bab05758121c1a8e0e47050d836ac1c620a3117208c50408820ed107a18d2426c4b0a4d06a68554c1cad2a2585a2839341d9a23451ffc8280c1bea3f4504928bb141f862f411bc08351c14620eab05958286c08b604db055d82fec084e0b8d09f583a5415ba0aa91c884bb166a0a14a1057184194178e0fc7021382cac09560eab07f58291c1dd637c11e82838c27e8b09bb06dd812ac1d560fc707a38528427d52345869882d1412460aa313d08284c0826092506dd82eec1d560bab04f58101c1c620b7105c64891614020d3105a28393412461edb197087d0c124a04411b08838c41462045105b8827041da209d10cb0811341d5609fb06fd8266c0a0e044704a382cac09560f9b05ad83cec12b6388507668de0414260f429c42c393412460e2d0b3082f2434c6096307b482a8c15523d1107768d0427a0b0a3118a083d0a6a0b0a0106a38131c16560bab06958291c17d604410518827441da20f429902c39341246)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x45d07db89e4a6c970b4515be8e92e4d860fc50ea54c92e17260e5307a985f7c1f260953026982d2c14560a4b18c94fe2e73461c8297c5cbc2c5616358106a2812e41d723c8b0c6889e8c5d160eab04f58c2cc6e2a0fef12a988c4a5d170bfb1cc98accc1f1a2b23027783c345c453c8b84918125c56a60f169245c34c41a561f430cf882cac0812270c9785c29341c460f9d022e8aeb25617358106a283e846a162d0b9ae983d5a6a17390b167182e5a721739930755827ac30860b93072983d4c33421def0bef83e4c12a604d3075e82d2c14560a4b18c9857744aa62b7d161989b0a6fe70d450549879da77e70e551f1983aac155609eb0a6883d54152e0fe706cb8245c1cae328304aa8954c0842093106a282d141c46331311898125c1e2e0f3915d983d5c1cf20e31051883e5c1b220d510c2182e4c08a60e5307a983e4c14a60953026982b9408e604f305b982a2c1716043305158292c57861919069a8e1cc150a20d09c39c24c41a8a0e2307ff826c41c1a0af905f18ff0c17b12bb386a282a4c646618429ed9c34c41a8a0bb9025c83ae4165e0d8f074789acc656638b3023849ace168a04d107c2810e265670d3105a2811442452047107c28647271670b4507fc87a626167130119898954c09dd2f3387c18128a6e6729d30d6849cce53a61c829d99ce68c4a452b3386dd82fec32c20f8d069882d1412463e130d088244c3015213387d08285a7c670d31050d82fec71452633848b8e8ce1b420ef69519ca74c43853233872986e8450653c339c198351258670d3105188adf45ea5383385dc8c74a506737d307114c0ce1e4e3f53025b4ff4e08623d9304f54df4e17260f5307c98134c1d960a4b06e18406c3ce135d385498c74a4ba704f7073a8135a53a73ad31f694c74e4da618431f69c29341ea6167108f649b4e30863ad3852682e4c1ea60f93026982d2c1d960a4b04e18370c36560d2d0f984fd4e1aaa3ce297a9c3fc408e137538698811342d16219295a9c4c045c460eab05518844a5aa7048510914d54e42a60d4492a9c246c2d160bab06e38700242a704f905a4829625ca71ddb16294d94e1a620923050d82fec2e82097506ba8263258a72f0d1dc983b2c1f260b931ac08610a40a70ecb07c982e4c39060d5693c9cf2541b793b9386e183bf41bfa2c9091c9c3e743df93d93875582fec138e1c0108454e64e138e1c011a894c64e65260e2290c9c43041f193e9385bd83dec165604ab04fd83b1c21153293978987fc245270b4506f4810940831349385ad83d6c165604ab04fd8106c1d8e34a29789c2934177a0fbd07ee84fb256270f1d06974cc4e7a260b449189cb44c16893d13823c8df025a270a791b914d44e14360bfb04e38928c32c13113824e8b84a4227183904914f84e5e461a109709c10041a8a0a4d1ff183b14138a191907e583e4c126609f318098616c79c5301382008f08c14993fe39bf185acc79c537e3820083514149a0e23059283c94154a0ee5070c827cc1be6142f07c98254c09160fcb026583ef416ba04a306f18278c14693ce38a688b38e6b0209310711854dc6cc6095d07d28610c1f4209a11d5182e4c1ca60f5304bc83de41f260953026982b4c09660a0b02058292c35fa28629b31c293470c6184307a98134c14960acd05b283b94174a0b1e9c31ce68c308528638772829341aca0b6505f28ce8c159927a386a282464574739a30b104ce8e1262095d0f4085e841ce204e092d1c1354096d39a38bef82d741c460e531c06877bc12a60fdd0abf4ea8e149a0ee50c218e03412da1dee9651cadf4548534a382268928e48460f8c9c51c3e341e1a048d1791811c27e470f5504cb4bc8e3a1609229b91cf88c1c61272387d08265a7647229105a54ac8e168a0e6f07f78346450c204ae9a91c9df408652523826a82e5a72470a4b1491c134c1ea61c829091c3f2417b13e239de0834c25c470923098087a2408a20eab09218271c3e913c2384c4836241e513423826a85a2a48470d310491827d41dea156102384ff0e149a0429059482b3408060a5895e1c3514149a0e23022183e0c159a04a302648100c1df20a5890e1c10041a4214aa9761c3c741fbd36c3878e83d5a4d870d3105a28721c34220eab0555835ac13d609470718828c447060a0106988248c51c22643056887d4c09a2040904a883e341a820dfb025582cec6c860aa305b18bc541e8536438e3d82c124c870d3115c8811c254870d45027288a0c1caa1a11075582aac13d60ddb049d828c44ca20a931dc183d547d053b83869882d145b06238384928618c2d952d839786834c41eaa0997069383f9c1c2e3f909f41c34c4168a0fc507f8811c420a2328386aa82e5a45073f03027b82e7c1bfe0d2f07ef835145e1a0e1912e04fc0e1a8a0a9305268388c7dfa390307a68133414fa0e7d04f38940e761a14129c81c1004149a1d531501826241b120b8f04e78434c38152a0386a28386408020a4d07118e7f45e1a2601059283c941ebe0e5f07728714c13e60bf307de83e4c16a60fcb05e58370c2a1209c29cfec399c1c3e049f19868dec27dfb04010498835141e020481058883c4415220ab107db825dc1c020ab705da82ee41a8a0e1918c04bdf63232377d851589df612a60e530e414adf61a620d450711836c414e230cd07898124c152604c50762827141b8a31cd14e68fef409ee0b9f06ff83bfc1a5e0be707ef8128c1456095307298d7027f7b39cd12d68c1b4417a26bd11de8279c5db923bd8200824c41c462edd04b0835841d6204a307e583e4c13a60911069349af608020f010240825dc2882043707e5828ac1f26095302398112c447920bd8228838c415d60eeb04f582fac57ba0b2b025583aac1756096b07cd8276c12f60b7b056383a6c1fb6098707c3836ec17f604c71dce488f61a620a4d0726862ac22d604fd025682b3414da0e2d15ee838c41f220d7115124af7615d60eeb04f582fac165604ab075582eac158e0fc705fd8131c55392edd984e838c415d60eeb04f582fac1656) (ReplayFast.packedGroup 6 0x4d705448ad1a4b2f0b4507268248c412e1ddb1ebd8c25c512e0b7d07be8268c16ae0f5515d18fb6c1a7e2e5b073c8bc5a512f280d1a8b4c25e1f3e3a16904bc12d46e2d3f17855a82afa5e2f0da105074dc5e462e0fa1020b4ec5e168a0a89073a8ff4a462f3ef91a8b83e8416ad351787d083a5c1a4e0957022b8b85c45b6386a970bcf5ec4c2d36179d6d8974a4c2f1fed0e094e85e17fe09ff05a28fbac151230db07074d05e14020e4d07ff83e0408920a490724825241f4e0bd702278133c1d9e0fcf049782604170231e71073839d42fd931e7824e8bb9c1caa36da9773c2d1471ce0b3907128b39c70d60e79192383bda59cf0d45059782a4c79f538e785a28fd9c1b2620e79ebd82cba7ecf0d45137d8351456ce0919048b4ad9e168a27471f2d83aac13d6043b049d83d1c42ce0a8913194859e168a2d471a4981094144a042105a28954c6ea609fb06fd83fec165604ab04d582b1c12b60edb1c938cc9c161e0d1902478245c62963a3306a2828c41c620d5110538363c090a0fc9146d8498c1db22ca7078c83ecc39060b5306a94b29e1c46377d1a91864643b121f0117994829e1a62092314a38134417460471076e85892664f0abd04d48d49c09d20b189a93c123c424e09169c93c35141b723db3077b4849e746609310698835141c4609230518838c41b2234c705ac83a3c09f2377d1a918c52c32321d8905e28971c1b1e2947026882e8c08e20fa30538878ac094525c78498834c41a8a0e23049183a14150a04a304d883e8c14e20ba30238812f4142222929a63c248c09fa38db07478420c1c060a1105d1812f4452527479ea38353a768f0a7712ad4ad1e094e3ff51c3548d1e093a29ea9ea3cd81c122d2d47959983aac14d63e4711234a51e168a0e430222828e27c8f21c307a98134c149615ed1c358c91e136a0f4e9123c3bdc09ca091707aa84bb4091e0a611fc34c11e080204811ebd4fe1e149a258706a682d3415ce0fb706a28edac1c32049d1b4d8395a4b0f0e4d049189a1c16fa0f7d06f3835dc145e2cfa9343ca8ac14020d4507268981c1a4a0ea504d28369416ce0b3705278365c12320f551a7d8297c09aa3e931a118dd4c13f60dfb0595812ac158e0d7b1c7d826bc093a2f7d1aad4d81e4336235a9303ca01c59462b131761857b41e3a36c3052582f9c09ee29229403c5acc6df625fb15fd8395477f60f5519414efee74960b4495fdc53443bb6049d17b58e1ac7fea3c9a92fdc359c7e460b4510068bbec09aa3a4a977dcc44c08bd36fb824e8adf24df70b2f070c82a4c1e3a0bb9106d4f3ee1e3a20da967dc277c70b534fb86a2824646dd538fb84918bdec097a0ba3077a8c56a5ef70d3107ca836541422242302388378409293d7b820083514149a04c3054982c7464f6098906c482e3c139e042f06a28434c5ab5327b85268388c50f60a7d073e8279c12ee2502943dcbeec1a8a0e57048c8ab6a5f7733bb1ddd83e8408ad3bbb87ff8c6ec5df133bb86a283f441f720ba107f38349c152e14d11a6d4c6ee168a2ebb0544884ca5d7726bb07d083a5a4d770d45070c8bcec154e04d7050783a9c13ee0ff7056b89bac096a0a170ea98f56a5e770a0106988b0ec68760d110748826441e4e0d37073b83ddc62760f55020b4c4ee54760db518198105c7ab6255b059c8ff4a547704b5075b8105c26c625da961dc3e84164d343b91ed8776c57b60e37054f82a5c6fb6330d1c354df6e1a8a04b510ad82c7a57b7358106da8f0ca47b70de706bb8267c79d63aea92edc744c335a2da10fc98794c1f793edb9b75813541a7d36db848b8dbac30493adb85d083f9a55b70a4d05a689a6a45b73ef905a282a243bd934db8b76836d47ab538db99488d54a51b7126312354c36e1b420f56906dc3d3c6eb60eb51c354dd6e168a0a89048b83bdc1f6a373291adc2d547f153d5b87aa8dfca5ab70bb90e054d56e6496162092adc3514123236eb12d14c56e1dba0f1490adc2ee42a253e5b9b298e64a5cb70d3105a28364c1f860d4707a382cac1d560feb05fd8d94c2981385b86a28e66c1caa3b9b05ff82d5c1232239b05ab4ee6e168a0d93167583f0a47370d45054983c741772276b04df4e66e1a8a0e191e0d82d5a433739230af64fa6e45362e9b824e8da6e764631ea934dc35141dfe0a93058e8d892453729551e4dc34c4124636eb150d825d41aea0b75051f8280409aa0d8d04fd837ec17f60b2b025583aac1a560b7b06bd827ac14620e311b0d811041a8218da9b0dc280413820bc105ca4a86e093a386b17be8adaa78370d45049183ffc08fa0ea3027f82dfc6dd60d3f16f582ffc15260b1d04df82ed43fbe24cb0b104b7ae168a0d930d438135459d529eb8b908e1aa63d70a4d11c98388a7dd7049d17868e1aa6dd71ced15d149bae1b6a386a9d75c35141b6a0b5705dc8dfca79d70f5505ab4b3ae1a620f4702638721c1d560bab05fd82fac23b52f6b86938c03470d5276b875a89cca76d70f55072b4adae58d60db516b583d5460192d6b98b584ca43086324b07d08577262d7132905a28610c1f4239a3058b8285c1eae0b97073c813546c952c6b85a28364c5e19246b96a98351270d70b45109582c4c38020d9305638271c1b8e0b2b075582eac15d60aab048d89aac1eaa0fe70a688395c1aae0f5706a282a5c706526ab85268388c49560a7d073e825dc1bfe20530561492ae6b020d451165853441f420a9706cb8245c0842252b1189835141eae0f1707cb826e45ca5252b850b83d5c1a8a0fb91519484ae3bda0fd114aa8efcc64563acb1515c3e84122d322b8500835141c9a0ea504d283694166e091f056f8365c123227a3052f813547d2634231ba9827ec1bf60b2b025582b1c1af616210cef877bc14ba0bdd078a8908c1b293acb86a28832c599622cb872b824645e152ccb8a6883e84719524cb8b7f8c00271970a9707f38eccc308520cb8a6881084168a0a4d07118e52c16720e7910a5835141f420a9707f38b42a7297248b184a8be2a6297229102794852e1f3a)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0xde7199bc38644a6d233786a28386447ad2d37870c82f3c682d2537909b8257c177e0fbf11eb484de2d660b4505268e0dc1e9a09e706cf8f5ec1bfe0461020782a241cea23469c1bc10047fae0b01057388f5a7faf0a4d19eb835341f6e0e5707aa8ba6a67af272311ebc127414020d3107ff8b0ec6eae0d1107488264417620fb107938375c176e0e7707bb8105c7af60f5515d18ed1c15ee04b71fab82e8415ad3f5785a2839e4762d37578b59839341ffe2d570216825fc7e2e351696abcfbe41246285706d183d9c136e0d5f023f8115c74ae04b51a8b4e95e168a3d7b07aa829fc17420bf70544839e408423e9a942bc24c44b2e04b1049b835dc1fce2b971823813da572f04c31b0b83684168a) (ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xab102538275c1b6e047706bb8ccda70ef309507268c2dc776e0a2d05ce8137c15fe23369ddbc35147b6e0e4f07178b4da7b6f39b7079b829dc16ee23369cdbc3ffc4d6e0e7f06bf82d7c14ae24b706a249ade1a8a2c3b1c5b83514516e047d027f82d5c496f091911eb4e2de13be3336945bc53444a6d30b786a283ffc1cc20f2706d38139c1dce) (ReplayFast.packedGroup 1 0x1a8a0fff173b83a24174e0dd705c782b3c1b9e0a2f199b4b9de12620d4507ff8e1dc1a22)))))

private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check : (ReplayFast.runProg 8 (ReplayFast.evenMask 8) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = neg 4 ||| neg 20 ||| neg 36 ||| neg 43 ||| pos 45 ||| neg 56 ||| pos 72 ||| pos 84 ||| neg 103 ||| pos 106 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 4 ||| neg 20 ||| neg 36 ||| neg 43 ||| pos 45 ||| neg 56 ||| pos 72 ||| pos 84 ||| neg 103 ||| pos 106) :=
  ReplayFast.finish_target 8 8 (ReplayFast.good4_fromStore2 (Replay.init h0)) pr check

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  C5SharedInput.rootMap_claims (Replay.init (Packed33Bank.Shared0.bankLink m sz extraU0 extraU1)) _

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 4 ||| neg 20 ||| neg 36 ||| neg 43 ||| pos 45 ||| neg 56 ||| pos 72 ||| pos 84 ||| neg 103 ||| pos 106)) (b4 : f 4 = true) (b20 : f 20 = true) (b36 : f 36 = true) (b43 : f 43 = true) (b45 : f 45 = false) (b56 : f 56 = true) (b72 : f 72 = false) (b84 : f 84 = false) (b103 : f 103 = true) (b106 : f 106 = false) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [9, 41, 73, 87, 90, 113, 144, 168, 207, 212] := by
    by_contra hno
    have : (neg 4 ||| neg 20 ||| neg 36 ||| neg 43 ||| pos 45 ||| neg 56 ||| pos 72 ||| pos 84 ||| neg 103 ||| pos 106).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 9 : Nat) ||| 2 ^ 41 ||| 2 ^ 73 ||| 2 ^ 87 ||| 2 ^ 90 ||| 2 ^ 113 ||| 2 ^ 144 ||| 2 ^ 168 ||| 2 ^ 207 ||| 2 ^ 212).testBit k = false
      have h9 : (2 ^ 9 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h41 : (2 ^ 41 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h73 : (2 ^ 73 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h87 : (2 ^ 87 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h90 : (2 ^ 90 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h113 : (2 ^ 113 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h144 : (2 ^ 144 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h168 : (2 ^ 168 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h207 : (2 ^ 207 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h212 : (2 ^ 212 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h9, h41, h73, h87, h90, h113, h144, h168, h207, h212]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 9/2=4 by decide, show 9%2=1 by decide] at ek; simp [b4] at ek
  · rw [show 41/2=20 by decide, show 41%2=1 by decide] at ek; simp [b20] at ek
  · rw [show 73/2=36 by decide, show 73%2=1 by decide] at ek; simp [b36] at ek
  · rw [show 87/2=43 by decide, show 87%2=1 by decide] at ek; simp [b43] at ek
  · rw [show 90/2=45 by decide, show 90%2=0 by decide] at ek; simp [b45] at ek
  · rw [show 113/2=56 by decide, show 113%2=1 by decide] at ek; simp [b56] at ek
  · rw [show 144/2=72 by decide, show 144%2=0 by decide] at ek; simp [b72] at ek
  · rw [show 168/2=84 by decide, show 168%2=0 by decide] at ek; simp [b84] at ek
  · rw [show 207/2=103 by decide, show 207%2=1 by decide] at ek; simp [b103] at ek
  · rw [show 212/2=106 by decide, show 212%2=0 by decide] at ek; simp [b106] at ek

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
  have b4 : CertH5.Sinz.extAssign p w 4 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (4 : Nat) = CertH5.slot 3 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (3, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 3 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b20 : CertH5.Sinz.extAssign p w 20 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (20 : Nat) = CertH5.slot 19 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (19, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 19 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b36 : CertH5.Sinz.extAssign p w 36 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (36 : Nat) = CertH5.slot 35 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (35, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 35 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b43 : CertH5.Sinz.extAssign p w 43 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (43 : Nat) = CertH5.slot 42 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (42, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 42 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b45 : CertH5.Sinz.extAssign p w 45 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (45 : Nat) = CertH5.slot 44 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (44, true, false) (by decide)).mp ⟨i, (coord (q i) 44 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b56 : CertH5.Sinz.extAssign p w 56 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (56 : Nat) = CertH5.slot 55 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (55, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 55 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b72 : CertH5.Sinz.extAssign p w 72 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (72 : Nat) = CertH5.slot 7 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (7, false, false) (by decide)).mp ⟨i, (coord (q i) 7 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b84 : CertH5.Sinz.extAssign p w 84 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (84 : Nat) = CertH5.slot 19 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (19, false, false) (by decide)).mp ⟨i, (coord (q i) 19 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b103 : CertH5.Sinz.extAssign p w 103 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (103 : Nat) = CertH5.slot 38 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (38, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 38 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b106 : CertH5.Sinz.extAssign p w 106 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (106 : Nat) = CertH5.slot 41 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (41, false, false) (by decide)).mp ⟨i, (coord (q i) 41 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  exact Packed33Bank.L0Data.block (CertH5.Sinz.extAssign p w) result b4 b20 b36 b43 b45 b56 b72 b84 b103 b106


namespace Packed33Bank.L1Data
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def s0 : Replay.Store :=
  C5SharedInput.rootMap (Replay.get Packed33Bank.Shared0.bank) (C5SharedInput.unpackIndex 32 0x1628062a1d15068a028a8245601141e15070a818502857010a0e0a8305408283ffb040a07fe800543fc81fcbc0fc837ca0be503fe01f2877960de41bfd05fe81790279701fe0efe837f40bf813fb00fe0f7e83bf40df835fbe01e41ee5077281b906b9415cb057e01728739419c805fb81390239401ca1cfc1f6583d901d9419fa04fc1b65e0b6408fd01b28759003f43efb06b202b2825941ef802cb81df06df43cca0b7c0e6580df075f41afa057c0665f8699025f402fa1e7c0e7d0532c0cf804ca1c650d3e0632e0a7c0465013e8219071f600641fa5063e811f03e97821f01e9400fa1ba40ba50fdec1f78074a07bd0dde05dee03bc1dbd06de816f0769609bc0da504d2806f07a97c3d781d7a0ea50352035e86a960aa41abd0e528329012970452005287c941e480e4b0d92059280c943a481a4bc15780a4a092500920f1280af61cbc0e250312828900897065e0e12830940848104b00120fe283f140f88378bf82f100f143b8a0dc404bd045ec0b88017a1f3d079e04e2e073c1b3d00e282cf00cf61d3c0d3d0f62814f03b1781b106b14158a02c41cc50662c0988118a00c50fa207a2e093c07450da282d100d16013c1e3d071e818f07517c1a88347a0a3d02a204a280516023c1e450e1e8391030f703220d22829140488388b062202228211400883f0bc1f080f0a1b8505c201c287616043c0d8502c28261006170f42074281a143508150b01420e42832140908107bf0442001e87f7401083e0a0fdd81f703c140e0a1bdc1b05c17b8160a03dd0eee06eec0bb813ba01dd0f6e076ef01820e8281b7435b81a0a050582b700b7439ba09040cddc02083c0a0e0503020502c0408380a0c0502020402f800107fe41ff21bf80bf901fcc3bf009ba0df902fc04fce01f808dd0f7c83be01be61af80af9017c873e033e7813e0037411f200f81f5d87de03de40ef21b780b79c06f03af20d7902bc04bcc02f03cf20e7907ae03aeff0dae05ae80d743ab80cf21a7983570157412ba0a78015dc3cb804f21c79072e032ec18f034ba0a5d012e023cf043c003c871743f7018ba0fb98117021740f721bb80bb9c07703b720db902dc04dcc3d701d7206b90d5c055cf80ae072e4197204b808b9005cc3e701e7207390d9c059ce03381d39069c814e0017609381f9d009c878e038e783e701e74373a1a380a39011cc387018720439041c001ce1fd80fd903ec86f602f6603d81dd906ec817602e77e09d801d901ce87b603b640db30ece0d6c82b6405b01b3b87360336409b208d800d987d601674133a0f58019de07581b5905ac80d607a743ab306ac02ac825641d380d3b805606a743cb20e580659869602a74053a1c9c0c9df052c012c8716418b0093a04598216022743f320f980799c3730013a03990ecc0f8ec1e380e3a1b1d058e06ccf02cc00cc80c743a3835320d1d814702a64123a02981c99c02383c3a0c99024c0f8cc1e300e320b19070e018cfe1d180d19028c81870246402330f0c070c828740438383b830701074103a0a1802198007070643fda0fec07ede1bec0bed060c810600fb43bdb040c06f6817b43fd013db83fa01fa437d20be803e9877a037a40bd209e801e9f0f740774807b40dd03dda1ae982ba00ba439d20ce804e9c11d001d21f6907b40776c0ed00dda1b690d760576f05b401b4875a41ad005da0569825a005a43cd20e681cedc0cd019da1a6905340134c09d811da0c6902340076fc3ed81eda076d0434003487ea60fa807a90dd482ea00ea70ed406d4816a436d816db04d400d487aa406d83adbc1d500d521aa906b60554815b602a81ca904b6832a005b702540f36822a401501cdb03360f9483ca40e5034dbe1b280b290194874a034a414db02940494804a404d83c53871b038a40c520a280229870a030a4085208280029e1fc80fc903e486f202f2603c81dc9063683720172702360436801b43f58139300e407d687b241d900d93fe1ac807ad056480b2073241993026404648032437583e9383d202eb40e9203ac1dad86d202d2406921d480d49e0548094906d6816b026b4035b0f5600a4879241c900c93869203ab4149202480c49821207e241f121b880b89f01c40356876243558155a0d8981620262403121e8802adc1d10395a0cad02560344c3510151208ad00560144f0f960e448322409101112008987c203cb41e120708072dc3610161203090e840d96c16581a12032d02840484fc02103a5a0d2d0f040704814b6092c06090504804b008270e040604810243c581c5b03160404800243fe01fe3c0fe0145a1bf105f801f8808b61c2c0c2d0216877c020b706f802f8827c403e03de30778037886bc415e0005be02f01cf10678813c023c401e30fe607e681f343798179b87dc03dc40ee21b7003cd82dc00dc43ae21dcc0dcde0d7005cd00b8879c019c4139b00e60d3887b3414e01d9b81b3009c4359a1c700c71811c02b34059a08700071fc39983f620fb1066602668233600cc07b10dd882ec00ec70fa607a6836c40e98369b00d80f5883ac416980d63c35601562034d0ea606a68153602b01cb104a680530793707260326832c43498149b01260258802c43898189be044c084d002687e307cc41f1b079803c681cc43660371b82e302cc4071a03301d318763036341a62058c0531e098c018d071887a303a340d1b0d46054680a343918191b8123022340462008c1c3187c303c340e1a1b0c0b0df80c3074341a1a0fd007d10de8c17a007a21dd106e802e8e050c090d00868783027460e0c060d00e882830083787b4070341da206d01ad10568c05a0181a1cd106680206e04d0080d000687fd03fd607f408d1006887d406fd7c1ea00ea21b5105a801a8875460d500bf502a88254005470f2807288194434a014a301280e288314408a007ebc10a03bea00510fc807c8c1be80bea09f500fa0f7ae07901b9105c880e403bd61d9006f506c886bd01647f82bd0264403221e900e910348c352005ea0a9101480e48e0c9004910448802407c461cf40cf5027a81c4023d786c402c44062200f41f7507bac0ee836ea1d1106880288e0910011105ba878403846037406110eba828400847c382018220d7502ba04ba81046081000110ff083f801f870df005f080f843bc002eb0f3a06f08178413c003c3c3dc01cea06750d3a053a809d61c740ee10370831d06b87057001708738419c008eb02700070821d400e83f6bf0fb007b081d841f6836c20b6180d8075840f6a0d601bb5c0ac012c20bb500b00f30c07683b6a0db507300330f02da04da86984036814c20261871807ad418c20eb406b5c08c0356a0861055a0030c3f401f4207a10dd005d0f80e8076841b4205a009a100d0c3d401d4202b503500e5ae0cb40aa1025a80a8022d600b41f350e50832801287822803cd40e6a00a01b3582cd00cd41e421d340d35c0a680e421b210590049ac06403a420d21009a0f1afe09200121071a818d068d43c430710051a808d40c40144380880708418421c340c358208010d4106a00340021e1fc00fc103e087f506f041fab03ea0dea82f5407a8178380f0077043baa0dc005c18270007043d820dd405d5f076004ea807540d8035820ac180b00730419821ed40ed5c0da835aa0ad504600060c3e801e8207410da005a0f01a00ea080b5439a819aa04d58235035040a82094000d5c3ea81eaa07550daa00a0c16a806aa1d550f2006aafc1c800aaa06410d2005208255601541e55072a81950710706200d2a8110410800083052a012a8715418a81703c3b000b0209810f40034086a060a8002810e40832001207022a042a801543f281f2b03ca0dca8220401003e03e0f000b95038086c000e543b2b06ca02ca8265403280603874007a541d2a0d00050181a506a54152a02941c95e0c9409010080878003806060004950500808007007044a004a87c541e280e2b0600020086c5410000003ff).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xce30b698bb0279930c3305354b3262ec61679045c493262f120c330bb94a3261a5a09129864c21c43c9a3e4915c48780c12360b1b0b8d87c6c4082096b0fb5833ac2dd608c713d087a1c3e8e24489f24c780c11361e9b04b585bac140e0a8704a387b1c3f5a086d1224c7cf45d11384984388593410aa1dbb0fdd825ac19d6089b0b8d8ae262f620bb10b688f4227b130a070f638d62644221fac92c4c589415c61e45069c8244c194617629744c2b8c11c61f630b498aa2616a609129944c589411ca1e3904bc4b2262cfa1e829a44c24cc49131eab0b314e22618020d6b041d8350417821dc10b9c4dc261ad20b950b504ec2611ca0bc504894cc261a860aec9184c5f3412253d098b1885fc25a13174b04998312a4a1325b10f414e4263d3a17cb0fe5830cc2c661dab0695886424c133f7106364e8262c9a0c3e9504c7ec4144a174906a4823c258130871138087dac15361e07056385fc45c022ff18b9687eb26fe31f6b138049fc640820bb09df8c20047962099899f8c31b419c60abd0b5e8220a6be30ab504ba8795273e30d430bfa4a7c619ea161e98f8c21b4764209129f78c2cb43f592ef184388589415c61dc505e285fc412261e9b0b7587b1a69e3096b0463493c62cfa15e29c78cdb0451e30c190441883c6430217f29fb8c8ec415da088312d88272a76e316250fed820ec12d60b6b044d8231c1176244115984a5c61726091298b8c7ec4144a1dab0fd5830cc3e660c8b06b9889c264e3092b0441489c611e216c50ed24b1c6100235210f40491c619ea0c5e9c38c79ac2ed6096b0fb58281c158e2b809bd8caf442bc527b18b198212a77630a990b4c85ff4162123b1867182ff46d8235b19b908578a4b630c3304954e6c618da0c9d0f8e886c63cc63eb1968887a0a5d631663046e82aac1866082a9558c35ac16d6161a9158c30cc10e53cb1869085a6259630b2105884d2c62fe208e518308226a516309430af14c2c63ffe0b4b05658bcc62b9a1df49b98c77341725273196888798a76631f6b0bb54acc65c0208e49998c30cc2de60ce89e98c26ac166609f30674494c619c608330f19830cc12660aab111885eac4b2126318619820ca746315e30be18254a646316890ed2488c618da092b05558220c3cba16629c18c31b419c633d10441879743dfa16630af182aac57a30c330ed54cf4619c6092b0595830cc12661dab0f558578c2f86166290e8c338c10661e330619824cc12560aab0bd58220c79a316631668c7e4c2bc534d1846282b64107138d184b582dac16b60cdb1cd04fd46144a1ec505fe831b413321ff30405830cc2c66092b05558572c110629518f318c5462e3a0aec90a8c31b419c6171d0b218578c144a1ec505fe8220c1332092b1a28c30cc3fe524518fe18578a70a30ce30439831cc14e60c33049987ccc3b560b2b0ad58d64267231fb1051282d24129208f09ac8c220c4b2316630f3185f0c63230b130af14864611060bfd0af14ba462c8615e29b48c30cc126609cb0ed582cac58412291853682e542d4215dd053a4924614da1f9d17884a246127a173e9848c200413420ba10f404bc4618ba0b929b88c2b341811271185ac82892762309330f554ac4615c61dcd0ac9834d27a230c3304e54b44661c21eaa9a88c5df42e312511861182bb272231e430f314a4465c2216aa9888c30cc1555211185558f84618660d0a9708c58cc1695361185718780c66413a118fbe82e4a542316150b4a821524423086d1e08c77347ec12c118fb582c6a68230ae30f3585dac12d61f6b050382b1c7f4227a09bf0c29b415ba0cdd06694af862c4a0ae3044d87a6c12d616eb0f9d8281c3d8e08e5043687eb43b9a2a609b70c21c42c4a0a491930823943b9a0abb043685bac1a0d24e18b968592271c30aed1470c21f43d0530e1849982caa41c33e810bf84fd86165a091297b0c21c42c4a0ae3054d832ec3c0e0ac713d085fc43f5a0a490f968239462c31d930489485863ed63e61865d823925cc31fc504894d98667421f6b13d04e98616d61e7a9530c234c1225326184388589415c61f2d05248244c11ca08c71830c25ac3e7520618fb58781a7f431fad0ee68de863e5a091293d0c781c158e2e0104364ce8614da1f0705a3834746b431763056e8238a734309e90f0c4a6863f0a0c9298d0c289419c63981176087a0a6d432fc10f3d49a863f620ce30af1876ac3f560c330f99828ac1ae6097d0b70823c261430d1d04f48fc861632085d0f0c4dc863b962721849985eaa764308c71590c25ac140d33218549833f246430b2d0401829d25a430d1304894d48618da0ce304198d8845581312186368338c2ce62f411b10c30cc157a16bd10404a88614da099d0bce8238a78431ec50b4c4b08673022bc09a10c200468021fb09c10c23143df20bb89810c20043e0215e715e04bf0616d616069be0c2dac107527c184b5879ac1a812bc186368338c4b8216bd1b608b6042bc525c18512831b419c60c830b4182af45d831ed30af14db0618da0ce30b5e8d90255830a2506368338c10661e330b99830cc12661f33049585eac1796294097a0c289418da0ce30b39825cc1ae60c33049987ccc12561dcb0fd58a506730215e30f698b6042d0636418afe82bb24c831fb10fff8227c11e13241849687eb244831fad04368b1062e5a344185e685fc2488308710b12833242d9217f09020c246c1636096b0fb58231c3c0e2b81970087eb267031fb1067185dc42bc52d81851287b4c3f7a1e829cc0c28942da60bfd0b41486062c660d2a9f40c25ac11352e81857687a0417961f330b994aa063c12086c9940c35041a620bb09e40c30042ed60b1b06a0824c4176128818ee285fc26103096b0f354820612560c829f80c2894170a0cf90ed249c061802176b058d82ec42f6209311680c7b441a81350185128256415313901851287b1417fa15989080c28941ab20be89700c589460020ae29300c30042ed617db061d835043db21ed10b9c4d0063d0208f10f19824cc12e530018ee985f4c1225) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xc170fe387c5c152e08010f40820cc14661e33069985ccc18661633049982ccc3e660bf306458792c12560b0b04b9877cc2f56160b05e58225c19b20a25162a85e5c7eca16e91ae28f5543c4a0b250562833143f620c6d067187ffc2bc608f10b3e85fa43d060883040c824a413c20aed04fe85dd27aab0a2506368338c672235651564821a43b4a0aed0bc287e1418fa34210af18220c17a21f930fdc4b156144a0c6d06718231417520bb905e88ed943d7a3565057449e56472a27149dcac793453ca2b1506a048e5618020871053682b8c3f920a29053b87934735217f1044d8326c3d36096b05b585bac12361fdb05038586c3d8e0bb10f9c87eb43e6216c314644bc563eee3b1513f249c56462a3de49d8ac7934562b2c251bd28d692462b087105718585c3c9a2c251ad28246c4082361504b58f6925c2b1e210f404d85611360a9b0f4d825ac3ed616eb048d8281c128e1f070f638b0945c4a0cf6900ac2b8c70e22fe59d6489e826fcb09a90b9c49f961802168f0fbb835043c9a29e49ef2c30042c2e1e4d14f28245c1a8129e58438879ac2ed6096b0fb58246c153627a10bd88cb963c1217f09172cf8442f713ce58f3585dac70e2096b0fb58251c158e2e8913d04fd962c4a0d170fac82c5a4ecb08310f404ed9610021e810519858cc2d66080b1dd84d59610020a250f40820cc14661e330699830cc2c66093305998322c161609730bd58582c67222ac9066c876941772178505e88d0825f4b17330f404de9610e20ae3048d8810412d6089b1ed2c231c759217f09ad2c21c44f42086d0fb58281c2c0e17db04b582dac3db2089b0acd8e2242fe209d10b844b296180208711de285fc411360c9b054d87a6c12d60b6b0fb585bac12361fdb05038251c2c76176b0f8387b1c484a0d4116128b7145c4b0a6d0526821b43f5a2e891912c34f4167a0d1c9e12c7b0c1a392c258f2687b442f6124258600829b415c61fc90414828a43e720d790b618aca2778b39450f26829345b8923c58b51834727b8b0c7d05764b716518a1e969ae2c31b4147a35189ce2c7ccc538b0bcb05764c7163e660bca90e2c338c13961dcb0619824cc125617ab1cc0893c463413cc586368338c157a16bd05414e3163bf20a249462c218419ed30c58b198232c1a193f458ae6820325e8b08f5041f4dd162c2208f093a2c2e3c12be23b105574cd163d661db3061987ccc3b561f2b17f44e51665321e7513888300414da2df9040f85b7c3bbe0b810af687fb4488a08f7043085a5a488b162505718780c2da217b1048d8346c1636171b0f8d825ac16d61f6b067585bac118e0bc70bf58566c10760d870ae3832ec3d0e1f47047288214490a0913065187d8c19ea1f3c9242c5b0c2f9a0b930b0c832e2410b0ae30f0182f3c6a0a0ca3048985b0c2f9a0b930b84828d415f9350585718780c2ec61f63052185b0c107a09130bc9888142e120c11057a87cf2440b0a25067187d34179a0cad0f2f8334c3cfa16fd0641824ac1a560c330b19876ac18d62ac914d08578a5bf308710b1282b8c3c063ed91a3c82f341a1217cd0f04832b46cf23dd91bf487dac2eb60adb0aed832ec170e0ac70be38239411fa091306698cde43c060a03046c4cde618021625053687d6413d23c590b8c834741552088706a085bac15d536798600829b410520a291cd48cf24116223990fed4d1e618020a6d05718e6e43f92082905148e6a411622e990fb58781c158e0bad1ecc825ac3fb631990f9c4e6e618020ae3185c8251c1a8e0b4704b582dac3ed61e6b04638566c10761e0706a082eb413a239990b844c2e615c60cf51d9c85d8c3ec616c3189c4ece614da1e030b518f7641a3a16c305838238c12d60a870f9e4c4e674721f6b0f0382b1c7ec20bac931cc96c42ce53a39853682b8c3c361e3b067d827ec3e0e27010b7a834743dba16dd0fbc85cc42d1a0d2d04898231c12d60a071f4c4f76614da0ae3065185a8c12260d1d0563887663ed61f069f6cc29b42dda1ded0f618f3642ec60ca316b48bd6279b30c0104a38351c12d60b6b0f35820ec1a8209d1180c4bd6618020a6d05718238c54420b9d172c8350413a20cb90fed830ec12d61f6b04638771c52e12e598571879ac2ed6096b0fb58271c158e29709e2cc300410e20ae30f0182f341a1217cd06568244c11fa37e10b8c87d8c155227c104a348e6612d63d99851d89f243d460d7892ccc28242e31399985e0832e4633316c31fb0486662dea168c9f4cc24b417592e998f0d878ec12f20d790f5185cc265330c010438829b44132082905148e6a4181a08b118144826618020a6d1c8c857943bca15ed0ff685a5c4a320861047b4b46669e21dba9a8cc78f415d925199c248c32272330c0104388b3a419462be905e6834243c1220190f6185d8c4b920d4704b582dac3cd6083b06a08c0663d520cb8900ccdfa43ed63b2897f4cab243d0537e9853687c1c55520d1c95f4c29b44f42086d0fb58281c3c361e3b0f8382d1c4e02096b0bb187d8c178e1ec3068e87b746fc21f79069685cc259d30ae319348b5a44f42086d13d487dac140e16070f6182d1c12d60b6b15108231c2b8e297096b4c29b415c617cd04898231c158e096b0fb587f6c128e1f07068e87b0c425132698438829b415c616ed0b5189ea4179a0d090be68782412262aa91bd4c7dac158d27a9857189e8410da1f6b05038ce8412d616c312d4c231c122539a9853b85b442f6233c91be08346a5d531e4d0526833da4d530ac71d948244a55530c01053685dac13d61e3b04dd82d1c67420d410fb187b741a7a0d79048a824e418413b298f038fbc256530ca304894cca619c62609044185ea412560c331c94c7fcc3b5639010af1484a618020871053682b8c2f9a1e09065c87aa4173a0d4105b185dac19461f6b05638244a605327c904b587f6c140e2a8119e449f2614360a3b0b98825e267930c01053687f24145217389ae4c7674184125c98438829b43fb60a0704a3821b411c61e0905ce832e2759317cd1fb04ab26144a) (ReplayFast.packedGroup 6 0x35010af187fc414220d13053e85fc42b1e089b064d85a6c3d3608f504b582dac19d616eb046d8281c2ef61f5b0f63827a412260b2d0bd687eb418ea158d041a8f674148a0b189d51c7ec410e20a250b128338c15c61f450f12824941a4a0c991e11830cc2ce61dab04788578c3fe20d13053e85fc42b1e089b0f4d823d412d616eb0f9d8281c3d8e08e5048982914165a1fad0ac68f67278471625067187acc3c160aab0bc889a8416261e630fec856343c1e0a451c414af0e3f620a25063885b143c2e35c385128338c12220d49054c87fcc10160c330b19832cc3d66092b05d585e443d0639810af1859f414fa15e09461c89f419d130c38fd8821c4144a16250b328b804118e16c70f63825ac19d616eb046d87d6c3d3609e90bf887fc4470608f10b628785c19c62a09048882a643fe6080b0619858cc3d66092b05d585e443d063981047085ef42bc60b190b3e8203a47070ce30b39835cc18661f33049587eac3d0639810bde8578c2cfa0a7d04078563c3fc20b189141c21c43e120cf113818920e3b1a0b8e9c41c28942c4a1f450462823941a1e37f1065d49c0e56063a030f0b4ac0e5c0208c70563825ac3ed6091b0bb58c40c7c063d9c9881c31342c9a2bbc9f01c3004176217b105188b4027407240305c74a80e3ba216311101c343c563a16231088821e248070a250b128f67467fa1f450ee28343c3df227fd958e8588c45ca0aaa99fecc9f418021625053687a0c730217bd0b968f5f4101e0a45047287cec1176096b05b5879ac2bd60b5b05bd82c1c2fd60cdb04f482c6412320aa90b548350410220d1d05188224411ea22909ebec7ec4144a0ce30b3e8578c3b561fab061987ccc17e60d73047882b842f0a0be8993ecf1f444fb0bf905124f1f61656287d1a3ec24cc3f8624889c3ec797415d9287d8671824ac16560c330499876ac3d5639110af14aef618021625057182b4c2fa608650b32835942eca1dd30b568ecf4127e0a5f059f8263c45792abd84958d1443d3122bd84898331c158e0b6b0fb585e6c2ed60d410518822442c912f3d86a0828c43e2216489d9ec300413020d8105c082d04127e2891062f85cfc527b2711069f82b8c167e09131db88231c198e0ac704b582dac3ed6091b0fc3858ec2c8e17db104e85b644f3a33dd19f8857bc16563b11158e4cf767bba0a67146e4f77610021fb105128214418a20a51066b834dc2dae15f90ba18588c563a0aab0b55830cc2c660d0b0485821e43ed20c38946ec7ec4144a0c6d06718587c3d2e1faf061f833bc2bf21743158e82aac2d561eab0619858cc126616730ed58242c2b160b4b063585a2c11e22a090fa8836143b4a163905628578c159a0c9304068227414fa081493cec29b42c620b7904bc82f7413453d9d840087ec4144a0c6d0ae485f2412ae170f0f0782e3c2bf217430f3182aac2d560c330b19859cc121608f10fa8830e2513b0aab1b4887aaa413b1ed10f58858c43db2260116a6822e2563b0a250f7c8588c2cc53d1d95108b4763b8633a09a8ec2c2c2c660a3311264a47610e2162517b087dac16360bb1062482124543b1fad04728341c2dd60aba960ec58942cca32ec920ec212411c9381d8fd8828942e861e63055585aac3d560c330b19824cc2ce60a0b048585a2c11e22a0906c287d4469a21da490f6c2fe4144a09f905b74dbb614da165517b6826741a3932ed86b28b804118e16c704b5833ac123608db0fad85ec413d23b6c97b6c29b410aa16dd0b2a4edb6645a0c0095b6c7634187d336d8600821c43c06246d05e087f042f62091b068d825ac16d6089b05ad8566c19b60d870bf8827a42e120bcd047e82c6248db0c01043888eb42fe2089b0b4d825ac19d6091b046d87d6c779a17b091d6c778415a217b1048d8e3441a3539ad84388231c3d8e096b0b758246c13361e9b0bf88778415a217090f5685ec2595b15e305fe82662495b08710f3585dac12d61f6b048d8281c153617b11972821b2565b085d047e4ccb62f622c1113d04f4b612360b1b1020825ac3ed608c717f24c4b61802164d0bd882ec43f5a08210f988223410a9322d8ee087f043c313c2d8b1282b8c11360c9b04b582dac3e760a07059d823943f5a08d306124ef363b8239a095e6c21c415c6176b1c3887dac1a5a0a9b056389e84461217f090e6c598c15560c3305058342c19b217b89566c300410e229e506a087b446b4a17b1048d8346c12d60b6b044d82f6c107608470bf887b64117217cd0b9c8b5363d5209c29aa6c7ec4144a0ce3068287e7c13a61da49f26c21c42ed61f6b054d82b1c402a17f09926cd484449b08010ad08b1362f421e809a26c2004144a16251652892d42eb2086111ca8e8345e2a328d1f068589c2bee0bf705bb831dc2cae1677197a87d643cee15a10bd087a0458e217331546cc7146b89328d84008f8342c4e15f705fb82ddc18ee16570ad085e845d520cf70f408bfd410661e330b99879f4186609330f99824ac2f560bcb15648d7143d053e0d9dca830025c1b3d111ae24d8363db217389306cc3843d053a0d8600821c416ea2ea917fa820fc19ee29e506a08b0946b4a091b05e6883825feb0c011bda8f6d415ee0d41161288fd612360b1b0f8d825ac3ed616eb05838231c3c0e1f4717124bbd610021fb10419859cc6e8a1e80997ac300410e225750b124b3d6158a15e29a7ac76ec2f761fbb04b587dac19d60b0704638781c2e8e2e249dbac289417a20cc505dc48dd62cfa17e89ebac5eac55912d75966885a0a6aeb08090ed2495d611ca3b710f9d825ac3cd6089b05ed835042fe21ed90554827442e7122758ff885fc278eb08330f1985ccc186609330f99824ac2f560bcb15648e3826f6b0c010438829347b6a0d4110da8d6927b6b0a6d05758f3942dd60b3d069e8221c1a3921b585e685fc411360a9b0f4d825ac3ed616eb05038251c3e0e1ec71712492d62c4a3535047287cec19760abb04b587dac2dd60b07046382d1c1a0e0917171287a5a6a6b0a250f2c89e543bf21fa10ed08785c10ae))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x37bb06a04c41e18020a25168d826b4171e249b0f588906c1a8239ad040783564680f3f1b1e454901e4bf61e591dfd8fcec3cea3fb305718a7947a5a2d1a9dfdc30047e761e75165d8deec1a823fb31f26497ee144a2b7b05078256479163fb3060082b8c7e761e75165d8deec1a82176b13dd8e1c43ed608d3147dc2b1c61f7230913d0483ee3f6216250fa282e946b86238304784adee57762c7b051285894171e229b124d87ac416361f6b065d823942c8a09450f078203c44960d5917a5879d47e352c7b93888fecc7e760c010f3a8b2ec6f760d41114d89eea6f770a610f4749eee10e236bb0b124aeee180208710b128774448363e3b0b5889c447e761e751a5d8b2ec1a8236bb8f3585dac12d61f6b0f9d89e8479770b0904724b2ee2cc21e8e9a5dc58943e8a15c5068782ee466620d0a9f9dc33a45e770ce30b7987bcc13e60c33049982ccc3b560b2b04d585a0c3d061e630b3187e4c63213e3b9fd98c76c74761e75138d4e8ee144a1625121d83564101e0945114d82392487708710b128338c15c6275b0f078892c75b608e50b0482d142f62091b04b58231c122617930af18ccc43b5531db8f9d832ec12d61f6b0f3582c6c5a353adb8b128338c3e8a15c506878ae6c17720c330585824ac155616330b418598c17562cd093adc589415c616d10b2285ec412360d1b058d825ac16d61f6b04638571c197608e51d2d87f145a413a5b8b1282b8c11ca1f450fe28571412260d0f0be68ae6c1866092b055587a0c3cc617bd052182e4a57370ce30685876ac2f722d9b84118578a6b370a25056885c2411c20be10ef08563c101e09851080879f4553717f310c087a0a453716250fa2857144ffa0d0e924dc28941aa216d10f07857e447153f1b9ff58920c7f66271b958d8f8ac62352b1b8438833c453ca281b168dc3004176217b1120d82b441a81311b8600828945ec21f6b0bb582c6c176217b1120d835043da21e0f0afc8a4aa48370a2504988ff2a50370b1b0fb58f8cc4f413feb91958920c18020a2515758b804118e0ac704b587dac1236176b1d758fecc2f620ad10b68835043c1e15f91be54ebae7f660bb09575c28945ad61e0f0afc8cdaa59d70c01057183134579a0d41056885ec4665a091b102085f3412d60d2d12d44cdae171e17431e988798a5ad716250b688591444fa31ab1a358774464d608e5065d87dac16363fb30bd84c9ae2c4a1f450ae28ee2c1a1d346b8b1282b8c7a561eb10fb58246c1a361d9b065d82b1c12d60b6b047282f6c3f8a15c5048987b642f9a38890b844c6ae2c4a0a6d1be587ac412360d1b058d825ac16d61f6b0af582f6c160e083b065d823942b8a1ed90b9c822e414ba0d1d05ca825a4192216a09195cf8ac54553d2b860085dac16360d410f6887ac252572f610fb582c6c61953e2b84388b8043d8e16eb0f4d8ffca545721cb12418ef2c7b3a3fb305128bd843ed60b1b138082ec47f970d0f0f7c8df2e3ba2093111014ef2e7f6623ca95e5c23943c8a091291e5c30045ec21f6b0bb582c6c1a8217b10f688f672439708710f8485fc411360a9b04b587dac12361f3b12418289468961e0f0afc8892c5e9530cb8bd88354447160b8e97a5c589419c60b8f0ba18f1f43cc61683055585aac186616330685876ac121615e30fec8594c3f261e850bdc823942b8a0d0e9125c250c78e6358b0f314d12e144a0bf914254e12e12620d409425cfecc144a0bb11380877441a1e0cc51dc5c2ee41a163111158e48e2e2e863d8b8f31830e46b1716ab0b198242a73170c0106508228414b1218b85128338c3cc6287d0f5587a0c126608930b458769279170a0f1269879d44fe62e01046387b1c12d616eb048d87a6c7f6617b106a88785c4216167313998802c186616d10f058f1cc3c1d210b8fd88289440161ff10b68823c43c1e0b8f0b62824442bf21743054c830e43fe6300b86198782a401708711ff9c5fc43e122483158149fce10e20a250571881cc3e1216c51fd98e1cc18661e0b1139893cc2fe2089b0f4d825ac2dd60a070f63821b43f5a1e1705ba8f0442b1d24f38f0b821c42c4a0ce305ba824442b1e0a9905e68202c10da332d13d0858cc140e0d070568858243ed60bab04b585bac790215e3069d82aec2f260c250472489ce72663c738512857e412860b850fec4e1ce3fe6350104888785a40e72fb31fd9c59343d1d2fb38fd88289419c625331399823c43fe22f610fb582c6c176217b10ee883544796615e313a987fcc18160c3304998782c2e1620b29e59c28943b560bab0619858cc3c160b0b1059cdccc1a1e270117894dcce70420a249399c338c3ce60d730b1987ccc10161fab1a99c9d4c2bc525339b698e4ce3c1e26330b688ccb47c671e1705e682dd42b1d26338438828942c4a2f610fb585dac163627011f0182ec41a1e17f10ee887be4118a089b1e1682e3c1772096b0f42829143c860d0b05038203c1866086d0b3e821ac3e9a0c929b69c28942bf2094305c287f64121616330b558920c3cc524d391418c30c57861e1715a982cac12661ef3146149d4e144a0bfd1e104ad4e3f620871067185a0c3d0639810b7e85ef47afa080f1d518958c18660b730f05828ac15562be3130985fc411360c9b054d85a6c3d36096b05b587dac19d616eb048d8236c140e177b0bb587d6c14f61ec705d885ec413d20d511c898578c4d42097d05d587eac16aa16330f998355410160d731a80823c454120a111d89833d43d1d2f138f07857e41b0a17d89d89c300410da08750fa682a8418120d410f428edb272270ae30689829f41226158f0596823d43f5926138fd88338c3fe208f106b987ccc3f5615e3044982c4c14fa158f047a82f34665a0d510b68828e43c1d2be38fd8828942c4a0ce30ac68f674148a2b1d068788b8c3fe208f106b987ccc3f5615e3058982fe43cc522e38438858942fe2089b0b4d825ac19d60beb046d87cec3eb608e504f48bbc412320b19068982aa412fa0b5504084958e3f6208710b128338c15c616730ff9876ac11e2) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x306f853687c1c168e2faf868e8debe3ec6159d0bb14eebe14da0a9504968215414aa1fad0ece8281c1a3a096b05834c6be3d2a0d4090d7c305c3e9238c512ab4dabe3e9217909357c31b4495e1e830495830cc3e9609cb1ee782bb2495f0c6d191788cbc565e0bab0bd5858cc126608cb0ee58e8ba565f0ce318978578a465f0c6d067187bf414a60aed18628572a525f092d10e74c4be4f9e0c6d06a5830cc3e9609cb1d17c933c15d92a2f855083502645f0c6d0671879743f260aed04e58772c1866093306a585eac6f9d2fcf8f16834326f9f15e313e7c34dc779f0ce30f8982c4c17e923cf8efe8c13a7b9f095d15074b73e14f20925043c4973e131a0bb10b7d825ac123521cf9b33821c4125a27f10698878c459d617f09967c28942df20bb89e67c2894124a0d2512ab4933e12ba0b0c9c67c338c11f22f3b1ba78fd3e409e16e31d274dd3e18da0ce31e478e09c2cfa0b130f3185aac3d5616330499833cc12160b2b041c85a0c19520d5d06744e93e591e0c6c9527c2894649f0c6d05768272c1866092b0b4182fe4484e26569827c29f42bc5204f91878a23a7f1f17ab0af14be3e563a15ee9bc7c331411e1278f867182c4c3e26080c99c7c350c3d39238f8419878cc1866093304958f5d43d05298f84898570c7421218f84198da3c3c652e8f859185fba6d1f0c330499824ac2f562ac90b4148a3e2e821e809e47ccf4467ad2c8f85768995c598e09ca9c47cd1f41655288f86368338c2bc6242706198272c7ece0aed0f318b4445b01230f8636876ac2f560c330499824ac15561dcb14a887a0a7c1f0ce30b7487ff417d216e304be4a83e3cba0b0c9907c28943bf23c0f851282fe43fed340f857687bf42bc5380f855587aac1866093304e5876ac165621f70b414efde117a1fdc95fbc31b43b5617ab0619824cc12561dcb1c704e7de3df2166294fbc2bb43dfa168290fbc31b419c61dfd04fe8578c5b020aec957bc2a8410e932f785368dddc15c53cf784388251c76ee20e0927bc29b415c608e30bb182b7418860b5305d14ddde10860c430bb14edde10e20b470fa387dac2dd61e070f8d87eb418920bb094bbc300410e20a6d05718bd843ed60c1b058d8356c188e0b471e8e82ec42f620a310624858c43f1215d10fd687f04140e160704b582dac16b616db04638336c12260d1904f48badc636f17630fb1856743b852eb7857187c8c1aa61769052c4aade1802081b048d8236c2f6230b7068c87f042ba128b785d185d8a616f0c010ee0857427e6f08710b128236c19b6096b05b58226c1a3608bb0bf88907417612537843885894128a2a37058c8336c16d60d1b0b038e8de550217b0951bc21c414120d090bd8821b440c20b1a921bc29b415c60913059688e9c10060a0318504df5e1042163493ebc58943f9e0a4504374cf5e4cae168291ebc289418da0ce306c182e0c17fe0a6304e98fac243af0a2504e98a1f43d0536d790f6828924daf08010fd8830642fd20d610b744f35e14da1edd0bb44d35e16d60d6a926bc770c2ec538d78b1282b8c3f8a0d5305a987e643f5a2b210b6d4ed5e18da395719abcb55c18d9235786368ca9c5aaf163d061e82bb24aaf32e70b2b4e55e3cc6166305a18944242af3e110fdc4f95e2c4a0b4514534d95e166a1774932bc31b419c630570af1876ac2f560c33049982aac3b96387d0b314c15e18da0ce30f7e87e4c15da3f170b314ee5e1a521e8095cbc2ba4538d339785128338c3fe61dab0af182ff43d8a099894cbc20043f6208510528820e25d2f1e631ac5820e24d2f08010636857243b920bc90be48249c12ae1e0104b68d01c199d30979c848338a412f392906714fc5e622209ca978bc200418da08330af987fcc13960aed045485ca43d020ae91df84e45e3f620ce30b8282b62422f1fb1051287ffc3c5a0a8905c487692542f09430b1c4c85e3f620a2504448c8c2582f0c6d05398e1443e661e5d0ad58598a402f1fff046a857325fcf0c6d0671821cc18e60a730619824cc3e6609cb0595856ac40ce166294f3c338c3ffe15e305898909c121a0883045a878b255cf09210f404cb9e10021fb1042883144156134e786858fd9c10461fb89473c2894114a0cb10bec4fd9e18da0ce304e5876ac4b4d3b678fd087a0256cf08010fd88214414a217d896b3c31b43b5617ab0619824cc15561dcb0f318929c2cc536678fd68ac8411353a67851282d6419d13267867185bcc13e60c330599876ac13561e631ad38598a40cf1f930be18c544110537a786368338c162616431c3e8220a474f0ae3046382f1c5a8d35a784a18b66a4b4f2e9105764e69e18da0aab0b55830cc2c6609cb048582bb416861fd89553c271411e132a786368798c2cc60b430be182bb2494f0b43051182bb2514f17cd05c94c29e19c6092b05558798c2cc60a430fc982e4c2f7a08829193cc71c2b1d3d278b1282b8c19760ac719c382392524f096b0f9d82392424f09130412823925c4f20e10f9d4d89e19c6167306b9830cc3e66092b055587eac79a216829213cb61c19c5382786718224c2e2621b09013c338c18a616531be3c598c5a2216829de3c7a2c3b492bc784388589457c217f10be28db84543925c78fc985a0a738f0c8b0ed24a71e658e0ce298e3c289419c63cc70f3e87e143d06092b06198cb1e3fe61dab1a994f31e3cfa24c69663c96c42d0534c79805876aa498f1e83107885fa2518f08610f0b4c31e140609129063c338c2ce60d73061987ccc15561fab19a3c798c2cc61e4312284b51e19a609129aa3c226c3d36096b0b758281c3d8e3e479ac482b8a5c8f288711c38f8ac4e223f3b0f3a8785c10e20ae305ba87a3c2b1e164d1dc385fc411361e9b04b585bac7b113b87950185cb44fe1338786a28244a470f271114c38fcea5b0f092b055587a0c16261e6294c3c300410e21e75165d8deec1a821e6b0bb5825ac3ed60a07054d82b1c2fe22e011fd98bfc2510f0c0104388589419e224070b3285d945c0208c70563825ac3ed6091b0bb58c41c5976) (ReplayFast.packedGroup 6 0x5de184388589418da0ce33db093d843fa62e01046382b1c3d8e096b0fb585bac1236176b0f4d85ec417620d5137b0972842fde1fe7069182c8c2bc60aed04e58772c186609330f058322c125609730f4182c4c112670e105b79a3867c0616d10bf85c386144a0cf9041c87ae43b4a2a09052b5bd86aec20870a7b0c7ffc11ce6760abb0db904790167618fff88934172d7b618fff97284f74216250fe994d862c9a173eb1b0c28442c9143618b1287ffc15fe1fd32e5085ffaeac30c6d05368338c15c61fff3bd08247418260aff27d082cfc98c20aed04e5830cc12561e830b4187e4c2bc60a7d04df82bd4549e17ff197b82d1c79ee1f6b05e68781c10d94c61b2308cbdc184617feb230c300410e209470fa3825ac2dd61e6b044d87c6c2f620bb105919008417dd4fa18b2682cfaef4363a10fff9ae84b9427ba18b7f825342c7d6ba18512859343c9a72a10b9f58e8610e20ae30fff99a841a9a0b4d0427859fc175a1e070fb593a843dde2701053797a842efe4f410b2e8c1babd430a250afc8e07a9d4316230bbf99004147d66a1a9508349cc682224d048b5aa8611e20cc51f805ca8617f2381ea950c7ffc83826ca10b7f9728618462a4eb650c31b419c653c105768272c3b960c3304998782c1916092b04b987a0c2d0616fd0fc9994842e7e16230677828942c4a0ce305718578c483e0d130b3e857e42f9e1faf052289c043ed60cbb05638ec22ca430a252f1082ec41236096b044d8231c178e5bc12810504862f9a0cf513d05788610e20ce32fe09ef042c461fe70af1939041a2615bf057a8d51c984217f1042483124474e2b210fd6530863f620a250ff885b4411e20a5705b7829fc1a920cf91aff54086649e4f40b010c9c046dad40218b18824c4c4815fc18bd88246c12d6089b046382f1cb7827bc1952793d02b7830a250b1187f9ce9820a56a9e0c31b43cba16830495830cc106655c1061187f9aab830c233ce0597063e860b85041c5e706449a0a56ace0c21c42c4a163105e285fc42c1208e4a0e0d3504c6825ac10f4b5bb062c4a0ae3065d8781c158e08e5153082eb2b5830a6711265ab062f624a4105d85cb063da21dc2a960c300410e217f10f9882b442c3634d706a05d30615f26b00aa60c29b412361f1b04b585bac160e1f4717d75c30614da1e6b0575825ac2dd6094704438beba9e830c6d067182bb4139615cb0619858cc12560cab0b4187e4c2e456341863685ccc431e1f330f2e8a7129a831fff3200984043ed60a9b065d8781c158e17c7244085ec417626a81047390904172d6e418b188f7fa9c830c6d06718348c164615e30576829f44a1209caa520c300410e20d3119ff589067bfe0d40a120c20041802087125409fe04a0820d4105a082b443d0217f110c78212418925480a820c7ffc12626a8104f75fe0618da0ce305718348c2bc60d13048996e0416460aecadc0c200418021fb10438828942c4a0ae30fff8272c3b960bcb0619824cc3e660c8b04b985ccc54121e8105a083504146217f10ff885b443c121609047882394198a08d31f8082eb42cdd6a81867a9c40295030c010438828841a820ad10bf882124189254813a40c863c44995481867182b8c2dfa1f9306698b4842bc548818f8d97c042dd60d3d0fa387d8afe031d93061657c0614da091b0f8d825ac2dd60b070fa383474167a1f62b580c272c3b960c3304998322c125609730f4185a0c2dfa6600ba80c31b43b5617ab0619824cc12561dcb1c3e85a0ae203087111fa8b9bac2030a6d0f3582bac12d616eb04a38221c644a1f62b300c7ec410e20a25067182b8c2bc62a0906898224c12261da50fa28331419a608f10f96889d2c8030b471837834f43ec558018600821c4118e0ac70f63825ac3ed616eb048d85dac3d3617b105d88cffe1a821e311effc2b442fe12dff849585a0a6bff1fb1051282e147e021f430f5c8331410721f51047849bfe3da20c6e9d7fc589418da0ce3047c87814100a0a05135f82bb4139615cb0ee582f2c18661633049987ccc2de61e0b04c58352c12560b0b04b985eac2e661e830b4187e4c483e080105128338c3fce0b6f0bf78578c170a0b130f89829f45f7e1db904188ee5c19d12fbf9edf856e419d20d290aec82054101a0a7e9edfc20043f620a25041c87f6415821e81053f87ea43ea236bf9bc782ee24d7f0c6d0f2e85a0c12560b2b0619824cc3b561eab17478338c144617c30f318a2c42b5d373f840087ec42c4a1fff04288314414a2165106ab85cdc116e16b70edb8580412e20a3714cf8e27c11f2383f0f02820143f6e16d7120f8288c4b3d383f8b12831b42cae3d5f1d6f879742eba1683049582cac186609330685831cc3d563ccf05dc85b5c180a1ff90fdb8335c791e09430f314eb7e2c4a0c6d05768907c139615cb0fdb830cc2c660c050b02821cc3c160b0b0b6b8335c4aae3ccf147387da4659d3d5f8b12831b44b3e1fb70602858142dae0cd7162f82bb4139615cb0619858cc10e60b0b1e6787ee258bf0a250671821a410f20d0b0585830cc2c6608730f05824ac175625570f4185a0c114a1efd18c8820e24b3f38cf1f588598a533f0a250526859343f6e0d370b2b85fe4483e3c8f1c0f8f1f42cc61e830b558b844779d389f8b128338c3ffe3bef0fe98b8043f6e0ac70fb58c87c5c3e241f1e478308c2dc624270b31830cc701e1f4b0b658bf3a5c3f0a250f7c857e42dae2701066b4c87e144a16570bfc8907c582e37ee920fcfd3c19c5381f861187f0c409d301f8512856ac3e660a731bf7c955c3e920c169df7c289418da26af0b41824ac16560c3304998342c3e9616cb04e5831cc15da165d1d378cbbc435e16569977c33d459dd22ef96e78289279df169305d64b3be52de34ef8600831b419c60b0d068685c543eba0a2d0f2987eb440820a790f0385ec42dae1f6b0bdd8f2041042085494b7c7ffc5f9e216f8f8a82c327cdf0d3106a04b9be2f6227a10f048bd8274df0c6d05e182d7419ea3c6f8611824343f6e0a2d1837881843f59)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x87b05bd8231c19b61e7b0ae39524411420aa139a491ca4b6520b1d068e8570c46420c2504898300c10b208750f748e8441aa94729851287be419dd5b298b0f829b44e2250c91b9f85bb4b9927d1105338768c3dd27388ba94c200418021fb105128589419c61e7535a8892b410da27a1047283504140e16070fb587d14cda2096b05b5826ec2f761f07064385a1c188e1e471e4082ec416b616db069d82dec118e15c70ee8834c4194208a1055096f24e6920cef0f7c8588c563a0aab06198342c3f721705052889c44db915bc9853682c741a3a73490f0188c84184a15a306018efdadb937349053387ec4144a0c6d0671833bc3df21623158e82aac3d560c330499859cc14160d0b0fa58272c3b56168b047887ee418f20aed066c87d742e1a0a890b168fc042bc55cc985368fc842c4a0ae304f4876643f8a087504898355449220b7d069a5432618da0a6d0571834742b86165d119082bb4122609cb06898f95c186626570bde8c9c2e6931625053682b8c10aa0a55343887674162a1ee904f487f14531d454986008589414da0ae30b9f833d4d6a224ad043689e8411ca0d4105038581c3ed666d10f4a825ac16d609bb0bdd87c1c188e0bb1042a8295416b616db069d82dec118e15c7045087674d0e20b15068e8570c3dd223211d088244aff13168327888dec412554f89a0908244aef1308710b1285824128a17b10f748246c12d60b5ab9c4c3004144a0a6d06718780cd6e23cf717b087dac2ed60c1b0f0d82c6c1ab617bb0f8385a1c2f620bb10ee8942241b021ded040e91224159e56d10b9e8263c17f20aab0f5582954afa20c33049985c542dc638270fa585b2c2d1621170b86512262ec67089069c85742d1130c330b7e8b7fae113291d30a854226180208710b1282b8c97e24a09148e8fcdc2fe26151044d8326c3d3635470b9f825ac16d616eb0adf87cec140e1edb059d85dec3d8e08e50fd68295c165a0913068998424f6e20d40b084c30042c4a098105a08c4b476da15c50b17826bc3cfa23b116388784466514a098600821c42c4a0ba52ea89bbc414ae173f0bf89e0447c060c49051887e242ba21fad0ee082084140e160717b6825ac16d617690b6d8336c2f3274812f68826bc2c5e21c51b6052fc6180208710bd19cbc4dde217f13c0887c247c060c490ae887eb416821dc10b038a37416d636d7066d824ecafa25ed1068985d12dde30ae3044d87a6c12d616eb050387b1c3f5a086d05968c582e5e30c0104388589415c6291d0bf88226c19361e9b04b582dac2dd61f3b050387b6c1676177b0f63823943f5a0b2d04898344cafa26f311b6b89c04559a7b71855082284d0e16b718600821c42c4a0ce306788a8dc92a26b511256823943e8a66d10bd882ec41aa20ad10b688782410da27a105038581c3ed6096b05b585eec3e0e0b470b6d834ec16f60cdb2fd883504c5a20aa104509a1c42e7e1e97379887ebc187e17432be88831c2dc62a0910c55a1c614da0855052a876741a3a2321066e91742bf630c010512829b43f92090f048b8786413f20c0f04c2878a4eb620acf0bb18290cfb6316392ed8c782cdb630c33041988932eb63241f129888932cb630a2505719d2c419ea08f52c5885cfc107e1f6b065d8781c158e66b104898344c17f257d0b358c21c4144a16250bc982cb4175a0b090472830fc178a0cef0f7c95f4414fa21d6ba58c21c48e6217f1054d9e2c63ed658b1867a823d42e7e083f37988598cafa21eab053e89832de630a250f7c857e419de27010fd751cc6144a16250f84833d411ea173f0f4b820fcb2620d132be887be42bf20cef0fd7901443b8a1e4510b0564c62c4a679105d2918c43ed6176b060d82c6c2f620bb11f01857442c62663185a08a3728c631fb1067182b8c158e17c72fe88244c3e9a0cad0bc98334c2dfa16830495834ac186616330b3985e2c3b56084b0478825542bc616e1053e82752bfa30ae30f0382b1c6f420bacabe8cf23c483d67d18f9e87d8a8fa31f3105d85ef4610e21625057182eb416121e090be682394e5221dc30489826a4178a360caae8c345c3cfa0996a2e8c300412620ca1042c8309293a30c010f358286c1a8209312b4883092bda30c01041087f046dda0d18ab68df144159d66d185718246c1636204104b587dac11a608c7187d58b4618020871053682b8c2f620bb1056885b443c120d41043689e8412620a070fb5825ac3c360c4705a38c1bc113616db069d87d8cd3220cdd2b488778c18496b518438832ec15761f6b0b7582c6c1a0e3a36aea8c300492a22f610fb58306c16366c510bd891c44130215d0a4a8c21c42c120b0919965854610e20ae30bf88f3dc11362be10bb1825ac2bf60a07043685a4c18596a5184389c4443ed66ec10f04994442f617c51851282fe42cc56c518600829b415c6176b058d8311c168e306f06a085ec42ec616ed0f499cb0280a3176b058d82ec47c0616310ad75de463cfa238f112659e4610e216251930996443ed60b1b05d88212411ca08bb055d82dac2dd61dfb0683830b4175965918b1282b8c19760ac710935a64614da61910bb185bb43b85619184388c1bca9821f6b0bd887824dd8176919cfb82892ad230c010bd882ec4948252c12a488228410b1729184388346c16360b6b0fb58336c3c0e0b19068482eb2a9230c01065087cc2892308710b96833d43f5a0a070f03825ac3ed60b7b058d831d43f120bb0a788c5a0c12a63cc9049559c46159a0c92a388c21c42f620d390bb18251c12d653118f358226c7c0617f0be88c2f0c75fe75013a0885b9cc6824c10b288c346c3e360b6b0b758211c3e8e24d6b888c311c168e24d6b088c300410e21f3b045d832ec12d60b6b0fb5879ac11360847058d82d1c2f620bb10bb19cb041a820a310bf885b443b854c11912687e5ae82316253ab08219486c26810bc08c5ec4dec20bb0b408c58943ffe63412ff0859fc3fa65ca10bbf57f8618021625053687ffcbbc2082905148293c3fa62e0105678331c2c460b6b0587858ec1af1) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xae3068e82cf4ca8a175304898231c198e0ac704b582dac3ed6091b0b2385dac7902754585d88f9bc174565458600922043ec6610105d885d1c1a820aa1067587eec14a97e458600829b415c61fff0ef1858fcf88a09c70ae3825ac16d61e6b06a383504f20a6f85068e5f11618020a6d3822834741a7a6f8506a0879acc202096b0eee876ec14a97045859e9e414492217470b2a97e1619d61fbab7c2c300414da1d95069e829543b761fbb04b5833ac16f61ffb0b8d85d1c17621f6306988228413ba08ad053a5561614da0ae30fff85ec412360d1b0b8d87c6c12d60b6b067585bac160e08c70acd8336c3d7615c70fdd87d1c990a1e750b1f922042ea609133c82834743bba0add052a5321615c646052c428244ac90b0a6d24409e414478958858438829b415c61fff2582834243f9a169304c9832fc2ec608e3056e83474173a1f1904179de44172d4b058600829b42e12660524409e4141a3a1ddd056e8295418aa61050be082c52f20b0ac3059e8238ad20b0a6d055182774115a1674b082c29b4186a0a3505c982b0c12c60d1d0eee83152cc0b1fff0b1f5181615c61fff2d02c5d4c9102163ea502c22e459921ed8a902c5894f13217b1048d8346c1636171b04b582dac3ed60ceb0f3582d6c17b60b7b047d85bec3ff60b07046387bac2b360cdb041d87aec108e15c7065d87eec11ca1f452efc889f4e87163f98f3e87a0c41e20818aefcc200418da1fff377c857243b920bc90be48249c12ae170f06278593c169e1e0104b68b91c199d6ef98600829b415c61fff3a1c97ae43efe0cff0473822dc113e1f5f13889b5e43cea5d59212c859bc2c7e0cbf3dbc85c2417c20d410f4a8295410aa17d5050a85bd41a3a0cdd056e85ed410ea08d30456822843d197b798b12829b415c61fcd048982f143db208b90b9c8297413856d798fd8831b415c61fff3f6c859bcd7720913068995f446c4e166d1cd8823c4409e72793adc87f342d2616af05df832fc19720d43043e858a4612d72798400830043ffe1709185382384186608330af985e2cec720cbf0ff082f84172e082f06a08a82418fa0a210f418cd143d020d2b0bc887ca42c6609110bf985ba43fd16bb98b1287ffc2f260bc50fe28813c13de16af0511831a4439975b98b1282b8c3f8a15c5048987b642d2608b8a4dcc29b415c61e03058c8786413262b2caf5cc2894cda21e7505ac891c418da0ce3205c8360c3f0609e30af3856dc3dc623d70f3185ef4155616ab0619858cc1066088b245c879f411ea1ebea45cc28bcdfb20857062296d62817329f13aec8589418da0ae32a9c85f34122617930fe285d4c409e166d1b9f9f444afa21663121387aac701e0c33049995762aa730c6d0b849bb0411c20d132be8859b47362204f1853830cc2f167639371cc23d49c730cf5041f5d8e610021fb10fff821f43d064039069587d8412aa16331c078212c15961e630aea8350c139974398fff85bfccda20cf50b9f5e0e610e20a6d0f0185f341a1273d915968786280731e830f6a89ec41a556fd9840083004e7b217090ef08350414421e810fa0823047b1573d984388589415c617cd06848244c16321fc504f45d76619ea1e3eaaecd96c413961dab05958c084114d69d986368338c13961dab05358e8c415d97ed9851287ffc3efe0cff045b8227c3ebe7f99063682b8c3ffe6759055587aac1866093304e582cac3d061683206c859b410fa0c7d1027832fc105e17930ff08244c3f9a1708a06cc589415c61fff2be88db041a262e610b5759d663cc6166305a19f442b6b30a25055587aac186609330b3985a2c54121da4aeacc7ffc3cea66d10fbf833fc11ce08b7044f87d7c2c7e60592fcc90964197e0bbf04008300414da174304688798c15560c330419971643d020d1d05108bdb42c2a0d40a12cc7ffc16ea0b96ae2cc200418020a6d0fff828542caa0b9d05df823443d020a2106a082f8418416059851287ffcff33175905cb57e663ffe77990ba182efaef330c010fd88289414da1fff0f3182aac2d561eab0619858cc1266167305058342c2f160a4b04e5876ac14d6090b05a582b2c2d16094b0595823c4a5320b1d068e8bdb417ca0bbf040687d342e1217c12f7482c54170a0b550ae654a66144a0c6d067182bb4e8320b85132b8578c2f8664998b168254a8933621905125e2663f6208710512831b43ffe0d51056885b443c120a093c7487dfc19fe08e7045b8313c113e1f5f0b7f859bc177e15f90ba18798c155616ab0f55830cc2c6609330419859cc2ee60a0b068585e2c149609cb0ed5829ac1216158b05a582b2c2c56168b04a582cac11e27ae92df482bb44e227419310cc2e14130a3831100b825f43eaa080cba0cc7ec4144a0c6d067187ffc10723217056c8331414461da5063c8a82419120a890fae835746be2088304a98c13c2ee95be993888289419c61fff2f74822943c4a0b850af182e5c10020c6d0fff82dd42b9a080d0b4e87f942c5a3d8b0f408bbd415b208310bc457ba6144a1fff041c82b64198a1da5150482e5af5d31fff217489c443d0639b116c0821f47e8942e9840089c44afa21e831c138a85c14fa278f0b6082052f1d308010512831b48a9252693534857e4bcd27b69363482b9413ca095f0ba199da63cc629110bfa5eda6144a0c6d067187ffc1b0617830fc187b8c10fe1e630b5587aac2c660933048582d2c15960b2b041c85fd417ea1f250ae685d5419aa1e82af34c28942f7e17430f3187aac12660b2b19f885d642f2d6a6986b7879bc2f5e6c68a934c200418da15c90be48926c171d6c69ba9482894166a75a9047a833d4d0d215f90fd75a1a6144a6ba927d49f6a4afa2373f3e888344cf1626ec0a7d4c7ec419c60d050b8282c7c3b5e1743174b5aea687521faf041f82d0c10fa21b0a1d4c2894fb5317590f4b576a6187e083f1e3e8a382eb530c010b12829b415c66b511256821b44f42292f047283504140e16070fb599b4412d60b6b0f0d826ec2f761f0706238791c79020bb105ad85b6c1a76) (ReplayFast.packedGroup 6 0x66d10bd858436180216250571939d413020ad10bd88246c1a360b1b0f8d825ac16d61f6b0b7587fac3cb60b5b0b6d834ec10f60b7b05838231c2b36083b0ae3832ec3c0e1f47047299b443cea57753bfa8244c82420d3f26fa5dfd62c4a0a6d05718778ccb2a1f23046987d4c3f8a6ec10fb182f342dba0d550b48859d29beb0a6d05718244c1a2617cd05d685c2411c20be10ef087ba49dea0d1d2090878fc18be56f4a77ac2b0c54420b92ab7ac5974d96a16c320908587c144a16250671904843d6a16b50be787ebc107e70f50f3e878a4130a2bf70ae28a3c42bc60bfd04575c3d614da0c25042c82f7479ae1f62afbac29b42d461f630f6e85de2aeeb08010600831b415c615c90ee482f242e1e164f05a7915d4122617cd0b848d66c17821e0f0b61832e28aeb1625053682b8c3bc665950fe29bb042dda336d050782f34464e080ea73ac21c42c4a0ae3334a879d4ecaa67b50ef1996543e4661113528823942da20bc50fe285ec412360d1b058d825ac16d61f6b05ad82f6c18b60cdb041d8361cdd8209e90f6c83424179a49b91bf259ed696aa165d2a1a87744e76a4bb585a79f752e76b63b529dac33d414cd63b5beda90ed619ea0d3ebedac30042c4a6eb51e4085a8c12621f6b06a0832ecc20208e50ae2878fc18be161f051b87a5cfbca08aeb75ac31b4896a51c5068998ad416da0ab719f89aad612560c330419889342f2d62b5be5a90ad619ea0a36be5aca7c448e24cb4b65acd68414d94cb5bb9a9d2d6144a0af904fc856ba896b0ae30b6885ec412360d1b04b582dac17b608c7041d87b64122616c3045c5dcd6ce6a0cf5067759cd619ea2f4506718afdc2bc60d23369a830cc846a1e96a19ac30041a822ab10f985b4d63f620a250b398342cd26a08f10fd48331418f169358fd88289419c616730ec587d2c3b560a6b04788578c198a162d04a985c343bfa0c94ad1ac7d2c18660d4aa51ac200418da0b2906948ba02846b0c6d049587a0c449a087d1ce285ccaa86b0c010b1282b8c1762091b058d825ac3ed61e6b0af5834ec118e0cbb0f0383504122608e50be682eb4172a1eb50b508dc2412d20c24a9eac5bd4154617950f465f75610020a250b12831b419c60ae30ae487724179217c904938255c2e1e164f0f009e3541a1e4f550ee882ec412360b1b04b587dac118e0cbb0489823941a261f45057c833a42de61ef30619824cc1a161dab05958b5d42f7178d58b128f2043ed6175b056d832ec11ca15c504f48283c41f61e16a7aac7ec4144a0af9067485bcc1866167306858dafa96ab0c0105368780c1a3a0b070b8387c1c110e096b05b587dac2dd6091b05438251c2c8e0a9b057585ec417626a813f2ad29041a82093105d199f42ecab1625053685bb4cb2a46c5056185f34872a08e53fca85d8ca982306f04a382ec43ed6096b054d85d6c13b6173b0f038771c175a3e570b5a82df43dd249d0bfcadf09454420b93172c8271c2b8e1dc704b582dac3ed6089b05238346cf02262250bd850e5611760cbb05b587dac2b8e0b4715108f95acb2b08710b1282b8c3bc661910ba982d4c11ca0cbb055d87dac2dd60b1b068385ec43c120bacb34ac300410e21625053682b8c546e6b511256823941a8266d10bd882ec42da21e090450824c41a6227a1043687dac140e1607052d87c1c188e1e4704b582dac16b616db069d8336c962a16ed183785d4c17454b15853682b8c1a3a33a10ad48b47415261f190ef187ba48ba209dd316851456180208710b12829b43ffe1f7f067f8239c116e0c4f044f87d7c4e2245e5047287cec11760cbb04b582dac3ed61e6b0b6d82c1c118e1ebb042382c6c2f7617b105d882b442da21e0906a082a84172e57e50f3a82dd42c7e0cbf042a82954142a0d3d068e55f9614da0ae30fff977943bc62d1d0b768c1bc1aa6398b0b579f7965582224caef2c29b415c60913389285bb4bf4a4d24a2f2c300410e20a250fff956141aa20ad10b68878241412166f37d282c1c2e0e1f070443825ac16d61f6b0b758246c10b608db0edd87e1c128e09c70f6d82cec2ef608070b2382a6c2eb60c7b057582ec41a820aa1252082284126209ef05cb833e4a2ca1e7505ba858fc197e0855052a834f4d2ca08ad061282e8c14ea1fb50bb18766417aa0a43058c91596105e09850f149f6c2d2cb0ae3046987d4c14e95165853682b8cccca16ed273285d4c6f5d4e65a8e282e8c15867024b332c29b415c662650ba982e8ca38a5fa504ee90292c4cb0ae30bb18290c3b861de305499d196144a1fff0ad487c64105e1ee904c2878a48ba216390b7e8242c43021682afd2c7ffce7496fa5853682b8ca98a43c50ef19c4942dda61a50fff94e94e74b0d3d0b1f54e9618021f6304a38351c2e8e1f4704b582dac19d616eb0f3587aec3f761f1b06a082ec415424d24b0d2c300414da16a305518777415ba09dd2952835043cd60d6b04b582dac1236161b23e854a96ba4a1f6b0bad82b6c13b6173b063d87dec180e1dc7205282ec41a36171b05b5833ac3d761fbb269250296180208a122e887ba4ce4a3a1106aa9a412ce4b0ae305499ac943e315b25bc928338ad64b15a9062d8596c16d616eb05dd856ec9a495d2584dd85eec9a4b1fff0b1f9549614aa6525862a87dd4162979258f198863c12661dfd1fc75c49614da0d1d05619c094f84a2a2105c98b964138e15c70ee3825ac16d61f6b044d8291c1a363c813112c2ec494820ba2be12c3004128e1f4704b585bac3cd60a470f8d8350417620d31049882e8ae04b0c01053687ffc60de54c1386085d8c3ed60bb106a085d1c3b8e0aa106758924417261fbb29e2c267418aa163ea1e2c30042c4a0ae30fff947143f8a17530b57858fcc2020d4105109271658e217a105cb5471614da0ae3048991b14118e0ac70b76825ac3ed61f87168e51b1618020ae304898231c198e0ac704b582dac3ed6091b0b2385dac790275451837553163ffe1e753f22858fc14da0ae337a2834f4ca8a17530eee8244c5a320a54b7a2c300414da))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x162505719bf743d0a0ba50b0482c242c8a094505a282424ef1217b1048d8346c1636171b0f8d825ac16d61f6b067585bac3cd616db05ed828ec160e08c70f75879ec108e1e070fdd87d1c2db209130bc9980f4bd7a0d590bac8345abd7b0c010512829b43ffe673d0f3a9254411ce08b7044f859bc172e4259065f9c1742c2a0a1506a082efc1a3a1dc30f4a9b2d410060a550b7f8db5c15ba1edd0ba187e641af2503d0b57827bc3cc608c52dac59cf6d67a493d0fff9c4f4113d6b3d851282b8c3ffe0cff0517835bc92a20bad057a82d4c3d7e48810f3e82ffc10fe15f90ec688f5a927b513d389ec33d492a1513d8600829b43ffe1f7f045b8313c3ebe082f0b379f0f491021f23068e82cf411c60c5d052e83154184231aebe1ec289418da1fff0b7f857e4a07a6759102787aac2cda09332be882cac5911503d8fff97172c07b1fff0b1f82cb417595fdd98db829b2dfbb750d39ce8303484ba7bdd23eecadb42e7d7bdd8438858949bba1e090bd88246c1636096b0fb58231c197648dca6eec33d42c4a6b51043682394140e096b04639c37293bb0c010438858943cea6b5114f282394cda217b105d882b442da21e0906a089e8410da0aa1045087dac140e160704dd85eec3e0e0c4704b582dac16b616db069d82dec118e765ca46ec2394e1bb0c0104389a9742f620bb1056885b443c12565d219a82a8411426b5cbdaec7f9c3b1a0d66b5aec29b4eaba0cf513d087dac137617bb2eaec295410aa1d9d058a5d57615ea27a1043687dac140e160704dd85eec3e0e0c4704b582dac16b616db069d82dececbb15c739a4559762c4a0ae31e4082f143ed64f88b52ec33d4cda14a5d8aff876342f7d525d8fdb876341a6d425d8fff85bfcb8bb1d8d05df5b176152a168ca62ec79f43dc233450bc859176ff120ce2a22ec231cb002096b06989217612360bb0b82ecdbb41a69505d86368338c1b060b83043157e7618da0ce304e5876ac14d60aed0af187bf412a669d9069185fbae73b0c010b12829b415c61fff326687dfc19fe08e7045b8313c113e1f5f13889a0b4ea5a4fed340e9a274993a1de3045187d8c2ec6159d068e984442dba08e5046994a741a820d3112e754a761ad608eb05b5833ac3df60afb10cc5327614da6f0d320e87d8c2ec6159d2f8e83472d13b0c0104a387d1c12d616eb0f3587c6c65015f1d853682b8cd96a1f63054985b0c3dba16dd066e98c7412d6091b2a8e9f912c63b0c010f35823ec2df60d410b7a834c43d19551d8600821c42c4a17b105d8828241a620b3106a0879ac1ad6176b0475825ac16d61f6b06758216c11b61f3b0f6d82cec3df6175b057d856a411ca16f50f8c830942d1a1ee90f5a82162c83b0a6d05519f094a0da0d1cb40ec2c1c3e0e088704b587dac2dd6091b054d82bacd5814fed8600829b43ffe55ad37869e5b42dda71ed04a38351c2e8e1f4704b582dac19d616eb0f3587aec3f761f1b06a082ec41542163f069e95492e3db0a25053682b8c3ffe6cb5052182a4c2d86166f0b1f834f43ec616a304ee8777413de0cf93a768346c2e360b6b067587aec3f765524ba76c300410e217b105d883544141243350450983b43cea6f84b076c5894c6da0a550edd82eec2f76096b05b587dac16b616db069d8316c19b60cbb3a3282392c6db656d04b5821ec16f61ffb045687dd41aaa1674b2b6c5aec3b766524bcb6c300410e20a25053682b8c3ffe406d283683474160e17070443825ac16d616eb048d8216c11b61647057585ec417620d4106a885b44141209310b3782e8c13de0cf905cb85d8c14860a930ad487c648ac9506d85619fe542ec5406d8600829b43ffe094706a385d1cf84a096b05b5833aca98270c105838571c3f760bb106a08347449220aa1056194f14172555ad86008589415c61fff0ef19eab4128e0b4704b587dac3cd60b07065d8350411ca0a210fe285abca98a49c4bd56d74b418021625053682b8c3ffe4b2d0bd882ec42da2163f3f9682cf43ec608e30ba98328c18ba08e5219a832ec15421f6b0bdd83152fe5b1625053682b8c1a3a0b0704b587cec3f0e08e50ee185d4c2ec54b2d8b1282b8c163654c10fb585d4c7cc15d2d8fff87c8ce74a1f62ba96c300410e216250f0485ec412360b1b0f8d825ac3ed616eb0f35823ec2df60b0705238231c19761f4706a082394d59a0a6d057187ffc1a624c2d048994f541a3a79050b1f530b614da0ae30ba98234ca9821f630b6e82632d05b1625053682b8c15a217b1048d8346c16361f1b04b582dac3ed616eb047d85bec160e0a47046387bac2b360cbb0fa382394bd9a7ecd0b849c7342d2609130ba98234ca9821f630b6e88662e39b0a6d04719b2d4a99a0d1cbf66c7ffced995ecd8fff9ab342e1276cd85f087784197e0b97041790964ef216acd857187ffcb40a0ae30fff8244c2d261763365a82e8cc90a163eaa66c2e746b9164cd86008589414da0ae33c86879d48c9a0981056885ec412360d1b058d87c6c12d60b6b0fb585bac3fd6087b05bd82c1c118e159b041d8571c19761f4704729dfd4122617cd277a85c241a3a0be10b2e89c44aeea4121051b8317c14ce1e3f069f8587c107e1e973cc6889328c9b162505719d954a71a1de332ca87c8cc2226a51047285b443f8a08d30bd88246c1a360b1b0f8d825ac16d61f6b0b7582d6c17b608c7062d8336c10760d8704238781cdd821f4704f492814179a78391b089ef42a71b0a252cc685d64f6197d8d86368338c1a161dab0535831e42bc60d5d04a95e63678ea0c6cacc6c300414da1e03214683474160e17070f838221c19ea096b05b587dac2dd6091b05438251c2c8e0a9b057585ec4fcaa0bb0a146c5974976a7b0d123890ed4856a75d914f8823d4a76a0c6d112685ccc471e1f3305e582bb410fa4e38af86c2ca418716f0d85718244ca38a0ac7225a87dac79017b0d867a87a5ab61b0a250452835243f620ce3047885c143fde0a9f0ed7928d42fb1750d8512948148a2a0b5930865e4362c4a6b51334a8239415a2) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xaed06918578c2e26089316c08220c3d3a1ffd045a87cd413ea090cbc69c2894118a0ba919675234e10021da11db35434e10020bcb0f99876843f422fa4b7a9c29b415c616a306518347415860912bda9c7ec42c3e0a370533823c2e6a717970f0b8d712c6a71d8d0bc685bdafaa70d67065385a9c2e86162306315554e2e663090b2a9c24f417fd4553843087fdaf2a7093d0bef5654e127a0a56b4a9c28943d1e0a37053387a5c3f5e0cef0457827e4118a0ba91a8e831e2cca708710b128f3dc5ec21f6b0bb58306c16361e470bd882ec4dd260c01043882b8cbaa267930f188f80c2c620c490ae887eb43b82160705b5824ecaf261de30f499b2d41745579394bb85d12cf270871377885fc2f7270a25270990a4c3cea2f610fb585dac18360b1b0bd882ec42e7e09d322c989c4483254593843885894174a08490f4b85fc416ea2be1041f5064e10e216253b499ba4e11ca291d17135da4e10e247dd0f1f8317c1a7e0a3705339bbc42fe278110f849a44a852768930b9f5f24e10e216250be2857142fe2089b04b58246c2f62678305d85a24e144a09d3051b834fc44fa1e8f051282d64f6256f1386718798c2cc63b5704a191c4e3f8635b0bd89c587c8fba0c5f04389c44c3c7e0a67047a8d51c5ec217f10fb587c2468220c1b058d9e0442f6269139f01998c42ba17113861f878fc107e3c7d2ed487a0cdc270a7d2be85384e10021fb105129738c19020a8104288314414a216510bb882adc2b6e0a7104b887edc13a66de3060b9e04cefc60d36bc09c79d416ea2f610f1b87dac2ed60b1b0bdd87c1c3c8e17b12f6182ec2efc70a250bac94974fbc63bef1e3e85aac73622d810f41858cc10fa30b0bef1d4974bbc7381f0b315b78e10e20a250b1282b8c154a16a5170f857e43df21f6b066b85b5c15361f9b065d82b1c5ec217f10f3a82bd4182e16310ee2878dc11ca0a450f2287d5c12264c5d0f9698d82b9c70a2506368338cdac60d8305c185e0c17fe09d3043f8300419ea2f610fb5876342ed60b1b04dd85eec3e0e1e470fd185ec417625ec30555877448c860c33041087d2c10aa171505865b58e19ea2f610fb585dac3c360b1b04dd85eec3e0e1e470bd882ec41aa25ec306008289414da464305a0877043f821ed104108db5c5eda36ed042a8a4bc1a3a171526c182c744e2240633f118274c2bfe0ccf0ff385f7c14ae486395649c18e2f5650638499878cc4499406385129be8c13a677a2b7d1c56fc16ea0a56bbd1c21c415c658432fc189a5cfe4667830f8483124523a1e852ec1825ac10f608c706aa912442dfa60a3275197a8c3cce086f04cb95a8c3b1a381d06898c31c195d5ea385ba87f1c85454ea38f9f82dd42b2d56a385128338c8546086f25218265c3b1a1e632dac8b59c59e942a38fd882dd42e2e1d8d106385d0c563a3c7d047885aac11060ccd0b1987d541696080cb051c7c5c16ea0aeebf91c5894dec2089b3778825ac7e6e54430f8c87cec140e08e5043687eb43e8a2ef10fa6828b41a26412334ec830cc13160d4b04958220caba20b750f9f9290c102a1d8d04065048eb0462656bf11c5894a38658432fc189a5ce0466f61044d85a6cdde2096b06759510c3e760a070fad827a411ca1fad397887d145de20a2d06899a08cb0471d8d13a25a08e2d0625b134ec5c08e10020871063699e0c18921f89148e9760c12d6087b05bd8355418ea16fd0b418863c12560b2b0619824cc1396082b0f5582bb4b3860a2324e18598cf6ba1e80ace1c5bbcd3871d8d1e3e5270e14461669046e5470e2bfe0ccf0ff385f7c91855ec38600821c4525e35470bf89e0441892084905188a4743f5a0d4105038581c3b8208211508825ac16d636ed042a8768c3cf61e351588856d4474d48c38600829b42b7e464304c0877043f821ed1041082dbc5eda36ed149783474163a0a5705129650cdec26ef11f9b9510c3e3209af0b1787b843cfa1e2910e28261471e159438438858943e621da33a409de4418920849148e85bf42c5e5d8306a2825ac474d46438600829b41a820aa12eae5290e3e7e174304375490e144a0af90bf75090e67e215ef252e82cac2c463488ba21d4c4410e154438438858942c6215c51a585610e10020c6d05728279412be17af0ba187634ced15f838bdf8cfc43cde4a5d0ba189cc2cf070c01043885fc411360c9b04b582dac1036161b0ae8826043e615d838afd8281c9d054d83851287e7c163e09d30ec693ea2f307086911775660e3f620a250671834143e0a1f9f044b8247c139e09d32b4153a0e175a7f01057155a0e3dc263f8b341c21c4144a0ce3067887fc4a8fa16d30f698274c194a1ea5333e97c0c3f6e1f9f05ff857fc199e1fe70bef8578c2f5609330f199e702c107162524a899b4411c95f03ab3e833d4c5fa1e3f37019940c18be1e8f069f8338c2c3e0a670af185eac12661e332e81c89343d2d6d038ed5830cc3d6617910fe35940e10020c810540856dc67020cd70ed585eac186609330f058772cd0056e038b6885ec412360d1b058d87c6cf7fa096b05b587dac2dd61feb05ad82f6c10f60b7b04638316c10760d870423832ec3c0e1f473afe5a00e10e20c6d05368ad9c532e0a43054e82bb42cba0d1d3dfe85ec415a216093b2a5eff612360d1b058d87c6c12d60b6b0fb585bac118e15c70f0387d1cadf975fd86008589415c61e030b2285b0c3d8608e537608244c179a0cad3adc9dfd411fa09e904c09ef42adfb0a6d05719b2d42ec60d1d20be8a884965a3e57048958bf6180208710b1282b8c160e17070f838221cd03a096b05b587dac2dd6091b042d8236c3e760a0704a387b6c167616470bad82bac2f620bb1056885b443c121609050483504ecaa0bad376082394126208a10469893dc152616b522e887ba42b521f18a4bec2adc19ae29971a638ce0282fb08710b1282b8c16120b45154482eb2acfb49513c86599f63ffe1f7f067f8239c116e0c4f044f87d7c559217ab0499878cccec16c7da4a89e43493ba173eaa3ec21c4144a) (ReplayFast.packedGroup 6 0x1da50ae8836142f0a2c1d0b675c7ae144a1e2f058b824bc135e0aaf0ba182b141a461d8d043182aacb6b20c3306c29b4d295d70c010438829b43c060c031cc5835043e621fc10ee085cb43f120c59052c87ba42fba1f19053a823d411f960ebac159f9acbed57f6bb470821c2bed71fb104388289418da0ce330b59c5ac73020bfd0f62824ac186609cb041597e7415da08530b16823c43fe217f11f018574416822c71044a829a411b9716b84d79d9ac155d616b844c999acbcd57e6ba92e8dcfabcd7566b0acb8295cecd71d8d2be8559ae5412526ab335c28943e1209c50b1694b04bf3a68891cc5549ae3f62752b0478509ae10021fb10b12829b41ac20b610bb0828041ae24cab045398aaca35608650b3285d943fa617d3170087f9c118e0cc70563825ac16d61f6b048d876ec2c361edb0bb587c1c2f620bb13ad583474163a78aabad5c30041806398b06a087cc410427b5d149e833d45ed951aba95587f1cbd5653b5355557aae144a16250fac87c9c18fa092919a28931c114a1790b555d9a0cf726630b053354aaea9560a66b155c24b488ba2e0129da8873ad9577c933329532ae730225b119cb552ae19ea630b0ff39e2aef6ba57d0ac55c2b8c4e022c090b6887dac665a0ac711845fcae18da0c8b0f45830cc166609cb0b958a7da8e5716730f39830cc2c66092b046585a0cc6570ce30fc98294c3e195d2bb9e582002da5715c90ee4833a2ea57080106369d8ac15da1efd0f1185a0c431e092b3615830cc19c2082b0f4082254124208dcbb15c7ec4144a0ce304e58572c186616330f598322c125616b30b4198f2c2ca63574b615c24ac3e560c330f9982acc3b6663cabc15c23d46a8d582b8636859cc12e60c330499824ac3b9629f6bfe5c7bf43c464f10b7e5c7ec4144a31211cc087b1411e22a090495858b4122224c8b9e5c237459622096b1e5c20042f2216210b885772e10021fb1064082a0410a20c510528859441aae1fd70b008340414e209713b658595c3d427f4b05c6834daed977acb0f509fd2acd970a25056287ee2f59762cb292e828dcbfe60cf51eda54b2e2e860862b165d752ca4b942cb843882b8c15361e07056385fc446120bacb265c25ac128d44cb86369032c2fb158cb8512831f42e52098512635432e144a0b593fa55032e153a0838bfa5c28942c4a734b0b2b9ad2c96961fd30fdb85fe4603e5de2b5a5d892c14494b4b9c629712ae6970a253aa59712c17f21fb72ea5c28dcda970cf531855352e584a384abaa5c28942c4a0c6d056987f4c5c02373f0fdb8231c158e1ec70b3682fe412d61f6b0b758813c703e091b0f4d8809c2cc6781105558855c2dad524b858d82ec2c4971ea53c055092e10e2457305715712e856a744ab625c5fc414620d40ba25d112c1a6d544b8eca83502c8975ff331855112e144a1625063687ffce016480b3ed99f62c2da609d3156487edc175617ab0f02858cc126608cb0f658772c15da165d3cc59accc16ba2fcebec5c7a84b316528b051b5362e19c61fff05868243410a61e2cbcc5dcccc1619598b8b12831b43c0a0a051b9f87edc19ae17430f3182aac2d560c330b198272c12160b4b0565858ac15da4499041c54a2e18da630b0fdb93c2c15da490b04e58572c3b960c330b19824cc12560aab05c58232c3d9617ab0f318598c192a1fc314f353c2e2cba5a0b06198342c3e9616cb0fff8308cd6660d0d1a77878b2c617087111fa8d3d4d5e617b105d887dac15361e0713d087eb43c120c490bf85242e18da0aed04e5830cc13160d4b066582aac3ffe241f0f31825d43c86081517985682e18da08f30b7982aac3cc616630ba185d743cba3a672999832a2e81709950aca9902e1a3a1e1506a05e02e144a15a520058ab22901747f30b125c02e18da166d058e9dfca80171dab11588955abfe70c010530859841a8177f38b1287a84f7e647f38f649f6caf7e70c6d30f985b5ca0e609cb0ee5830cc12660d4b055585eac559269f3064e828dc3cc64f732db987edad3e716251cf887edc180a5872b0f9c589415720a3734b987edcb6e64f73397987814f8e662f30fb59abce3e0e0b4725e95cbce2cae0861229958bce3c0e27a10fd687d34145a1df536d98352c169673730619858cc3c6e1d8b0fa5834ac10fa090d044187a0c3e6a0c94a7b9c29b417ca17e517b6878dce6e60d1cadb9c589469ea1e053ed95cdce10e20ae3058387c1c12d61f6b050382a6c158e27a10fd6915ce179a1dcd1bd085fc2d2e70a250fff8274c563a1623055585aac18661633068587d2c2d960b4b0fdc83434161a39f10562878b42e6a39b0b139c24a418fa1e9cbe39c28942c4a09d3156487edc3b561e0506198352cb0e71df50bfa87d3414863660a839c28942c4a16d725d98274c2b4a2ac90fdb876ac180a0c3304398955cd5660a36a5d9c589491661e65051b926ccfb67165704308305adb670a6d068e9374c5eda0a5505f285c543bea5a350486526ce18da6ab30fdb8350cc3a616ab0b1982d2c73e20bf50b4e87d347b1627a11bf88335ad5670c010438829b447ea34f51eda85ec41762163104988350415a208210bf88bdb4153621d9068e522ce2c4a0c1704308595c146e080533418f3dc5ec27b930fb58d3d43e0e1625060292f4ad6671f1510b79ccce17863c6ea999c262c1a960ccb04958220c2d061e7d0b3e8805c102a1df4a299c2894b4660b4904a48305ca2657133a6e982952a2671fc73319584ce2cfa0818a099c34743c2a31aeaf19c31b410d21f690576958ce11861638b319c225c3b421fa11a10568ce182e17970400876843f421fc7044b87c5c3d0250d30be8820cc14661e330699830cc2c6609330599821cc191617cb049582c2c11961e2b0bd58582c15622ac905a885d4468420cd9376952f4e14da4dd332008238c14aa16550eee831741a394dd39912829b2eba70a2506368338c16460d2305768578c165208c305c2858e2c3a70c6d0b318798c18463308b769c289418da0ce31dba9e34c198a08690fb487ee43b4a))))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x29c6a953c20043f620a250b12831b484d6631b2ee5928ec14ca54870ff89b51cd84e398105fe87b146242092b069585cac11e20c330b1982ccc2be60a0b06858272c2f66090b0f459c89c15da5e270ed283224995620970574857a418fa7ec705d48e45c2b5e2f17226587f64118628f1066083342bc4f1f17069187ec4144a645d06c487a24995666cb05748261419b172278fd887c5c12460c69322e83624412d6c278fd882894b28e3f650478857a4138a54c73f959fb1c2e2e0985190b8769415121e290f8b8200418da71c7061985bcc17e60a2b04958e99c2d061e830490821a43cfa0aed0ae58772c17961633049987ccc3c561df30b9988a3c7c1d71c786368272c15da09233ec65fb1e18020ae30b6885ec412360d1b04b582dac17b608c70bf58566c10761ed9048985ce42f9a332d0b84823d417820c10aa63c2b8c18fa1e830495834ac186616330af985fcc2dd258cb0b8b85b442f62091b068d825ac16d60bdb04638566c10761ed9048985ce42f9a16290b84823843fd16d478fd8828949d0e59471504823c4138a4146aca3c59ccb0560c33058e824ac8f0e1e82a0a3c2894ef0e582b3f959d7ec3b4a58470691820043f62755b0f7e85a0c431e645d049587cac1b121e89061987ccc1a161db3063c85e442cd2228eac23c28942c4a092f21fd87d6411ea0bcd0f678ccb4130a16d10ad75de1e163a47873b0387a0a8f0f0ae30bde831f410fa5e07047a82f34546e086d13d08ccb4140e16070fb582b442da2096b05b5826ec188e08c70f3d8571c12260d3505c983454c61615c2a743c7ec4144a39810f628c4841256172b0f958a82411e20c33059987ccc122215f30f45876cce60e1da4aa43c2004144a73bb267d9981cac0e43071cc08c4846a42092b0b9587cac54120c33059987ccc2be61e8b0ed987694e60e1e1116265cc1e995617910ef482ba2860f087105129d81c3d060c7d043e9781c11ea35470bf887c242e5a20410bd8835448e761749246d9a2eabc0f16250fe787d64195d7607b6d8824aaac0f42bb05125981e3f620a252c158a824a40e09c53cdd823c2a40f08710636997ecebf61f090bf88226cf056096b048d8281c17621dd121fd9801c2d061efd2aad5801e19c6092b0595830cc12660a0b068597e743d560a2d042987eb4cd960cf5066c85cfca5960c3ea1fdc5894125e0aef0fac9de443d9d75fb8fd8956ec11e165fb8fd8831b419c639810495830cc1a1609cb2fce82bb4145a08532b7d87c24bb7608f0ab7dc21c42fe242cb044d87dac12d60b1b050382ec43f5a1dd1067a833bc18d20c78a67ddb9ecb05664faaa7dc228455ed64fb8fd88289418da1f17052b82b1410464b7b1cc082ff41256645d061982acc1a1609cb041582bb418d20c790f44974aa96f708711fb2857a4aaf61e832ae8823d46a8e17f10f84979aaaaf70c6d0495830cc3d2e0d0b04e597e7419ea0aed051689fc410d21dd1063c5b9ee10020a250636859b43e2e0ac5243d8fd9418fa1e8311c7824a412560d2b0595830cc2c6609330af985fcc3de616e90ff48e99c2e822ae6a43dce60417fa092b0595830cc12660a0b0f5587c5c14ae082304319da44c8ba0b43066c8583469cd73bbb6a587a5c9d76755b0f7e9d202bb771fb106389e6ec649a55bb86369d8aca9b629f6bcddc28942c4a0ce3056287b142ca6092f0b4187d64d8560ae10f6753aee144a0b1d294d85ec417620d510ee89ecec3e12473b0ba49f2ec85771ec52c9d5f2ee91b668bb1cc0824ac19de0c3306918282c1a160cd933655a2ee2c4a54db0f41821f418fa4f3b0fac832bcae761e2ea79dc7f3c2d9e573b847a8d0447c05473bb4ed87ec2f6770871057185fc411360a9b0f4d825ac3ed616eb05038ce843d8e09130b4985b0c175a092d33c1564ee144a1625067187894158a1653049785a0c3eb2092b069587b3c18661633063e824a42be617f3136b528ee3f620a25067199a0cf7266d4b2f2d87a5cf5b60b1d294d85ec41aa2503b06928594c138a7b5b36ad540ee3f6208710512858949bb60c710ba49536c91b60c0d0f419be6c10fa0c7d38ed85fc42f8a6653047a821bc4fae29273a215376e3f62087106069be6ce3b617f10f849a76e11e249dba831825cae3b70ae3044d82a6c3d36096b0fb585bac3e760a0719d087b1ccab60912bd6dc7ec4144a582b150490b6c11e209c52e6d50b6e3f620c713a955736e3f6208f10b169ff2ceab554db8fd8828942e566c2b059982024778d48db8512831b41b0a1da5054587a2c2c660b33048585cac3d06089d0b8e858e2f6b70a25067187d14158a1653332985a0c11ea6c2b0b7082bbadab71683131c823c2eab70c6d2aadd856c15d9655b8b1282b8c2d261e930b6182eb411ca092d3e495856e1796415b8f9985ccc44995e5b85128226473020bfd0f628c4841256172b061982ccc156615f304e5820ac3d161fb1063683034df360aed0f119ff2c2c5a08f1382d87c5c18d25d2ab82dc289454121da5067785e1418d22b96b7cdc31b42cda0b1d294d85ec417620d510ee89066c125e0d2321cd830ccb335439b84388282c1a1666cb066c82764cf0608493329833d4115d599b849587a0c10fa0caf047a98c2c115d419b85128e60417fa1ec518908d48412560d2b0619858cc14160d0b04859fc6ae5370ba9063c54a6e10e20a6d05718246c16361f1b04b587dac2dd6089b05838231c3c0e1f470bf8834741226172d1e779b2d2fe37224d0fd88565c3e2e0d232788858b411e24b1b066c82ea42f714b1b85128bc5c1b0a5632b18dc20043f6216250636829b410ca16650bb287f4c2fa62e0104638331c158e16c70f639117412d60b6b0fb5833ac2dd6081b048d8236c130e161b0f6d85dec2ed61f070fad87a6c2f620bb106a887744fed660eb0b3682c741a3a4aeb2ff5829442ca2701b8b008340414e20971292e9fd2abfd70a2538f58e6043d8a3121049582cac2e560c33049982ccc13961eab0f45937ac2b2e0a570ec69874a9bd70a2537e58a8243fe2) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8cb0f658798c563a558f0638830c49b15558f98b88311413b20bd92c215663e711e3980b4c7d623c152d498fab4782a5ae31f78d737fb5463e19c60a4b0b25830cc2c66092b05d598a3aed1f3c7d0f4155a3eb11e468eb347c21843eed468f862f833d43d42508f0fb585eecd5e67c8eb147c5a0c479e1e82be47de54c10c278d70fbb5323e119a1e4322478b4242be9448f853e8233415a9588f843087ddc2c9a0c5eb847c9aa415c5508f8f038fbc4ee1d408f854d9695afe1f176b1c3887dac165a770fb02b8bd82ae1f1ec93387cf6d4c895470f8b1287a8410c21f770f64833d483ad530f868885ff41969430f8b128781491a61e26b687c7dac2f76750f8f509abcaaa1f224d0b0b5943e10026d2b06365e43e4c62092aac87cdea45c01690f843e9b84a921f5b250fde88e3aa21f238f053e8338c3c66798d10c7824cc3dfa3f8eab07c7a0c10fa0a7d1a075e83ecd067b92ad07c20043f620a250fff85c043e02088104b08358416c217610fb087dc4184e0d270ad387e9c2ece08e70b738779c140209010b3882d64d7ed6ff7b3419a24a9fef36af05125dfde18da0ce30b3685c743ffa1f9304315afde2c4a1ea12b9b90fdc3d927076a1fbdd7dc3f8e08610533859342c4d75f785129e7dc2b4a6d0315645e7de144a1625247b835945c021fd3046382b1c3d8e1fe704b587dac2dd60bf9048d87a6ce0ee0a25391b82ec4f0220aab0f5587744f6ba16a70619824cc3f8e49571c0f8342c13660c79069285e4291ef53b522bb8299cbeee1fe731859c1dabeef0a250bd182fe4aaee7b5d2dbb59dde2f5215fd155e85a0ab6ef162524ab95f44c0ee24270f93830cc3eb21ff304e58229c6d821e98aabbd41dccaef78d70b13515de2c4a0c6d0671823e490ee0aed04e58772c18660933049582aac2f561e830b41961dc3fce241f2e3b8578c3f261fc704308589c140a41570653571de19c60b130431858942f1a162704028588c2d4d58778b1287814e0ed4877b7db9c1de2c4e5077843087f1ac0ef0a250fc2984cc2cfa2a9ab7dbc589411621e050402828143fce16a70653821a414460ce30fff9fadc186616f304c587e2c19960a2b049582aac74ce1e83043194b2c3c520b13060a827342daa097cbf5bc28941a161dab285b8250c10c616ab0f55826ac2c66093305998562c169609b30595822cc13e61e8306308e99c14fa1791040a834942f7215d906b39ed744f1d50b785128338c2bc63c8f056287bf4d046160d063c55cde144a16250636859b43f8e086105338589c3d92164d3f6b8cd142f2215a50692822942d4a1e832cab824ac1a560b2b0f93830cc2c6609330ff98282c3b56090b063587bcc3d567237301b82bd43cce40390bf28359ae46f162506b28b8043fa608c7056387b1c3fce096b0fb585bac1236176b0f4d85ec4fed678113dae9f54ac06f162520eb87f9c97ae0805050285a9c194e0b2905a187f6474ce15b9043152f5e2c4a78d70fac8229c672e2151054c8324c3cc61f6905d487d342d4e391713d08ccb43b1a1fd90fb589bfc790141d7a66b85892fdaf0a250b12831b4113a171d043e87ef43cce0af5296b82b4c13a64cd70ff354b5eb9ae0a250b1287f4ca9ad5cd78b129d35c99af1e0531855d35e144a54d78ff382fe4f6ba58d6bc6bd9a0c9c2558d785128589419c61e63179d8813c15561eab1c078e99c2f263f510619824cc15e61d8b0fa5826cc16561e69064a85e442d060ab904118229414a65c9705028329c734e09b90b865655e18fa092912635255e18da241f06ae85d746f8d4157a9658359afcaf525715e35795e10da6e57a12587eb29caf0b1304315d95e12d6167b0f1a5995e3f5a4657859685cb4b4af60570bf85a95e3ed61e0705638f91aa4af16252a2b8239410e21625057182d14161231f0aa2bc2b8c3e760abb04b585bac118e0d07048985f3410d96057947d82b8a80af0d2333655fe5e10e216250571879d492a26b51048b82394c1060b7505d885ec4131e1d8f0f04821b44f420a070b0387dac12d60b6b0f0d85eec19f609fb069d82dec118e15c70f9885bd4184a0913049682a542d1a0855052a8258c7cae0bd50bda82e643f69729784b994a5e12661e33246950a5e88ba2e00be4bc2ea4135d5c9784008289418da0b35338b857243b9217c9068782b14144a0af906748338c2de61ef30619824cc1a160b2b12e385ee2ce2f0a25217382494144a16253bf382ff4a22e5917334182994ca2e6d4b225a833bc19f21faeb28bd879c144a1ef929215645e144a53e70f7c833e4bdcd51178b129c85c3fa62e01046382b1c3d8e096b0fb585bac1236176b0f4d85ec4fed636d6b90bc2894dfce54170f7c833e42e7e0b6f067a8348ce02d5417851285fbc2bf20cef0ad7833d43f867017b22e828b43f5a20410503825ace8856fe7b6a59fb9c19dd77e78b129fb9c125e43e729f399a0c14ca1f593f639d2d2a7cf16250fe99879a87cf0871051285894a3ce1fd3170085fbc158e1ec70afc87dac2dd640510f4d85fc2a3cf41e730f3c89f42fdd41e7b6a5833bafdcf0af9051257b9e2c4a1fd3170082dbc118e0ac70f63825ac3ed616eb048d85dac3d3662e7bfb585ec285cf08010438828942c4a0c6d295382b942dca1ee504f285e9c2fae1e6d047782b148b4e172f23d39719c14ca0a970fac8773c84ce165f047a8d51c1a465e672cb385fc42e5a3411102089fc42f627f6b0ee885ebc8e56098515049d19ab2cf1fb10ff882f3411e227a1239587dac3ba2524aaf33c21c4144a1f0906a4858b43fa217f1278898cacfd8e1f4b0bd7830cc130a39c6a133c7b843cfa4038ae33d9a0cf7266d4b062f5d19e3f620a250ed28322c15161e8b0619858cc16660ab30b39858ac2b66172b31e5823c43d0616e10570825f28f4f16250fe98b8042fbe08c7056387b1c12d61f6b0b758246c2ed61e9b0bd89fdac1aa25842a2d3c7ec4144a3981049585cac3e560c33059987ccc2ce615f30f45876cc152e2a090ed29cc1c122208f10bc282ba41752) (ReplayFast.packedGroup 6 0x1daf0ba1991fc144608691a8e85ee2c8ff224d0ad0820cc946a0c330f0587f62e0ff289d331f541fe80fe0b1f3c1f501fe3f620a2506719c0fc160a08970fa48d5348f7f603f06455eefe144a51bf05af82b7cb19e7a9f2d4f9cdcc3ed64dd3058d85f7c13a60bf92cdf916fe3eee0861054b566fe2f620d511aa39fd3cb08551bf8512831b419c65fdf365f8360c170615e70adb835fcb53e737326e982ffc13a60bf9043198afe15560c3304198893410ad6cbf840087ec4ee7e573f04288314414a216510b9b82adc2c020d010538825c4fe965a9f39b99374ca4b9773f85739683aae7f0c6d067192cfc157a16bd359fdaad419054b3f84388289415c6493f06a6821b43c0e1f6b256785dfc13a60bf92c9f92f7c3b2d593f944e998fc3b7d493f851296a7ce6e64dd3251f8a2748c7e09d3113e9da7c2b2e663f8ec69377a8c7f689f052b5e8fe144a1df93ccf87fda947f7fdf05128274cf07e227d396f8565c7eca69c30ec687a0c2cfa0c7d2be85e0fe144a17f904308565ce07f7ddf281fc2aacc07f0c3304199234affbf4bdf052b57f7e15c60cbd0b0985b9c2d6e09ff0fcb9a27c97be086121ef52f7e10c272deb9efde044fe9e0ba32fee50f7eb03e1f96beefc7e349bbd5ddf8fc69e77c9bbf1e630f218350cafa165df9c0f8598cf3bf0aab2cefc30cc10663090a4efd53ec180171df84388326c3cf617f13f6fc2f3414120934b76fc2ec42f620c010698929041a82089b0b0a87704ecad4adf84969b172e5bf08710b12889342b4217a1304f820cc14661e330b99830cc2c6609330f99832cc3d6616f30645828ac12560aab0b59878ac12e617ab05e58a824559235c50b4187a0c2dfa21f734779b67c3fee177f0567877fc10be17ff0adf826bc2c5e799f3d4f96a7cb19e1f590fb582c6c1ab617bb0f8397e7c1aca17a5040282814d05e3547343785fbc16de445f0bc8857843fe217f10b9682a4414ea0a590b4a87a542ed1445f8fd8831b414221711052c826243b523f011d338227412f95f9f860085894f1ae0bb10432859945c0208c70663825ac16d608db0f6d8e62c1a8216150bf09067adb3f0a25067182fe4efee6341272b825f2f33f0a2505fc85dfca33e719f8fb59ea7aa33f08f930109490a833f0a6d17b68dbb41a3a0b9d0f8c5da7ec13e689eab4fc781c158e2e011f235ea7e158e589ead4fdcb3cb19e2e01046382b1c12d61f6b0edd87c1c9e9d6c9f8f649327e10aa1dbb0bdd825ac3ed608c72c4fcb804fc9d689f912685ccc551a3520a84fc7a5414a9609f8512857fc13a676071e625bc7e10e21625057187f4ca65e621f048282214190a15a705d382f5c191e0c1f050f87a7c133e0b9f0bcf8347c2eee0af50f6487814bb9e08e50b128893410661e330b99830cc12661f33049585eac17962ac91ae28b0843d060b2f347787d642b9d621f8b12829b4b03e1e1d048e85f9c2f6e09bf0bfb82bd43d92422eac0fc33d42c4a0a6d0571929bc143a161d065e826f42b7a1dbd05de85b9c13ce09b70b4f82b7c13fe16bf0efb87b243c0a1ea126f79b6c43d656defade7830029bdf08710b12889342b4217a10419828cc3c6617330619858cc12661f3305f987c2c1916092b0b59825cc3be617ab05e58a824559235c5163888e3c431e1eaf0b74887dc892224ad24779a3bc185e1f59129b88384556d68efa2578338a91df0c0104ec92dbc2f2208e125e78350419221e95043a82dec2ef6096b05b58246c19367f4ea5b7c7ec4144a0ce30f4885c4418e2098922b787694112615e32fe7831128adf0a250b1285c9415f208e90ef782fa44e0215c5061787dac3eb20a451f305d9be3cd6176b04b587dac140e0a9b11205a9be58821faca537c30042c4a0a6d3fd7857943bca0c67061b8797c11ee1ec93f2787dac2f761ea1042a5a1be16f6177b04b582dac140e0cc71f235febe2c4a5baf04b287b243cae0a770f1389104da1e0a9aadd7c300414da412f2457820a418520d270b938223c2d1e094f0fa78763ccb5f682f04388338c449a17a10419878cc2e660c33049987ccc19661eb30495825cc2f560bcb15048ab246b8a352111c78863c2c1e16fd1aa39e2bc14220a910bc885fc43fe215e12257d7f3c49e178af8b12821643f4a1658a457c5894f65e09670f13878143d42622eaf97c29b43e0e0b4732009374c2d463c2504715ecbe2c4a43cf39b99374c3d4272cea997c21c42c4a0ae306a682d343ece1f37042785d7c12fe0b7f045f87bdc15ea1e050ad68281c9b9e1e06a097c300410e216250b20879043ca209510f78826dc2f6e09370f2b82bd43c0a23f50ad8588bed4ae4acea117c781465ee094705a3825ac3ed61e6b0f0397fcc10da0bcd1e7b5a0be2db61edb04b582dac140e0c9b06639795abf9f0c6d0b4187a0c3dfa3dc4abe7c5854584a16552fc285c6ab79f0d412248892b2979f2c250b0a8346c74c21e34a1e7c2bdcfb9f1e0533875773e3e760cbb26e7c25ac3ed61e6b2ff992b3a8b9f7acf043882a6c3c0e086d0fd682f342fe23cf706248238c17621dc3068d82dac108d66cf849e8333a8d9f53610ffb5eb3e3ed60c4705a39b33a959f17bb35795cb3e15ea73733f279633c3ed617bb27a75b33e3b8608e2a667c589415c60bd30ae98244a899f086d1b50834d2b19f176b1c3887dac15360ac7212589e82819f5f4f0b125fd3ede9e1624afa7c2014f0216f4f850298b9a9e9f0c0105368595414aa0a150b0a9512c1a396b4f843885dac70e21f6b0b9682a6ce11e41210bf85b53e10e25ff30bb58e1c43ed60b2d0b969023ab29f764f0b2f5a53e2ce6362706198909aa29f5ff3067a9fc3a829f16a31e125f93e15361e0705639b95c4f41764f85129263cd31e724f04e985f7c152e470f062f5c93e152e0c5f0f5082184989e1f77123898c2a989f17df04309e54c144a162521338773c3eb2172f05fc97e3cff1e404f8ec68257aff1f598f37c757e3ea31e530eb7c7dde3c991e095ebbc7c7ec419c615e30ed582eac186616330f8582aac3f66))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xab0c150fa284718a08f752508f03b39430cbb0f0389e843f5a08710b1282b8cee1e2f6104698f2eb49430a25067b82be413f20d7704bba6c84be5de8a1c450aa28610ae086105fb62287a14217975850c21842bedd0a18512abc842c2e08f70bac9218c3d42224d4410833ddb6421ff6d790c7a8410c2f720c790e6c842f75f721851285a5d8e420a5704e989c453c41c721ed9087a5b0e430a2504e9acc049bbddb21a567a6c863ed6e320f590c21cc14e62c17061987ccc2b561e6317f38fd9bc6430871054d8781cccad8321860082e043f021e5f3d4fbb4863ed61deb0bdd87985f241f5218fd88289419c61e25066282b1411e267110af17e48618020a6d0af28779410aa0a5ed490c595562420a54c490c245de2430861053b6c48618020a6d0b4a904cbc2430c010536bef049ba616950f4a9902c2ca99e21c4109234bdc431e331390a18839c430bf905ff6388691a60bf6fb10dfd3c3cddb621b01f824abac43087105d899a0db781a6218efc827db8c430d130af161887e4420ce2fd10c289417f21dfeed10c223c3f3e1daf0bb7879351443719f13807c88610661733061987ccc15560bcb0f3188d5c5161fc218f99827f45389dc21bb37821c3384332f70bff7b0865442361119d07308610021fb104288314414a216510b5b876dd884316010680829c412e2744aec10c338c3cc6166330e98790c8e258821c810831b42e6625311ce26408618da08330b99830cc3e66092b055582f2c2cc61e631bd385c7443a18fc1bc878320bef830a250671876942f0a084505748b2b38f832ac9294b85eabf7830a4d38996ef069ba64f4eede0c21242fe19bc18b9e87e53d783087104368d51cd4dd8bc1b01f821cbe783084d19206cf063f620a2504a182e1414fa0c930b669aa83fb830b75041f6f7064e0258ab0fb58778ce11dadc1e920a9d053e82eec105aa9ea7c3ed60b1b42e08335d2c8185c18ba19bc4c155616ab0f55830cc2c66093304198272c12160b4b0565858ac12969ec1040087ec410a20a5144a067b063ffeb240f760c589582821743378982aac2d5609ab0619858cc1666083305058342c3e9616cb04e58242c16960acb0fe5858ac13e60b35486082dd4182ef4c130518e45c100a89413c6b83544665a17b1055688103e98308010512831b419c61fff0b11a83041a520b290f4082bb410621669044a831e45d62170d0b29833143c5990c184cb878dc4499a0c186368e99c10d20aed043e85f94671d9f418b1282814f1ae2e01046387b1c12d616eb048d87a6cfe9da7418438858942eca1e655800acd0412360b1b1020825ac3ed6089b232b6cd06144a17b105d8835443ba2ce417f20b05042e866f13055585aac1866163304198282c1a1609cb048582d2c1596162b1126a250415b2162364a08fd95528308c5394d72507b8820a24c4a0c289418da0c39041c82ca41b0a449905767050610de0b750b8b7f9063da216d13a21825ac2d761dbb23217390616aa7a9f0fb5ae90494fe96418b8bb0904819e15af158ebe906db620aaadd20c7ffcde260aab0f55830cc1266083304a5ac906449a3656e920c5dac3ed60ac717009ad3b84831e9b1aa385bac3d8e2e00ee20c26143c521638f620d683d08821d8d26efacc05c8820cf5047aa5403c8831fff065f87dd42c7d84418fffa2104116e1d8d26ef82aac1866083333b0621063d420c01043885895f7028b810fc88794412a21ef104f8826dc2f6e1d8d3b479a43c126ed7810f64b1e03af03569f0fb582c6c1362c7818f2b9977c142dfb818513876349bbe0aab0619820cc449a0826c5c0dc1fc18020a6d4ac0857943bca1fd7050f85d7c3dbe0bdf0ec69da3cd21e1e5f0b4b85894cbbe0a5f364f823db2b03162564c08355c3b1a768f34878245ccbbe098f053b87b24e5bdc9818b12b720416ca1e655740820043f6208510628829442ca215d70b9b85adc3b6e701ad740faa043b1a4ddf055587aad66020c3304998272c3b560b2b0f419a3bc7eca5ddf396f7aa062c4a47dd04579377c3eb20aab0f55830cc126609cb0ed582cac3d0668ef0be7772062c4a88810f2487b24c6a64ddf0555856ac18661f330419829cc4aaec880c240c21c415c60a9b0f03891041a9a0b4d0ad672206f07e550ec440e02042bae1d8d3b479a43c192e65df2cbf8787b010397010edb87634ed1e690f7b807bc0618021655052a85854635df701862b9977cb2fe0b3ecb80f6c042e6e1d970ec69da3cd21ed501051f76c07b002d9014a80bcc043c6eb3013ef17cc063b1a9d00d980c31b419c60aab0f55830cc126609cb0ed582cacac1e1682ce80d377c3d560933059587a0cd21e09976a80d977cb2fd9501a3ee9377c3d560933059587a0cd21e083eec80c2d54f53e58cf0fb585eec3e0e810123ee9377c15560c330419828dcba0581018b129effcb53e086517008331c16d61edb0ec69377c701ec601046b82c5cf07e72dee300c200418020c6d05368338c3b1a69c33b478e07c9bbe1683055587aac2dfa0c3304999b5fc10661f4b0b6585a2c1a3a0b1d0ece9f9acafa2241f182b821541126095d108b87a542e1a0d4105a08b853b00316b70fcb87634ed1e65df049f9a43ce5bdb001840087ec410a20c510528859442c020d010538825c4a4ba444abbffc300414da16553a0582952f7ff08010fd882d54f3fe08510628829442ca217710aeb85cdc2c020d010538825c4a4ba744abcffd41fce3fe09052cbf8325ae3ff697f2cbf987fe2c2e1d972c6796a7cd05e73730acb9c1fc162e4a3f04008589418da0a6d06719c63c2f4a0805050287c5c2e2e797f0619820cc3e9616cb04e587634703e69c326ef9da3c5e7616830f558e03c2dfa09330b459b5fc1a3a0b1d132b9255c15da305704498e99c12ba2117069489d942e196d7f8600829b43dba2a11052c832441a81797f8555998fab2ff689f396f5a5fe3f620ce3068282c142e0a1f1f05bb9633cf53e1f6b058f82c6c112e727f0bd8835449b064a7f9aa39fd3ae4ff16250402828142ede) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xc6cd768c2bd4993dced1e3689d7644e2242b514f8a5b46dc72510f11269ec338da327110f50aeb43f5a37dcf0b126eb462c4a0c6d0671acd4411f21e650f0282014140a86510512ad344112e0c17052b85c5c13a6675959808265cf53e1e970fb585eecc3fdb4d18512b134413a61f9f0fdb9218b89a308010fd8b234410a20c510528859442ee2c420e468f834416aad0d134bfb6b83a1a31f9f2cbf85cfbc1a380d10fcfa3e442b7d80d18fd88289419c6dae1068282c142e0a1e710bb79c9fc449a15a10bd0820cc3c660c33049982ecc3c160c8b0555825cc19a21da50b318288cb619b351d3c887ec4144a16250671b99443e0a09d7054f8225d92a20b550b0f9075cf1ae1f9f2cc187d6413a60d2f05fcaa5452d42224d04c8820ccceee0c33211a6a546db620c8ae4a8c2894123e7a9f0fb585eedfca2ee5104e987e7cc896161eff28c28951ca20af904fcb6883dca3161f20eb9e7fc3f3d8e51851287be42bf2176f1380876bbcca30c6d0671b69450ca30abd0b5e82adcd67dda518512bde4504a21e9720eb9e35c14ae159770288265d0e421ef90afcb5e4304a3a05147c885894d13e9051041f822bdb5c2173f722887d642f9e48637c28791462c4a66836228d994c174a2bc6fc28c893570a308330f1985ccc471e0c33049987ccc125617ab05e59a3bb20a341d72cbf7814616aa4b3ed028c289415f209f947c8bbe44c43e9f91bb4f9cb7bdf231faf0677a2884107d8f91a88788933ef2308014dc887ec3af230ae30f8baf7042e2da7918438879ac495a387104b58312490b99b9184288314414a2165162d062e463ceae3210fb585dac18361e1b058d85f6c18761e3b0bdd87c1c168e271154c88225c2d2e09170bcb87a5c144a5ff320eb8295c13a6c96174c86e64695be77ff056e8eebbd323adc10acb6a64616eace9158c88355db921b191d0c8b72443fae5ff3051b68647f242ee91047cb7244146e2e1f20eb9467bdd23dc91055bb30839d231fb105128338c160a170504478207c2c3e091f612097fcc819e7f4f20eb9d2d42ede1daf0fcf82c7c13a64fa90ba1835443cc609b105558588c3ba22156ee48c300414da1ea10ec8856441722f9214c88820a41452094f06c085e043b1ec24175e08281c12d608c74448823e595c188918512a53843f6208710b128338c3c0a17b105d8889341aa21dd10419828cc3c660d330619858cc12660b3305b98782c3ee60b0b04b985eac2c16178f7e8883364121e16d1767085fc4161e1f090478b0c4480ae15e2e188c2894108a3710fe88c7ec4144a0ce304ec857443fe208f1628882b652a2265c10af165446144a09c50b1685e238a230ab904388574419e20c0d0f9866446144a162575088781593c2644b78f085ec417621e3f061f82ae41aa21dd161208a4bcfe9e1faf067c88934e0c608330f1985ccc55920c33049987ccc17e61e0b0645877cc1796cb60f508f258564220abf4d70b0904819db2118636829b42b42224d2431820cc14661e330b99a208418661633049987ccc2e7e15bf6eb085bcc3c160c8b0be5821ac16160c2b04b985eac1796ef0175e09a0bc819e7f4f053f8581c2fde0b6f05b58336d48c293e105d8877458fc20d1d0b2e8bdb415da4a3505f28230cc4e63a6705d4ae5838fc30c6d058e8285415da0855043485c5419d208dd063c88bbc1a061dd97a9064f86180216250636829b43cca17a50632be7841a3a0b1d04ce82854173a0aed042a821a43d2a0ce906a0878a575c2162efcf0c29b42cba0cdd251a9b5fcf92e3a66e4f0ff7043cbe670ef8f0d912c19dec24175e09033c140e16070683825ac16d616eb05cd8231c2b360d870ae382aed89c1b6e18600829b43c0615e50ef2857b43fda9bc1052f6eb862fc21f18ed70d218dc7419ae18512857fc13a64242e570c21c4144a0bf9057c827e4159e0b0f0487af385d9c2d4e10bf86f3862c4a16310ee2825e3d9c308710b1285b444b1217f10ee289093a9c3a4e10b1265386159e09d371d0693862c8a33c8e270c300410e2b0e104e087b042b829d610ad8bb0842c62344122676c38618020a6d06a0824c43e4217210ad8abd842db297612fba8a8841a39af618438858942da2eb610bf887e9449c197618b1282b8c2db2b6610bbc82f14dea609131f2b85743d6c3087152b08589396c375d334a9822642dd2c3610be787d64cd066caae1b0c289419c609850f14a1583bac3c2410adf67586180208710b1287b04138215b10b1885fc4179a09450b84695862da228811944615863b4a2375167a6e5862c4a173f04d7858bc3eb278d6e4b0c89f4a33d896186368338c1b060b830adb87d3c3bbe08577730823e4144a1ea16730b3883dcc31ea16330a39839cc36d4b069f639861a7e6d4b7d306d98618020d411e40824c43e420978e330c58943c0afa6185ffbe90414c5da61c1d0823e5514227116fd0879d5c6421f6b0bb585eec3e0e84610b0b829dc16ee16570afb823dc16ea0af7067b9218c3d42224d3967a20849ba61ff6d230c338c6bfe8060c230c7ec57f42a8610bb88355c3faecc20d430c2184112e1697048bb1f043d4248d3441087a5dc2420a56c030c348c2bc5ffa1c4108c2437f4308610bcb77e87df420ab754d07be87f542cfa0d7d0d677c1915cfa1bed9aae842d2e09170b0bb1f058f429e21052b71e863d4248d30f4b9443c132e9ba1b96782bd58741aba184309218dc7421ff71126833dca21e581ef1d0e20844499a3a1b967b0e86e6e64dd2c1d0c20043f62c6a10f3a87a85b34208510628829442ca2177106ab87f5c156e15b762d0c58041a020a7104b89432bb343a9a114f890ed58341a9a18512831b419c60abd0b5e85e5c2bee175947e08c24383430a253d8685d65ad42309128879b8e3dd43098f057a8763b9d430cf504c763a862e66218f2487bf083ad430cf5067b65a863f620ce305828d5338d4389214d50bea86112e086105bb76a868f7e1da4cd50c289505421fd7055b856dc182e16570bac877e59841e2a1851285fe5d642) (ReplayFast.packedGroup 6 0x9b896dc4d856c6b899b898fffb2e251f220cbee5c4c7dd5de018b89843882b8c16a60c49045664e26180208f50ed68281c2c0e1e0704b582dac3ed61e6b05bd879ec16360bb10bd8a96241a821dc11beb69626180208a1055087ed3f3136cb5145b6e62615ce15e72d0766626180208710ff085f845e7a17f0f8c4c289419c60d250562acf042bc5a189c5e082ac38313083d049e8358c2ffdbe898fd8821c4144a0c6d0bf8a9c243e120c4905a0823c43b5a0d850fa6830b42c72080d05aa85a7410299a898b9ebbc03d513087105a387d1c79ee1f6b0b758781c3e363a36f144c2895c6421f6b060d8786c163617db061d878ec2f761f0705a387a5dfb82f1e1057ca9223c91335477ee0692263d2e0b75051b8299d632248637984662261236171b04b5833ac160e1fbb26e9aa483a1130a6d0f3582bacc202096b0b75876ec110e4dd30b2a82954142a1ddd068e63c261236171b5b84c25ac19d60b070fddaef034e130c010438879ac11366c4add84c7ffc172e1fff05dfaac263b1ae3a0e584ce8242ded8b09851bbcc276012161f6984c34fc2c4a1e3f067bbf4243fa647dcfe84cadb58a11bd09b44fbe144449a74810419828cca21e238f0619858cc14560aab0f159b67b8a1316250b9f87815241208af0f4bb24243cea96d0e484e9e442c4a224d0419878cc1866093305f98322c12e61df30bd58a8242dd2aa097190bf7043ed6737372289e0ac18360b1b0bed878ec168e1f593fa7bc7842f9ec3610fd76a8262c4af851288785f3c107e1f5972286482619c608990f4b9a27dfb821e7571909cdccb19e1f6b3c158306c163617db0f1d8311c168e7f4f206782ec5e3c21dd138319a54c17860d23631097f7390131625060285714fcadb00985c6830fba013162543b8b0025dfe20bfee004c58957fe2eff10aff6ffc62c4aaff14ff8c7e7ddfe31fd36bf86bfc6144a9f710bacb3bc52fe2d7f1867abddc32fe31fb75fb882d5415ea5a9f2c679a0bce6e67a9f0fb582c6c2f760a7f53b887fdcb2fedd6175e09033cfe9e16070bf782dbc16d67063066db17c4449a08330b99830cc3e6615a10b7982f2d27c1c5f18bd882ec41aa21dd11126820cc14661e330b99830cc2c6609330f9982e4417e61e0b064582c2c3be60bcb3ae9bfdc42dd2c3615cb073bc62c4a086506b285d945c021fd304638331c158e1ec70fdb825ac16d61f6b0b758246c3b761edb0bb587c1c3d36bf7105aa82bd4b53ea771053687fdcb2fe5ee7206785ec417620a7f383185fbc1aa21dd11126820cc14661e330b99830cc2c6609330f99856842de61e0b043582c2c1856097305e5be784eba6c7e1068e7fdc752820a24dfb8c56fcdf468f90cfb8c58959ee21fd3052b73dc619ea0a577bb8f8c84d69e1f6b0bdd87c1dc241a77185c6829fb8ee31f6b256761dc62f462711252ebadc43b1a1596f5b8c33d516e1ab718b1283594852d8b718b1298d4c1162aa7106b282014140a525d7f3882dd5c6421f6b058da31c580e21d8d403885bbc18de1dd10fe88588c106209b106a8828943ffe224d0bd087644172208331a10830cc1b0a0b73066582aac1812086304a187b33fce31fb10671bd9c41a0a0b050b828567ce4fe0b1efb38e1cc5a8e1b6718536824b43f5a0a070f03825ac3ed608fb0b7d82c1c2f7616f55cc86a9c61162a3b1292eab1c411361e9b04b585bac140e1ec71700a31c580e2d4710ec6baf049d45ac71fc38bd1c518e31d8d058f7d1c780e29b214a38751c7a762224cca38c2c6c819e0bb13fa78774500e1f8718b1285d945c029f41046382b1c12d61f6b048d9033c1762cb310ee8a01c580e31d8d043f601c6449a0a2506368338c10660a330f1985ccc18661633049987ccc15560b0b0bd582f2c3b1a0c6f0b778588c10c6094305a18578c15da0ac50434831e3a763510f2cbf64ec61aeaeed1112668ec62ed6590f53c860ec610021fb1051285895dba20ad30432835942eca2e010fe98231c198e0ac70f63825ac16d61f6b0b758246c3b761edb0bb587c1c3d36e1310f3aa0cc42eb20d7505ba87a85f242c6b10428831442ee20d57055b856dc3f6eea310b2b889f41a6e7f4f42e08335b8d63ff3105ff857fc159e1f9f0adf85cfcf47e5a9f053f9154c14da17b105d89e044bdce0d510ee885fbce0c6224d0ad0820cc146617330619858cc3e6616f30f058322c161608cb0f6582f2df3c275d3068eba2c6144a0c6d058e8285415daaed1043485c5418f2170d0f1282b14422dff31f3988253c67e20b2b0499889f42f7e1eab5b108798c2bee17437b1079cc76662227d7d98a1cc7f482505cfd98c2895c742cb3105bb87d248f7e96a0e598c5ec4fe9ed7d0f998c300cdafdb33185128223c3e9ea330f198fa8c42cada33185fcb8e8386631f496d5060cc62d2e0c1713888245d2a621797042b8295c112ed0310b0b97fcc3d2d9531842b8295c112e17975898828942c2e78113fa787c5c2b2e1717067cab7043d2db131851285fe4112e9e20f098c31b419c6ee3106c182e0c2b6e0bff315f87e8bdc6308010fd8b28c410a20c510528859442ee20d570feb82adc2c020d010538825c43d4250caf518c28943e92e2a0e518c31b419c69431055e85af4129e16df0aff87c0c12560b2b0619824cc10661eab0bcb878fc612215f72ff99e0445f1d94319388b80c4112e1697048b87a85e0627f4f05128295c2e2e15970afcbb103e0631617052bb40c6144a17f94f10780c6144aa7d104478207c3f3ecfd105bb87d242ff2afa14b5073f463d4217b13fa7a3945afa30d5126c165f463fee5ff30b9f69f463d428f9161e882185d7a2769f371c9cb7bd7a30a2504c7833dc2e7e78113fa7833bc3f5e0c3f067cbb10387a30c010536857943bcaddd18f2fabb4414bdedd186008289414dada610458a2585172289d16768820a418520d5704478253c122e175947c88763ddd4265aec4e8c300414da15e50ef2b074323a31f6b0bdd87a85f241c1d1852f87a8419ea8f21042a77b463cbe1ea157687bb471d42)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa819849e877fb903316250fe9878148b9e57cf500c9427cdbdda019f3a485eeb8033087105128589415c6d5e906a682d342e9a17670b9b87cdc3f1e084f0f8f82d7c2ebe1e7f06bfa0fa5bbd21dbf05ac82fe5acd21ef70f648765c2c4a938905028763414deee21112660fa62c4a1dad0fb2856b3bbd30a0704b5879acbfe62711113e8765d76d21ef6eaf4c31b533d20ced0ff78337c13be2711054b889f5675199e98400831b5edd215c90ee485c3c2c9e0b4f48f4c289416b20bf9067485bcc13e60c330599876ac13560b8f0ec68cd1c19c5f6e98fd88289419c6ace9048283414160a09a704eb8775c111e081f49748225c2eb2d2e905bb85fe58661d2e9cb348589325d30a250b12bf3a416ee1ec960647f3a6144a17f94064879244e22daa0d674f23a43f4e1fd7061b8287c2dbe1ddf0512b63a411ee17f905acb59a41abdd8e98512858943d920bf94634723a644fa88e98b12a5da42bce15b705db87d3c173e505d0555830cc1066ef696bb4a0323ded3b76941d89b53c17ee1f8d043f6dda62c4ad7698f64a38832ed3eb690ad38575c3d3e27116db48325b76d3178d7fd076da75612171ecdb4c5e353c41eb699388af5a41a4e0d570bab8253da6d3178f51b4876350761a3698b1287b24122ec669053b6f5a63d42ad690fc887add4cd1ad698b12af9a501921f650f64b15a4156e33f15b10857db8ad308010fd8b05a542d208510628829442ca216010680829c412e20d370b2b87e34e895a1698430a19a382d30c170b0bb59a42b2dbe69840085c0415ce1fc75734c5895ecd21ec975d47d9a6f6bab669d5d4b22a3acd31f8d4f10659a63d9258cf2ff9699a790d20a16e334c7e35ff418669dd34be9a756120b66dd34c30042c4a0a6d5e34a49a42bca1de5047b87b251f22ded0c934c33d42c4afc690f6487a85a8e1fc69b1a9b6b8378d316250f3a82dd518d21ec931a9b8e8318d383b131a9a11a43cbe569f0fb585eec2d0eb6e0c234f61a43b1e6d4f4064761a6b19ea8690ec685e3b50d35ff34064721a6180208710f28825443de20c2705ab85eddc742158d0bc6858943cae1ec967d47bea63cea0b75706473ea72762bd090f3a82dd4126e569f0f5087dac163609b0c3d4c2dd51f21fba98ac6859351042224d75d4c21842c4daba98b1282d942eca1e6567546cea610021625063687ffc19ca0ae50b7287b9413ca17a7043385f5c106e168f060f82d7c3ebe0adf0aef82c050b521ec93347616a618bef9a9a02785895915217650f3299a3c2c9a1ea140d49a53c541281a92ca782d5415ea7bbec0d4c79d416eae32153c88597c3ed60b1b2cdf73aa6100216257c5487c041a4e1fa75cc4879d416ea0a670f33821842c4e164d36a7a1d25848258cf06b387dac163640cf6c109fd3c176217b10b5382aac2d560ca70ee8835442c460c330b1985d0c1a16090b64a0bfdc43e4e1f5904537e2a610c298a971d0762a62c5a08f0cc54c200418da09c96964722a610c280a904e48349c2eae168f053ba0ec42c9a098ec054c20043f620a250b128338d8f921f0104408358416c21761061387e9d731216270f3a82dd41aea0a670f3385934ad3ec24136a79633c3ed65a9f4fa08786c163617bb0f8385a1c3c8e40cf065385a9c1ace2d670ba18798c155616ab0f55830cc2c660933068587d2c2d9609cb0bf985a2dc45215e3068982e14c2661f275f148359417621dd10b11bfdc5905208a6df14c589414da0ae375e0ad9c4f41e0a070b0385e9418ca096b05b582e6c16b608c705e38336c12260b2d1bf0834743b460b9d0bbe890dc1232998904f4788a62c4a0a6d067182b8c2f2616e304118ce5c114ec82975e09a0bcf41e0a070b0385e9418ca096b05b5bccc4118e15c7068e8244c1afa159d1b98720a62c4a1e030432859941aca17d31700aadc42f620bb104638331c2d8e1dd104b582dac19d6e8b1046d8261c3db6177b0fad92bac2e79c7c984008589418da9ac971d0833942dca09e5041b87ddc18be164d6ee485ebdcb9208ef0402ad7248f4ed5c91700777262c4a0a055ae4821943ba647a76a6497fcb6b93514f3d0775726158e3b312ff9797263f620a2506718ac742c460aab0b5587aac186616330499859cc3e961dab0485831ac2d162a090f0682c34145a1e890ee8823c41b0a1da50562bc6242d7215e30b2f8317c12860af50f509623c1072204106a8826c3359308010636857243b920bc90be482d5d8591d2c98ae487724179217c96164c2a3c3c02096d4e64831dbb9930861063b673262c4a2e47040282814ca1e0d0f19338783ba99316250571879ac2ed6096b0fb587cec158e2e0115e566326518e0c76f464cf4443d65a8c9862f878fdb7121e96f864c300410e21e510bd88795bc193569f049b68326127ac0c985fca03270ee283b0ffa4c58943fa6fad0efa4d2b3c3ed68480f7a4d5c3c2c49af49e804a0ec39e9308330b99830cc3e660aab05e59874bce931f6b53a4c21c41536eb48c3a4e1204f53dfb49849f82bd42d7ddb49f9a48cd5d1691eb498f03a12044481cb49f9a48cd5b1693510f18487cd2617961f332aa974d26559217ab0499878cc6121c3498458bf5230693093d47c87f526144af1490f3abd5242ffe0c570baca552418adf5498b1287f4dd5121762caa4c289413a6093d05fca152756120c7efca4c780c1236171b04b5833ac3cd61fbb0f43a6a23e2930a2505acbf924137e0c57059f82bd4de3e9f90ff24c58951c9217ff0fe985d8dd5120cf5059f63926127a510f5b24c893418add6498600829b42bca1de50baf87b7dbba1fa4984388589411920ac90bf87a9262c4a1fff0f02858fdef12a248d924c30042caa0a5504108a8bb44931fff6dc4af124d13e16aede24c8934180208710b1282b8c3ffe510f11c78863c197e17bd048185bf43eeab8512567b4224105e1f6b4c4487d6415361f9b04ed825ec17f60bb10bd899a0dac4217f11e938e62c18921de306a0a66241042082d069a7de26999e08c70563825ac3ed61dbb0bb587c1c9ba6) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6f1ecabcc79d5c6420b75754487dac3b1e0b1b0bdd8791dd7820bb11d90b69e312f308710b12a1ea43b1e581f7750b8c85d782682f3c1587dac1a0e0b1b0b7582ec4157696790bf885f143f121798cb3cc21c42c4a0cf124a8823942b8a1fc53fcb769e615c608e30fb18295471ae0a8d048982e8c3d26c808c93cc289558f20ce50fd387f5c151e16970bacb5925d8f3db8943d46b1e7f0f27a0f33679e54c6b8a093d2ca982f2c3fce1fb720ad611e612e62a08fc3cf7ee43d1e8079062f828943d2e0a67051b85d6540f20b55371cb11442c49a079841fbfee50f518079b341bfee614ce0a37546477ee619eaef48cfdcc2b3c16b209d3049e82fe5a6d1f7b9a5679164ccca5d7b9849eb4da32f7328913d0779ee62bbec348d3dced9a43c2dc7b98b12835958691fbb9851285894146e0cf7049f858dc167e1e1f0b338587c3d921e970bac8adb4144a0bf95b347f6e7313216bededcc5895b372c5b945ecabd243d920af70fb28259509021f6b2567a6da42b7dc5b98fff832fd7d72feb90b7f766e62c4ac1b957a487b243eca0965424087dac959e87a90b0ba6da414adc1b98fffa1ea4172dfeb9849eaec237d730a250b12a0ae4999ee6b95b5c8259416b2ccb8db5cc289416b2a7d9445c79ae6144a1fff047cb4224959e8f090fb582a6d4c420c010438828943ffefa493fa782ec42f62166f067ca78e3057308c70563825ac3ed61dbb0bb587c1d7781ccb9851287ffd317208f904fc877e5a1124acf0b37827dd1e121f6b054d9fd3b317316250fffa22e43c0aabd8c45cf4224959e8f090fb582a6c3f3609db065d825ec180e0ac74becb64e4107a35c5047187d8c139615cb0ee58290c17860c330b19824cc1916086b0b35825cc2f562ac9738c87ec4144a0ce30fff827dcfe9e0bb10bd8859bd64920b970eddba9245412096b058185c0c160e6f5305df827bdea423f010ed28578c1b0ad8a904a9764e6180208710fffb5f6413ee7f4f05d885ec42cde1dd106a892904172eea4938318ab25dc729e39a010827bbdc730ce3057187ffd447217630fb18290c9ba60b3d0583825ac3f0e1dc30ef18344c2bc60d235bec85abda472082f591cd76c59281d2398b1287d65ac423d26d11cc7ffc17868b895bec85abc180208710b1282b8c3ffe0b9111268764410661e330619824cc16e60bf30645825cc3be616e961b0820bc3eb266836b1085fc533123d27047287c2414621f8906a987a144c820d41062c830242c2a0a190fa6834d36fb3351d7fb875f663ffecbd8cbecc251d6e121746d3ecc58943ffe1f6504b292b3c3ed60a9b7d24aaf6613eecbd9843082e5b17b316257aecb0f65bbb21fd35d4ca8f6612cadf48e1ecc569c2bae0c1f1388ae763bbb30a2505aca0b643f6e17df0ff3ae763ebb31f0f0fc7b976505b20ccef2ecc58943fa6ba9943a4825958ee1b9d985128589553329cd950ec823e417f2d1d90fe9bf363a3b31625190787b24f47da1d98b12af2659db2e6d906bf82fdc3d92fad1416c82ffb9db316250f8f82ddc3d92fad1416c87e7bcdb316254d6c82595753282d90bbf857fda5b19ad98b12bf36505b2177f0aff87fdc3d92d2d9ad4f820f507620a572431b402305b3fa9905127f366a65e4acf0fb5a1d2339b30c0104388589414da0ae30f0182fc4120a0885064282a142d0a1e9f05cf82bc42fc608130bbb87b25e3321fd30f02b4224bb9e4acf4784823943ed60bb10bd882b6c13b615db04bd87dec3c0e0b870bc3877441aa2086d0fd687d34145a171f42ccbf965de021dbb05dd87eec12d60b6b06758286c148e08470ba38238c3ec60c8d42ac824c5a9321e7906a08770c2c2a1dc10fe085e743c6a351105da876d4f15e08d8c2acc300414da1e035d2c952443e6216ed0eee8277411421dc3043a9e2bc167208350fea85c6411b1fe59841e9374c167a0d3d058385c1c12d60b6b0edd87e1c128e161b04ad858ec2c8e0c972431b696374b30c8d05d176966180216250f01bcf057f320b2f0fac8573c19fa9c590fb7824c41a8216150ee082154136a1e34ce2cc2ae5f3121f3105218770c3d2a09d9042a82f94449a0c6d0419828cc1a6617330619858cc16661f3306a585f2c1616160b05e5820343fea6273066c82834f3060aecdfccc780c11321603046ca5e6415721f310f4a9277c3baa0854cbccc30043ede093106a082da42c2a1dc10fe087b441af208550b8c82ebc178617150bde88934bb6208330519834cc2e660c330b1982ccc3e66092b04658582c179608830b8687c34722e36c10f7a97c330b330c01051282be413f21f6f26a582ebb533338c570cca266610c20c96f8ccc289410be09d3049ebdba3c33316255e4ca9a6412ca84810fb585dac2f761f0705a392f4c9e9e083d4b4cb5a6610c20a56cb4cc289413a6c018d34cc28957532a2997d4cc274d6931ba99843882b8d47420d4d04368281c3c0e096b0fb5879ac160e17bb5de068a662efe5a9f041ea9dc50761bc998b1282b4c3eca1fd35a4c85dfcb53e083d57a46d266127ac018ea4cc29b43b761fbb04b5833ac160e174704719053c3ec598998b12829b415c61fff065e826f42b7a1dbd0b098784c2dce16b70f2785a7c15be09ff0f7682fb417c61fe3047fb5c643d929718eb8cf1c652e33a7190efb79c66a1a635c4d38cc21843f2dc7198b128780d3032d31906b287815d633a7496e1087dac2f7616870b9eb2e23a63316250fdfbf465f4421fd36e10b7463fa33bc19688cb7466180216250fe9baa254e9244910fb582c6c188e1e4705d885ec4ddbe71df39ef82dac1136177b04b59277c2cf60d410b0a877043c69d1198512877fc13a6f949060082ec42f620d510ec6b6084418e16ab0b198242c2b160b4b7d0c8350493be0a310bbd82dace3bdfa198600858543da21dc10568825bc3c6a17430b3d879ec1af6096b05b5833ac113616070bfdafa23783308710f35835ac2ed6096b05b587dac1236167b0bbd82a6c176217b16c0c85fc418921f89063a76066fdbe0870cc0cc20f59032) (ReplayFast.packedGroup 6 0xec790f50b5923a64b08b10b4bbb1e4dc7283217690b1493fa4b083d7f12b8c83ba4b0b7566928f313da4b2e01067a9ad3b9a4b59df049563497dfe2f924fa92c289413a69e24ea92c21c415c60d4d05a6a0fa38a4b16250fb2a1203f24b17ff0fef877fc2c4ac9250f64b7893924b0a250b9f82d65624b0a57763c833d42b7e58cf6eecb5a652fa1fe25b5a787dad5ff1de25eb4c87fdb3c4b0ad3156485eac12661e333ce093045ac4bb649246988935968a16977e829740bf44b0c01053687ffc12821fc90414830a4145217270bab8323c109e0a4f06a78233c2f02081d0512b6095084ab42505fc877e4159e1e4d053b6d096144ab82505678274c131e164d4e8261096127a0acf5c12c2934131dd8258b12b0094127a35c5056782f2c3e6617337a22b5f143c0a48d3053b700979d4216256be2823e412ca8fc541d887815a08a0a76c7e2c2894159e09d36bdc75f16144a16256de287f4c159e098f05acad115da09dbc58512a7ee4144a8bc50bac8245b178b162555a2a1d243ed60b1b061d878ec168ebdc50f64a24837b8b16256a229a0bc3f4a0a650f50858958482ebc105038581c120e096b05b5833ac118e0cdb0eedb0b15e58a0c0f0fac8583c122ea951789082894176217b10ee8aeb14161e08c505d4adf646a3a0bb94b62833642c16224d0599834cb2d8b0ce338319276c55922a091f80a0183758b08710571ae1142c6209130bf887df44b31f2c58f01857a5c58a0899046c78b162c1ebcc5048b70b16144a1df96570829db798bf1210fd8821c4144a0ce3057182ec42f620d5173a287ce4121e098538319276d52a22ac9150487695418a0b0f5c22858c4122617f1068987fc4554e15e2d062c7ec410e20a25067182b8c158a0cc50af1823c41a261ff1048985fc414060a913c5779d1615c60a43591c8243c689a16c305488244c140678aed5a2ed1143b1dcb45e9a285893168b0861763c929bb668b569f04b374d163d921616c9a2fb1e410c21656d1a2c20dc3d6eec78c1a2c57dc3eeeec78dea2d932c3cd5dd458600821c43ca209510ed88795b1a8b1eb704a785b7d614295458b1287815de91a545de8285e8dd28a0857069f82185bf720bf6f4a2c200418da864565228339415ca16e50f72827942f4e17d70b4787fbc19be0b01051282d64152eb6450b2faa91418bdb645851282dd4ec9e1f490fbbb7ee418bd864584e482a3c3d1e1e17067a99c3db991aa458f50a6e83948b27115182b891414be0cf548e8a7283c48b0c010536a861410520c2905148349c1aae094f0bc0820759d42d444fa22fba85688bec79048b7511739421f6b0f0d82c6c18761e3b7422a4113708b1625065182f141af1e845a46985ccc3e660bcb1ae2a0ec5a08b0b8d0bc76411614ee098f4cc287ec410e20ce305718245c16ea1d8f6120baf05d30a0a070683825ac2dd608c7055d87a84449a159105c885e842b420bb10bd8af5e414661e330606877442c1e16330499aa5443ee6080b04b9877cc2f562ac952c285fc43e621ff12ce0823c412269511631069616144a1f095e708d084161e08c57be066617aaf20916f4c2c21c4144a0af904fc82c3c121ebce10bf885b45a9c1a185d442879d539421f6b0bb582c6c2f76f2850fe387a5cc89616173a8782894146e1e3f0efc87a8491a61e330b99824cc3e6617ab05e58ab246b8a8e04f942dd43c10c20871067b87a841762f7b906789b1f3f90b0a25067182c0c2e0635c504e58572c3b960c330b19824cc1916086b0b35825cdea421da51f80836142bc664993da96a21610021fb14d82b7c141ac20b610573ae6243f8ebf0527fbb7ee42c4dbf05970687acbbe0bcf05060b82185bf721656e782f5c142f2e086147bc857dbae0bc7055382bb1e4b03da705efdc8585b8e0b086128698d71507620b8d0acb66c1614ce0a370f1f87a5c10c20cf70f509a27deef208aef182e8145a611a30584478207c2c3efd058f50b5fc37a0b1ea1568277416127a9b68ce82e6da414eded05c16c8763b5a0b0a256282827241a4e0d57044785a3c129e1f4f4fdc7141610020a250636b44142b921dc90b878593c169e0ccf04e999b3d23d1d105db028297c3d2e0a250bac85cfc144a09d37b0285fe418be0a671448a3817161283b0fb02e5ee419edb6058512bf7e5d00ab205067287e9c3fae081f0b6f8777c3e5ed6490fef85a5c12b20b7541a46c817040a0a97052b87f1d440b0a2504e9bd013040b0a250bacad01413a6ac05049e995db580bf4050fbb9e54cf41df405d06482893680b17df0ff387edc2bfe0bff0fcf87fdcf41e083d3967bb1e42b7de8058458b5a6410021fb105128274c2ff2dff904408358416c21fa705738579dc5f1dff9c7fc85a5c152e94f8d7fcc5eec3e0ea920c7fcc28942eb2fbf9067287f5c103e16df0eefa7be5ac91fbf98400831b547f294f9057285b943dca09e50beb8337c13be0b013ca9be6a347f31fef054f8567d6bf1fdf98512be7e4134e1fef040f87e7c13a6baf967bc82ddb6bf30a250bfc87d255e9296a119ab8f4441915f9f9840087ec4144ad1f9054082dc43fae0ab70fdba83e5a9f1d1f9c77c833943f4e16df0eefb59243fbecef90b4ba7be6144a175905bab6d239df3ff79047b63be6144a0c6d6d7c835b416da0ae70aff8274d75f2ff790afb6ebe6116294f8ed7cc20043f62a0f9747cb33e411020d6105b08589c3fcee2f98fe3828942eb29cf90f3a82dd517b21e66ce7cee6249feee8c919ab733e6144ae4f90ffb87ddda9f309d34a7ccc83db1f1e4f9843082a5c144a0a5704e985fe5b1f3093d4064663e616aa8bd8f47cc289418da1f6d0af382ffc17ee09d30bfc9954d5e91a0f984589e83ccaa6f778ffbcfdde4129e16df0f7fa3de42bfecf79849e9e83b1ef3dfb90f1f7dde614da0ae35dbc8787410860c430ef3876dc2e9ee7b8ddbcc3004144a0a6d493c825041392082906148349c1aae168f0bc082074122e175904c7af5e71af20acf049ea1ea43b1eeea14b4c635e712f2083d4abcb55e7d8f2))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa554dbaac205c3bfe177f0bff8217dd34a48d323677ed56144a09d345aa821dc102e8d5563e091b3b16ab087151aa827c4136e163771aac2935aaa9a355eeaa8599d1aaa2ea969a487a5bbaab08710526a35543be209e76aaa6355792aae9557a926d556129ad5558f50b45532aab17f94db47955691a68554d2aac28942ff25de2c2aacbaa48d9ecb09113e9377b32abec790fcb7a55612fe0b7f4bd2725563ffe0c9f04cf85e7d03c9d1558512829b415c61fff622a8260c10860c4305098779c2fce1db70bdb85d3c3b3e15df0f7f827b42fda0aff062b85d65ea4a0cf505128589504aa1f6504b287b25090217f70fb582d1d3842c1890bfcaeda304ab0a25763c826fda8aa17ff05fc824f568aac7b95db485fdb68ab1e03758c751562c4a08610bfb87815ea91c4558fffbb19540aa090504d38769c3bae170f0ff78227d20aa16255102a7fc320ab16250f64bea8340ab1625063687ffd0f2a1f6d04768579c17ce0bb705cf833fdaf2a1ec9545075e562c4aa20505ff87f4d2a8aa8a0c3cac289418da1fff4aca82db42eda0ae70f7382adc3d6e1e9f0fbfa63e4157e0b590512b365413a6f4050b1287b242beedd250bcb736562c4a15ff0fe9b5fc547b21624cacac28943ffec515056985b4c3da609d30592832943d4a09a51564876ac175617ab0619858cc126616f30f05822ac16161e330ee5bda542b4e0ba705eba0794193df6958400831b5ea2af7154f8aa2a542d0215c90ee482c9c199e9545063b833a410c27352c54af2255d12a35c5424ab0a55c52b08170fdbbe493852b08010fd885895b12a0851062882944144ea5450602858142dae0cd724be82ee489965e3306616125612c2b9894c7ca4b93b12bd6252187bcc53d12b08676bf885f7b912b162504b287b248b7ebf15256787dad8a4a096105139218c104dbf158ff387edcf3819f158fc88309c16ae083724318285bee2b162505b2879955a2abb150fc88309c106e48d361326ec57d62a08677bb885f7bd62be31504b08289c102ef315a56787dac104eec7959a278c5731f2ac657e8aae395ea49fd158fd882dc43c6e1fb77d68a4d135a2b0b2705abbddc4199df5158fff8239c19ce08b7065b8313d96c9c5158512a8b9416b20c010438858943ffec2150420825842be20a2705938219c19ceba15047cb8d9416aaae150f13bd85594ca0826d70ac58943c0add65040b7d856102e0c050b0287a9c154e729719c882d9c2ea29014dd0ae685410c20826cd0ac58943c4e1ec971b28209d242a08170fe9988bb242b0a2505fc824f5f4d1c2158fffb3b95d82a08b7065b8313d56c9ec158438858952fca1f910f7882d5c106ed7e5049ba805411f2096506b282cdd1fca412f0602858143dae0ad7394b85d446722901585c685f454311a0158b12abf95efca1e576ea287b2447eab49961326bf962c4a1fd347f2ed26410edf7e584308285b6fcbec79050b75f97468a0a16cbf2c200531f281e570f2b4f942d0209570b12aaf95dfe20cced5f2c28942f46093d05fc8920d4f71d3e58400831b5d3ca0ae50b7287b9413ca17d70580a97954a8a08f90b12ab1952bca17df0f0299a3b2bcb17a3049ea16a34bcb0a250b1287f4c2fbe795305fcbe6a558c9e9e58b12ac69563ca1fd37a0287edb63cba545047cbf4955e91e1e58b1287b25bdcaac64c0f2c575c3e1e0c1f4bd277b97b992668f58d2a4d143c6dcee58400858943ffe1f0104408309c2b4e08e74c7c8799db5cabae58f64a5193b5cb1625797287f4c3fce093d7172ae623e5cb92e55cc4824f571c992e58f33b8b9616eaac64d172c2004144a16250fff8796416ca17650f32b63942e02088104b08309c2b4e08e70fe3b5fc43fce0bf9049eab9a371cbd7f10ff37639610e20a250fffabd943f2216f10f7882d5c106e0cb77fb285e8c17f2093d44747fd9610ee4acf0fb58285ddf528b44d7b2c200418da1fff44b2b6d942b921dc9059387c3c189ebb656bf88333b76cb093d48f476d963ffe8b650673aad96193ecb658fafb819316cb087176b2857c410cec36571b2c259dd8f20826e1b2ff594c45e0816feb2c289417f2dd65849ebe9a4104ded658400831b52f4a0ae50b7287b9413ca0c1f0580a159517b2165ec2b2c2894152e0b753b27bddc42d4a79537cd485f7b12cb08010fd8828943ffe0c810540821442ca20a270aeb822dde80a1fb7318592b3c69ea16570fb5877e44f42af490fa6834dc107a35c505c68595413960be506198352c3be9ca65851285fe524ca0b6765a4b19a324cb1fff4bd28327d8b71c265843887ffc3de20cb7786488fd410edec65867ab119358cb1e17054b87f1c182e08570bcba5e9328cb7db354509c1dd2f49c465851287ffc3efe0cff0473822dc189e089f0faf82e5c2eb21fff763c87dd4197de065851287ffd7f4af7a504e9bbe937f4b0a250fff82fe5df4b16ff05cbbb1e57d720cbefbd2c7ffd8b72ec7905cb65e97474a0a3f6dd2833d5774ab9d9045f6ee97d8f21d96edd2f2e9415ea1d97763c822fb974bd5250503825ac3cd65ff30f7b821843b2da3a5f4d28787d5b4a1e754ed2aea941a3d9da585ba8325bdb4b093d6b346b6972b4a2ac90bd5824cc3c66224d064b65696144ab9a50bd1824f417f2ec410b8f6e69610be89996abc8325bd34bf52558d2833d43d2eec79371c6c697ad4ae1a548d2c21843d2de1a58512858943bf208610f50bda943eca0965629287dac959e59535edc7da962c4af405469275a962c4adaa50f64b2d1419ee8345057baea963d42b9d8ed52e7c95814a083f067b9633cf53e1f6b060d82c6c2fb61e3b0f8382d1c2c4ad7257c9287f4c3c0a1ea10bd882ec4187e1e9752529856c6b8ae30541d869297c912e28937b09fd3de3c2083d1ae29d2d43f5e08e30fb18772ce0c60a4305e1824cd08f2fc84e052c7a85e80ab9d95892bfd2415ed9f258b12bb1e43d2eb7257a02bbfc56249b725b6a78585bae4b17a3049ebeee3ce4b0c010b1287ffc143e175f046f82e043f02d325047b87b242d2e) (ReplayFast.packedGroup 6 0x1e3f059f8a245eba98b0d8fff832f415be09ff047f8289416b2a775049f829355031bd0d85128589414da0ae30fffa7fd53c1a0c1d050e85874197a16130f098279c136e0adf04ff823fdf7ea1df70f6487e5c2eb2a7750b12bb1e4127a093f7da485afd1e6ad7d52ff987f4db8419e0dd7068213dcfe9ae0d8512ad8351c1b168f0fa7a1fd36c1b16250fffa4834106e0cb70f5b82eddf7ea1e570f64858dc142e2711763ca9dd4127a08770fe9904bb241b1fff6a0687dfc19fe0ce70faf8237df7ea0b97051287ffc2eb2a775049ebecd42c7dd40d8512b40357fea0a250571b7fd413060a130f7f8315c2eb2a7750b1282cfc127aabb5714a7403618020a410433a27542cce093d71aa8205b7feb15df4bfa77fd64e22f5f4cffac28943ffe096106138349c11ce16e70ef3a5fd616b2f5f4f3fac289412fe0b594efa61fd616b2dbf4fdfac9c4537eadbf584a7be89337ebcbf5065eb9c654ee9cbf5cefaacfd410c20c56d9fac300547ea1e416aaa858db47eb1fff7efa8237d38e9fdf58600bd7d41482e6d4cefac7ffc3ece1f370b3f82dfdebebd9f50bb385cdc3f1e0b5f0baf879fc1afe0a25743a828fbb3eb080148fa85a04151e164f05a787a3d4eea093d779a647d618da0ce3437a87db41b060b830af3856dc3bbe0d3f0512b8d5417fe09d36aaa856342c9a0bf70bfc940fc18c586f58400bcbd411021fa70573a9dd414cee355049e87f9be5eb16250636b93d416da0ab70f4f85b7d39ea15f70f64bdcd43c7d9cf58b12878fda9ea1fd3052685e5c19ea8d44ea7ac2895ab6a15fef27ac2005d1ea0a810feb828dd4eea093d71aa87edbd1eb0a25487a8339414be83350fef8274dbd6990f5fbbaafdd418bea3a5738c8baa45121bf75c7baa8e9519aa164d738c824f43fed8f75f1aa9e54beeeba775062fb9dd5c6aa17def3baf91d41449a7758600821c43ffed9b552ba879043f2209f1061382d5c196e09b70bdb8285c2c6e1625679a824dc15eaf57546ba85e8c3fa6f1351c62ac6d5fa698d75cb4c821dbeaeb0a2505268593410eeb2750f2b695d6144a1fff673a8255c3e1e0a8f0fc78313c3c9e174f0f47a85d4149a164d0667b56d418eda175851285895a2aae35506678274d796a0c770f64b5cd39ceb0a6d0fffa49d4183a0a1d0b7385adc11fe1f977aea828959e6afb490b5fb49d4149a164d0eff877dd64eb09d344da749d63d429898c93ac7ffd48ea08e7045b8237c2cfe0b97763aa71d7aaaa6604f63ad98143ffeb47504a68218413edb475851287ffc2dfee47585fcbe6d348eb0a25643a85d9c2e6e175f05bfbd755d0ebefd504e9b46d390eb08010fd882895ef6a0851062887f5c182eafb50fdb8274c146ed5550ac685935c661afb5c7da82934146d8fb5eaaa828dbef6bbdb579da82b8d536a87d57dea8284c18ae9bb50bff889f503699bb58b1285e8d576b08614d9a878142fedf3b58fd38779d73121fc70f3a82dd43cce0a670f50a63e37b6b0a250ac6a56d43bcef5d50526859343fce16276adac274d796995b5fdea829342c9a320f7e9abe6d6144a09d360da766d610e21df10593a0f53536b8d5505efa1f53136b0a250bfcb06d3636b0b8d059b746d6147e82b5466aaf2d5dfa9c1b58bd1a06d77d6aaf35054b6fad71d6adeb58fff8237c3dbe0a5f5e5abfcd31d6bd6b504bfaf2d50569d6b58fffb1ad4196e09b7533471ad63ffe9ab5049f858fd796afbb8cd5ae6da5156a1f97558487efb156bfeb9049eb8ad50faa8549062b78ad62c9acb0955848585b056b0b7f505a828fb796b0a25045885fe5696a17670fc7879fddb4a1dbeda5ac31b5096a176d0573824f56c4233f0c25ae63243ffe98b50473b7413316b093d4db48569c3f4e1de70533ae6243cea1fc77dd4bada3416b17670b9b87c7d4e69ff3586728319c186e0bdf4b9a7bcd7c6aa0cced79ac5e8d6751cf3585babe7531e6bfb497edc7dcd62c9ad1556b9ae9b54bfe59735f3928593411eda7358fff87cdd21aa167efd9ac7ffc196e0c9f47ea66cd62c4a0a6d6bea87f4c149a83350f0ea70842feed15504a38c204bfe58335cfeaa3353fa6b1fff5a9a8349c3f4e1767047385b9c14cee3550ff36d4d610e216250fffba0d5f44afbd5709a827c4196e09b7043b87f4c149af1350430a7753e26b16250f2b87b256fca412ef09ac7ffd7c6a08df0f6f82f7dbfa9be358b12829b415c61fff691a830742c261e13047f877fc3fa60a4d431a82185fba986358efba68d419ea99557edc668d6bfe61f970bb5bb1e43ed616bf7da4a9d23a46b1fff5e1a85dfc2dfe085f7c92a2f548d9dbc358b1282b8c3ffe8435060982bfc3fa60a4d68aaa2f542fee1e052ff9af515384184358fffbbf5519aa0c9f45eaa3f53d06b16250fff87e441aae15d70feb85cdc116e16b70edb828dc3f6e0a4d5d72a0ec3bfab1fdf4feac2935ce49efd58fff859fd19aa177ec7eac7ffd2faa16ff6bead1b3df24997d58fffb55556aaa0a4d04fb61f57ce4a97a4fdeac7ffc2c7e0a5f049f828fc2c6e0b3f42ea62f563ffe086163e0b0f5547aa9b690b7f68f5736d29dd4e1eac5e8d7ba983d584f3a2753fbab1f975eeac7ffc172e9dd5850b8315c14ae1697466abd756144a0a5f049f828fc131e0a673ed4a175773aaa3a4fcead443df5a9b9d58f1fa4694144a2ea90b9f8274df77189d5860087ffc18820a4104b08289c19ce1ee705f3b9b542b1a0a250b33829342c9a08170f1382d9c13a617f94b6af3d2491a5e6d5eaaa8599b4dab176b0fb582b1dda49fad58438bed556602d2d504f8826dc2c6e48d30f2b85935aaa9d2d58571a9355f9aa1613049f8293501a9fcd58438bb3543be2e3550b337b357e9aa0b7f051fa3356149a97a4fa6af935592aae9a56aaa82cfbc9ab158d72aa6935751aa1667049f82cfc147e173f4bd2bdd55f771a8d5dbaaa3d55feaaa0d504bf82dfd21ab1ef70b26a5e9341ab80d50ac6a155301ab99556aaa7fd5610e21df104f385f9c3c4e164d0f50b11531eab955505127dd562b1a)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0xb58d8fd8828943ffee98d0fc885dc4144e0d57045b85adc3b6e97f4f4c6c7ffdb51a090504d38769c3bae088f0ff78207c3e3e089f054f85a7c2b3e1d9f0b0f82895751a09d3049e82fe5cd1a178d4b6a82c7bcd1b162505bb859343d92a6d554346ea37c6aa1f9eed46c28957a1aca8d0693a3833951b08710fffaf2343be2086706738279d13aa16670526824f4102dbc8d8438828943ffee88d04f88309c106e0cb70f5b82edc2c6e0a4d0b26821dc3cae09d30bfc82d64127ad6b4f446c28943ffe8b0d68468260d2fea0cfee846c28943ffef70d0fbf8239c3ebe0b5953ba858fc127a35c50b7f82534a1a609f6fb86c28957feadb0d051289c45ebea0b3f0bfb82935ab6a17feed86c79342c9a) (ReplayFast.packedGroup 0 0x51287ffd6b1a09c9059382d5c2e1e0c4f0f2785d3d2fe9))))))

private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check : (ReplayFast.runProg 8 (ReplayFast.evenMask 8) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = neg 4 ||| neg 20 ||| pos 36 ||| neg 43 ||| pos 45 ||| neg 56 ||| pos 72 ||| pos 84 ||| neg 103 ||| pos 106 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 4 ||| neg 20 ||| pos 36 ||| neg 43 ||| pos 45 ||| neg 56 ||| pos 72 ||| pos 84 ||| neg 103 ||| pos 106) :=
  ReplayFast.finish_target 8 8 (ReplayFast.good4_fromStore2 (Replay.init h0)) pr check

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  C5SharedInput.rootMap_claims (Replay.init (Packed33Bank.Shared0.bankLink m sz extraU0 extraU1)) _

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 4 ||| neg 20 ||| pos 36 ||| neg 43 ||| pos 45 ||| neg 56 ||| pos 72 ||| pos 84 ||| neg 103 ||| pos 106)) (b4 : f 4 = true) (b20 : f 20 = true) (b36 : f 36 = false) (b43 : f 43 = true) (b45 : f 45 = false) (b56 : f 56 = true) (b72 : f 72 = false) (b84 : f 84 = false) (b103 : f 103 = true) (b106 : f 106 = false) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [9, 41, 72, 87, 90, 113, 144, 168, 207, 212] := by
    by_contra hno
    have : (neg 4 ||| neg 20 ||| pos 36 ||| neg 43 ||| pos 45 ||| neg 56 ||| pos 72 ||| pos 84 ||| neg 103 ||| pos 106).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 9 : Nat) ||| 2 ^ 41 ||| 2 ^ 72 ||| 2 ^ 87 ||| 2 ^ 90 ||| 2 ^ 113 ||| 2 ^ 144 ||| 2 ^ 168 ||| 2 ^ 207 ||| 2 ^ 212).testBit k = false
      have h9 : (2 ^ 9 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h41 : (2 ^ 41 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h72 : (2 ^ 72 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h87 : (2 ^ 87 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h90 : (2 ^ 90 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h113 : (2 ^ 113 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h144 : (2 ^ 144 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h168 : (2 ^ 168 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h207 : (2 ^ 207 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h212 : (2 ^ 212 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h9, h41, h72, h87, h90, h113, h144, h168, h207, h212]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 9/2=4 by decide, show 9%2=1 by decide] at ek; simp [b4] at ek
  · rw [show 41/2=20 by decide, show 41%2=1 by decide] at ek; simp [b20] at ek
  · rw [show 72/2=36 by decide, show 72%2=0 by decide] at ek; simp [b36] at ek
  · rw [show 87/2=43 by decide, show 87%2=1 by decide] at ek; simp [b43] at ek
  · rw [show 90/2=45 by decide, show 90%2=0 by decide] at ek; simp [b45] at ek
  · rw [show 113/2=56 by decide, show 113%2=1 by decide] at ek; simp [b56] at ek
  · rw [show 144/2=72 by decide, show 144%2=0 by decide] at ek; simp [b72] at ek
  · rw [show 168/2=84 by decide, show 168%2=0 by decide] at ek; simp [b84] at ek
  · rw [show 207/2=103 by decide, show 207%2=1 by decide] at ek; simp [b103] at ek
  · rw [show 212/2=106 by decide, show 212%2=0 by decide] at ek; simp [b106] at ek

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
  have b4 : CertH5.Sinz.extAssign p w 4 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (4 : Nat) = CertH5.slot 3 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (3, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 3 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b20 : CertH5.Sinz.extAssign p w 20 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (20 : Nat) = CertH5.slot 19 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (19, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 19 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b36 : CertH5.Sinz.extAssign p w 36 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (36 : Nat) = CertH5.slot 35 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (35, true, false) (by decide)).mp ⟨i, (coord (q i) 35 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b43 : CertH5.Sinz.extAssign p w 43 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (43 : Nat) = CertH5.slot 42 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (42, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 42 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b45 : CertH5.Sinz.extAssign p w 45 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (45 : Nat) = CertH5.slot 44 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (44, true, false) (by decide)).mp ⟨i, (coord (q i) 44 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b56 : CertH5.Sinz.extAssign p w 56 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (56 : Nat) = CertH5.slot 55 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (55, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 55 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b72 : CertH5.Sinz.extAssign p w 72 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (72 : Nat) = CertH5.slot 7 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (7, false, false) (by decide)).mp ⟨i, (coord (q i) 7 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b84 : CertH5.Sinz.extAssign p w 84 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (84 : Nat) = CertH5.slot 19 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (19, false, false) (by decide)).mp ⟨i, (coord (q i) 19 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b103 : CertH5.Sinz.extAssign p w 103 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (103 : Nat) = CertH5.slot 38 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (38, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 38 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b106 : CertH5.Sinz.extAssign p w 106 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (106 : Nat) = CertH5.slot 41 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (41, false, false) (by decide)).mp ⟨i, (coord (q i) 41 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  exact Packed33Bank.L1Data.block (CertH5.Sinz.extAssign p w) result b4 b20 b36 b43 b45 b56 b72 b84 b103 b106


theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.H2 :=
  (Packed33Bank.R0.main Packed33Bank.L0Proof Packed33Bank.L1Proof)
