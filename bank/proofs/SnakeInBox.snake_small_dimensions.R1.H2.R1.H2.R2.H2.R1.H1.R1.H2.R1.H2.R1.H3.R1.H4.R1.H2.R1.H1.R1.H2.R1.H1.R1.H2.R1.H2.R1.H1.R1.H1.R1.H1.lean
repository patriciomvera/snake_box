import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1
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


namespace Packed34Bank.R0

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
((∃ i, q i = (fun h : Fin 6 => (47 : Nat).testBit h.val) ∧ s i = s 0) ↔ True) →
  (∀ z ∈ ([(7,false,true),(61,true,true),(31,true,true),(55,true,true),(41,false,false),(52,true,false),(47,true,true),(41,true,false),(42,true,true),(63,true,false)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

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
((∃ i, q i = (fun h : Fin 6 => (47 : Nat).testBit h.val) ∧ s i = s 0) ↔ True) →
  (∀ z ∈ ([(7,false,false),(61,true,true),(31,true,true),(55,true,true),(41,false,false),(52,true,false),(47,true,true),(41,true,false),(42,true,true),(63,true,false)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

theorem main : H1 → H2 → OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.H1 := by
  intro A B s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 jall
  by_cases en : ∃ i, q i = (fun h : Fin 6 => (7 : Nat).testBit h.val) ∧ (s i == s 0) = false
  · exact A s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 (fun z hz => by
      rcases List.mem_cons.mp hz with rfl | hmem
      · exact ⟨fun _ => rfl, fun _ => en⟩
      · exact jall z hmem)
  · exact B s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 (fun z hz => by
      rcases List.mem_cons.mp hz with rfl | hmem
      · exact ⟨fun h => False.elim (en h), fun h => by cases h⟩
      · exact jall z hmem)

end Packed34Bank.R0

namespace Packed34Bank.Shared0
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def bank : Replay.Store :=
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (.fork (leaf 738238467) (leaf 1275109379)))) (.fork (.fork (leaf 2348851203) (.fork (leaf 4496334851) (leaf 738254851))) (.fork (leaf 1275125763) (.fork (leaf 2348867587) (leaf 4496351235))))) (.fork (.fork (.fork (leaf 1275158531) (.fork (leaf 2348900355) (leaf 4496384003))) (.fork (leaf 2348965891) (.fork (leaf 4496449539) (leaf 4496580611)))) (.fork (.fork (leaf 638797008801739530532833755139) (.fork (leaf 9060786307) (leaf 13087318147))) (.fork (leaf 13087334531) (.fork (leaf 10939883651) (leaf 13087367299)))))) (.fork (.fork (.fork (.fork (leaf 13087432835) (.fork (leaf 955748349207967563039883952259) (leaf 1089541))) (.fork (leaf 7147429601283) (.fork (leaf 11545476112387) (leaf 20341569134595)))) (.fork (.fork (leaf 37933755179011) (.fork (leaf 11545744547843) (leaf 20341837570051))) (.fork (leaf 37934023614467) (.fork (leaf 20342374440963) (leaf 37934560485379))))) (.fork (.fork (.fork (leaf 37935634227203) (.fork (leaf 78582687194285503361908741) (leaf 90718904295555))) (.fork (leaf 81923079708803) (.fork (leaf 108311358775427) (leaf 90719709601923)))) (.fork (.fork (leaf 108311895646339) (.fork (leaf 108312969388163) (leaf 117273036364967636236304517))) (.fork (leaf 1105927) (.fork (leaf 8246941245443) (leaf 12644987756547))))))) (.fork (.fork (.fork (.fork (.fork (leaf 21441080778755) (leaf 39033266823171)) (.fork (leaf 12645390409731) (.fork (leaf 21441483431939) (leaf 39033669476355)))) (.fork (.fork (leaf 21442020302851) (.fork (leaf 39034206347267) (leaf 39035280089091))) (.fork (leaf 79187223900077411688054791) (.fork (leaf 83022725570691) (leaf 91818818592899))))) (.fork (.fork (.fork (leaf 109411004637315) (.fork (leaf 91819355463811) (leaf 109411541508227))) (.fork (leaf 109412615250051) (.fork (leaf 117877573070759544562450567) (leaf 1122313)))) (.fork (.fork (leaf 13745036271623) (.fork (leaf 40133315338247) (leaf 22541666164743))) (.fork (leaf 40133852209159) (.fork (leaf 40134925950983) (leaf 13745036271621)))))) (.fork (.fork (.fork (.fork (leaf 40133315338245) (.fork (leaf 22541666164741) (leaf 40133852209157))) (.fork (leaf 40134925950981) (.fork (leaf 22541666230281) (leaf 40133852274697)))) (.fork (.fork (leaf 40134926082057) (.fork (leaf 79790579942186610048679940) (leaf 79791760533807327459983364))) (.fork (leaf 79791760605864921497911300) (.fork (leaf 79791760605869319544422404) (leaf 79791760605869320014209030))))) (.fork (.fork (.fork (leaf 79791760605869320014209028) (.fork (leaf 84122371432583) (leaf 92918464454791))) (.fork (leaf 110510650499207) (.fork (leaf 92919001325703) (leaf 110511187370119)))) (.fork (.fork (leaf 110512261111943) (.fork (leaf 84122371432581) (leaf 92918464454789))) (.fork (leaf 110510650499205) (.fork (leaf 92919001325701) (leaf 110511187370117)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 110512261111941) (leaf 92919001391241)) (.fork (leaf 110511187435657) (.fork (leaf 110512261177481) (leaf 110512261243017)))) (.fork (.fork (leaf 118482109776551452418818180) (.fork (leaf 1138699) (leaf 14844279480323))) (.fork (leaf 14844413698051) (.fork (leaf 23641312026627) (leaf 41233498071043))))) (.fork (.fork (.fork (leaf 85221614641283) (.fork (leaf 85221748859011) (leaf 94018647187587))) (.fork (leaf 111610833232003) (.fork (leaf 1155085) (leaf 15944059559941)))) (.fork (.fork (leaf 24740152582149) (.fork (leaf 42332338626565) (leaf 24740957921293))) (.fork (leaf 42333143965709) (.fork (leaf 24740957888517) (leaf 42333143932933)))))) (.fork (.fork (.fork (.fork (leaf 42334217674757) (.fork (leaf 42334217805837) (leaf 80999653353768227677749252))) (.fork (leaf 81000833945388945089052676) (.fork (leaf 81000834017446539126980612) (leaf 81000834017453136196747268)))) (.fork (.fork (leaf 86321394720901) (.fork (leaf 95117487743109) (leaf 112709673787525))) (.fork (leaf 95118293082253) (.fork (leaf 112710479126669) (leaf 112711552868493))))) (.fork (.fork (.fork (leaf 112711552835717) (.fork (leaf 112711552966797) (leaf 119691183188135269071143044))) (.fork (leaf 1171471) (.fork (leaf 17043571204103) (leaf 43431850270727)))) (.fork (.fork (leaf 43432789811215) (.fork (leaf 43432789794823) (leaf 43433863536647))) (.fork (leaf 43433863667727) (.fork (leaf 81604190059559036492267526) (leaf 81605370651179753903570950))))))) (.fork (.fork (.fork (.fork (.fork (leaf 81605370723237347941498886) (leaf 81605370723245044590043146)) (.fork (leaf 81605370723245044522893318) (.fork (leaf 87420906365063) (leaf 96216999387271)))) (.fork (.fork (leaf 113809185431687) (.fork (leaf 96217938927759) (leaf 113810124972175))) (.fork (leaf 113811198713999) (.fork (leaf 113810124955783) (leaf 1187857))))) (.fork (.fork (.fork (leaf 82209907429036952849072140) (.fork (leaf 82209907429036952849072136) (leaf 82209907429036952849055752))) (.fork (leaf 120899075936032527735685256) (.fork (leaf 120900256527653245146988680) (leaf 120900256599710839184916616)))) (.fork (.fork (leaf 120900256599719085723467916) (.fork (leaf 120900256599719085723467912) (leaf 120900256599719085723451528))) (.fork (leaf 1204243) (.fork (leaf 14844816416771) (leaf 14844950634499)))))) (.fork (.fork (.fork (.fork (leaf 28039358603267) (.fork (leaf 45631544647683) (leaf 85222151577731))) (.fork (leaf 85222285795459) (.fork (leaf 98416693764227) (leaf 1220629)))) (.fork (.fork (leaf 15944596496389) (.fork (leaf 29139004497941) (leaf 29138736029701))) (.fork (leaf 29139004465157) (.fork (leaf 83418980840614172431630340) (leaf 83418980840616371454885892))))) (.fork (.fork (.fork (leaf 86321931657349) (.fork (leaf 99516339658901) (leaf 99516071190661))) (.fork (leaf 122109329903209914249134212) (.fork (leaf 122109330011298504329281668) (leaf 1237015)))) (.fork (.fork (leaf 30238650343447) (.fork (leaf 47830836387863) (leaf 30238247673863))) (.fork (leaf 47830433718279) (.fork (leaf 47832447000599) (leaf 47830836371463))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 47832447049751) (leaf 47832446984199)) (.fork (leaf 84022336846697872777953286) (.fork (leaf 87421443301511) (leaf 100615985504407)))) (.fork (.fork (leaf 118208171548823) (.fork (leaf 100615582834823) (leaf 100615985488007))) (.fork (leaf 122712686017380005652349062) (.fork (leaf 122713866609000723063652486) (leaf 122713866717087114120544390))))) (.fork (.fork (.fork (leaf 122713866717090412655427718) (.fork (leaf 1253401) (leaf 13745439023113))) (.fork (leaf 31337759301653) (.fork (leaf 84626873552489231146975240) (leaf 84628054144109948558278664)))) (.fork (.fork (leaf 84628054252200188107210772) (.fork (leaf 84628054252200188107210760) (leaf 84628054252200188107194376))) (.fork (leaf 101715094462613) (.fork (leaf 119307280507029) (leaf 119309428007063)))))) (.fork (.fork (.fork (.fork (leaf 119309428007061) (.fork (leaf 123317222723171364021371016) (leaf 123318403314792081432674440))) (.fork (leaf 123318403422878472489566344) (.fork (leaf 123318403422882320981606536) (leaf 123318403422882320981590152)))) (.fork (.fork (leaf 26) (.fork (leaf 154) (leaf 2080612379))) (.fork (leaf 1946378259) (.fork (leaf 1946378251) (leaf 3959660571))))) (.fork (.fork (.fork (leaf 2080595987) (.fork (leaf 3959644171) (leaf 698225385127853240133640929290))) (.fork (leaf 10671595675) (.fork (leaf 12550643867) (leaf 14698127515)))) (.fork (.fork (leaf 14698143899) (.fork (leaf 14698111123) (leaf 1015176725534081272640691126410))) (.fork (leaf 1286173) (.fork (leaf 15944730714125) (leaf 33537051025429))))))) (.fork (.fork (.fork (.fork (.fork (leaf 51129237069845) (leaf 33537051025421)) (.fork (leaf 51129237069837) (.fork (leaf 85837127663781805736230924) (leaf 86322065875085)))) (.fork (.fork (leaf 103914386186389) (.fork (leaf 121506572230805) (leaf 124527476834463938610626700))) (.fork (leaf 1302559) (.fork (leaf 17044242358287) (leaf 34636696870935))))) (.fork (.fork (.fork (leaf 52228882915351) (.fork (leaf 34636696870927) (leaf 52228882915343))) (.fork (leaf 52231030431771) (.fork (leaf 86441664369572614550765582) (leaf 87421577519247)))) (.fork (.fork (leaf 122606218076311) (.fork (leaf 125132013540254747425161358) (leaf 1318945))) (.fork (leaf 53330676293663) (.fork (leaf 53330676293661) (leaf 53330676293657)))))) (.fork (.fork (.fork (.fork (leaf 53330676293649) (.fork (leaf 106113677910169) (leaf 106113677910161))) (.fork (leaf 106113677893785) (.fork (leaf 106113677893777) (leaf 106113677861009)))) (.fork (.fork (leaf 1335331) (.fork (leaf 21442960056323) (leaf 54428308889603))) (.fork (leaf 54428443107331) (.fork (leaf 54428711542787) (leaf 54429248413699))))) (.fork (.fork (.fork (leaf 124805644050563) (.fork (leaf 124805778268291) (leaf 124806046703747))) (.fork (leaf 1351717) (.fork (leaf 29140078370853) (leaf 24741763391493)))) (.fork (.fork (leaf 55528357437477) (.fork (leaf 29139809902597) (leaf 55528894308389))) (.fork (leaf 55528088969221) (.fork (leaf 88255274378863047984037892) (leaf 88255274414891845003001860)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 88255274414894044026257412) (leaf 99517413531813)) (.fork (leaf 95119098552453) (.fork (leaf 125905692598437) (leaf 99517145063557)))) (.fork (.fork (leaf 125906229469349) (.fork (leaf 125905424130181) (leaf 99517413499013))) (.fork (leaf 125906229502117) (.fork (leaf 125905692565637) (leaf 125906229436549))))) (.fork (.fork (.fork (leaf 126943852662114104741478532) (.fork (leaf 126945623585576177102004386) (leaf 126945623585573977877397636))) (.fork (leaf 126945623585576176900653188) (.fork (leaf 1368103) (leaf 30239724216359)))) (.fork (.fork (leaf 25841275035655) (.fork (leaf 56628003282983) (leaf 30239321546759))) (.fork (leaf 56628540153895) (.fork (leaf 56627600613383) (leaf 88859811120685952419553314)))))) (.fork (.fork (.fork (.fork (leaf 88859811084653856798556166) (.fork (leaf 88859811120685952352403462) (leaf 100617059377319))) (.fork (leaf 96218610196615) (.fork (leaf 127005338443943) (leaf 100616656707719)))) (.fork (.fork (leaf 127005875314855) (.fork (leaf 127004935774343) (leaf 100617059360903))) (.fork (leaf 127005875364007) (.fork (leaf 127005338427527) (leaf 127005875298439))))) (.fork (.fork (.fork (leaf 127548389367904913555996806) (.fork (leaf 127550160255335989672951942) (leaf 127550160291364786691915910))) (.fork (leaf 127550160291368085226799238) (.fork (leaf 1384489) (leaf 57727112224777)))) (.fork (.fork (leaf 89462576903014139050622984) (.fork (leaf 89464347826477860678582308) (leaf 89464347790445215167578120))) (.fork (leaf 89464347826477860678582280) (.fork (leaf 89464347826477860678565896) (leaf 101716168335525))))))) (.fork (.fork (.fork (.fork (.fork (leaf 128104447402149) (.fork (leaf 128152926073696271925018760) (leaf 128154696997159993552978084))) (.fork (leaf 128154696961127348041973896) (.fork (leaf 128154696997156145060937864) (leaf 128154696997159993552978056)))) (.fork (.fork (leaf 128154696997159993552961672) (.fork (leaf 90068884532266470469812234) (leaf 90068884532267569981440010))) (.fork (leaf 128759233702948603344208010) (.fork (leaf 128759233702949702855835786) (leaf 1417261))))) (.fork (.fork (.fork (leaf 90671650296583557193433100) (.fork (leaf 90673421238059478307651620) (leaf 90673421184014633310388236))) (.fork (leaf 90673421238059478307651596) (.fork (leaf 90673421238059478307602444) (leaf 95119232770189)))) (.fork (.fork (leaf 130303739125925) (.fork (leaf 129361999467265690067828876) (leaf 129363770408741611182047396))) (.fork (leaf 129363770354696766184784012) (.fork (leaf 129363770408741611182047372) (leaf 129363770408739961713229964)))))) (.fork (.fork (.fork (.fork (leaf 129363770408741611181998220) (.fork (leaf 1433647) (leaf 61026049810471))) (.fork (leaf 61027123585067) (.fork (leaf 61027123585063) (leaf 91276186993368266130636814)))) (.fork (.fork (leaf 91277957943850287122169894) (.fork (leaf 91277957880799342247591950) (leaf 91277957943850287122137102))) (.fork (leaf 105015105904807) (.fork (leaf 96218744414351) (leaf 131403384971431))))) (.fork (.fork (.fork (leaf 105015105904783) (.fork (leaf 131404458746027) (leaf 105015105872015))) (.fork (leaf 129966536164050399005032590) (.fork (leaf 129968307114532419996565670) (leaf 129968307114532419996565646)))) (.fork (.fork (leaf 129968307114532419996532878) (.fork (leaf 1450033) (leaf 62126769446959))) (.fork (leaf 62126769446957) (.fork (leaf 62126769446953) (leaf 62126769446929)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 106114751783085) (leaf 106114751783081)) (.fork (leaf 106114751783057) (.fork (leaf 106114751766697) (leaf 106114751766673)))) (.fork (.fork (leaf 106114751733905) (.fork (leaf 92487031319405306755432466) (leaf 92487031319406406267060242))) (.fork (leaf 131177380490087439629828242) (.fork (leaf 131177380490088539141456018) (leaf 1482805))))) (.fork (.fork (.fork (leaf 33538661834773) (.fork (leaf 93089501971846011145191444) (leaf 93091568025198314593337380))) (.fork (leaf 93091568025198314593337364) (.fork (leaf 93091568025196665124454420) (leaf 93091568025198314593222676)))) (.fork (.fork (leaf 134702859460787) (.fork (leaf 134702322573461) (leaf 134702859460773))) (.fork (leaf 134702322458773) (.fork (leaf 131781917195880447467733156) (leaf 131781917195880447467733140)))))) (.fork (.fork (.fork (.fork (leaf 131781917195880447467618452) (.fork (leaf 1499191) (leaf 34638307680279))) (.fork (leaf 65425170161703) (.fork (leaf 93694038668630720082395158) (leaf 93696104730989123407855654)))) (.fork (.fork (leaf 93696104730989123407855638) (.fork (leaf 93696104703966975552176150) (leaf 93696104730989123407757334))) (.fork (leaf 132384387839312852956790934) (.fork (leaf 132386453901671256282251430) (leaf 132386453901671256282251414))))) (.fork (.fork (.fork (leaf 132386453901671256282153110) (.fork (leaf 1515577) (leaf 35737953558581))) (.fork (leaf 35737953558569) (.fork (leaf 35737953558553) (leaf 66524816023607)))) (.fork (.fork (leaf 35737953542185) (.fork (leaf 35737953542169) (leaf 66524816023605))) (.fork (leaf 35737953443865) (.fork (leaf 66524816023593) (leaf 66524816023577))))))) (.fork (.fork (.fork (.fork (.fork (leaf 106115288719541) (leaf 106115288719529)) (.fork (leaf 106115288719513) (.fork (leaf 136902151184567) (leaf 106115288703145)))) (.fork (.fork (leaf 106115288703129) (.fork (leaf 136902151184565) (leaf 106115288604825))) (.fork (leaf 136902151184553) (.fork (leaf 136902151184537) (leaf 1531963))))) (.fork (.fork (.fork (leaf 67624059232283) (.fork (leaf 67624193450011) (leaf 67623924949019))) (.fork (leaf 67623924883483) (.fork (leaf 138001394393243) (leaf 138001528610971)))) (.fork (.fork (leaf 138001260109979) (.fork (leaf 138001260044443) (leaf 1548349))) (.fork (leaf 35738221977645) (.fork (leaf 35738221977629) (leaf 68723839311925)))))) (.fork (.fork (.fork (.fork (leaf 35738221912093) (.fork (leaf 68723839311917) (leaf 68723839311901))) (.fork (leaf 106115557138605) (.fork (leaf 106115557138589) (leaf 139101174472885)))) (.fork (.fork (leaf 106115557073053) (.fork (leaf 139101174472877) (leaf 139101174472861))) (.fork (leaf 1564735) (.fork (leaf 35738356211759) (leaf 35738356211743))))) (.fork (.fork (.fork (leaf 69823350956087) (.fork (leaf 35738356146207) (leaf 69823350956079))) (.fork (leaf 69823350956063) (.fork (leaf 96114251522628260181950494) (leaf 106115691372719)))) (.fork (.fork (leaf 106115691372703) (.fork (leaf 140200686117047) (leaf 106115691307167))) (.fork (leaf 140200686117039) (.fork (leaf 140200686117023) (leaf 134804600693310393056346270)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 192) (leaf 4362592317)) (.fork (leaf 4362592313) (.fork (leaf 4362592305) (leaf 4362592289)))) (.fork (.fork (leaf 4362575929) (.fork (leaf 4362575921) (leaf 4362575905))) (.fork (leaf 4362543153) (.fork (leaf 4362543137) (leaf 4362477601))))) (.fork (.fork (.fork (leaf 792320313167227029817276104736) (.fork (leaf 12953575613) (leaf 12953575609))) (.fork (leaf 12953575601) (.fork (leaf 12953575585) (leaf 17248559295)))) (.fork (.fork (leaf 12953559225) (.fork (leaf 12953559217) (leaf 12953559201))) (.fork (leaf 17248559293) (.fork (leaf 12953526449) (leaf 12953526433)))))) (.fork (.fork (.fork (.fork (leaf 17248559289) (.fork (leaf 12953460897) (leaf 17248559281))) (.fork (leaf 17248559265) (.fork (leaf 1109271653573455062324326301856) (leaf 1597507)))) (.fork (.fork (leaf 54430456635395) (.fork (leaf 54430590853123) (leaf 54430859288579))) (.fork (leaf 54431396159491) (.fork (leaf 124807791796355) (leaf 124807926014083))))) (.fork (.fork (.fork (leaf 124808194449539) (.fork (leaf 55530505183301) (leaf 42336097181701))) (.fork (leaf 55530236715013) (.fork (leaf 97926681115941660810297348) (leaf 97926681115943859833552900)))) (.fork (.fork (leaf 125907840344261) (.fork (leaf 112713432342661) (leaf 125907571875973))) (.fork (leaf 125907840311429) (.fork (leaf 136617030286623793684693124) (leaf 1630279))))))) (.fork (.fork (.fork (.fork (.fork (leaf 47834058006599) (leaf 56630151028807)) (.fork (leaf 56630687899719) (.fork (leaf 47833655336967) (leaf 56629748359175)))) (.fork (.fork (leaf 56630687948871) (.fork (leaf 47834057990151) (leaf 56630151012359))) (.fork (leaf 56630687883271) (.fork (leaf 98531217785703672605851654) (leaf 118211393167559))))) (.fork (.fork (.fork (leaf 127007486189767) (.fork (leaf 113812943986823) (leaf 118210990497927))) (.fork (leaf 127007083520135) (.fork (leaf 137221566992414602499211398) (leaf 1646665)))) (.fork (.fork (leaf 57730333745221) (.fork (leaf 57729259970569) (leaf 57730333745161))) (.fork (leaf 99135754527527676485877828) (.fork (leaf 99135164195684672269221896) (leaf 99135754491495030974873608)))))) (.fork (.fork (.fork (.fork (leaf 99135754527527676485877768) (.fork (leaf 99135754527527676485861384) (leaf 119310502125765))) (.fork (leaf 119311039013063) (.fork (leaf 119310502125705) (leaf 119311039013061)))) (.fork (.fork (leaf 128107132035269) (.fork (leaf 119310502109321) (leaf 128106595131529))) (.fork (leaf 128107668971721) (.fork (leaf 137825513366366805143617672) (leaf 137826103662177163849269384))))) (.fork (.fork (.fork (leaf 137826103698205960868233352) (.fork (leaf 137826103698209809360273544) (leaf 137826103698209809360257160))) (.fork (leaf 50033081294923) (.fork (leaf 99740291233316286277107722) (leaf 99740291233317385788735498)))) (.fork (.fork (leaf 138430640403998419151503498) (.fork (leaf 138430640403999518663131274) (leaf 1679437))) (.fork (leaf 59929625469003) (.fork (leaf 51132458688525) (leaf 59929625468941))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 100344827939109294114947140) (leaf 100344827885064449117683724)) (.fork (leaf 100344827939109294114947084) (.fork (leaf 100344827939109294114897932) (leaf 121509793849541)))) (.fork (.fork (leaf 130305886871749) (.fork (leaf 112713566560397) (leaf 121510062301381))) (.fork (leaf 130306155323589) (.fork (leaf 139034586759936223286427788) (leaf 139035177055746581992079500))))) (.fork (.fork (.fork (leaf 139035177109791426989342860) (.fork (leaf 139035177109789777520525452) (leaf 139035177109791426989293708))) (.fork (leaf 1695823) (.fork (leaf 61028197556295) (leaf 61029271330891)))) (.fork (.fork (leaf 61028197556239) (.fork (leaf 61029271330887) (leaf 61029271330831))) (.fork (leaf 100949364644900102929465414) (.fork (leaf 100948774286038799349235726) (leaf 100949364581849158054887438)))))) (.fork (.fork (.fork (.fork (leaf 100949364644900102929465358) (.fork (leaf 100949364644900102929432590) (leaf 131405666967751))) (.fork (leaf 131405532717255) (.fork (leaf 113813078204559) (leaf 122609439694991)))) (.fork (.fork (leaf 139639123456720932223631502) (.fork (leaf 139639713752531290929283214) (leaf 139639713815582235803861134))) (.fork (leaf 139639713815582235803828366) (.fork (leaf 139639713815581685712470158) (leaf 1712209))))) (.fork (.fork (.fork (leaf 62128917192783) (.fork (leaf 62128917192781) (leaf 62128917192777))) (.fork (leaf 62128917192721) (.fork (leaf 114912858317001) (leaf 114912858316945)))) (.fork (.fork (leaf 114912858284177) (.fork (leaf 114912724066449) (leaf 140244250521373594172883144))) (.fork (leaf 102158438020455122562727954) (.fork (leaf 1761367) (leaf 52232775721031))))))) (.fork (.fork (.fork (.fork (.fork (leaf 65427317923927) (leaf 52232775720983)) (.fork (leaf 52232641372183) (.fork (leaf 65427317907479) (leaf 103367511432038939215151174)))) (.fork (.fork (leaf 103366625961301253300994070) (.fork (leaf 103367511432038939215151126) (leaf 103367511405016791359471638))) (.fork (leaf 103367511432038939215052822) (.fork (leaf 103367511432038389123694614) (leaf 135804250415303))))) (.fork (.fork (.fork (leaf 142057860602720521998090390) (.fork (leaf 1777753) (leaf 53332287348809))) (.fork (leaf 66526963769431) (.fork (leaf 53332287348761) (leaf 66526963769417)))) (.fork (.fork (leaf 53332287234073) (.fork (leaf 66526963769369) (leaf 136903762043081))) (.fork (leaf 119311441666201) (.fork (leaf 136903761928345) (leaf 142662397308512430458568904)))))) (.fork (.fork (.fork (.fork (leaf 142661511833270045606740120) (.fork (leaf 142662397308512430458568856) (leaf 1794139))) (.fork (leaf 67626206978075) (.fork (leaf 67626341195803) (leaf 67626072694811)))) (.fork (.fork (leaf 67626072629275) (.fork (leaf 138003542139035) (leaf 138003676356763))) (.fork (leaf 138003407855771) (.fork (leaf 138003407790235) (leaf 1810525))))) (.fork (.fork (.fork (leaf 68725987057741) (.fork (leaf 53332555702301) (leaf 68725987057693))) (.fork (leaf 139103053652125) (.fork (leaf 143871470702081848601378972) (leaf 1826911)))) (.fork (.fork (leaf 53332690001999) (.fork (leaf 69825498701911) (leaf 53332690001951))) (.fork (leaf 53332689936415) (.fork (leaf 140202699579599) (leaf 140202699579551)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 140202699514015) (leaf 144476007398866557538582734)) (.fork (leaf 144476007398866557538582686) (.fork (leaf 1843297) (leaf 53332690051161)))) (.fork (.fork (leaf 53332690051153) (.fork (leaf 53332690051105) (leaf 53332690018385))) (.fork (leaf 53332690018337) (.fork (leaf 53332555800657) (leaf 53332555800609))))) (.fork (.fork (.fork (leaf 53332287299617) (.fork (leaf 106390194929471084095537232) (leaf 106390194929471084095537184))) (.fork (leaf 106390194929471084095471648) (.fork (leaf 106390194929471083827036192) (leaf 106390194929469984315408416)))) (.fork (.fork (leaf 98) (.fork (leaf 226) (leaf 6913040483))) (.fork (leaf 7718346851) (.fork (leaf 6778806307) (leaf 7718363235)))))) (.fork (.fork (.fork (.fork (leaf 6913024067) (.fork (leaf 6913024035) (leaf 7718330435))) (.fork (leaf 7718330403) (.fork (leaf 6644326435) (leaf 876496006111077417330701516834)))) (.fork (.fork (leaf 15504023779) (.fork (leaf 16309330147) (leaf 15369789635))) (.fork (leaf 16309346531) (.fork (leaf 15504007363) (leaf 16309313731))))) (.fork (.fork (.fork (leaf 1193447346517305449837751713954) (.fork (leaf 1876069) (leaf 59930430972003))) (.fork (leaf 64328477483107) (.fork (leaf 57731139264581) (leaf 57731139264549)))) (.fork (.fork (leaf 59930162520133) (.fork (leaf 59930162520101) (leaf 64328209031237))) (.fork (leaf 64328209031205) (.fork (leaf 55531981545509) (leaf 130307766132963))))))) (.fork (.fork (.fork (.fork (.fork (leaf 128108474425541) (.fork (leaf 128108474425509) (leaf 134706081079523))) (.fork (leaf 130307497681093) (.fork (leaf 130307497681061) (leaf 134705544192197)))) (.fork (.fork (leaf 134705544192165) (.fork (leaf 125909316706469) (leaf 146289027247455171178430628))) (.fork (leaf 1892455) (.fork (leaf 61029942616163) (leaf 65427989127267))))) (.fork (.fork (.fork (leaf 57731273482311) (.fork (leaf 57731273482279) (leaf 65428391780451))) (.fork (leaf 61029808365639) (.fork (leaf 61029808365607) (leaf 65427854876743)))) (.fork (.fork (leaf 65427854876711) (.fork (leaf 56631493189671) (leaf 108203214782563847118569510))) (.fork (leaf 131407277777123) (.fork (leaf 135805324288227) (leaf 128108608643271)))))) (.fork (.fork (.fork (.fork (leaf 128108608643239) (.fork (leaf 135805726941411) (leaf 131407143526599))) (.fork (leaf 131407143526567) (.fork (leaf 135805190037703) (leaf 135805190037671)))) (.fork (.fork (leaf 127008828350631) (.fork (leaf 146893563953245979992965286) (leaf 1908841))) (.fork (leaf 66528037642343) (.fork (leaf 62129454243913) (leaf 62129454243881))))) (.fork (.fork (.fork (leaf 66528037642341) (.fork (leaf 62129454227529) (leaf 62129454227497))) (.fork (leaf 66528037642313) (.fork (leaf 66528037642281) (leaf 62129453998121)))) (.fork (.fork (leaf 108807751456828358694338600) (.fork (leaf 136904835915977) (leaf 136904835915945))) (.fork (leaf 128108608430249) (.fork (leaf 136904835899593) (leaf 136904835899561))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 128108474212521) (leaf 136904835670185)) (.fork (leaf 147498100659037338362216648) (.fork (leaf 147498100659037338362216616) (leaf 138004616012003)))) (.fork (.fork (leaf 138004750229731) (.fork (leaf 138004481728715) (leaf 138004481728683))) (.fork (leaf 1941613) (.fork (leaf 68727060930661) (leaf 62129722662989))))) (.fork (.fork (.fork (leaf 62129722662957) (.fork (leaf 68727060930637) (leaf 68727060930605))) (.fork (leaf 62129722466349) (.fork (leaf 139104127590605) (leaf 139104127590573)))) (.fork (.fork (leaf 130307497500845) (.fork (leaf 139104127393965) (leaf 148707174052606756505026764))) (.fork (leaf 148707174052606756505026732) (.fork (leaf 1957999) (leaf 62129856897103)))))) (.fork (.fork (.fork (.fork (leaf 62129856897071) (.fork (leaf 69826572574799) (leaf 62129856700463))) (.fork (leaf 110621361574202983892762670) (.fork (leaf 140203773452495) (leaf 131407143362735)))) (.fork (.fork (leaf 140203773255855) (.fork (leaf 149311710749391465442230478) (leaf 149311710749391465442230446))) (.fork (leaf 1974385) (.fork (leaf 62129856946281) (leaf 62129856913489))))) (.fork (.fork (.fork (leaf 62129856913457) (.fork (leaf 62129722695761) (leaf 111225898279995991999184976))) (.fork (leaf 111225898279995991999184944) (.fork (leaf 111225898279995991998988336) (leaf 111225898279995991730552880)))) (.fork (.fork (leaf 111225898279994892218925104) (.fork (leaf 1990771) (leaf 67627817787491))) (.fork (leaf 67627952005219) (.fork (leaf 67627683438675) (leaf 67627683438643))))))) (.fork (.fork (.fork (.fork (.fork (leaf 138005152948451) (leaf 138005287166179)) (.fork (leaf 138005018599603) (.fork (leaf 2007157) (leaf 68727597867109)))) (.fork (.fork (leaf 68727597867061) (.fork (leaf 66528306044981) (leaf 68727329300533))) (.fork (leaf 112434528969722038816768052) (.fork (leaf 139104933028069) (leaf 139104933028021))))) (.fork (.fork (.fork (leaf 136905641205941) (.fork (leaf 151125025714356761367576756) (leaf 2023543))) (.fork (leaf 69827109511255) (.fork (leaf 66528440279127) (leaf 66528440279095)))) (.fork (.fork (leaf 66528440148023) (.fork (leaf 113039213253971786519593014) (leaf 140204444672231))) (.fork (leaf 140204444672183) (.fork (leaf 136905775440055) (leaf 140204310323415)))))) (.fork (.fork (.fork (.fork (leaf 151729562424653919393988822) (.fork (leaf 151729562420147570182111414) (leaf 2039929))) (.fork (leaf 66528440393833) (.fork (leaf 66528440295481) (leaf 66528306077785)))) (.fork (.fork (leaf 113643749955258445950943320) (.fork (leaf 113643749955258445950943288) (leaf 113643749955258445950812216))) (.fork (leaf 113643749955258445145505848) (.fork (leaf 113643749955257345633878072) (leaf 141303956185305))))) (.fork (.fork (.fork (leaf 136904835801273) (.fork (leaf 152334099125940578825339064) (leaf 152334099125940578825207992))) (.fork (leaf 152333840858011647692439736) (.fork (leaf 152334099125940578019901624) (leaf 152334099125939478508273848)))) (.fork (.fork (leaf 122) (.fork (leaf 250) (leaf 8523849851))) (.fork (leaf 8389615707) (.fork (leaf 8389615675) (leaf 8523833459)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 8255332443) (leaf 8255332411)) (.fork (leaf 16980599027) (.fork (leaf 16980599003) (leaf 16980598971)))) (.fork (.fork (leaf 17114816755) (.fork (leaf 17114816731) (leaf 16846315739))) (.fork (leaf 16846119099) (.fork (leaf 1252872095844639916863203786938) (leaf 2072701))))) (.fork (.fork (.fork (leaf 68727732084845) (.fork (leaf 68727732084829) (leaf 68727732084797))) (.fork (leaf 68727732019293) (.fork (leaf 68727732019261) (leaf 68727731888189)))) (.fork (.fork (leaf 114852675792886373586534460) (.fork (leaf 141304224768237) (leaf 139105067180253))) (.fork (leaf 139105067180221) (.fork (leaf 153543024963568506460930236) (leaf 2089087)))))) (.fork (.fork (.fork (.fork (leaf 69827243728991) (.fork (leaf 69827243728959) (leaf 69827243663455))) (.fork (leaf 69827243663423) (.fork (leaf 69827243532351) (leaf 140204578889951)))) (.fork (.fork (leaf 140204578889919) (.fork (leaf 140204578824415) (leaf 140204578824383))) (.fork (leaf 140204578693311) (.fork (leaf 154147487882384119948886206) (leaf 141304358969537))))) (.fork (.fork (.fork (leaf 141304224751809) (.fork (leaf 4210947) (leaf 4235779))) (.fork (leaf 4243715) (.fork (leaf 4268551) (leaf 4276483)))) (.fork (.fork (leaf 4301323) (.fork (leaf 4334095) (leaf 4342019))) (.fork (leaf 4366867) (.fork (leaf 4243717) (leaf 4210951))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4227337) (leaf 4276489)) (.fork (leaf 4309257) (.fork (leaf 4227341) (leaf 4243725)))) (.fork (.fork (leaf 4292877) (.fork (leaf 4210959) (leaf 4260111))) (.fork (leaf 4227345) (.fork (leaf 4260113) (leaf 4292881))))) (.fork (.fork (.fork (leaf 4309265) (.fork (leaf 4342033) (leaf 4227349))) (.fork (leaf 4243733) (.fork (leaf 4276501) (leaf 4210967)))) (.fork (.fork (leaf 4260119) (.fork (leaf 4227353) (leaf 4260121))) (.fork (leaf 4276505) (.fork (leaf 4325657) (leaf 4342041)))))) (.fork (.fork (.fork (.fork (leaf 4210971) (.fork (leaf 4243739) (leaf 4292891))) (.fork (leaf 4325659) (.fork (leaf 4227357) (leaf 4243741)))) (.fork (.fork (leaf 4210975) (.fork (leaf 4325663) (leaf 4227365))) (.fork (leaf 4243749) (.fork (leaf 4210983) (leaf 4227369))))) (.fork (.fork (.fork (leaf 4260137) (.fork (leaf 4276521) (leaf 4309289))) (.fork (leaf 4210987) (.fork (leaf 4243755) (leaf 4292907)))) (.fork (.fork (leaf 4309291) (.fork (leaf 4227373) (leaf 4243757))) (.fork (leaf 4292909) (.fork (leaf 4210991) (leaf 4260143))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4358447) (leaf 4210995)) (.fork (leaf 4243763) (.fork (leaf 4276531) (leaf 4325683)))) (.fork (.fork (leaf 4227381) (.fork (leaf 4243765) (leaf 4210999))) (.fork (leaf 4260151) (.fork (leaf 4211007) (leaf 4260159))))) (.fork (.fork (.fork (leaf 4227393) (.fork (leaf 4260161) (leaf 4292929))) (.fork (leaf 4325697) (.fork (leaf 4358465) (leaf 4227397)))) (.fork (.fork (leaf 4243781) (.fork (leaf 4276549) (leaf 4211015))) (.fork (leaf 4260167) (.fork (leaf 4227401) (leaf 4260169)))))) (.fork (.fork (.fork (.fork (leaf 4276553) (.fork (leaf 4309321) (leaf 4211019))) (.fork (leaf 4227405) (.fork (leaf 4243789) (leaf 4309325)))) (.fork (.fork (leaf 4211023) (.fork (leaf 4260175) (leaf 4342095))) (.fork (leaf 4211027) (.fork (leaf 4243795) (leaf 4276563))))) (.fork (.fork (.fork (leaf 4325715) (.fork (leaf 4211031) (leaf 4260183))) (.fork (leaf 4276567) (.fork (leaf 4227425) (leaf 4260193)))) (.fork (.fork (leaf 4292961) (.fork (leaf 4325729) (leaf 4342113))) (.fork (leaf 4211043) (.fork (leaf 4243811) (leaf 4276579))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4309347) (leaf 4358499)) (.fork (leaf 4211047) (.fork (leaf 4227433) (leaf 4260201)))) (.fork (.fork (leaf 4276585) (.fork (leaf 4211055) (leaf 4260207))) (.fork (leaf 4292975) (.fork (leaf 4309359) (leaf 4227441))))) (.fork (.fork (.fork (leaf 4260209) (.fork (leaf 4292977) (leaf 4309361))) (.fork (leaf 4358513) (.fork (leaf 4227445) (leaf 4243829)))) (.fork (.fork (leaf 4211063) (.fork (leaf 4276599) (leaf 4227449))) (.fork (leaf 4260217) (.fork (leaf 4276601) (leaf 4325753)))))) (.fork (.fork (.fork (.fork (leaf 4358521) (.fork (leaf 4227453) (leaf 4243837))) (.fork (leaf 4292989) (.fork (leaf 4325757) (leaf 4407683)))) (.fork (.fork (leaf 4432411) (.fork (leaf 4440451) (leaf 4465183))) (.fork (leaf 4473219) (.fork (leaf 4497955) (leaf 4505987))))) (.fork (.fork (.fork (leaf 4530727) (.fork (leaf 4538755) (leaf 4563499))) (.fork (leaf 4424069) (.fork (leaf 4440453) (leaf 4407687)))) (.fork (.fork (leaf 4424073) (.fork (leaf 4424077) (leaf 4424081))) (.fork (leaf 4456849) (.fork (leaf 4489617) (leaf 4506001)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4424085) (leaf 4440469)) (.fork (leaf 4407703) (.fork (leaf 4456855) (leaf 4473239)))) (.fork (.fork (leaf 4522391) (.fork (leaf 4424089) (leaf 4456857))) (.fork (leaf 4473241) (.fork (leaf 4522393) (leaf 4538777))))) (.fork (.fork (.fork (leaf 4407707) (.fork (leaf 4440475) (leaf 4489627))) (.fork (leaf 4522395) (.fork (leaf 4538779) (leaf 4424093)))) (.fork (.fork (leaf 4440477) (.fork (leaf 4407711) (leaf 4489631))) (.fork (leaf 4522399) (.fork (leaf 4424101) (leaf 4440485)))))) (.fork (.fork (.fork (.fork (leaf 4407719) (.fork (leaf 4456871) (leaf 4473255))) (.fork (leaf 4506023) (.fork (leaf 4424105) (leaf 4456873)))) (.fork (.fork (leaf 4473257) (.fork (leaf 4506025) (leaf 4555177))) (.fork (leaf 4407723) (.fork (leaf 4489643) (leaf 4506027))))) (.fork (.fork (.fork (leaf 4424109) (.fork (leaf 4440493) (leaf 4407727))) (.fork (leaf 4456879) (.fork (leaf 4489647) (leaf 4506031)))) (.fork (.fork (leaf 4407731) (.fork (leaf 4473267) (leaf 4522419))) (.fork (leaf 4424117) (.fork (leaf 4440501) (leaf 4407735))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4456887) (.fork (leaf 4407743) (leaf 4424129))) (.fork (leaf 4489665) (.fork (leaf 4522433) (leaf 4440517)))) (.fork (.fork (leaf 4407751) (.fork (leaf 4424137) (leaf 4473289))) (.fork (leaf 4506057) (.fork (leaf 4538825) (leaf 4407755))))) (.fork (.fork (.fork (leaf 4489675) (.fork (leaf 4424141) (leaf 4440525))) (.fork (leaf 4407759) (.fork (leaf 4456911) (leaf 4424145)))) (.fork (.fork (leaf 4489681) (.fork (leaf 4407767) (leaf 4473305))) (.fork (leaf 4522457) (.fork (leaf 4424157) (leaf 4440541)))))) (.fork (.fork (.fork (.fork (leaf 4407775) (.fork (leaf 4407779) (leaf 4440547))) (.fork (leaf 4473315) (.fork (leaf 4555235) (leaf 4424165)))) (.fork (.fork (leaf 4440549) (.fork (leaf 4456935) (leaf 4424169))) (.fork (leaf 4440557) (.fork (leaf 4407791) (leaf 4424181))))) (.fork (.fork (.fork (leaf 4440565) (.fork (leaf 4407799) (leaf 4424185))) (.fork (leaf 4473337) (.fork (leaf 4522489) (leaf 4555257)))) (.fork (.fork (leaf 4407803) (.fork (leaf 4489723) (leaf 4555259))) (.fork (leaf 4440573) (.fork (leaf 4407807) (leaf 4456959)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1204235) (leaf 1138707)) (.fork (leaf 10200743947) (.fork (leaf 10201686040) (leaf 286731)))) (.fork (.fork (leaf 1335307) (.fork (leaf 1138723) (leaf 1335435))) (.fork (leaf 11274616843) (.fork (leaf 11275427880) (leaf 11543085067))))) (.fork (.fork (.fork (leaf 11543863340) (.fork (leaf 11677319179) (leaf 11678081070))) (.fork (leaf 12080021515) (.fork (leaf 12080734260) (leaf 12214255627)))) (.fork (.fork (leaf 483339) (.fork (leaf 1531915) (leaf 1138747))) (.fork (leaf 1532043) (.fork (leaf 548875) (leaf 1597451)))))) (.fork (.fork (.fork (.fork (leaf 1138755) (.fork (leaf 1597579) (leaf 13422362635))) (.fork (leaf 13422911560) (.fork (leaf 13690830859) (leaf 13691347020)))) (.fork (.fork (leaf 13825064971) (.fork (leaf 13825564750) (leaf 14227767307))) (.fork (leaf 14228217940) (.fork (leaf 745483) (leaf 1794059))))) (.fork (.fork (.fork (leaf 1138779) (.fork (leaf 1794187) (leaf 1925131))) (.fork (leaf 1925259) (.fork (leaf 942091) (leaf 1990667)))) (.fork (.fork (leaf 1138803) (.fork (leaf 1990795) (leaf 16643981323))) (.fork (leaf 16644137080) (.fork (leaf 10200743955) (leaf 10201751576))))))) (.fork (.fork (.fork (.fork (.fork (leaf 286739) (leaf 1335315)) (.fork (leaf 1204259) (.fork (leaf 1335443) (leaf 11274616851)))) (.fork (.fork (leaf 11275493416) (.fork (leaf 11543085075) (leaf 11543928876))) (.fork (leaf 11677319187) (.fork (leaf 11678146606) (leaf 12080021523))))) (.fork (.fork (.fork (leaf 12080799796) (.fork (leaf 12214255635) (leaf 12215017526))) (.fork (leaf 483347) (.fork (leaf 1531923) (leaf 1204283)))) (.fork (.fork (leaf 1532051) (.fork (leaf 548883) (leaf 1597459))) (.fork (leaf 1204291) (.fork (leaf 1597587) (leaf 13422362643)))))) (.fork (.fork (.fork (.fork (leaf 13422977096) (.fork (leaf 13690830867) (leaf 13691412556))) (.fork (leaf 13825064979) (.fork (leaf 13825630286) (leaf 14227767315)))) (.fork (.fork (leaf 14228283476) (.fork (leaf 745491) (leaf 1794067))) (.fork (leaf 1204315) (.fork (leaf 1794195) (leaf 1925139))))) (.fork (.fork (.fork (leaf 1925267) (.fork (leaf 942099) (leaf 1990675))) (.fork (leaf 1204339) (.fork (leaf 1990803) (leaf 16643981331)))) (.fork (.fork (leaf 16644202616) (.fork (leaf 10200834072) (leaf 10939990040))) (.fork (leaf 92369177608216) (.fork (leaf 94568200896536) (leaf 95667712540696)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 98966247473176) (leaf 100065759117336)) (.fork (leaf 10201030680) (.fork (leaf 12550602776) (leaf 10201096216)))) (.fork (.fork (leaf 13087473688) (.fork (leaf 109961363914776) (leaf 112160387203096))) (.fork (leaf 113259898847256) (.fork (leaf 116558433779736) (leaf 10201292824))))) (.fork (.fork (.fork (leaf 14698086424) (.fork (leaf 15771828248) (leaf 10201489432))) (.fork (leaf 16308699160) (.fork (leaf 136349643374616) (leaf 11274616867)))) (.fork (.fork (leaf 11275624488) (.fork (leaf 11543085091) (leaf 11544059948))) (.fork (leaf 11677319203) (.fork (leaf 11678277678) (leaf 12080021539)))))) (.fork (.fork (.fork (.fork (leaf 12080930868) (.fork (leaf 12214255651) (leaf 12215148598))) (.fork (leaf 483363) (.fork (leaf 1531939) (leaf 1335355)))) (.fork (.fork (leaf 1532067) (.fork (leaf 1597475) (leaf 1335363))) (.fork (leaf 13422362659) (.fork (leaf 13423108168) (leaf 13690830883))))) (.fork (.fork (.fork (leaf 13691543628) (.fork (leaf 13825064995) (leaf 13825761358))) (.fork (leaf 14227767331) (.fork (leaf 14228414548) (leaf 745507)))) (.fork (.fork (leaf 1794083) (.fork (leaf 1335387) (leaf 1794211))) (.fork (leaf 1925155) (.fork (leaf 942115) (leaf 1990691))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1335411) (.fork (leaf 16643981347) (leaf 16644333688))) (.fork (leaf 94569274638376) (.fork (leaf 95668786282536) (leaf 98967321215016)))) (.fork (.fork (leaf 100066832859176) (.fork (leaf 11274772520) (leaf 12550733864))) (.fork (leaf 11274838056) (.fork (leaf 13087604776) (leaf 109962437656616))))) (.fork (.fork (.fork (leaf 112161460944936) (.fork (leaf 113260972589096) (leaf 116559507521576))) (.fork (leaf 11275034664) (.fork (leaf 14698217512) (leaf 15771959336)))) (.fork (.fork (leaf 11275231272) (.fork (leaf 16308830248) (leaf 136350717116456))) (.fork (leaf 95669054717996) (.fork (leaf 98967589650476) (leaf 100067101294636)))))) (.fork (.fork (.fork (.fork (leaf 11543207980) (.fork (leaf 12550766636) (leaf 11543273516))) (.fork (leaf 13087637548) (.fork (leaf 109962706092076) (leaf 112161729380396)))) (.fork (.fork (leaf 113261241024556) (.fork (leaf 116559775957036) (leaf 11543470124))) (.fork (leaf 14698250284) (.fork (leaf 15771992108) (leaf 11543666732))))) (.fork (.fork (.fork (leaf 16308863020) (.fork (leaf 136350985551916) (leaf 98967723868206))) (.fork (leaf 100067235512366) (.fork (leaf 11677425710) (leaf 12550783022)))) (.fork (.fork (leaf 11677491246) (.fork (leaf 13087653934) (leaf 109962840309806))) (.fork (leaf 112161863598126) (.fork (leaf 113261375242286) (leaf 116559910174766))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 11677687854) (leaf 14698266670)) (.fork (leaf 15772008494) (.fork (leaf 11677884462) (leaf 16308879406)))) (.fork (.fork (leaf 136351119769646) (.fork (leaf 100067638165556) (leaf 12080078900))) (.fork (leaf 12550832180) (.fork (leaf 12080144436) (leaf 13087703092))))) (.fork (.fork (.fork (leaf 109963242962996) (.fork (leaf 112162266251316) (leaf 113261777895476))) (.fork (leaf 116560312827956) (.fork (leaf 12080341044) (leaf 12080537652)))) (.fork (.fork (leaf 16308928564) (.fork (leaf 136351522422836) (leaf 12214296630))) (.fork (leaf 12550848566) (.fork (leaf 12214362166) (leaf 13087719478)))))) (.fork (.fork (.fork (.fork (leaf 109963377180726) (.fork (leaf 112162400469046) (leaf 113261912113206))) (.fork (leaf 116560447045686) (.fork (leaf 12214558774) (leaf 14698332214)))) (.fork (.fork (leaf 15772074038) (.fork (leaf 12214755382) (leaf 16308944950))) (.fork (leaf 136351656640566) (.fork (leaf 548923) (leaf 1597499))))) (.fork (.fork (.fork (leaf 1531971) (.fork (leaf 1597627) (leaf 13422362683))) (.fork (leaf 13423304776) (.fork (leaf 13690830907) (leaf 13691740236)))) (.fork (.fork (leaf 13825065019) (.fork (leaf 13825957966) (leaf 14227767355))) (.fork (leaf 14228611156) (.fork (leaf 1794107) (leaf 1531995))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1925179) (leaf 1925307)) (.fork (leaf 942139) (.fork (leaf 1990715) (leaf 1532019)))) (.fork (.fork (leaf 1990843) (.fork (leaf 16643981371) (leaf 16644530296))) (.fork (leaf 13422362691) (.fork (leaf 13423370312) (leaf 13690830915))))) (.fork (.fork (.fork (leaf 13691805772) (.fork (leaf 13825065027) (leaf 13826023502))) (.fork (leaf 14227767363) (.fork (leaf 14228676692) (leaf 745539)))) (.fork (.fork (leaf 1794115) (.fork (leaf 1597531) (leaf 1794243))) (.fork (leaf 1925187) (.fork (leaf 1925315) (leaf 1990723)))))) (.fork (.fork (.fork (.fork (leaf 1597555) (.fork (leaf 1990851) (leaf 16643981379))) (.fork (leaf 16644595832) (.fork (leaf 112163608428616) (leaf 113263120072776)))) (.fork (.fork (leaf 116561655005256) (.fork (leaf 13422518344) (leaf 14698479688))) (.fork (leaf 15772221512) (.fork (leaf 13422714952) (leaf 16309092424))))) (.fork (.fork (.fork (leaf 136352864600136) (.fork (leaf 113263388508236) (leaf 116561923440716))) (.fork (leaf 13690953804) (.fork (leaf 14698512460) (leaf 15772254284)))) (.fork (.fork (leaf 13691150412) (.fork (leaf 16309125196) (leaf 136353133035596))) (.fork (leaf 116562057658446) (.fork (leaf 14698528846) (leaf 15772270670)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 13825368142) (leaf 16309141582)) (.fork (leaf 136353267253326) (.fork (leaf 14227824724) (leaf 14698578004)))) (.fork (.fork (leaf 15772319828) (.fork (leaf 14228021332) (leaf 16309190740))) (.fork (leaf 136353669906516) (.fork (leaf 1925211) (leaf 1925339))))) (.fork (.fork (.fork (leaf 942171) (.fork (leaf 1990747) (leaf 1794163))) (.fork (leaf 1990875) (.fork (leaf 16643981403) (leaf 16644792440)))) (.fork (.fork (leaf 1925235) (.fork (leaf 16644923512) (leaf 16643981427))) (.fork (leaf 16644989048) (.fork (leaf 22541129293831) (leaf 22541129293829)))))) (.fork (.fork (.fork (.fork (leaf 40134926016521) (.fork (leaf 42334217707533) (leaf 25839664226311))) (.fork (leaf 25840603766799) (.fork (leaf 43433863553039) (leaf 113811198828687)))) (.fork (.fork (leaf 120295719821861886777966726) (.fork (leaf 83418980732527781374738436) (leaf 30238650327047))) (.fork (leaf 118207768879239) (.fork (leaf 31337759285257) (leaf 48929945329673))))) (.fork (.fork (.fork (leaf 6107144219) (.fork (leaf 6107160603) (leaf 3959644179))) (.fork (leaf 88521357615255) (.fork (leaf 88521357615247) (leaf 29140078338053)))) (.fork (.fork (leaf 88859811120682653817520134) (.fork (leaf 57728185999369) (leaf 103915460059277))) (.fork (leaf 61026049810447) (.fork (leaf 61027123585039) (leaf 31339772698647))))))) (.fork (.fork (.fork (.fork (.fork (leaf 30239992635415) (.fork (leaf 93696104730988573316399126) (leaf 94300641405253634983526424))) (.fork (leaf 136617030286625992707948676) (.fork (leaf 127008023060679) (leaf 119311039013001)))) (.fork (.fork (leaf 100344237589254090412032012) (.fork (leaf 139035177109791426989342916) (leaf 140244250521373594172850320))) (.fork (leaf 48934106488855) (.fork (leaf 135804116066455) (leaf 69825498701855))))) (.fork (.fork (.fork (leaf 140203773452463) (.fork (leaf 140204444672215) (leaf 136905775440087))) (.fork (leaf 140204578889967) (.fork (leaf 4309293) (leaf 4276533)))) (.fork (.fork (leaf 4276537) (.fork (leaf 4243787) (leaf 4292939))) (.fork (leaf 4260215) (.fork (leaf 4407695) (leaf 4456905)))))) (.fork (.fork (.fork (.fork (leaf 4407783) (.fork (leaf 4440571) (leaf 9663807499))) (.fork (leaf 9664815120) (.fork (leaf 9663832080) (leaf 9866182672)))) (.fork (.fork (leaf 83572547584016) (.fork (leaf 9663963152) (leaf 10939924496))) (.fork (leaf 92368640737296) (.fork (leaf 94567664025616) (leaf 98965710602256))))) (.fork (.fork (.fork (leaf 100065222246416) (.fork (leaf 9664159760) (leaf 12550537232))) (.fork (leaf 9664225296) (.fork (leaf 13087408144) (leaf 109960827043856)))) (.fork (.fork (leaf 116557896908816) (.fork (leaf 9664421904) (leaf 14698020880))) (.fork (leaf 15771762704) (.fork (leaf 9664618512) (leaf 136349106503696))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem bankLink {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) bank :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.pinC 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 4] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [1, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 4] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [2, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [2, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 32] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [4, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [8, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [16, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [2, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [4, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [4, 32] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [8, 32] (by decide))), ⟨(sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))), (sz.lift (by decide) (m.sepC 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 9] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 9] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide))), ⟨(sz.lift (by decide) (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 3, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 17, 33] (by decide))), (sz.lift (by decide) (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 2 (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 6] (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 10] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 10] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 18] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 18, 34] (by decide))), ⟨(sz.lift (by decide) (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))), (sz.lift (by decide) (m.sepC 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 11, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [2, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 7, 11] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 11, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [1, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [7, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [7, 11, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 0 [11, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))), (sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))), (sz.lift (by decide) (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [2, 7, 11] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 7, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [2, 7, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [2, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 11, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 1 [2, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [1, 7, 11] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 7, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [1, 7, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [1, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 11, 35] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 3 1 [1, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [7, 11, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [7, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [7, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [11, 19, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.sepC 4 (by decide))), (sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide))), (sz.lift (by decide) (m.upC 4 0 [0, 12, 36] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 1 [0, 12, 20] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 36] (by decide))), ⟨(sz.lift (by decide) (m.sepC 5 (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 1, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 37] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 13, 21] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [7, 13, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [1, 13, 21] (by decide))), (sz.lift (by decide) (m.upC 5 0 [1, 13, 37] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 5 0 [1, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [13, 21, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))), ⟨(sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 21] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 1, 37] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [7, 13, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 13, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 21, 37] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 5 1 [1, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [13, 21, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 6 (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 14] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 2, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 0 [7, 14, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [2, 14, 38] (by decide))), (sz.lift (by decide) (m.upC 6 0 [2, 22, 38] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [14, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))), (sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))), (sz.lift (by decide) (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 14] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 2, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [7, 14, 22] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 14, 38] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 6 1 [7, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [2, 14, 38] (by decide))), (sz.lift (by decide) (m.sepC 7 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 8 (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 24] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 40] (by decide))), (sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 24] (by decide))), (sz.lift (by decide) (m.sepC 9 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 25] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 1, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [13, 1, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 25] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 1, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))), ⟨(sz.lift (by decide) (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))), (sz.lift (by decide) (m.sepC 10 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 42] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 2, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 0 [14, 2, 42] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 10 0 [14, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 0 [2, 26, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 2] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 26] (by decide))), (sz.lift (by decide) (m.upC 10 1 [14, 2, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.sepC 11 (by decide))), (sz.lift (by decide) (m.upC 11 0 [10, 9, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 11 0 [10, 9, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 11 1 [10, 9, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 11 1 [10, 9, 43] (by decide))), (sz.lift (by decide) (m.upC 11 1 [10, 27, 43] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 11 1 [9, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pinC 12 0 (by decide))), ⟨(sz.lift (by decide) (m.pinC 12 1 (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [13, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [13, 4] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 28] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [14, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide))), (sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [13, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 1 [14, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [8, 44] (by decide))), (sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 13 (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 5] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 29] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 45] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 5, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 45] (by decide))), ⟨(sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 45] (by decide))), (sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 14 (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 30] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 30] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 6, 46] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [12, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 46] (by decide))), ⟨(sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))), (sz.lift (by decide) (m.sepC 15 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 15 0 [14, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 0 [13, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 0 [11, 31, 47] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 15 0 [7, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [14, 11, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [14, 7, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [13, 11, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [13, 7, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [11, 7, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 16 (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [17, 18, 0] (by decide))), (sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [24, 0, 48] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 17 (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 25] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 21, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 1] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 25, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [19, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 21, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 25, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 1 [19, 25, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [21, 25, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [21, 25, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [21, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [25, 1, 49] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.sepC 18 (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 26, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 22, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 26, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 1 [19, 26, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [22, 26, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [22, 26, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [22, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [26, 2, 50] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.sepC 19 (by decide))), (sz.lift (by decide) (m.upC 19 0 [17, 3, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.upC 19 1 [18, 17, 27] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 19 1 [18, 17, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))), ⟨(sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.sepC 21 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.upC 21 1 [20, 17, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 21 1 [20, 17, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.sepC 22 (by decide))), (sz.lift (by decide) (m.upC 22 0 [20, 18, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 22 0 [20, 30, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 0 [18, 30, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 22 1 [20, 18, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 1 [20, 18, 6] (by decide))), (sz.lift (by decide) (m.upC 22 1 [20, 18, 54] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 22 1 [20, 30, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 1 [20, 30, 54] (by decide))), (sz.lift (by decide) (m.upC 22 1 [18, 30, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.sepC 23 (by decide))), (sz.lift (by decide) (m.upC 23 0 [22, 31, 55] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 23 0 [21, 31, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 0 [19, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 0 [31, 7, 55] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 23 1 [22, 21, 31] (by decide))), (sz.lift (by decide) (m.upC 23 1 [22, 19, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 1 [22, 31, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [21, 19, 31] (by decide))), (sz.lift (by decide) (m.upC 23 1 [21, 31, 7] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 23 1 [19, 31, 7] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.sepC 25 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 25 0 [24, 29, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 25 1 [24, 29, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 1 [24, 9, 57] (by decide))), (sz.lift (by decide) (m.upC 25 1 [29, 17, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 25 1 [17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.sepC 26 (by decide))), (sz.lift (by decide) (m.upC 26 0 [24, 30, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 26 0 [30, 18, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.sepC 27 (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 25, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 31, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 0 [25, 31, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 59] (by decide))), (sz.lift (by decide) (m.upC 27 0 [31, 11, 59] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 27 1 [26, 25, 31] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 31, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [25, 31, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [31, 19, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [31, 19, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [31, 11, 59] (by decide))), (sz.lift (by decide) (m.sepC 28 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [24, 12, 60] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 28 0 [20, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 28 1 [24, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 1 [20, 12, 60] (by decide))), (sz.lift (by decide) (m.sepC 29 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 61] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 13, 61] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 61] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 13, 61] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 30 (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 14, 62] (by decide))), ⟨(sz.lift (by decide) (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide))), (sz.lift (by decide) (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 31 1 (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 23] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [29, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [29, 23] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 15] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [23, 15] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [30, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [29, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [29, 23] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 15] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [27, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide))), ⟨(sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))), (sz.lift (by decide) (m.sepC 32 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [36, 48, 0] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 32 0 [40, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 32 1 [36, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 49] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 37, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [35, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 49, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [37, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))), (sz.lift (by decide) (m.sepC 34 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 42] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 38, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [35, 42, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 42, 2] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 50, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 0 [38, 42, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [38, 42, 2] (by decide))), (sz.lift (by decide) (m.upC 34 0 [38, 50, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [42, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 38, 42] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 42, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [35, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))), (sz.lift (by decide) (m.sepC 35 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 35 0 [33, 43, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 0 [33, 51, 3] (by decide))), (sz.lift (by decide) (m.upC 35 0 [43, 51, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.upC 35 1 [34, 33, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 35 1 [34, 39, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 1 [34, 43, 3] (by decide))), (sz.lift (by decide) (m.upC 35 1 [33, 39, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 35 1 [33, 39, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 1 [33, 43, 3] (by decide))), (sz.lift (by decide) (m.upC 35 1 [33, 51, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 35 1 [39, 43, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 36 0 [37, 38, 44] (by decide))), ⟨(sz.lift (by decide) (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))), ⟨(sz.lift (by decide) (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.sepC 37 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 37 0 [36, 45, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 0 [36, 45, 5] (by decide))), (sz.lift (by decide) (m.upC 37 0 [45, 53, 5] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.upC 37 1 [36, 33, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 37 1 [36, 33, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 1 [36, 33, 5] (by decide))), (sz.lift (by decide) (m.upC 37 1 [39, 33, 45] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 37 1 [39, 33, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 38 (by decide))), ⟨(sz.lift (by decide) (m.upC 38 0 [36, 34, 54] (by decide))), (sz.lift (by decide) (m.upC 38 0 [36, 46, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 38 0 [36, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 0 [34, 46, 54] (by decide))), (sz.lift (by decide) (m.upC 38 0 [46, 54, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.upC 38 1 [39, 34, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 38 1 [36, 34, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 1 [36, 34, 6] (by decide))), (sz.lift (by decide) (m.upC 38 1 [36, 46, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.sepC 39 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 39 0 [38, 47, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 0 [37, 47, 55] (by decide))), (sz.lift (by decide) (m.upC 39 0 [35, 47, 55] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 39 0 [47, 55, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [38, 37, 35] (by decide))), (sz.lift (by decide) (m.upC 39 1 [38, 37, 7] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 39 1 [38, 35, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [37, 35, 7] (by decide))), (sz.lift (by decide) (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))), ⟨(sz.lift (by decide) (m.sepC 42 (by decide))), (sz.lift (by decide) (m.upC 42 0 [43, 46, 34] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 42 0 [43, 46, 58] (by decide))), (sz.lift (by decide) (m.upC 42 0 [43, 46, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 42 0 [46, 34, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 0 [46, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.upC 42 1 [43, 34, 58] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.sepC 43 (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 47, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [42, 47, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [42, 47, 11] (by decide))), (sz.lift (by decide) (m.upC 43 0 [47, 35, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 0 [47, 35, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [47, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 35, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [42, 35, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [35, 59, 11] (by decide))), (sz.lift (by decide) (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))), ⟨(sz.lift (by decide) (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))), (sz.lift (by decide) (m.sepC 44 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 44 0 [45, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 0 [46, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 0 [40, 60, 12] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 44 0 [36, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 44 1 [40, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 1 [36, 60, 12] (by decide))), (sz.lift (by decide) (m.sepC 45 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 45 0 [47, 37, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 0 [47, 37, 13] (by decide))), (sz.lift (by decide) (m.upC 45 0 [47, 61, 13] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 45 1 [37, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))), (sz.lift (by decide) (m.sepC 46 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 46 0 [47, 42, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 0 [47, 42, 62] (by decide))), (sz.lift (by decide) (m.upC 46 0 [47, 42, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 46 0 [47, 38, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [42, 38, 62] (by decide))), (sz.lift (by decide) (m.upC 46 1 [42, 62, 14] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 46 1 [38, 62, 14] (by decide))), (sz.lift (by decide) (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.sepC 47 (by decide))), (sz.lift (by decide) (m.upC 47 0 [46, 45, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 47 0 [46, 45, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 47 0 [46, 45, 15] (by decide))), (sz.lift (by decide) (m.upC 47 0 [46, 43, 39] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 47 0 [46, 43, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 47 0 [45, 43, 39] (by decide))), (sz.lift (by decide) (m.upC 47 0 [45, 43, 15] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 47 0 [43, 39, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))), (sz.lift (by decide) (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pinC 48 0 (by decide))), ⟨(sz.lift (by decide) (m.pinC 48 1 (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [49, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 56] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [50, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [50, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [56, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [32, 16] (by decide))), (sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 56] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [50, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [50, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [56, 32] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))), ⟨(sz.lift (by decide) (m.sepC 49 (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 33] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 17] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 57, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 53] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 57, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 33, 17] (by decide))), (sz.lift (by decide) (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 50 (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 54] (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 58] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 58, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide))), (sz.lift (by decide) (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 58] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 34] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 58] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 54, 34] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 34] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 34, 18] (by decide))), ⟨(sz.lift (by decide) (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))), (sz.lift (by decide) (m.sepC 51 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 35] (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 55, 19] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 35] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 55, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [55, 59, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [55, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 51 0 [55, 35, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [50, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 59, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [50, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [49, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 59, 19] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 51 1 [49, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [59, 35, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))), ⟨(sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 52 1 [53, 48, 60] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 36] (by decide))), (sz.lift (by decide) (m.upC 52 1 [48, 60, 20] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 53 (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 61] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 49, 37] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [55, 61, 37] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 61, 21] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 53 0 [55, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [49, 61, 37] (by decide))), (sz.lift (by decide) (m.upC 53 1 [49, 61, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 53 1 [49, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [61, 37, 21] (by decide))), (sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))), ⟨(sz.lift (by decide) (m.sepC 54 (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 50, 38] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [55, 62, 38] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 38, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 1 [50, 62, 38] (by decide))), (sz.lift (by decide) (m.upC 54 1 [50, 38, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 54 1 [62, 38, 22] (by decide))), ⟨(sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))), (sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 55 (by decide))), ⟨(sz.lift (by decide) (m.upC 55 0 [54, 53, 51] (by decide))), (sz.lift (by decide) (m.upC 55 0 [54, 51, 39] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 55 0 [54, 51, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 0 [53, 51, 39] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.sepC 56 (by decide))), (sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 40] (by decide))), (sz.lift (by decide) (m.upC 56 0 [60, 48, 24] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 24] (by decide))), ⟨(sz.lift (by decide) (m.sepC 57 (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 61, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 49, 25] (by decide))), (sz.lift (by decide) (m.upC 57 0 [61, 49, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 25] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))), (sz.lift (by decide) (m.sepC 58 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 50, 42] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 50, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 0 [59, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [62, 50, 42] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))), (sz.lift (by decide) (m.sepC 59 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 59 0 [58, 57, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 59 0 [58, 51, 27] (by decide))), (sz.lift (by decide) (m.upC 59 0 [57, 51, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.upC 59 1 [63, 51, 43] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 59 1 [51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pinC 60 0 (by decide))), ⟨(sz.lift (by decide) (m.pinC 60 1 (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 62] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [61, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [61, 28] (by decide))), (sz.lift (by decide) (m.upC 60 0 [62, 56] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 60 0 [56, 44] (by decide))), (sz.lift (by decide) (m.upC 60 0 [56, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [61, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [61, 44] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 1 [62, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [62, 44] (by decide))), (sz.lift (by decide) (m.upC 60 1 [56, 44] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [44, 28] (by decide))), ⟨(sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide))), (sz.lift (by decide) (m.sepC 61 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 45] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 57, 29] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 29] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 45, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 63, 53] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 53, 45] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 53, 29] (by decide))), ⟨(sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))), (sz.lift (by decide) (m.sepC 62 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 30] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 54, 46] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [60, 54, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 46, 30] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 58, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 54, 46] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 54, 30] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [60, 46, 30] (by decide))), ⟨(sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))), (sz.lift (by decide) (m.upC 63 1 [62, 59, 31] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 63 1 [61, 59, 31] (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 0 (by decide))), (sz.lift (by decide) (m.conC 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 0 0 1 (by decide))), ⟨(sz.lift (by decide) (m.conC 1 (by decide))), (sz.lift (by decide) (m.bitC 0 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 2 (by decide))), ⟨(sz.lift (by decide) (m.conC 3 (by decide))), (sz.lift (by decide) (m.bitC 0 0 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.conC 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 1 0 1 (by decide))), (sz.lift (by decide) (m.bitC 2 0 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 3 0 0 (by decide))), (sz.lift (by decide) (m.bitC 3 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 3 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 0 0 (by decide))), (sz.lift (by decide) (m.bitC 5 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 5 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 6 0 0 (by decide))), (sz.lift (by decide) (m.bitC 6 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 7 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 0 1 (by decide))), (sz.lift (by decide) (m.bitC 7 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 7 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 0 4 (by decide))), (sz.lift (by decide) (m.bitC 9 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 9 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 0 2 (by decide))), (sz.lift (by decide) (m.bitC 10 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 10 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 0 (by decide))), (sz.lift (by decide) (m.bitC 11 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 11 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 3 (by decide))), (sz.lift (by decide) (m.bitC 11 0 4 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 12 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 1 (by decide))), (sz.lift (by decide) (m.bitC 12 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 12 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 0 0 (by decide))), (sz.lift (by decide) (m.bitC 13 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 14 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 0 3 (by decide))), (sz.lift (by decide) (m.bitC 17 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 17 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 0 0 (by decide))), (sz.lift (by decide) (m.bitC 19 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 19 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 2 (by decide))), (sz.lift (by decide) (m.bitC 19 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 20 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 0 1 (by decide))), (sz.lift (by decide) (m.bitC 20 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 20 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 0 0 (by decide))), (sz.lift (by decide) (m.bitC 21 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 21 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 0 0 (by decide))), (sz.lift (by decide) (m.bitC 22 0 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 22 0 4 (by decide))), (sz.lift (by decide) (m.bitC 24 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 24 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 0 2 (by decide))), (sz.lift (by decide) (m.bitC 24 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 25 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 0 1 (by decide))), (sz.lift (by decide) (m.bitC 26 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 26 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 30 0 0 (by decide))), (sz.lift (by decide) (m.bitC 30 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 31 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 1 (by decide))), (sz.lift (by decide) (m.bitC 31 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 31 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 4 (by decide))), (sz.lift (by decide) (m.bitC 33 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 33 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 0 2 (by decide))), (sz.lift (by decide) (m.bitC 34 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 34 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 0 (by decide))), (sz.lift (by decide) (m.bitC 35 0 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 35 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 3 (by decide))), (sz.lift (by decide) (m.bitC 36 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 37 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 0 1 (by decide))), (sz.lift (by decide) (m.bitC 37 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 38 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 0 1 (by decide))), (sz.lift (by decide) (m.bitC 38 0 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 40 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 0 1 (by decide))), (sz.lift (by decide) (m.bitC 40 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 40 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 0 0 (by decide))), (sz.lift (by decide) (m.bitC 42 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 42 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 0 0 (by decide))), (sz.lift (by decide) (m.bitC 47 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 47 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 0 3 (by decide))), (sz.lift (by decide) (m.bitC 47 0 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 1 (by decide))), (sz.lift (by decide) (m.bitC 48 0 2 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 48 0 3 (by decide))), (sz.lift (by decide) (m.bitC 48 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 50 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 51 0 0 (by decide))), (sz.lift (by decide) (m.bitC 51 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 51 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 54 0 0 (by decide))), (sz.lift (by decide) (m.bitC 54 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 54 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 54 0 3 (by decide))), (sz.lift (by decide) (m.bitC 55 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 55 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 0 2 (by decide))), (sz.lift (by decide) (m.bitC 55 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 55 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 0 0 (by decide))), (sz.lift (by decide) (m.bitC 57 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 58 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 58 0 2 (by decide))), (sz.lift (by decide) (m.bitC 59 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 59 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 2 (by decide))), (sz.lift (by decide) (m.bitC 59 0 3 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 59 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 0 0 (by decide))), (sz.lift (by decide) (m.bitC 61 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 61 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 0 3 (by decide))), (sz.lift (by decide) (m.bitC 0 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 6 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 1 (by decide))), (sz.lift (by decide) (m.conC 7 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 2 (by decide))), ⟨(sz.lift (by decide) (m.conC 8 (by decide))), (sz.lift (by decide) (m.bitC 0 1 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.conC 9 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 4 (by decide))), (sz.lift (by decide) (m.conC 10 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 1 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 1 1 1 (by decide))), (sz.lift (by decide) (m.bitC 2 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 3 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 1 0 (by decide))), (sz.lift (by decide) (m.bitC 7 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 7 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 1 2 (by decide))), (sz.lift (by decide) (m.bitC 7 1 3 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 9 1 0 (by decide))), (sz.lift (by decide) (m.bitC 9 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 10 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 1 1 (by decide))), (sz.lift (by decide) (m.bitC 10 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 10 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 0 (by decide))), (sz.lift (by decide) (m.bitC 11 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 11 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 3 (by decide))), (sz.lift (by decide) (m.bitC 11 1 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 12 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 1 (by decide))), (sz.lift (by decide) (m.bitC 12 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 4 (by decide))), (sz.lift (by decide) (m.bitC 13 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 13 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 1 0 (by decide))), (sz.lift (by decide) (m.bitC 14 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 14 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 1 0 (by decide))), (sz.lift (by decide) (m.bitC 17 1 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 18 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 1 1 (by decide))), (sz.lift (by decide) (m.bitC 18 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 18 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 0 (by decide))), (sz.lift (by decide) (m.bitC 19 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 19 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 3 (by decide))), (sz.lift (by decide) (m.bitC 19 1 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 20 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 1 2 (by decide))), (sz.lift (by decide) (m.bitC 20 1 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 21 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 1 1 (by decide))), (sz.lift (by decide) (m.bitC 22 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 22 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 1 2 (by decide))), (sz.lift (by decide) (m.bitC 22 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 24 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 1 2 (by decide))), (sz.lift (by decide) (m.bitC 24 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 25 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 1 1 (by decide))), (sz.lift (by decide) (m.bitC 26 1 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 26 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 30 1 0 (by decide))), (sz.lift (by decide) (m.bitC 31 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 31 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 3 (by decide))), (sz.lift (by decide) (m.bitC 33 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 34 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 0 (by decide))), (sz.lift (by decide) (m.bitC 35 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 35 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 4 (by decide))), (sz.lift (by decide) (m.bitC 36 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 36 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 1 0 (by decide))), (sz.lift (by decide) (m.bitC 37 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 38 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 1 1 (by decide))), (sz.lift (by decide) (m.bitC 39 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 39 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 1 0 (by decide))), (sz.lift (by decide) (m.bitC 43 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 43 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 1 0 (by decide))), (sz.lift (by decide) (m.bitC 45 1 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 46 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 0 (by decide))), (sz.lift (by decide) (m.bitC 48 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 48 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 4 (by decide))), (sz.lift (by decide) (m.bitC 49 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 49 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 50 1 1 (by decide))), (sz.lift (by decide) (m.bitC 51 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 53 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 54 1 0 (by decide))), (sz.lift (by decide) (m.bitC 57 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 57 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 58 1 0 (by decide))), (sz.lift (by decide) (m.bitC 59 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 59 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 3 (by decide))), (sz.lift (by decide) (m.bitC 59 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 60 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 2 (by decide))), (sz.lift (by decide) (m.bitC 60 1 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 61 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 1 0 (by decide))), (sz.lift (by decide) (m.bitC 62 1 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 8 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 8 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 11 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 11 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 16 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 16 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 16 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 19 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 19 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 21 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 22 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 25 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 26 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 28 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 32 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 38 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 41 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 44 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 11 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 11 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 16 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 16 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 19 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 19 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 21 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 25 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 26 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 28 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 32 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 35 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 37 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 38 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 41 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 52 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 16 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 19 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 22 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 37 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 44 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 19 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 19 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 21 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 25 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 26 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 28 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 32 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 37 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 38 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 41 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 44 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 56 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 25 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 19 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 28 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 35 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 19 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 41 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 19 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 26 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 32 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 44 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 25 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 28 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 41 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 28 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 32 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 38 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 28 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 32 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 38 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 32 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 38 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 41 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 44 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 37 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 32 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 38 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 41 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 44 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 56 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 32 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 38 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 35 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 56 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 35 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 41 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 37 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 37 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 37 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 38 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 38 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 38 0 52 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 38 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 38 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 38 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 41 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 41 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 44 1 52 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 44 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 44 1 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 52 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 56 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 56 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 7, 19] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 3 0 [7, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [7, 21, 37] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 2, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [7, 14, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 22, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [14, 22, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))), ⟨(sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))), (sz.lift (by decide) (m.upC 10 0 [14, 2, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 11 0 [9, 3, 27] (by decide))), (sz.lift (by decide) (m.upC 11 0 [9, 3, 43] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [13, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [14, 44] (by decide))), (sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [15, 12, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [15, 12, 6] (by decide))), (sz.lift (by decide) (m.upC 17 0 [21, 25, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 19 0 [27, 3, 51] (by decide))), (sz.lift (by decide) (m.upC 21 1 [20, 29, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 22 0 [20, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 0 [30, 6, 54] (by decide))), (sz.lift (by decide) (m.upC 26 0 [27, 18, 10] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 26 0 [24, 18, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 50] (by decide))), (sz.lift (by decide) (m.upC 35 1 [39, 43, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))), (sz.lift (by decide) (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 42 0 [43, 34, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 1 [34, 58, 10] (by decide))), (sz.lift (by decide) (m.upC 46 0 [47, 62, 14] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 54 1 [50, 62, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 42] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 50, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 54] (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 0 3 (by decide))), (sz.lift (by decide) (m.bitC 25 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 27 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 0 1 (by decide))), (sz.lift (by decide) (m.bitC 36 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 58 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 6 1 0 (by decide))), (sz.lift (by decide) (m.bitC 35 1 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 50 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 7 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 7 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 8 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 8 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 7 0 11 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 16 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 19 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 25 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 7 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 28 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 7 0 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 7 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 59 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
end Packed34Bank.Shared0


namespace Packed34Bank.L0Data
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def s0 : Replay.Store :=
  C5SharedInput.rootMap (Replay.get Packed34Bank.Shared0.bank) (C5SharedInput.unpackIndex 32 0xe78367a0b3d019e0e9e834f6053c193d049e804f078f41c7b818f068f4147a023c1c3d061ec0878107a003d0fee07eef03ee0dee82f7407b83bba0ddd81770677413ba01dc1eddc1db80dba1add056e016e873760cdc04dd0c6e823700377c3eb81eba075d0dae05ae80d761d5c0d5d02ae86570257402bb8797039740cba1a5c0a5d012ec38b818ba045d042e002ef0fce07ce81e743738173a039d8767036740b3a199c099dc03383d3a0e9d034e0d4e82a76029c1c9d064e812706277e089c009d0f8e83c701c74363b058e018e874741a380a3a191dc1238023a1e1d070e030e868760a1c021d0e0e8307010778207000743fda0fec07ed0df6c17d807da1ded06f602f6e19ec09ed00f687bb03bb40ddb0d76057680bb439d819dbe04ec18ed0476803b07db41edb03b60db682db406d83ada0d6dc0ad832da096d00b60f36839b6066c1a6d0536809b071b7831b011b430da086c006d0fd6c1f580f5a1bad05d601d6e1dac0dad02d6866b026b4035b0f56075681ab43558155bf80ab072b4195a04ac18ad0456c01583e5a0f2d03960d9682cb701960e96834b40a58325a092d804b078b41c5a062c1a2de0a2c022d0e16830b010b4105b00160fe683f340f98379b82f300f343b9a0dcc05cd0ce6c1398039a1ecd07660366f86b302b34059a1ccc0ccd0266c3198119a00cd0fa607a681d370da605a680d343a981a9a054d865302534029a1e4c0e4de064c1a4d0526809307134189b02260426801343f181f1b81e306e34171a038c1d8d06c6c0b18331a098d00c60f46fc1d180d1a1a8d05460146872360c8c048d0c468223002343e1b83c301c34361a0b0c030d0e86c1a180a1a190d04860086f0f060706818343418141a020d870303034081a080c000dc3fe81fea07f50dfa05fa80fd61df40df502fa867d027d7c03e83dea0ef5037a0d7a82bd602f41cf5067a813d063d7047a007a87dd41ee80eea1b7582dd00dd43aea0d740575e1974097500ba879d039d40ceb0d3a053a809d438e818eb811d061d410ea00741fb507dac0f68376a0bb501da0edaff06da02da866d41368036a1eb583ad01ad4356a0ab402b50e5ae0cb404b50c5a822d002d43e6b079a039a86cd41668066bc3a681a6a05350c9a049a804d61e340e35031a868d028d7011a0e1a830d40868106a003587f503f540faa1bd40bd5f01ea0eea837540ba833aa09d5807507b541daa06d41ad5056ae02d41cd5066a81350635411ab006a0faa83d540ea836abc16a806aa1d5506aa02aa86556095401550f2a8395019570d2a052a8095438a818aa04558215001543f2a0f940795f86e502e54072a1d940d9502cac3328132a01950f4a074a81a570d4a054a80a543928192a0495862502254012a1f140f15e07141b15058a80c5074541a2b028a0c8a8245402283c2b838501854342a0a1402150e0ac1828082a0815000a0ff2f83f901f9437ca0be403e50ef2c1bc80bca19e504f200f287b970772037286b9415c805ca1ce583390139431ca08e400e5e1f640f6503b286d902d9406cb0eb206b28159432c812cb8059079941cca06641a650532c04c838ca0c6502320432fe00641fa507d281e906e94174b01d20ed2836940b48334a09a5c03483d4a0ea503520d5282a9602a41ca506528129062978229002943e4a0f2407250d92c1648064a1d2506920292e1924092500928789038940c4b0d120512808943848184be04240825001287f103f140f8b0de205e280f143b881b8a05c5c3388138a01c50f62076281b161ac40ac50162873103317813106314118a00c41f4507a2c0e88368a0b4501a20ea2e0d4405450ca28251005143c8b07220322869141488048bf0e220622811141088008a1f8583e101e14370a0b8403850ec2e0d8405850cc28261006143d0b0742034286a141508050bc3908190a04850c420442802161f040f05038286c102c1701820e82834140a08320a09058041078141c0a06041a05f05020102870141808080a0805800107fe41ff207f81bf9c17f007f21df906fc02fc867e609f801f90f7c83be01be786be02be405f21cf80cf9027cc31f011f200f90fbc07bce07781b7905bc80de075e41af302bc0cbc825e402f03cf3fe0e7806790d3c829e009e438f3063c023c861e410f000f21fb9c1f700f721bb905dc01dc876e60db805b90cdc826e006e787ae03ae40d721ab80ab9015cc3970197204b90c5c045ce00b81f39079c81ce06ce41673019c0e9c834e40a703273e093801390f1c838e018e43473051c011c870e4187008720839c00703fb20fd903ec0dec82f6603d81dd906ec8176067678276007643db20ed806d90d6cc15b005b21cd9066c026ce18d808d9006c87d603d640eb30dac05ac80d643ab01ab3f02ac0cac8256402b03cb20e5981960696414b202581c59062ce04580859002c87e603e640f330dcc05cc80e643b301b33c0b303332099900cc0f4c83a6606981a99054c80a607267064c024c86264113001321f1983c601c6436320b180319f0e8c068c814643230123201198786038640c321a180a19010ce1c180c19020c8206000643fd307f403f486fa417d007d3c3bd01bd205e90cf404f4807a61ee80ee9037486ba02ba701740e74833a409d031d208e9803a07da41ed207681b69fc16d006d21d6906b402b4865a6096801690f34839a019a434d3829a009a438d20c6804690434c00d03f520fa903d40dd4f05d401d4876a41b500b5219a9826a006a43d520ea806a9c3550155202a90e540654812a618a808a9005487ca03ca7c0e5036520b2901940e94834a6052819290494804a078a41c53818a068a4145202281c290614c0850105200290fe407e4f03e40de482f2407903b920dc9817206724139201c81ec9c1d900d921ac905640164873260cc804c90c64823200327e1f480f4903a486d202d2406930ea406a481524329012920149c3c901c9206490d240524809261c480c49022482120012787e203e240f121b880b8901c4c3b101b1205890cc404c4e01881e89074481a206a24151301440e448322409103113e088800890f8483c201c24361305840184874241a100a1386420242402121e080e090304c3410141202090e040604f02040404800243fe01fe207f186fc02fc407e21df00df1c0be033e209f100f80f7883bc606f01af1057880bc073c7f833c013c431e208f000f10fb8c1ee00ee21b7105b801b8875c706b802b8865c412e002e21e71839c019c434e20a700271e1c700c710238861c021c400e30fd807d881ec43760176380ec076c41b6205b019b104d8c03603d620eb103580d58f82ac00ac439620cb004b10c58c116001621f310798039886cc705980198874c41a600a621931824c004c43c620e300631e1a300a310118870c030c408630418001887f441fa00fa386f402f4407a21dd00dd102e8c33a013a201d10f680768fc0da035a20ad101680e688334604d018d10468803407d441ea381d406d4416a203501d5106a8c0aa032a2095100a80f28f072803288694414a004a21c5183140114410a200501f91c1f200f221b9105c801c8876460d9005910cc8826400647c3d201d2206910d48054880a461c900c91024886240224700480f8883c440e2036220b1180c4074441a2205101911e091001110f0883840184434230508010887044182008238204000443fc20fe007e10df0c17c007c21de106f002f0fe19e009e100f087b803b840dc30d70057080b8439c019c204e1c31c011c200e10fb007b081d861b600b6101b087580358781580658412c201601e610730c0cc034c20a6101300e30e0c6004610430801807e841f4303d00dd082e8407403b43e0da005a10cd08268006843d430750035086a84154005421ca1c1940094218a10450005087c860f2007210d9082c800c878748034840a42192009210090c3c401c4206210d100510e02201c21061081080208400430fe007e081f0437801783f01e00ee0837040b80338209c1807007b041d8206c01ac10560e02c01cc10660813006304118300600fa083d040e803683c168006821d4106a002a086506094001410f208390019070d200520809043880188204418210001043f020f800781f0dc005c080e043b001b02058186600260403021e800e81c0d0035020a8101400e4083206048018810440802007c0783c001c0436020b0003010e80c1a000a02190104800080e1e000e01030086800280404030e0006008100410000003ff).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2b698ae485b243d920a8905f882ca26ad308bb0b64495a6689214ca9cb4c57242da60b490ff882fc4128a0b290b9282da42ce61d929934c2ae45b5208b89e34c53cc15352c698b368d1a613a21e709234c29b470d31eb10b384a1a6100214e90e6a832ac2d5614f30f79823cc39960ab911d4c218412c2158096d4c55042b0135a9849e8598c10fa1dc318d4c7d1c3eb615c69f54c53cc2bd52ea98a79827cc1036099b12a84aaa62bb609da9954c2e643b323ca9843e87f64148134a98f558538c13e6099a9454c5d6c39b61f5b056d8309c2a4e27299e648534a76530c01049e894a410fa1ea10fa38db442d9125298600824f44052151d043c89ec410fa17990afe829042eb61cdb0fad82b6c184e15271214cf32439a53829852085344165130298e68873e24053151d17d84ff263c7a1fcb040d87af43ffa0a0306024cf2618c215610ac04f7263c7a0cab0555853cc15e6081b0b0582f2c3d7a17510f1185de24d93099b1d64c735413e61eaa9964c2ca4156235d09e64c29542da61f730bb9854ca71930c990ba24a3267e020cc69864c24f410fa21f11ba44bd263eb60c3a9ba4c572414aa093d043e8b824118e0cc704588536c15b61fb10bfd876ec2da208f918e84b9262b920a550b8282ac42a6a0b290bc4856a411912c49854d8538a68930af305e5491267e620a409c24c580c174528498ae482954127a16d30e6e830ec1476163b0fad8536c15b609bb063d85bec3e8e092705ed877ec29f60947043c82a0c10fa16c30a7e823f43f8215f90b7c82d2417e20ad50e8a879e416521d1d0a998241462112709856d8331a761315c9052a830ec14761f5b0a6d826ec3bf60b290a8a873e26213175d05b44842610b637b09f04c224c3d792e098600824f4133215991504c29046413087d1104c276c2bb60ac69604c30042b9216630e6e856e43ef608fb0a7d87d6c29b60adb0bad85f6c13760bfb05ed821ec2c7616471a788290411622ef090f8c30ec7de31f5b0fa34bbc63f62167112b885b4413a20b290f3683224165a1da09a78c30042b920a550b318737439a22d110fd8879c417821eb10558879b416521ccd0a8a82ea26ae315150afc495c62b920a550fd882a142da2179505944b9c6140217509b38c7bcc14d526718f5e8e9c629e6081a9538c554c3e8a2271862d82bcc3a552c7184008560411c238718479853cc3fe530718abc875e43a46175097d8cb344436137b186498254a4f630c010ae487d1c198e0ac70fad82b6c2bb60c3b045d876ec13b624b090d8c30042b921f7b0a7d873ec3eb60adb0f6d85d6c1376163b0b5d892c6148216c90f6482704586120b18fbd87ee27e63175b1798c7d6c3ef537318ebc8538c76630bcb057985a6a66630b2b0a79854aa7a6314f3042d4b4c616521e7905dd87b6c13f529318600857243e8e0cc7056387d6c15b615db061d822ec3b7609db10884b0c617e23a109a18c3004127a08bb065d82aec3eb614db056d85d6c13761f4705ed858ec1482087d0a7e8b4426ba315c9052a826ec17f631d1859485e543e093ed18f6487d1c6da31f5b045d49b46134608e3060282a6c29e61fca9e68c7d6c17f52cd18fbd8d30449a31f5b04dd4e3462b9215d9045887ee43f622f910b6889d463e8e0cc70fad82b6c11761dbb16a8c5b246aa30c8905944954641221e3c9ca8c7a8c3d7929518600830ec2c762f010fad82b6c2eb61f47055d853ec5f2216c90f6487ee43b821ea105204a14677221e3c9828c7dec2b7120518f8987af27f231fd9043e4be46127a1ec30661821f27723090d0f06856d4472315750f5e4f64610021e3d0486878346d221e030ac0856d43d793e9186368aa025d23178d0f164da463c7a08f30af9853cc3be6086b054d8786c3c1a08e30a718780c2afa1ebc9048c238c29c61ea30b1187af24e2315d90fdc4ec4618762b118fad85d6a66231e3d04218590c3d792d118ae4873443f821fb105f882ac4165121118b6487b2414820bf10e688e846165215690fd84c84613920ad3044e83274187934118400878f42a221d111700856146f4230e10ac0823cc2de615f30a7987bcc3be60b4b0465821ac15360a4b0f0d8818448c217ad05a18238c29c63ce10abe85fb412193ce18f1e87af412060cb9055c826942d3130e18400878f42a221d1117008de842b0208f30b79857cc29e61ef30ef9856ac10d60a9b05258786c40c217ad05a18238c29c63dc10f11891843d7a1e0305da8e70248c309c9056982f4c2fa60a289030c27243a7e0c9f05144de8610021e3d059a85cd4163e0b5f1a008e70429e6086a92d0c300465421ec9055d85aec15b61edb0b1d8261c3ce215c10ec64ca86180209c105e08b2863ce23e210ec6492862b921e710b3887b443e620b289f90c30044a4216c9055d85aec15b61edb0b1d8261c2ce216a10ac64948618020ca104d08c4862ce2158d1f10c58ec5c430adb0f434d886127a0ac30fa1821f254430c01061d822ec2ce20ca10b644d0862eb61cdb0fad82b6c187608bb0edd8bf062d921ec913e0c57243ce2167104d4855a416513dc185d68748c29c535c18b3685ed43b1939c18bd682d0c2c1931c18600824f47a821f5b0bad826ec3e8e0a411a60821e4798316c30461821f269830c010ae4853ec39f60adb0f6d858ec2d7616c90f648328419121fb104d482ca27a830c01045d87dec2d9208790adc8230c3d42224105204b9063d120bd90b64856e42d7632418f6d873ea4483093d0bad8276c3eb615db0fbd82b1c10f216c3043e4fe061802175b0b7d82fec14821679041c822c43e093d81856887fc473021ec892c0c55d43c193981849e822ec19761f5b0a6d87d1c17b6087d063a87f0255030c010ae4859c43ce20cb10b588920615a21ed11440c290416521cdb1f80c2b6c3b752f01849e830ec2c761f5b056d87d1c29f608790adc82a0c3d86087c9c80c24f42da60bc3041182be42a5d2e01840082724149e1e4f0fa785604145216f31600c7bcc1495340184008272411e6084b0ac087b7c1451) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x179d0f5e8eb562cfa16b2956ac3004127a16d31b2a829042eb61f5b0fbd85f1c184e08790fdc8b8243d3215990ec18a2a411a60c330e894f55618f20c0496aac78f42bd61deb0a7982bcc1036156b0f5e8588c169936558ae485b4c39a20999043c823ec732a14db0b72857943bf61cf8942ac300417720999052085d6c11b61f5b0a6d830ec2ff61fb11ecac23e43e092d95843c87ee43bb22e089ccac30043ef614fb0fad82b6c2eb609bb0b1d89c52752b33110b218206c29e615ab04b5876d42a99249585a68a3643bd52895858885d7a612b33110b0e8fc5610363ea90b1e4dc56642a0a54938ac290440f21cd10fd84cc561802093d0b698578c3bc60b2f04698309c2c4e1f5b0f6d85d6c39f626159d1c82902742b0a410bcc821f2642b15f90bea87ec2782b0b11056b4b0563eb60c269a0ac2954125e0bcf055b82cbc7bc92015903c87ec27fcb0a550bc2821143d9d27e58588854443f6d2be5852a8759418ca09b69ef2c57a44a512de58bf5827cc133620249cf2c27243c7a0c3d0fce828a410960c4b0525853cc15e61ef30a8d82a6c2ed60a1b0fb18cc4414fa164d0ba18300c2c592f658aec829026ecb1f410eda49d9629b61dfa9db2c78f418861e430f5e8206c29e615eb054d880943cc637a498b2c7be415aa0c849f32c57ac2fd614f304f98266c5e492a65861e875743f9a0b4d04b5855ac3ad614f30579827cc10961d1b05ad88f126f4b1e3d0f2187af4103614f304b585e742c7a17f512d2c30f43f9a154c94d2c27241096179d061e875743f9a0a290aa682aa43ad616b304f982d6a594b1e5d061e4d2963dc20a010b704e29614aa09d90aca87ee4798a08849792c79ac16d6081b0bc68e712564b1fa10ac04cc963c7a1ea30f3187af43cfa25258bce85d32724b179d061e4a49613921e3d0eae87f3414520a4b0f798286c3d7a1e7d1112c5e742a993c2584e48ff143aba0a2904258a09629e60a9b1012c248c3ec53fc5861e825343c9a1f630a968af16528a0a9a99e2c30543af123c584e4828a45a8a0a1514e2858f2738b2cc50f1e4a7163c7a1e630b598314c2cfa17429b62c20041392083106188bfe2658b0a2d1162c217418793cc5979882fea598b092d0fb18300c14fa1ebc9462c78f411c614e30f518a2125e8b15c9052a87ba413521ec895a2c27242c7a23458654855227a8b0c8504374b5161392084b12a2c217414513945840e8da12528b14f305b54c516180215c90b438261c3eb61edb0bad826ec2d762d5105204f116180215c90e6e85d6c13760c7b0ba382904165209a104fa87bd411ba0b6895c2ce0e411e533858ff682ffa470b0c010fda827046b0b1d8d0f648261c3db616ba98c2ce0e47ef121858b438fa1656220a409742c22cc2c7936858f2e828f24d0b15eb0bf5853cc13e6081b04cd88c12590b23a904004d2161452248596008286a710b09a31442c288c3d7930859aa882902410b1f5b0bc34fc162f0e2f059268881e26e0b08010b3085e842b012b05857487ba4165123059988880e27a0b1dfb0a6d823ea6a0b0c03040187bb2720b15eb0a798206c45b223f89f02c25245c0b1ef305c54d81629f61fb89302c29542a3a15e91902cfc844a7122058bf58f01613e6099b101c4d0162fe21ec89202c55a42d9138058600821e43f721d9905ec829025ff30a290fc8856024ff33639052a4efe618021e110bf08290247f31e3d05f585fac3de609f30e658266c55f131f98f1e85c2c11161ef30ef98732c2b362af9855c85ae429c608e304818d3e63afa1ebc927cc222c176217b104288294456b13f798400878f411e6081b101c87a6c3de61ccb0b5c82ae43a320b190ac08a5e639b21ebc98bcc57ac2fd614f304f98206c13363a79916c880e254f31e230fbc4c9e614520af10aa44f1e6103a1548963cc290419621ef505564e1e62b0228798a8482074129120798ae48c6e414a92fb98ae4829547d720cb10f7a82ab4108e0c470fad8536c187615bb15408c6e62dd209e905944fae6180215c9052a8bce4550216e904f48c264165209bb0edd87d6c15b617870e6d87b347e731fb505204bce618020c3b051d87d6c29b6175b0fc3829045a731fb5056887b324a730c011a10896841481313986008295413821dc11b1cc27e417aa16f89d1cc266410f12a398eba87832647336710f06488e62f3a163c9e1cc27243ed208e90514490e6109638398a7982a6c407130398f9485d12407315230a714ff663d361ef30e654df663e4239c093ecc2f942a3223d90e6a4cf6617520b2891ecc32ac2d5614f30f798206c399622d9045c4c7662aa625590f4d4fb6629e60caa976cc5e34125936d98a7982bcc2d960bcb196cc29e42af122d98f1e8290c76d12cd9852a821e42f7217850e9c4a36615e6156a986cc57ac3bd614f30579879ac2ad61f8d05a64ad6614521fd10ac048d667d52081a9eacc57ac5d5217ea9aacc58a414b925598f798296a72b31d130e694a56668921f7898accf16414a9215984cd8f96613e617ea972cc7bcc17d536598aae828a24cb308b90b1085ae254b30a550622829143cb13c598a8a87be258b30a550522821e248b317eb051e4e16629e61fcb0b024c1663b1a20598fad85a1a7f330c010ae4824f42da615e30ef182f8c3ffe16ef0a8f8a6642d9232e90f644a66618020a55045d832ec3d761f5b0a6d8576c2eb609070f13829043ea61ff10fea82f12713328c91b104a2662c820a40984cc3004490215c89f8cc23cc2b012f198b648768411761f5b0bed4ac661802093d1510859c43eb6163b0fa382b6c10fa0abb0f43853f42d9209a10b46498662da63cc90e698534c3c261e930a994b0664ce2085a9a0cc20043c7a14d9046c87af42b023fe98f0d8bfa63be615f29bf4c2b6c2a4e3cc89df4c24f413b62ce90aed82b1c10f92de98400878f42b0208f30af9853cc3be61ff304658786c29c21ebd058c85ae265d30a890bf887fc451012ce98b6985d6c39b628a90fad82b6c3d260c270a93854cc3c261cd29db4c250c3d79) (ReplayFast.packedGroup 6 0x32c30f518798c738527c38bdf8750c3a9d2bc38f1e8be0c103614f30ad5825ac2bd639c38bce830f44b4a30351492879f4169a09510eda4eb0e534a179d15324cb0e504a081a9161c797473c93cc38e68829025987166d13024d30e3c7a16a30f518ec0a51873311116c85b3a41870c01049e8d7043b1a158d043e87ed42bea0a4091a1c5acc67fa169a96a1ca50c139135438a998f3242d2614d294a1c30c4658a0a2890a1c24f410fa2c351a4187d1a4c8715c90b6987b942bca164f0eaf88e0c53ba15d90fdc8f3143e0930438f218310c3d793f838a6d87e1a5f0722d90ba74de0e1452085d16524ee0e147a163d0eae8b5124707163b1c418d6d415b61fd91b024e60e127a09bb0edd891f43eb60adb0fbd8331c10f21fb90acc8fe42450709d1100a4f20e1376247d1a41c7d6c2bb220b09c41c24f41876163b0fad82b6c3e8e14fb1e7e821f276071ebd0e99831f46a0615d90eec8b0d26a070a550b6987ee43ef61f5b05fd8249c150a36038fca854ca4c0715c90b3187374156208b105948d6d45b2a16d10f38853ec3cda0adb0b234fff63c7a30350fb1855343d461e7d0f5e4cff615e6155a91fec742c12d615eb0ed885944784a1ea30f318a49243fb1f5b0f6d8249c2c4e2728937ec5e7459493afd851e8757469f932fd8f8c87af245fb08c316ca4f3f62b320878967ece71411c534fd854d89cf429e62d44947ec782412d20aed044a82a4a5efb33110aa987d5451893b7d850d8cc4256fb0a290eae828f246fb1e0904b44f5f62b9209d10b68826fc3d3e0b2894bec21fc2b3e0abf049f8b9f640f22c689b3ec59b43ce1267d913e87efa74fb1e3f059f82a7c68f9227d8b5f855fc173e347d903c8fa4248fb0c0104dd876ec3eb60adb0fbd8736c4c2937bd9a1e854742d6e1eb1063b4cef63c7a0a231d6a8538a5b7b179d139e4d6f678720a3c92dec588c73b939bd8400878f42bd61deb05f5853cc15e61ef30f358206c2c16156b053587e343d7a16230f2187ad43a9a090d0f2082d425e7b09230a714dcf63c8a1744939ec2a6c133614f304f98212c2fd63c390b1e4d4f63f7e1eb105d74e4f62f3a09230b1e8856416c53e3d8ae4829542da61eb10536879c42faa1cf90af2879e2587b0b0904b44d0f6127e1eb104d74e0f614aa0935103c85d4c7fbb2c1504dd4bf763c7a179d0491858f42bd617eb0a79827cc1036099b0f5e8e7763c8614e294eec5dfc5db931dd8a6a8f0e4413a08e2976ec3004127a3dcd1b2a8ab5414820bed0bad8236c39b61f5b0a6d82b6c3ef615fb052385f1c184e0c470edd82e1c2a4e08790fdc8b6545c121e990acc87564130617d90bfe8760c17060b0f122e8a9762b5a0bad0638859c413a21e9f103c4917616fe205d0f8f874cc7c39205d8ae4829542da63c9d04e8831c43f620c6d0bb485f5440f215e50557855bc2bde159f0f7c87a14194a1f150ed18308c3ec6099b0ff28eb22793b084d12b6874cc7e39249d8a798562a713b1d090a798562c3c91209d9e348212a7e3b361d05e68f874155e1e9f0f428768c5a3a3d1d96f2888e25a3b16630e6e85da429d216710edb854743cd93e1d9e648744c2ea5361d8ae485b4c79da3c1d0eb38e3b42bcd3c1d8ecf88bb43c7a3b6d18f6897b43d7a23ed0556829b414461f6305b187a143c8609ae91f6c76bc157e1e850b1187d8a4bdb081b0a79857ac405931ed8f1e8535478721f6304718292c14fa1ef3050d87af245db376d17964f3b62b9216d30aab8275c71db1533103c8bad43f621f5d17b6c5b441651376d9db68288c64d93b6d854d8266c29e609f3042585fac7872202c92b6c272415a6089d064e85a743f3e1ebf0fee881e45aaa17910fd84c9b65e5a1d9f1fd687e5c13ae1e850556829b429c61e430e6b4feb63c7a31ad0bb48535478721fb10a718212c2f221e430f3e853cc615a096b12924c6b63c7a202d0af5877ac29e60af30f3585c6c2ad61f8d1de687a1429c61e430f3e88894615b0abf0f1f829b415592f2d8f1e87af410360c1b050d853cc15e61ef30af58542c10561f1b05258272c3b3e0c7919168768c3f2e15af1e1c888e2645b08011de687a14405a1f690aaa8f0e4100a0b010a98480b6147a163d0b2e85e747a6a0abe9de6c5b4c155e0ba305d9854ca7b9b0c010ae482954127a16d304ce856743b3a0933040b87f5c111e179f04ef85bfc2a5208330b198ebd43ef608fb0a7d873ec6faa1f5b0a6d82b6c3db60c230bad874ec2df60bfb0a8382a1c108e1e4705e38209c17b61dfb0fe38591c2a8e162705208590439a20999063887ec42b5a1769049a827542faa15e90e7c879dc3cf22a0d1d1a88fd4137a0c7d155a82bf42dfa0a6d05f685d4c3f820b3f0e7888c34451a16a304d6857b43be9228d8400878f43ec60b630faa8310c3d7a081b0f0d853cc3be6158b0af9879242a920a210ac048c3610021e3d054d87a6c29e61ef304798206c14d615810f5e8318418860b750f064a836127a1cdd0f9182b342cda2c350fe087764150a16830f418534c2ea61d13058e87b143bda0b250ac448fd6127a16630e6e8e8d43cda09bd155a82bf418c61e1d0ba982a1413b20b929d7ac3004127a08790fdc8b6545c1209990eac85f6413060b830ec187ebc1482161f0f4287c542eb608db0e6d87d6c29b60adb0afd8309c188e1efb04d6879e410fe1dad0ed18a1d413a209bf049187d8c153614f30b6587f2c7aa92875852a87ec42ed209350bea8534c3df20bed061187d8c13361e5d04f9891626b6b0c01061d858ec3eb60adb0bad853ec4c292eb5849e8e8d47a6a09830fdc4aad618020a55049e826f42b322241043c8290429f61cfb1bea8734415b61edb057e858ec2c4e1fb1049a8734a7a6b0c01049e8b0d4746a08790fdc8266417060a4104d68236c29b60c469d1ac598c11f637d50a6d8771c19452c35849e8b82410fa0879179887d1a606b15eb054d830f43f9a1f629beac30043ef608fb0a7d87d6c29b60adb0bad877ec2c760a410e68826646e2921d58f1e87d8c3d46))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x33db0a76857ac4fb714f30b754ef6e194a0be50e6a4cf6e2fda368491edc28942cad3ddb962d8db6c7216156b0579877ac2d36163d0a71820344db536db85878e36a4db708010f1e82cd42e6a390b0ab582bcc18d617ed05064e36e16fe3d0b0f1e8538c4b7a335b0621899c24eb71599043e4ed6e7982093c95adc5d6c1481335b84b5857ac4be617f50b1e4d56e11b2175904ca4e56e1802093d18e0821e43b0216c313d8821f24cb72a5b118d4e96e7f160b4c952dc790c64b73d59137e4896e4e222d949e2dc980c3f612c5b85878fe6a68b71db50ba64916e13921dc916f982d4260b71d8f0ea185dda7f370a55118587e0c4096251b12cd82edc2eca1d65051f8750c3c9d259b852a8ec6c5d363a9b0abb87594399d2e9b852a82a9c3aca0ba69d4dc2954493617650eb287d3c149e15971e114926e14aa0897065b856dc2cee0b651cb982ddc2c86358a9d8dc750c12863d1b118dcd62c4df93d1b852a855dc2eca17fe928dc2dfc4c35391b844a87352523708bb0f5d87d6c2bb609270f13890a24c372deb04218750c2c862d8b0400878f4166a1f670bab82c7c3dbe390b04b5855ac29e60af30ef585a6c2c7a1f6306298eb0a5bd725eb16524d7ae15b6163a92f5c200413921e3d0af5877ac17d617eb0ff5853cc15e61ef304f9877cc11e617f304258552c3e9616cb047585bac1036179b05f98582c1796156b0aad8202c3e16099b04d58f02c72161f631f058d62c3b4615a30f51831f412861e7d04be829e42a9a174d05c6820b43f9a17cd0bc88cef43bca1655050a87f94182a31ab0f0089aac14520bed04b4825b429da170905494c6ae10020b5119d182ec416020ae09355c200413920a550f008590418a20a290bd4825a412da17091c95822dc3cee1d770b53825dc2f6e0c97055b832dc3f6e0b77042289f947b25392b852a8c0ac15ae16e70b0785d7c153e0b3f04d7820bc2a9e176f0bf785e142a2215e904ec87a645811302b8e888a72c6f961d7f1d654df2e1802093d065a82ad4129e1eaf05f78263473e615870aed82bea53970c01049e828643c321f770a7b8ff9441c53acb852a824f42da617e710658778c3a6e1fff0567829bc3f0a25629065c295466960c370467857fc3f5e1f8512a94cd2e173e0a550bf38c52c3b2e08571b9987e145ea5314b852a8b12c2cde172f0b678747c2f0a34c31cf9857a4116221b09625c29542c5e0baf0ba782114652634c29025c75545f153f8b946c85a6a5f17288b0579855ac2ab6390b05bf878f475aa2d8b96528d62e3c7a15eb0bf5853cc13e6081b04cd8ac2a5d17228b0aa6855ac15e61deb19088e1ca45170b8d1cb9877ac15e6248b8aad85aca71173a7119884a22e3bd62ca49845c78f412d6156b0a7982bcc1036169b1585c7af43d461f629185c538c7a17099b04f985fac5949250b8f1b89182721708010f1e82cd43e6a154c9f05c272415a608e50a7287352741708010aa687d041699220b8493854ca7817080104e4832443d220b4c9c05c250c15e6169b0a714802e13921d2b0ed5855ac1736155b0eda85acc2e9a30390b094b7ce18620bb09af9c264c77d125f392d287d8a73e70a550bc28d54a63e70c010b0882f8414812ef39d798212a6de727b117c849bce10363af38a798248c589132f384e4875443e5238c89679c200414421621050282494132930f38f6982b4a41e708010b5c822e42c4227738eb08560276e708010b5c82ae439b214d90ac085c643cdd2573964285ae272e708010fc18ed9470e622d904a18206c29e615ab04b58cb0c3cc6179d181a896946eca0b4c9c39c295455c61da30f518798c44720bed1e598d78c18fa2bc312f18e6cc16ca1d651ca282dda73673cd30b1f82954171e1fff05ff85cdc2bfe1d5f0b3782914728a23329e59c20046622081b0a79825ac2f3a2a65181a896943e823a949b99c30042b921f71047882b24192d233386008572414aa179d061e8a9943f9a17911e19856443e2e16a71d4a857a42aa21fb119b18219a78670c011ee987ee43ef614fb0fad82b6c2eb609bb0b1d881e45f621fb105bb822c451323a949ee9c3004127a15d90eec821f4198e0ac7056d8576c3b7609db103c829044f6216411d4a82dda79a71e3d0bc98d78c3cfa167d1d61853cc12d6179d12d24bd4e127a08bb0b5d87d6c3db61f470e7d821f43bb21fb89aa9c27643f71255384008300414aa2a130ac085b842c8220131ec987ebc3cee092f19b18850c2bd21dd90fdc87dec39f61f5b0f6d85d6c2d760a410f64822c439e21fb10bc885b027b27329312c98d58c179d25938600857244a260a411b4988e0c730627629b49c29543d9e0ab70aec8b44a6527080106008a84c2b02164110098dc4c179e0aaf10a1822c4489222fc9b89c300414aa25130520822c4154216b71689c7ee42bd220289289c24f42eb609db145487d6c2bb61f7b056387ee474271d83043e4a84e10020a01051887dd416121ee10450827b412d20c25056c4804e2aa20b789ff1c200414aa08a50b328313c112a16090a92825a42a4216d89af1c878c3c7925e393718553c3a223945065b4878e3d7a1743040d853cc2a3526e39ca289f9275c7081d051e4ab8e2f3a0c3d0eae88b0a79c70b730a994b38e1622160e9a71c291414a924e386008b82441c622411e614838e10f23d050e7c4bd8e2c8e0adb0a7d49d8e74c60b289db1c7dec43fa1cfa99b1c58ec71060adb0eec8d8126ac7264305574958e127a16d30af18cc5414de08d30aec8589c64821fb89d31c81e42da21fb09931c30042b9216d10594826ec2b761dbb0fad8536c15b61f7b0bfd8736c148215d91eca82ee26747080104e4878f43d461e631191857ac3bd617eb0a7982bcc13e608f304258552c1036156b0aad87c2c13361ebd199285e7418a236c50b288cef42b020bb105148a4942caa0a2104b448c8e3c7a2e230f5e879f42cfa3ac30a79825ac1536179d1ffe4b88e10360a1b0a7987bcc14962d4311fe8e49278471e3d14618206c29e615ab04b5857ac4f86) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1dcb0ad5825ac2bd60a9b0ebc87d8c16a2179d05a685d343f9a234f0fee4e2be1002332f0fb385d5c2a021f011a00853cc12d6179d1c854ccbe5a5e1617048b884ba5a5f0b7f12974d4be2c4a091e9297c84bc146e08ff15874c4be29e6084a9097ce8bc2a2e09370b2f82bfc561d3a2f8ecf8c8ba545f09b50ac04c8be13920a550f1e82b4c751e0bed05ee857746b1e1f1d0b4e87f9c182e17d7041b8323c3f3e15df0b3b8b93c29c61f630fc18768c3d4617af0fc28f53c13fe1765106788b64421e1ebd0fa7874fc18fa1511101487ee43bb23b289067c78f4103614f30ad5825ac7416154d0f3e88d3e2fea1db49ea7ccc44183a1643040d8c22c29e63a0b0aa6856ac3b692e4f8f1e82a6c2d3614f3057985b2c16d6081b0b0582f2c2ad63a0b05a68553468020b511ec7829e43af21f7d0f5e87a8c11ea213a9ec7c768c2c62152c9ac7c9a3c29c6169b0579855ac78163b0e9f47c7af43a060b0304f649a3e511e3b0e9d47ce23c13921e3d056982274193a169d1beb87f72711f0be71d874a23e3c7a3c0b0eb58c22c13e6167d05ad85aca761f1dd71587c27241452084b05258bbcc29e61ef3054d8256c143621d49087cc10c3c793e0f8408827841481360f840082724627639fb12fb85a043d0215710eb88cfdc3aaa081d0bce878f42c7a1deb1ac58f56415e6167d12454cfde2f3a081d1efbc79245bef163d1afbcb964171525f784008272414aa1e3d111b85f243f921f9d119b826043bd217e9040c830642b4e1e9705fb8203c111e168f04c7824042e020b3d045e89bf43bd60beb0bf582bcc3de609f3050a8252c17961d2b0ed5855ac1736155b040582e2c1636099b16f2875e42d6614e30ed1823dc3f061cf705c2896dc3b1e161d0fd28750c2a861db50ba687ca42ca235b78e70855224b6f17931b9b882dc2eee174305fa82874616e1ea90bc88b2dc174215490ad28584a596f23831cc1881e478b538b7860885784148130b78b788584a416f0ba505a18802a5e6f1d090f244dcde14aa08a50ab285bdc2de21744919bcb0dc4dfa25370fc18f5624a6f1e3d137e8996c6b163d590f3e859f412860a1517454e8de18020a110ef082902446f36a71a1b8b0de740e39449a1bc27243c7a0ad31eeb822742d3a1f0f19088df5e7ab21deb1ac582bcc3cfa156b0aa64f75e100209c90f1e82b4c612e17e90ff4820643d4e1df7048085c04167a08bd137e857ac3bd60beb0bf587fac29e60af30f79827cc3be61ed30bce8212c2a9608eb0b7585e6c2c160a8b05e5876ac2ad6155b040582e2c39960b1b0f858266c13562de505148cf1429c61d5d1e4b8a65c3b1e161d0fd28550c472e16b30b2a8782412920969061887382472f09c9056987ccc10261cd50ef88a25a532f17930ba182874552e245b05a6820b4752f096d147e4aa5e2ec21ff505a885d32792f0ba50f9c82d0c16c20b511a2d4a25e10d21e48984bc272415a639670fb28239429ca0ae505b38755c2f3e085f0b2f89d9c2abe2e17052782e947bf63a7112fd4b85e442e16a50e6a826ac3be61feb1ca24885e13de24170fc18f56472892417980b832bc3b4637e6980bc29542b2a178504ec8cf9a6fcf1f6304cd827cc2fd6394499f3c29543c7a39450ef587fac6b163d590579877cc12fa0bcb04d5875e47c161dcf0ad2825bc3d3216150edc87dec29f61f5b056d826ec124e1f071e64881e42a6927678fd2873544bf61eab0a79827cc1036099b19888538a72cf09c90f1e8b69c4cb626fd0af5877ac6b163d590a7982bcc2a7a1e7d0b3e87e0c1286179d04258552c2ad62e8b16f2828a42a9a16551492820b446f923a78baf8a2546f952da784008272419221e911ca2878f46b16153d0bce8b5526d4f0801052a822945e4e0c8105408a29c174e0b650b8b898ec5e8d28a78bce8f02c2ad6380b18454bc9e14aa28c71163897ec29e6084b0aa587d2c1656081b0bcd8d89c644e1df704f78f7ec18ca0a4e9b13c29543e1e0a1f0b328d91a644f09c9052a828a43aba26fd0ef585fac15e609f30aad8266c29c61f630ed18568c3d46179d12e3827dc2cca0c65182d4971e14aa358b198888b64677a0a930ff28eb1c16ca3fe29d63c295451861e650f7748b1e14aa1def1d03888e42cca161d051f4a31e550e3747051f8e81c5e8f161d111c4dd1e4bf614f304798212c2a961f4b051582cac1036258711fd8d91c788e155f1f058cc446951364784e482b4c113a09ff19088c2547ab13c4784e4828a43aba08950b04825a43c620a31137e878f43fd6358b0ef9854f4135616d90e6a828943fca164492c3c200413921e3d0ff4830643bee1f0f0514822542c120a249543c272414aa0b650ab28cc1c3bee1f0f0b7b897ec4dfa14f30ff58212c3be61fe50514826ac7235330796838f01c3f06325a9683c2004163e15010f808e81c2f3a390b061e825ac3aba14f31a004e81e3bd60af30bce855ac72153c078f1e897ec29e608f311fd8293c109e26fd132d8d62c7ab2179d0ff28284c3cfa2e8a91fdcb2146bf53dfb9f0588b64695135fb9c8289bf24bf715eb137e4e7ee3c7a0ad3065e82af415c616e30f7182f4c2fa609170f1b874f42e7a1dd31f9d8a0ec51f538fb85788560251f709c91f5d877243f3a2d7a97bdc300414aa093d0bc2821e43f721dd90aec8e8525af71e5d040e8e5144e7a15eb05f58538c29e61ef30b7582c6c15da17430e8482e9448f6091e963dc57ac4fb60aec923dc7f141392081d1ca289cf42bd60beb0ff587d8c29e61ef30ef98768c11e61f2b05c5826ac132a2c850e6a822a42a913ebb9ca2857ac29e6084b0b75891843aba081d0f0482bb2597709bb05944d2ee180e150704a282c9251770c01048887f8414813f3b84e4858743f4a1e53042d8296c29e61ef3042582fac147a163d1c9dc75743f3a0a28989dc5e747bb5213b8fb18af142c592e3b8ae48ac1414a9263b9ac58590c7ab12a3b8f2e87fb41479223b8a8e854fa787716d30f138749c6a85243b8aed82b1c6c41283b8f2e85fb43cea) (ReplayFast.packedGroup 6 0x80104e487ca413e217b10ac082cc411415961bec08212ad2c30a9b0f4d853cc3de608f30e65829acfd415e6185118538adcc31e3d046582a6c157209030471519863c7a3c3918ee8212c120679c0b930c2b4c3da615d33dd08538c1536169b0f4d853cc15e61ef304798212c3e961f2b0f3582dac11d616eb040d85e6c12961ccb1e1c85ae4157220df0b2a96802f7431e3d05698288c196608b30f5e8206c18360a1b0f0d853cc15e61ef30ef98792c11960cab04558292c2be616b9055c8f0e4834370010e6a5fa8641e676a1055c5ba862fda1d3ea750c5454165176a18400878f411321f7d1bec85602b54315c9052a82ac43f2a0b290a8a854d285435c21051e5f28613920ad3045982acc29c6099b1a7e827cc3d5617eb174f8735291433f83051d5c286121a1e0d0f9082b042b017f2197f782002be431e3d0e6582eac14d66621107959c8615a6163d051e8574c13920ad32690853cc11660ab316a28538c3cd226c8a690dc88415a575218400878f415a60b350b9a82c7c181a086b0535853cc3de6084b05f587a6c78724e2197428538aec4339050eb094882cc431d7d0f5e8240c3c062cef05da83032e4430a9b3a1054886100215eb1c82853cccf815c2185698557469fa742184598538aa8430c01049e830ec14761f5b0a6d85d6c2df61f470efd829043cf2087d0ae8831643e4627f8abe0c7fb43efd67c185308fc628f8336210ac65ef0614aa09af05c2820ba97830adf116c5cf063a163a7118fc58f0655520a40a1e0c31b413a20a70aee0c204469e16dc18a7987bcc5a8a0beb0b1e59706134a0aa50f375e70629e608cb055c5a7062b920a550b6985794155e0bcf3f60c9fe4170a4ac0b760c2954b98252c1041a877542eca172f0b37857e495836a410fad857eaa5831f7f0bbf875fc9a82153eae60c572414aa16b7055b82e14d4821f5b0afd857e42faa47410542854e43af60b7b0bbd8536c15b61edb0add829ec3e765d40a3a0c57242ff61ffb04038536c15b61edb0add85cec2cf65d41859482e2416d14d41852a87374c0820baf0b5f87efc2c5e0b8504369a9043eb615fb0bc38751c2f8e0c270afc829743faa52410ee685ed4191a3958b520c55ec17f6153905425490618024c410542854e42af664410ebd5310618020bfb0bfd991063eb614db045d85e1c11b61ec90ee682f0414816041852a85f542c6a2e3b04dd856ec17761f5b0a6d87b6c2bf61d7b0bfd827ec2bf215390b3c87c143d9d7d818a798232abb030801052a878f415a61de90bf4830642b4e1e9705fb8203c111e168f0f478263c117a16b904658532c399614f3057987bcc2e361d2b05f5858f4187a0b330a9182fb43e8a08f70b7b820743e6e096520408768c6b7e150f0ff685fb43b1e0a0f0af48dfba81031e5d05d15fc0611660ad2af80c7bcc14356f0184a48d7dc147977018400878f41536169b0f4d8266c29e60af30f79827cc11e61e8b042587d2c3e561e6b05b5823ac2dd6081b0bcd8252c17161ccb0bf585ae4157232110bf489bfc17ce6600a700c77c42b021f1914bc598065bfe0b7f0eeb96806e0020add0400827243c7a2d450bce82a54112a0a69043485e3412da48010a9e87b643e421e2d189f520067d1e1e3cb800c200413920c3d0f34828a46ab61581046085d043d512bff840085ec417621741170f4b7fe13920a3d0b1e879a43bae2d4498ffc59b43a221ec90f388dbfe6bd60aba937fc2b4c3ba61fb3053987a542d2a0c95051e8c5fc56fe3f7e947fc59c42b1a3899103c4fdfe3c7a257f0f5e82c0c39b2357e95bfc2004139215710eb882924112d357f840e8b6fa4aff08010f1e854f45cfd317f840087e2454fe2e7f8f6c82c043e420b21149f4a9fe3c7a0b030e6c8eefa78ff0c011a10859c41876163b0fad82b6c13760abb17dfc5b2456d21e8905204eefe100209c916df875c42ee209ec96dfc2224527d35bf8400827243c7a0ad314ef8539415be2a3f054d87a6c1336203f0a7987bcc13e60b3d047987cac11d616eb0bcd8732c2fd616b9055c8c844113215810bac823643e420b21189f87ecc14e6293f84b6827b2627f09c904ca879a4433e096d0ff682a4c13d92a3f8f1e82b4c29c608e306398b67c15e60c1b051182c3c3d79203f8400878f415361e9b0a7987bcc10361ccb0f5e85fa42d712ddf8fad8536c1376087b19ec4a77e10021e3d05698274c2ba63e5f0f798732c14d60a1b0b5c82ae417d220df059a85cd4738230df8e8882d7a41bf09c90f1e82b4c3d7a390505118538c1536099b0a79827cc10961eab0e6a82acc142a3659061e4f97e15a616ab0f4d87354196614e2952fc78f4720a3211137987af42c4614e3054d85a6c3d3614f3057987bcc3cd6156b0e6587e342d72179d0fbe855325b3f1f1b0a6585a6c483d399f8f3c87be2533f151905f287d12433f09c91b0f8ba7e3cd20a3c9b4fcb1ec1479269f8644826c416d12a9f8eba85602653f093d045d87aec3eb615db0fa38249c3c4e3cc90a69898641326087c9b8fc5ed410f9271f8b7a821f2763f15c9061d858ec3eb60adb04dd82aec680a0b289c8fc54d43a2a1532988fc73c4118a0aee9f0fcf0ec10f92e1f8a90856026c3f15eb05f585fac29e61ef304f985c6c3996099b120fc2ae411c61ff905d14c07e3eba0b68900fcd7bc55a93fef8aae830f25fdf0a6113b94dfbe14aa0c450536898146c421f4313d8832c4563135ef94988ed6a4bdf0a6d04e18981253df1ef505204c7be3b760adb0e6d8331c63e626ef9dad8e60a75df08010aa08326265df1f4504628230419312cef840082ae42a8208b89c77c7d6c2df528ef85908560261df1da10520483be4cb208009fb7cd83c2ed21f690474853a439d2175510378538c153614f304258c5bc122e250a98b7c20044cde0c8105408585c425d266f913782a5c3bee1f0f1e1c489be1002286f0bab82c7c2a021f011a004a1be4a5e085f1097481be3b3e3faf8400878f4715e09810bf4820643d4e0a970f8782404167a3c390425853cc1416)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x41498fb4823a429d277892c2491924ac9315770a888733a8c9309c931248293c3e9e0ba70acb8d214df116249ae249b1242a220896ae24c5444154d6c49a4248286c3de60a4b0a88856dc2cee3c38ac24c5ddc2a221f36a424c2004df1227e51087854043e02341105db5be262a9e1e4f10875de2612860a4305a187cfc15ce0a0f0e6b9bb82971338b706005ce262d72178b04f982b2a87131eb121e05f62614aa16150f4c877129b13094915a2831a41451658986498742412a609490f2d877cc3f1571898fc58554c3be61e5aa0c4c20743a126510af44c742412916e899f07830029d131513042c87c8c17f96689971d927c28d130af50ac65ea2614aa4709049e5aa262eca1d650b675ca26180215c9052a826443b2217a70f338219c108a1e990b0a8838a89130a55049e824d42c6a2e3b04dd876ec3eb60adb0fbd8309c198e08790fdc8534cc2221cd2a384db424126a2e3b04dd876ec2f761f5b056d8576c184e0cc73d785b426c7e23cc92f78917c4127a08bb0613927c439a61dbb0bdd8544c12260adb0aed8331c7c3d6e098e6d8dfa4bde17609860085724127a0cb5055a8739c29ae089f0baf8777c2fbe163f0bc085ef4129e0b6f22a8826342d0e09870ac387d6c3db615db04dd855ec124e16bb0b1382bec5c763cc90b6487b2439a617f10ae282ca415122cd8a5f8c734c7fba2e3aa9f8c276c148163f184938549c3a4e1f5b056d8576c11761cdb0bdd927c28be31f5b04dd87d1c95e249f18600857242d921ec90ff885fc461095ef1849e85d6c13b61f5b0aed8309c158e7af1ba888734ab5e327e50e888553a95e31ebb0aed9b442a5e30a550522897bc59860abeae78c29542d9e0bff0bdf879fc148a29511f485e3c610360a1b0a7987bcc2bd60a4b1ade583c614aa0b170e9b82efc159e08bf0fff82914598567718f1e823a429d21ce90baa8f0e410960a4b0b25853cc3de609f305058772c2bd60a9b04ad8286c2b9640b1056f880e445b2210f0fc1979c43dba7f90af38dd1c43fb96e71852a82ddc116e1d7704bb85edc3cee1fb7065b8325c3b6e16a7043b85adc16220b650522859b4a2a174718f1e8548c2f3a1f630ffe87af412fa6551053c8768cfb620a770b8782f5c2fce0b9f052a85d3c3aca157f0b6f854fc3efe0a550fdf85afc18da0a4513025f6c64fca174eaed8c200413921e3d3c688750c2c8608430aa19a8c43ed208e90a74873a42eaa08d53b98828a410960c4b0525853cc15e61ef3050582d2c3b96096b04ad8262c3dd60a1b205887af42e6a08b50a8087c04e1621edd0a9185acc7216081337185c2c639da4351064982222816308010f1e85fa41032090118385dcc6100209c90b4087a042ae21d7105b885dc43c020b0113428cc4410360c1b0a7982bcc14160b4b0ee5854ac12b61fab0f759d8c415da1fdd0fc9823142a46179d3718c2a642ea21f78bb18c79743dba1cf50b768548c3f2616b2b518c200413920ad33ae885a043d0215710eb882dc42ee21e01058089a1466220a3d0b1e8a8ec10360c1b04ae853cc15e60b4b0ee5854ac19560a9b0fd587bac3e361523060a85ccc39ea1f630b7682e8c10a61cd5046285fe415326550bae8c20043c7a49d1056f9fb442fd2081932a8527463b960bcb0a7982bcc3bd64ad0bf68c27243c7a1ebd13428286c147a163d0f798557414962544b568c548c2d654ad1851e85574a5a32d450b1e58b46100209c90f1e85a043d0215710eb887af43c9244d1924e8206af1a31dd726a89a346fb222038a468c56ec2f7614db0aed87c9c3a4e3ce2afa8c22ec2d761f5b0f6d85d6c39f63804a3a8c7f8c3d797b5184ae85c4c12a60aed13ed8216aa6a316030f0185bb286a308010f1e85cd4116a14eca6a8c90e478717551857982f2ccaa3152319e2515462c7e151d0bdb56546154e151d0b8b52546112e151d059b545469ca261518b38879c4156208b1184c5b94647062c68a728c30ec2c761f5b056d85d6c3e8e14fb17bd5a94673062383103c8aa02a4a364510edb879dc196e0c77055b821dc4fca23831f48591462a3a1d110b67879fc2cde172f0aff8757c2f7e33631f485fe462a4633bd0fb187ff43d7977919a82878f2af231ea30bba858b28f230a550b6987dec29f61f5b056d8249c3e0e3cc91c8f5f646fd22273caec8c78f415a614e30471822cc14460b330b1e87af417d616030f7990642a323092316de8538a83230a5b05295fa461536099b0a79827cc2fd60a3d0aae8b5128d2370910b1e89cf42bd60beb0471853cc3de6081b053594c42b923223b053b5b24610020b0904b4874843dd964918400827243f221f290ac0824842c917091ae10828f42bd60beb0bf5853cc3de609f3040d829ac1336531104715ec46854217eb04f98266ce6237f010a7154c4654723d90b188ca144553e1e0cbe88c780c2c0614ecb688c24f45236751184898544c7c3d651184a49bc042b160b8b0aae9b702922314f30425828a2a2230b410ac0584462bfa3a12a088c2e642fb2087caf08c80e4100209c9054d8566c29e61df304798212c49f16a118f1e82b4c29c608e30f018783411660a6b172c858f298231e6115925d04613b21d24aa08c79e439f16411b9e09bd845e7978118f7a832c4624168119f10859c2902308010f1e82a6c3d3614f30f79823cc10361ccb05359fc84157269610f5e873641606158104da8e702a7c320ef0ac058f863eb614db04dd828eca3c16de19d2d8538a9bc315c90ec68b2842d0e1e870b6887d6c15b609bb0b1d94786165261e18b58859c283c30a290559879a439a96ee18f1e82d7c40c224850f5e59b862da6175b0e6d87d6c15b615fb0f7d8549c3cf21533045187be2b9c31583043e5b38610aa1532a670c538c1536099b0a79827cc3d561fe50409873544686089516a2583863fca08130b2997d8644e20ac4b7b0c2a6c3d3614f30f79823cc399616b915ff82ae2d6c316d3049385c9c79c5536193b2828eac6c36e61393050d863e2a1cd4beb0c21b42d195d618fad8882adac3) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x93d34e0855fcab720cb50b5a8237c2ebe1cdf0f5787f3c10da0b853520882143d9967b98b4d87a6c13360af30f79827cc12961ccb0f5585ae415720a1520d05b6e615a66e610f699ee82ab7308010f1e82b4c11e617f3051582cac103628c516a2830f42cba08733dd0855b42fda081d0eb682db42eda1d3306598248c16663e5f0bfe8240c1346171504ca82ae43f8a09250a658591415e61d4536b0874ac3d520ac50bc885d04123215810410822842fa26ec0ab9cc20043c7a1de90bf487fa42b4e1e9705fb8203c3e1e088f0b478263c197208cb0e65853cc3de6084b05f587a6c11c614e30ff68763cfc72081d0f9b5f8e613920a550bb29f0e414524a3904d282a942dee09f729ec970e294730ad3311c822cc1879623984e4879a47cbd7c39b61c970e62fda0a0eb61cd10e4134a0aa50b7b94f6413ed4439856987b4c10ba0a152ec0520e610021e3d2bec85fa43fd27bd9065c57f66642209ff0bd28e412efb315d3056955f6612fe47d8b3ecc2c8c3b6547d98ecf94762f7b30ad30e6587bcc17d61e9b271054f66f3b23bf93d448d8843e8e0cc70fad82b6c11761dbb22eccb8ec90b179d984ed890ecdc1169d98b3b8c844174a3904a8ecd7b64174a39053e50858f2bdb31e3d3ec88238c29c654d90af582fac720a14f30f7982a9411d616eb040d8732c144658d904b687af42aba7d10aa6ccba1415a564d98fa38249c6c422428ac6cc20043c7a15eb0ef58c5e429e60af30f45823ac2dd6081b0ba5825b414461ebd1e708580c3c060a01044485bb2a6b336210e888fb4286b316553b809cc42bab31ccb0535935662d720ab9385082002cab3080105c58732cb2b3154904a485ae4157208c11477585662e321580a0acc769454e17e59845d8fbc4127a08bb0b5d87aec52361f5b0f6d8576c124e1cfb0f138f32410f21fb930888534ab8b30c011954824f298b308010f8487db42b021d4106065e16614da3204ac2cc20043a820bb4a42ccbefc18017059a60882002a0b3093d238c9be6458b241110fdc5be663ef614fb0fad82b6c1376163b1a3e5ee662b920a550b6985d6c39b609db0fad82b6c2bb617070613876ec2a4e0ac70594881e479923b5b0eca85d4ce33315350f49824542a65419984e492a641452084b0525853cc3de61d0b0ac585bcc2f6261a9311452a6613924c99051e9bc042fd61fa904f987c2cc4514c9984e4831a42cd27aa8b24cc2004129216ed284c8788439e948998aae878246d3d509999e482002c133080104a4824342e422a2eb78cc76ec15b61cdb066392e244ddd47198fa38331cb6331f5b056d830ec3b76347ca98cc59b48631631985d2822e286330c01052a8291416222f910fa38331c158e1f5b056d8576c18761dbb04ed881e4c2331e7112509ffa2fc331d9704e185cdadc331f1704e185e9aec337a1904e18753c64b60b4ebd0cc5efc3cfe3d5938f4528662ce25c190b5885cbc3cfe220538f45706618020a550622879c42ce21cd10f9882902f033166d0b469a0662d0e1e870fad82b6c1376163b173e5ffa615a20a40aff4c57246c421f47066387d6c15b60c3b0edd8a3fc2d620b28a5f4d47a42b9173e9852a857fc16ca08cea1f4c295417fe16650f0f5b7a614aa1d5f0b32857baabd30c01049e8b1643f7259e98acc82664795149e98ea1822e2e3d326fd0bdf547a62d0e1e870fad82b6c1376163b0594881e4c3c156e9903c90f02cdd3093d0b698578c3bc608d2b574c53cc15e60a2b0e95995a2c5d30a6d234450ba65e0a1686be74c300414aa093d05228b164a9d31fb90bec82f64742978e9852a87e143e0968e985248209439a970e9848c82b12a1d30b3f0aff8270c119d7f698ae4826ec18f60b6905945dda62b920a5504dd8541c16521d950f925ada63ef61cfb0fad87b6c124e16271e6485d4abad3175b0fad87f6a9ad31e3d0fb187ff429c565698f22823128ad3085d0b1e5e5a6985209c90b1e8ad142d520b8b0bd887bcc2e157e69858885d3abcd322d9040d8786c29e61df30ac5857ccd4d21d11053b5a9a6174a7268a534ce3ec2a917269840e8552417ce08013a3482bc470f16c69844b82e9456fd746984e491ea42bd60beb0a7987bcc1096081b05c5828a445b21d113b948e8dc3c12081d3704825242b4a66a8a3d4c2724ae5274a93754828a4109614f30ac58e8dc103a1cdb14549b82415b615271e648d7cc1622084f062785694bd1171a98b52856943cdd61a98400825242a92092128885baa68d5215a51d1b9b824cd530b11042751aa6e5523a36bd54d88a412922e050b8552aa62aba3ae2b954c736c51520adb05898549c799235f322549d2a614ee17110ba7592a63a227728a254c20742aba1e09051e825243b5a158b0a798552c2f5616eb3f6482c44189d772993f2832daae5309c9116c8206c143614f30f79832ac12b60a4b0514904a4746e175b0e6d9b8243eb60adb06138549c79921cd30bf18ffbc3ac616b30ff2853ba82530ad31d1b8736c51526e09056d8549c799235f332e08307c112a41c8a514d0524d8520b430a9f588a63f5a0bb0a114c2d1414497c2984e48777446896c29a7e499522985315eb0bf5853cc13e608f30f85960a613920bb10bd8992442d522df6b014c7ea43fa251110b2457f2689a2210eb7e4c2f347edd4fc985bf82f9c14aa51c90ef482a5c3bee0bf70f8785a3c2eee0a0f0bd68550c97121d8f0e6d82d9451526e09056d85bdc2a4e15a51e6490624b29151c9ab64854fac393083d20e4c2acc39a97ec98aae82254d9221eed3bc8873d2ad9317ad0aa18790c18860a1d34a4993242d2e1557051b8565cc5a20b3704528569497126e09062b5932614aa6b4923a487d942fee0b1f042f8557c421e4b8905b28206cdc1214f304b7832ac2b4a3e0aa3a4c2b7cf69309c929a48843ad69309c905279be24a693081b050d9e3c429e61ef30af58292cea93163d0aae89512ca9379490ba7515262a220bb6bca4c544414ed59499af9827dad2931edf0e9f8c84446b2210eb0a4c7e742c79) (ReplayFast.packedGroup 6 0x4604b9cac5eb4a72b0b43283258e5615361e9b04cd853cc3de609f3042582e2c2fd64595b832828f2f32b509938325665616867f212eac526562e7209610ba882de2c32b151d36845065612821df0bf4ac2954a6321e65274ac7ee4b8b20878ab4ac5d6cb6321cdaa34ac274489297a958ae4829542f52155d05949fa94107962959b108547486297c9584258292c29e61ef30ac585bcc590a1548a24ac300414aa093d103c827a413761dbb05dd92fa43eb60adb0f6d830ec2bf61cdb04fd831c419623e3d0520831643f6a087d318ac5bd43d194315852a982147d22207904f4876ec97d20adb0e6d8830af22b1763054d990543d3549158f588e98ae22b0c3b11c1984563eb61f471dad5f8563c7a1edf190888d643d7976158a79958563de60beb256851856a9b21f62bd0ade5a483315a15851f8550c16bd4a1585738550c2e2d52158f9f82c44399d4215850e9ed22f82b32ef040057056139e084f0fb78e60cedc954158b0187af2c82b14f30f79823ccb02b2c8532ac5a0565f222209145d5c0563d862f91066187d1c61921f5b18285bf9677d259e4a7f2c29542da66b690489854cc172a15350b6282c9297cb0c01049e826ec3b761f5b056d87dec39b60cc72a74821e2abcb1e3d040d8ff244da21ebcacf2cca7c90b169e5849e821e43f72380505cc85f6464117ee58b3c87c12bdcb631104005bb9610d61e0ca772c2c44a0b176e5903c9b942adcb5c6504bf9f6448d2208e30a718308cf0ca7a650400827243c7a0ad32a6c857ac3bd61feb1102853cc15e61df304798212c3e5608eb0b758206c2e36094b04d5825b4518a66a50f699464411660cb305d18780c2c0648990b76828a42a121d090ac08265415e21cd50f5482f5c2b4a179134b2c29546a7a1fbf0a77858bc2d7e0b9f0ba785f9c2afe0a450b0a87a64fbf215f8bd32d724416ed5a658af5853cc10365d90b932d7644f942273cb132c7e9412a542658fd28554af8cb7d110f1e571963f12097f23489d196b9227d910a7187dfcf0cb0ad304598fc54bb214865bd88858f2e0cb4d8904e45419616726065a41c82fb4efb20a552b9c956943e3a0c17041b8323c3f3e15df047f82bfc642269d92fec8e4142eca09a50552873bc854a6ea0aad2d28142afe170f3c52822942f4a0ba504d282a94dff161a58fad82fec19097ea585ce87b443c2a17f105d45da96871242f9064259a96710a1e3ca352cb1a42cda6084ad52c5fb4117d6aa58600824f4196a0ab5265287f3a854b53d9060f5f2963d4609750b165b29629b60a3aa652d3f1411bd74a5849e85b4c1786082318ac5e296100209c9052a878f4720a31852702828a4d20a5a253f1299f14d18a0c3d0f34875747cbe1ef30b798732c14d60a1b0b5c82ae441be0b030e6c87d6429b21581056085c647382176f0fdb85b9c15ae0a9f0bf782594d3f17e25937e8a97c10026e610a79823cc3cd61f8d34629e712b44b0c01052a824f4fe8a0cb5055a8739c29ae089f3fe2990444dfa1cdf376293414188a0a6d0bdb87abc2bd21d110f589a0442d197fc5846f99f142f6e4fc5852a831143a227818b3e2c200413921e3d3462830f418d21e692c82978147cbe16b9055c829243de608c10b7985a2c14364e00bce2c30f4c47209230f799b784399616b9055c85d0439b21580b762da314100209c9061e831a43cd22a5f2f028248c7cbe6e6105248538c3de614f30b4d8732c3cd60af30b5c87e342c1608c105a89b782d18b70c50569523163dea1eacb862c22cc1566435913648538afe8b0c010ae4829542da60c4520c2989143dca15e50bb382d5c18be095f292282f3414da4d05055787ac48c8a0bfb0bfd87d6c29b60c3b0b438236c118e3a370638859c439a215e90520876dc3dea161d0ac68d8843abd464586429e3a42d461d5904718ff64157152459afd8567ac48b57c12422875fc2efe0bd7040e85f9cd08a0a772222c29542bd217651bf75a1166bf61fbea422c7444990970458fad9411618760a70b022c59c4808b0c3b0b1d87d6c15b61f470f4391f02af0b4be92ff4856328f0b15e30ef187d4ab70b093d0b6985f0c10463d44a9c2c3004510215c8a1c2c26eceb0a1f5b0e68830ec3ce175858600826ec3b761f5b056d830ec39b61671065882902a30b0b290b68879c2830b0bd70bbf875fc2fce62850f4f859b4f50a081d0edb5ea1614aa15e90e888b1a4c10a1fed0eaf58a16990a1d112be085afcd90b166d3a4253216103a0a76ba42d821458d220792242c26ec3b761f5b056d85a1c39b60cc72b82582161876163b0fad82b6c2eb61f470f4395c166c4220c2b382c5ae48e0b0ab90f8c85c6468316b058ae48295418760a3b0fad8536c13761dfb1ab882ca29a0b0a951f2f8a97c3de61f590e6582ae2b20b6e050e655a4162c5e3f790a7998d82a20b1fed0b97584163cde0b190e8c8d062bc0b0b8b3702c7bcc7cbd4e058425853cc15366db90a71518163d620a70bd02c2954188a16d10e7c5281613921dc90b949f3e4114a17a505d282694154a4404ba02c732ca80b1ef30f4d880e2880b157f37fc5e0161802093d042c87e6410fa0a4104c4858e4eed17ff98613878d43ea56ff985cf82f5c2fce67f8abfcc5fb4197d67f98b87829dc183e17ed3d7c5afe62a4e1d27056d8576c39b617bb22ec5f7e62bf61dfb0fad8536c13760a3b2b74597e63ea21ea8a2fcc300414825d690f885a7e614aa1e3f0417824fcf78209af0baf831b43d6215e921e08f1fc18762b1137445ebe62a7e16df0ebf85dfc3efe53d90a7758be65e924388a17ccf34418757cf99c829cf04458a0add04ae820043c7a0ad3050a9c9842ffa6e610a79823cc2fe6090b0425828ac16561f2b1fbc85fb43fda1d6d0f2e82db42eda67b904718538c2d46090304d18308c12460b33055c8532c39960af30f798252c3a563e5f0b8a826543f8a09250b229b584158a1ea9048c85c642f2215810410822842fa2527905eb9d1e2a4f30c010ae4829543f021d9105339fb0410cd74798b878300414aa))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x73ad9f4888a0c3b5e08b11af78896abb5b0c010ae4879c468420c3b052087d6c17e22cbaacd6c59b43afe7ead30d6858baa35b66a50471586b614aa0c453a425fab63efe174f3756c7fb4e5594ead8af585fac29e609f3040d8266c51895aad8b1d8b8842d194aad8ee082562e55b17a536e654ab62cda162f311682952f95b0ba10e88992b4c0ca4c35045f9a2b2c95b0acf2d789a2b4b15b17ed23485a2b63f064a28a456c5da411aa3c3904258292c29e61ef30465857ac1536085b0b798286cd85a1f8304718538c518a20393352964b417425bcd0ea782d3c2f1e1f8f063682744d16a6e88ac96dd8b43a9e0bbf0adf830bc157e5bcd3f90878fc888a7c2d0bdf5d8b68c5a174f39e6854fa8c5b166d0ebf9a8b2b45b09030a925a8b62efe0a553e16858bcc45b0c453a4287dfaf85b1fed3a1682b4ad85b63cd2a1685d3ae85b0b330aa9550b645b208e30a71880e4cd4a5bcd05d09fc842d7e0c01052a82ebc2a7e1fbf0b1787e142cda4de13c0895a547e715bcd8f1e85ae48cc234f8b9e6d7c84fe426360b1e6cbe0c518943cd85259f736be0222d8aee6c7fb4db9b72653e508fc52eb9b16f3050d96332cb9b0c5b05798556cb39b0c1535685a7362bd61deb38e6c53cc15e616cb05e59fb3614f2618caf66c2954dd9b1d650af49e162ed9b1e3d056982ccc3fc6395105b156b3618263e08b566c266c7cb23afcb966c2724662278f10eae89512f99b084b0525853cc3de60a9b050d8cc44518944cd84798206cb19b22d935a65a336174a40b53e508b2147fd222d8a066c5c3c3efe0a5505b285dfc2dbe162f24c685afa8e9b0bed2b725ed36d69a174eada6d4264bdc96b4d964298192969b15c9049e82ce469c609c30f618330ca1d27e19370c85cbc171e1d5f0fff82ffc2c7e087d298c9a0543e8e0cc705639d8643eb60adb0aed829b418761dbb04ed881e494325184a526c30842a61724d8a79857ac15364e20a126c30042eb617db18775b1362bd60beb0bf5853cc3de609f3047982e2c3e1637053f7a5c1362c7a085d252a58136612a3311040d9e3c429e60cab21c65de36e66a3705047985bcc29e61ef30655857ac1496163d051e90e3613920ad3042e90782db1b0a4d12fb536362bf61dfb0fad8536c2eb61f47047d92e24abd1498d85889b944a31b6f19103c58636130a6550a0c6cc3242b717e8d845982d8abd1b08010f1e82cd42e6a0c0cab46d6bd4114a1f550f2a87554174a1fa50ad285a94c91a548ca146c236c39b614db056d85fec3df67ee4aa46df6448c29648d8f1e857ac3bd60beb0bf5853cc15e61ef304f98212c2d961fcb0f3582dac11d616eb040d8252c14d60b1b04cd8238c3ec61f83053e8308c9a1a1f3d221a85d0a9a1b0801052a878f4b7ea1de90ff4820642b4e1e9705fb8203c111e168f04c785ddc3b1e09f70b7b8301439ee159504ec85e1414aa480d25c485d6c39b61f5b056d87dec2e0e1dbb0a93876e440f23cc90a9a87854138a7b98a406c29542da669e525f287dec29f620790fad82b6c2a0e09270f838f324e3324fe4adfac78f43d7a080306018280ccdea09c905698b79411661523063c95794c3ea0a2904b685bb418921ea90bc882f5cd2c961f58f04855743dd97ef5840082724b05262290bd8980a4145166f58f2e858b47a3a178cad7ad8e549a6a5f350a9f94bd615be0b0f2e7a50bd62c1209093eda573d6e6ea394505f587bcc171678f504a4513d62de20a28bc7ac78242a127db4b47ac300414aa0af50f0e98ba4808a57850b43827a43eb678112e9a879c2ceeb08010f1e85fa43fd217770ac287ce2e6eb40b5056990624ca221e090a849f6d42c7a0a3d047685e74a9b2173305b187d8c3ca61f830b4287a14130a4c7537da8285c186e0a8f0eef853fc3dfe087f04679cfa43f5e092f04df829b43d6209d105889394418e14c758ffb8227c18be095f0b2787a7c2b3e0aaf05e79b7a418da0b110f588274466c60c70b7dac2f5c2fce170f0b6f85d3c127a16d305889a6d42f86082321f48787c714a086ebedac2004139215eb05f5853cc3de608f3042582e2c64f21580b4dac20042c7a0a3d2568853cc2f3a158b0aa49c194149654d90f7982d8c3ec616f3050d87e0c130a15810f7885dfc3f7e0a6d2a5a8eb1c2e5e6a510bdf552d614aa0b65369a8307c9dca16beb45acec44d72948b5856391c642bb609db25c4502d6c66a4f353c7857cd610b6312f3a6a53cd62b0a63351c828206c143614f30f798562c14967064b99ac7614f429533599888254ac66b0b390ac288b64c0c95d358a688ad6ada6b5c150bb7534d610027c3504258292c29e61ef30ac5856ac10d615eb0b7985524129244350b1e828f4b46a7b49048687834198217210ac0568d610021e3d048082cf4e86a0a0d0bce82ed2f86b52d5221a82c3c90694c358ac294e52e86b1f6d3288550d62b2a09d90f92510d610021e3d059a85cd4141948358f1e82b4cf692090d0f0682d8c2afa2e850400857ac3bd60beb0a7982bcc3de608f30ed582e2c2a926099066082ed2fbab1e3d3da4824343c1a45d50f01830b49da945d58f1e82b4c121a1e0d0f0193b5410e60ba30b8d853cc2b1615eb383253b5610021e3d051e9e3c4de0215eb0f5e85c8429e615b51f8c54b5614d6166b0f79827cc17d6178b22ca5335664720beaba6ac296c3cb61ef30ef982fac3f164594b46ac73742e3948d58600824f42da616ad06568218c3f461ef50a99821f450aa0a410b918541439a21ef8b5aac30049ca23983112d87dec11f614fb0fad8536c15b6175b05ed821ec2c8e7e550520822c42bb21fb11d318b02411f235d0bf2ac2664bb815e558ac0826d414194e558bd4828a2ecab08010f20875043a9946558edd8e60c15b60cc717c85295695520a28b92ac572414aa16150f4c854d43b7217950f029e81416515455bf909ce52c8ab5f5134f292f943ef62b1124f8521563ef61cdb06638be445ef54055852a90f0413a243890b58879e4a70a31590a8a9e8143e460958b5cac29543f0a) (ReplayFast.packedGroup 6 0x15810fe08246441dd63838ae485a1c3d0e098718a287d6c15b61edb11c2826ec2c7616bb04388901416517183992d9720aa307428331f65860e10020a9b0f4d853cc3de608f30e6594f82ad07093d0e7e853f43f817a83ae41854fab50747030a6c9dc0a9507153305ae8564c2f460b72a141c2e84a0ca5af0ae41d080ca9060ba12832992a2a907170f0bf382e7c2efe0a77052a857a417ae16df052a9740c3f7e78593781c5d949e0757c128c85dc0ee80a1519107796c0a8e0774050a8c822e2b60708011ee08748c2a320be516f485a6c3c822958ae81c2954106a0c450fc282f5c1002174f0b1782ebca0ca740515c28f7043a460a9b0b4d853cc15e61e6b0ab587e34ecaa15810bac97bf43efe61950a7785464134a08b8a101c9f94173e0c01052a824f4f7fa0a190ed38265c116e1d0f0eb2829142bd20a6d162c87dec29f61cfb0fad82b6c3db609bb0b1d85aec5f817bfd8bf38300414aa093d05229c7f4196a0ab50a6b85edc39be098d0eb2857a414da098725f48b2843db616bb17a25c7f614aa0a770eb2857a417ae6efcaf7ec7fb4a3216efdbc2c87efa9dfb0a55049e87ef43a6e1d770b3f96bf6148a6eccb57ec2074d1f94afd8ae4879c4b8322f6cb17ec23cc2be614f30ef999072d9fb1f47057d83004127a1fb92cf4821e2f1fb08d10bd8563f6780a1eaab47ed4644cbda68d1307e543f6916a4314b07ec2954cf7a7b7d23be92af42f4e178f0ecb87ddcb379477d9a71935f2f6fb0c01049e832d4156a16b50e738535c113e1ddf046f911f43f9d4d7d8b178300414aa093d3d3e828642c321e1904878583c171e2ce325a682d9413a217b91071853ec2faa0adb0b1d8b1a2f4fb0bd7353e569f6c9ba0ab6b53ec3004127a57bd065a82ad42d6a1ce704078227c3bbe08df223e993742f6d447d852a997b4cf7a163f0baf8311413a2166d3bde8a25413861e8d217497672ef7b4abd04a755ef62fce79bcb3ded1a44a13208f30a7999cf2d77b093d0638830ec2c761f5b056d8211c3e8e14fb1dad87ee47106098305c182ab2f37b0a552cdec311499ba0b0f355e972f2a37b093d0b698578c3bc60bbf0b3f829bc3ffe383d1f489be64f57b27111ada56af648d215aeb55edf644bcc14abda266853cc2bd668cd0b1e50af62bd6312f3626572f6a43a7b3d339e853cc11e6773d3da6879dc3aee0977043b832dc907272ad358e82e8416ee1fb73d329b212ee7b1db735a68593ace7b15eb054d934f2f67b0a55059c9e4f418be095f0edb997b43abe0b65378c9d4f48a794d3db988858f2ea7b0ba1058891a44153d453db88a899f2f27b493d2432564f6e22a518d1f48524f63c7a15eb05f585fac9d5a14f30f79827cc11e6081b05358266c3d7a14e30471976442ffa1e0304d18308c3afe403d0f7f879dc137e15ff043f87ebce7d24ddd04e8831b43d620b3f0588980f6e22a0c70a01ed5b74ddba75dd26ee9af742d7e177f388a94634de323e9114be5af763ffe17bf0f3f832fc13a248b5063693d745f224494a6eed42643c1975dd852a824f43baa0b650fff85efc2cde1e7f04e887ac4916a7df9043e856642bf16edd85d09a844edbb0b110a9f55b7614aa1d77043b82ddc18ee16b705b294634916a43891dad9c454dce20ba10f06533763f120b0f326e553762a3a53d8b26ec2954b73a5c6505d097174114a176536e687dfac1bb15330a6e831743d5a150d0ee653d76969a6e50bbaec200418421d30b3aec295429fe09bf043f87ebce22a15e921c454d7614aa15e93cb650d762b920a550b6982b542a2a1d150594854cc3eba0b72bcaec30042eb60bfb0520857641509515d8afd877ec3eb614db0fa3823ec76b60878bb2ec30042b920a550fb8823c43dae17970aeb8215c2bd20c4521c48dbfc11915c5d8bf3858bc2e1e16df05eb9a174b9221f7f395692172d0bb6b1d242ec5dfc2e9e0a5504229d1943afe479d0fbf9c454de32227d2f8e87efa8f3b7d912d3292192b73b0bd70bf382e7c2afe7d9ca9cec29542bd20c4523525f6762dbe499caecec79c4147614db0fc387b342d9a0c2305ce89cf429c5699da45087b32933b170f3e8e97a74174250652c5696bc2bd3b0c01052a824f4813a1d651a7185dfc2c5e14ef0ebf85afc3d3215e917d88b1642b720a831cad8f6043efe6dcd0f5294874183e1fbf172095a541481709d8520879e42ba21cf8a04ec5dfcde3a174eaf8ed3ab467b56f1db9569ac743afe611d0a9f85afc3efe5b1d8b36986b2d63b0ad32a2a9c93411e5531d852a85d9412ca1eeebe8ec2954983a521d328e914742eca1f7eb28ec5444f959451daf0e82ce4134a7e1d0bbf854fcb35a16beb08ec20bcb35a0c2ebf0edd884ce415e1d8bbf85d3c3afe0a551a71858bc2d7e1f7f0fdf857a4e22a3e90b90ec57a414a9521d856993ab4d59a4e20be0ec58bc2d7e498d0fbf530763b4a6dccba0ecb8ec8caa162eb20ec2a6c3c3628c4bc0ec7dec39f61f5b0f6d85d6c137616bb22ec5007610021db10bd8830842e614fed865287912efdb09c90f34821a43dd947ed852a875dc156e087705bb83114d90a63ed85d094194ee517ded8f1e8538c11c628c5335294d44174565ed8fd29b7328bdb08bb308a9f962b3db3b5b17bd5a7b6a35a14e2a4f6c29542da61cf90afc854d43cf208a31b015bbb62fd609f304cd8bcf2addb1dd10ae8830228ddb0c010ae482954127a15e917d89e5b48ada1fff0bdf879fc2cde6b5504e8831b4ad2a43851f4887ac418760a3b0b1d87d6c29b60adb05438211c2a760c870fc382aec2d921ec924f8975b458126b05054187a842d121d690efa87ab2badb15c904cc8566414ea0c090ed4877328adb7a6d3fd65e5b614aa093d0b698208c2b7e0c7f0437827447d221eb1061d9f7e43eb61ef905fd82b54b7097a6d852a824f42da615e30ef182efc14de167f12b1827443d6243893efc830ec2c761f5b056d82fec144e1f530aea87f54150a09b90afc5feb663de711539d682afc2b5e225b0f588230c2d86201f1cad857646e91)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1eb13c745f6ce1742179126d95b6ce15e20a28a6d9c546417ca16b904658db64299579b38ae48274487120c3b1d8487d6c2c5235d0a0d9c5ac487817eb3b9c482522bd671f1505ac89f629d67081d35595dace10360a1b0a7987bcc2bd60a4b21595aace45b20ba5205a8786c5fd22c84a159c2724ea9278f0ae59d168c15596cb3851e82574fbd974b3af46821ac625e52d4a259d02ccca2278f53459c7824a5a20a3d0a7987db4ddc940b384e49426411e616f30a7987bcc2bd60a4b382651cce13921e3d056982af42dc61ee305e985f4c3e7e1dbf0bd692264b4667133284c823cc2de614f30f79857ac14967c32b899c200450f209493eda828f4e0ca1f6d04258292c29e61ef3043585bccbca95a3384e48562c171614f30f798212c17d67c33b0a4828a2b8670c4317ee5b0ce2f5a1f61261a5d0ce3c7a47d30bf7590ce16b21f1514345e0ceddda2238ac19c57ac17d614f30f79823cc10360a6b2da65ff4e3c7a1fef0f73876fc3c1e1d4f0fb791f4e3a1209490ac585e2c29e609f304798206c159625731db98cbf2dba75f833cd15374e139271d30434828a414967c950f79821242de66558b8e9d264cc82a7b92b0e9c2004d9a64ad30a7985eac11d616eb04b69064c39ea4b930e9087a549ca54ad384e49264c3d2a0a9505349c94c17464652b669c20043c7a0ad3045e854f4a0a614f305058322c2b160b4b0ee5854ac2bd6499304a487924107a1655054a8225412821733045985d443be2465332298580c3c060af30f759dfb2daa70801040d8306c2c3614f30579827cc3fe6158b0f7582bac12921e4904b68250439da1e210e705394e2a9608eb0b7585e6c752d46538569857ac1536083d045985d8ae4a71f1b044d8326c15e61ef304f9853ac13d61f9b0ea58ea5ac8a71cf30f65858ac590a0a790f2285de4f82950538f1e823ac2dd6096d20c98540c15d94f938569857ac10b6083d0b9990992f7270ad30b5582facc3914b9384009264c29e6154b0bd5873d43a422c3cb6c9c20041916158b0655825243c921cd504a087f943be149938569832ac2bd661c8b0c9c7ca45e6d41938aae9ba4afd27086b3b0a829aadd271e090e7653a4e195609ab0a79877cc3fd64ad0bd49c59b464095a939b108b30ad52715190ba252a4e3c7a0b7d05da54a4ec2320c00b149c548c182a1778be49c7c5477b55c9386368e1a2d92717ed3ec88bcf2e9274811179e5524e2b920bf524499824c12527ba30f3b5224e2b921e293dd1876dac1277613053b5024e949a0800bf89dd04c14a95f13852a82294106a4e130bc98599416ca156504db832dc3d6e5065388982adc8fda325b063b829b4870a7a831b1087d1c158e1f5b0aed830ec13b64afcb889d6a0c8e06087705ac859b4c10a61510b5b5384ebb9a0b76bb09c572414aa15e92dd1858a42e5263e32009875fcc9ba6c130eb285d942efe73e2b609db10ca82657c0ba09c311495f954138b1782954188a16d11302879c418761f5b0fa39804e2efe3620a009c293414aa6c433a2196f8c2a5e0c450b68879c4a6c274a4adf1d3c0c2c5e177f22225cf8e9e0659ad206158f8e13922205121c8ae14145258fd0b879a18c8bc565e38f688d9f28bc70a550a9f9ad8c64b61d231ee082a6c2d3614f30579879ac2ad61f8d3671875fc2efe16df0fdf9ea0c14da70e3052285d3c2f4a09a505529ebe4183d6ce38ebf9ea0c14aa177f0b6f87efc14da70e30fc29458c175d70e3860097d8c5f2249a30ec089ec2bec708010ba794194ecaa1581041092b444f6236212be05ad8e14aa1d7f20b185afc3da2166d0bbf85b7ca2c60baf0fc2879c463fe3b1f3042976b43efe08b11e3f9ee0aa2c70a9530b1c305439a941638b5f87b442cda4263052a85dfc2dbe1f7f0ed285e943d4a14ef0ba78307c148a5319322a5098e14aa177f0b6f98214e4461e710f64829142fe2174f04d2853bad0c70a550452875942eca096505329ee0ce2455fa3854d9c7342d354fa3abd182722ef471f85123455e8e8ad22b7cb3d1c7fb4bb625b9cbdd1c5f9cb7470bd73ed15ae8e127a53591e64856346b825ce10a695f68e2afe5ea2aed1c2954188a2c6904e8828ec7f0616cca2d1cbd24108d79a386009e044430a158ca4d1c300452a22f910b3882b1c196263c0af51dda8c2a7d6ea38f4482a24a70976a386008572414aa093d3191832d4156a16b5044f9910c2bd2168d0b4387a1c130e1f5b056d87b6c137608470b1d85aec165217a93f91822942eca5dcd0b1f5fc8e139215c9052a85b243d9227c10ab4875a4188a0cad0fe78737c440a24391bc158c8e14aa15e936219830c149a1d7f2d11822943aca176505329248caf8264dca491d7734e247531d0b678747c17ca151923818548c16b214e31b9882a6c14f214f30b655688eeb86177f05cf9308ae44708bb0b5d87d6c3db6175b0fa38261cae094c23ac1195f04b73a2205051e879743f7d5823840082954c10a63c30b2082b4410e21e710be8829143f0a59ad15c2856043f7e0baf0f2e87dd440721da315e2874b2c7870c010ae48c514b5860a4113a895c12eb87177f05cf83004e186608521618c514b5860a410f7a85634a6b236210fa38331c3eb60adb049d822ec3b7649f1060456b0e2eb679d90fad824ec11760c090f6450b0e2b920ad10fda821c42d620b2904dd876ec3eb60adb0b438331c6c421d8cb861d5f04d1a25b9cb061ddd0c2d7d40c3852a875942eca1d4f375685efaee8774430ebf96d0ace870c010bad8211c58f15b438bbf98d0ad6870a550bad8d0843eb67ff8b1a1c2e7c14aa6f032f7e9c60c18027e430ec087bd419621f7f22228d884808a1f47043887d6c10760bd0bf21c30042b921f7f29ac8d8843e8e0cc7056387d6c15b615db061d876ec13b60b29052085ac413820870b621c59b414da74438b5f8c96c3f7d64438b36829b411be325b0e6f5a10e2d0e1e870fad82b6c2eb609bb0b1d92bf2bf07166d0fda82b44b55a1e70abc1c20042b0238710a705ee0e183e14ef0a91933829707) (ReplayFast.packedGroup 6 0x2868a5adc27242b92093d0b69913ccd8b60c3b0fad826ec2df61f47049382ca43cf217a9051485bc42fca465b048c857e43e4608a3043e854cc3f461f5d0b499ad828cb716b90a658732c15960af30f79827cc3a5616ab0bc59a3a42e896c5b8ae4829c4871216b116985916e2cf2082f0b7d85464bd667e2b0fad85bc41876499b05d08aa02bf374f2b284d822fc3c7e093f0bb785fbc2ebe7e9b041785464bd667e2b04d785bc493360ba116428aa0411e60c3b0a7987d6c11966f730eac98c62933708010b5c936cc119640eb05655fa6e1802093d04e8953cc89e61ef90f7e8228c85361ec122fc825641962097b365290f02853715c90b698aa04870a0c3b059487d6c2d620bfb04939792c2a6609af043183212a13742eb0fdf824f4ae367a1b0b7782dbcb6361f6eab8dc24f417de151f0ff796c6e13a254f3227987be418461efd3a8d8778414226b0b20d994e12ea3715c9049e92fa4870a47193a42933cc16523621043e82fb4187616b10b7a9e4543eb61e8d0b518211c8c3708cd05565e86e1802093d3af592fa4e7d66c1b065a82ad42d1a0b530f465b06e139215c921c282ca42f5216b12f25828a42ce216f1061d87d6c2eb6157b0fa392aac17da57eb2e058b212afd77fd30aa4953cc2f16091904f982b2c2d7173eb84258292c29e61ef3046585bcc4ae62c8523825d7ae18021de1050899baca70a0a410b5885d6c11b61f5b0a6d830ec3af617fb21e095bacbc9615aeab75d21acf1d166eb8ae4824f43b7a08df2a7982564d6161e7b347990f0285d70801203582e843bc20a1133b587f3c16de0bef34f997accfc5608cb0565936cc2de240eb8a79827cc3ca208f30bc58560412120a48b3b5c300413925385052085ea42eb608db0fad8536c18761d7b0bfd9d1acd3e608cb0a658732c159614f3057987bcc13e6084b04a5874ac2d56178b05149f0a4102a1cd53935823bc103e15190b7885d14104a0a48b935c5ac4d0d60a710bc887aa42de21e6f321987cbae8d715cf04e7828bc2d62686b2f2587b3ad0d7428d2435c32143f461538a835c2fb4abe6162ea035c3004127a0c1f29d5832d4156a1cdf0fe782dbc97d25eb305f29f8aca956168ca9d5d56aceb566cab3f15830bc165e7d2b05175d6ae17da67f2aad5c58bc102a64332a5593aac157e167f0ed7982143ce21671056882ac411625384a755d2fa4f5561f5b061d8aa04b5797aab8bad855ec3e8e4aab8bbf95e14ae0a16f50f7a856bc2a7270f2b655c5bbc3ede7d2b0477552ae13920bed2af98b21411e616f30a7987bcc2b161dcb04e5829e42a4661930bbc53cae2b9216290b949342cc896594b26a59af2cba560bef0a8f8207c3fde7d2bb0428aa02ba57482b0f38830ec2c761f5b056d85d6c3e8e1e8720959f8ac3f9e0c2f059795c1282570b6f2c155f8ae10020be50a8c97acc845669f326d98232c2996774b0a7982bcc1216160b1738874c284572c8504b0823cc2de614f30f798282c3b9609cb0ba88cb62b05716ef2b8287dba90570c010f6885344177e0c2f0fb782afc11be5eb30ad787ac448d26045061d87bd47d096bcb85d0877849b9617910f68830bc3fde1f6f2f59936ca9b9751cb0e6f8207c145e3a3734f985d6cee961f5b0be894112a39709c9366582fbc3cde15cf1d1b82f94d3e6175b04658732c3eb614f30f79830ec109616ab35ca828a439aa0a9504575b32e127a50cb061d87d6c2eb6157b05fd8e8dc2f7a7d4b0a9c90ecaa1970a7135ca85f44ee9669f3055c82d643d9d774b84e48232c159614f304f98212c2a96178b05149ec2c2c1209dd04a45f52e3f9e0b6f2f5987aba9a977a053df9857ec3eb6175b0b6f8e8dab29708bf0f1f824fc2ede17ef0baf87b44dc965e4b8ff2990cadc97093d0b69826bc687a6b95061d828ec3eb614db05fd87d1c124e0b27064287e8c10c6087d0a998784c18ba67d8b225c30041232568b3825878fcd816082eb825df62ccf1665e30b38830bc3fde1f6f055f87ac4af175eb30ad759e2e127a0a3b0b1d8536c15b6097b0f438796415861dfd0ec65f62e180209c905d087b042d72165904658732c3cf614f30f7987d6c109616ab0bad828a4746e1fcf05b782fbc112a3bdaab45c27242da2153f040e9522c174216b9046582b2c29e609f3042585e2c1452094906349374aa9170c01049e879c418760a3b0b1d87d6c29b60adb0fa3825ec3bf61e8718ac87bf412b20b810be09804c3b197b0b844a8582412d16b0b849e830ec14761f5b0a6d85d6c12f63a370ede825629a170bed05a99afcc12324bf30b1785b442a7e1fbf0b5f85dfc183e16df0e849382c17427eb2a705c3004127a1e71238c9a10c147614db04bd877ec62b21efd3105c256410fa17c1318a5702e713a08f2b605c24fc2ede17ef0f6897acc135e343d35ca830ec14761f5b0a6d855ec17f6097b21d9832142cb21fa30ec0854e2cfe74bf30b1751fce922208cabdf9c5b4476121e70b5f9d47cc97e709c92af98b2142de61ef30525828a429de0c1f044a9e1caabe769f30565827cc183e178b2f445a7ce157216b90a8c98412a3e74ef3061785b4476121e7105d09ff4a9de71ed12979858bc2dbe1cf91d84857ec58d21f5b0bad8e8daa5e7082f0bb79d0cc76120ba10f385b3ce16b20ab8a679c31b468d174f385d68bcf2a9e744f331d9593ce16b27772a279c57242bf67df93479c7d6c2d622cbab879c29543f0a6f7317a4891a2fee70ab9204982012dee715c904dd8cb22eee7084b06258292c29e60af30f798232c2e5616f30f158591486e70801055c8b3bc144a7f21051095e0aaae70cab055585aac29e60af30f79823cc2d960a2b05e5874ac39966a72af39c572414aa16d304dd8249cd9c20b28a339c57243c0e63e104835a9ce10021519045c883bc2d72158104a087904d52615790f2282d6414f164738f5e8268c2ec57873840082b4c2a320be50e6a832ac155616ab0a7982bcc3de608f305e5874ac399616b910778560412821e41056282ccc3ef163b384e8873e28767))))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa5504ea85f54186a67670448856443b220ca705b38785c14ce0b1138b3878f42d461603064287af42ff60c130a6d9ca24118e2f90b3b3ded9cb2cd4767a32a881e2f6cf093d0b6985f0c1046152f043782c4440f209bb0add8f20c3eb614db0afd85fec720209b904425659e16227e67103c5259e2c067167856985ccc1666273d05b15f99e13761dbb232a87d6c15b648550f675999ef03a39f2a333d899c3dcd7a6785cb9899c2dad6a678400855043c821578a933cd29410016267a98c9b94284cf2f911cf95f19e2c060b62ae33c540c18196c678eae825a298cf1f9d0f545d19ebec21552aa33c88e4d59a15eb05f5853cc3de6081b052d9db345ef9606784e18263280cf0a090589875642a496fa78f51825d4125977a78f58831b4b9664cf2a3d3c315c17ca6a92add3c7fb4bb616ba78fd29a69a974f0ba105889b1a42b2d63a7ae4887dfa874f09710b4b8555c3eae1fd7051b824dc166e1cd705cb99e1c13ad69a78ff69b29a934f1fb70b538225c192e08b70bdb9460ca9256ea78f7498f8a9d4f5aa70ea18a30c174e1f4f0acb9dacab54f7727365387e942f4a0ba70acb832dc8c4e5db1326e5b29e15a660a70b1e9a29c29e60a9b042d9d0b429c568a785698206c2e6631d92ec85829e2bd617eb0a79827cc1036099b2ec85dc9e13a60ad2ab93c200413920c910548876c2b64f3d3104255ac9e18021ec91ac2822ec2d761fb50fad87b6c2eb60987052087bd42b1965278f1085bb28a4f17a524f45e49e924e3c38ac93c26142b0a178ea493c212c29e60a9b3a795849e180216d30e6e82904ce860cb10f7a832b412e614dca313c2eb4a3217a27852a824f42cc60cbb055d8536c15b60bdb043d87e1c3b8e163b2b4182ea47d220871043e831743c6a1ed5044187c0c15466b61045687b32bf8f1fb5169c87cb43d1977c786008572486322f91055f87d1c198e0ac70fad82b6c2bb60c3b0edd8276c2ce21e71065885ac4705165c7858c8788c1172176305fc875e2938f1f1323a85c71e3c7a09a30ffc85fe43d7a0b190ebc895a4117176c78f8a82d64f98e14f30479828ac1656164521b98732c3de616ab30b15f31e19566162ae63c5b4c3a6615230a9985d8c3d2616a305b95e31e2b920a550594979cc2f2a08a31ccf5831e14aa16d30a8a854d42b2a0b950f3c854cc11463158a3a3c7f14868e0bad3a499abf4a3065c912a49854fa868f6fbb22a3854fcea8e1dad0fdf5d51ed5fa518332a3d7244c125454785e69ee1c177e1e3f053697e1c185e5eb32003856bc2e2a1eb131439d91e1802093d0b38830ec2c761f5b056d855ec2df60bfb0fa38209c124e1e870513859e43e0a0c851b108f324add60a390ad08218cd1ea087d05c987a3413fa1752afc3c272412f26787043b9cfaca47567878e888547488897b87863685dfc890e6afd39f5928ec9d0e082f322d8546417ca5eb33f158d0f4135e17290b7897cec8cb60c3b164287d6c11e635d10a7987564119608b8a743d8a1c7d22608528358b21411e616f30a7987bcc3b9609cb324358a1e1742670504658532c29e60af30b6582f2cc90f4d070b175121e8a0e0ba133828232c299614f3057985b2c17964d072a8390c1c3f6e6e8904f0820442eb61cdb0fad82b6c18761e7b0afd87bec80a943079d1b874442eb62f49375d5341e2a325eb33f665541e156e1d1104175141e14aa47191f4895a5418760a3b0b1d878ec3eb614db056d87b6c3a7609bb063d855ec2df60bfb042385d1c124e17270a9d821ec12f61dfb0fc382c9c15761e8704438f324d3f616792ffd854d42e2a4007055b98a54105d400785f2955cc77b55ffb852a824f415aa5bfb1b1095c14b52647bb055b56fee18020a550b6987edc105e5eb304d78d0f4add60c853c748760410c61ea10a9982324162a0c08b4fdc572414aa16d304e89ddec3f6e62fb056a874542a2a1533059485ac43eba269f397d9508410c66a40b97dc5e8c2d26435cb17dc29542a6a49ed0b8a8246489f609af05ac88f64adb544fb86008572414aa16d30bca87e5416521533062e8228c3b660ba90f0992ab2eef715c9052a85b4c39ba362130d69a3d4b526457b0594854542a6a49ed22dd853e43cf21eb1058287e54c1b9457b852a824f42da616b1233d82b543a2a15330fae82da417121ef50f4687ab42f6a17a3043e519ee14aa153522dd85e543cf14a7b852a820d4146a16d50eea855942cca1765279d825dc3d6e09b70bdb875dce3760877375d830ec3eb6175b37dd87edc746e77bab7ddc5eb42fda6b1cbbddc2fd42cda7a65304251eeebd6616b71bde95bac97770c850f7a87e8c6e3e1e8ca1ddc78f4127a1d590a6c82a143d7a1fa3063e821f28b770c01049e87be439f21f2331055c6ee175a506505d09d24c3f6e7a652f895baeed5761fb70bd69ce54a8aa0ba1317e8fa4418ed6abb85fa859b4d1760ab716349460c3bc20a111d1b876b42eb60c770fad98cecf1771e7b0afd90152d17715192f5985adcbe760c770ed697e8c40715f3b95409f6ccd7294f3bb57e9b0cc2b5a1dad05d6875fcbf361fbf39ed8307caa7614eeb19dc5bec3df61f5b056d830ec39b63a371540554eee7d64a3b0b3c85bec3df61f5b056d830ec39b64e3b1d1b8aa0448d2578b0617538ee3f9e7d4b0a8c97accfc5624690b7882e8493354a3b84e4825e4a477743b0ee485824b8757c3b8431854cab877081d0aae9874a98771de129c25d0ee13920a290b7885f94afb6465b0b8c87c6468320ab904658532c29e60af316a28582c129665f8abedcb21412c208f30a798282c3c961f51276d5cf6e139208bf0f1f85dbc2fde175f39f59916c12f209d1336d8b21412c208f30a798282c3c960cab0fa89db6c145216f10bf293b6e10ba1ea8bb6dc2254adb71fe50e6a59b6e13924b5b0b94828a4112a16092e6d829c42fa2343d3ba59b3cab9b70c3b0fad85bec3cf21df923ad85ae411961ccb05659dd2c29e61ef304f98242c165616ab0bc5874c439aa0a49046c908a28eb717190f8c8d0643fca) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x85b062d8296c2cb614f3057987bcc13e6084b040d85c6c3b560beb0f4d859ac29c608e336539bf3c113a0c9d0fee5bf3e3b3e77cea7e7dfc849ab177cf8400827243c7a09231e1c99a94518a1d710bb887804c91e153d3da882e8abb9f16850f42826142b0a1d850a6a8255416aa1f55275b95a3cf19e70cf04b88229c3aae0837056b8765cbd6e728f0a798254c11e6084b052d8796c3de61df305f587e2c2c7a0a3d3cca8ee0cc0ee179d064b85444ecb978cf84488329c16ce0c172d475c33efc9e734f0ff385f5c191e15df0f1787d3c64221d3f3147857ac2a2214f30b3b823cca69d734f8ecf9953aa69f1deb05f582bcc3de61dab05c5829ac14b644770aa95953ef29e0be739475e53e2d2e1f570acb82e5cc51e15113b879c6248bad7e4f860082954127a0953042d8296c2cb61e5b0a7987bcc13e61df304798212c2e360beb0f4d859ac3f1632110b1e828f4d71e538f050c858643c3209a70b4b85fdc151e160f0a7b82bdc7706179d3cca8743c121e08b70f58857a4f3656b8f847387d5c2e3e4ad0a9c7c767cca6e798f057382cfc39ae09af041797bdc17425f3513f25e63e17ce1e3d0569822cc16c6768f05d08544456fe1e0d1dc18780cafad768fb1479f8daad1f1f650eb38555c3f3e5a8faf5b853cca6ee728fbb879c7dc2aa5628f8ecf82f9cba1e1f8b0ef98796c12a6770f0aa95923e3c7a1ebd05da8780c1819688f849e8598c4286087d18d48570a811f0a550b69824d413aa48d1103c5dc3e3c7a0ad33e87857ac2fd614f304f98206c13360b330ff19505416c57d0fbd0782b4aba1f080104e482954fbee15710eb882dc43fae1e0105808735c3f2e45d70f24875942bd26ff73e078554c15a65a0f0a79857acf41f17330b1e5683e16560813062b87a6458121d5904ec88f6af81f0ad3042d8296c2cb614f30f79827cc2e360beb0f4d8302c2cd6163d051e82384b06e1e0d06169fa32dfef0953042d8316c29e60af30595874ac3c4a165704ec8b02412321e990ba28315afbef6df7057f9eddadbef1e3d33bb874fc167e09af2f7b97adc29e6081b26bb9c7de10b60a5b0a7987bcc2e365576af7bc78f415a60953042d8316c14b614f3057987bcc14560b2b0b8d85d2c3a560beb0f4d858f4147a3b830bce824fc3c7e6f99287b85cccafae153d35eb96f5aa1ef0a550b2285dbc3cca1e990adc8756413b216250bf759ddec0ee59773dbbd7adc29e6081b0b8d90ddca6ef09532b0a8296a86ef1e3d2abb87bcc14b64d778aa99265c8ea1557785f587a6c2c7a3b832c1b565de14aa1f1d047f85ebc642215eb0ef582fac29e60af30f79823cc3b560a6b052d8254c2aa644770b3b857a419260a1f04ec8b0243d3215991864873bc2ffa0c133f0a511de1002509926ee85524c132090d066092a4ac0ef0801052a875943cca0c652f5b853cc11e6084b059585c6c9b6e50990aa482524bb6e0a1f0e7782424dd6d5db7a96a9f754ad194db78b3b8af943d6e7eb7052d87bcc17d61e9b0b1e828f47706583735eb95f5afd6f08130aa957adef56e0ad2b75bc7bc42b014eb7856982fd4f96e081b0a799eade2bd6085b0b1e85ccc2aa572b78400824241292162105125f2deee4e58d7042d8316c14b6165b0f2d853cc15e61ef304f9877cc11e61f4b059585c6c2e961d2b05f587a6c18161f8b0b1e828f4a66e753704d385a5c2fee4ad0a99bc2e84c9521d1115bf82c44149e0ba72f9a5d4def26e0a4f329bc2e9c2b2e4ad0bc9bd40dcc9ae1d9f309b8239c3eae4ad0b09bd78dc3f4e7e3785cb92b42bc6f76370a8b824dc95a17637b91b825c4194e1fd7051b91d9cc4ce179d0b6b5c8dee86e75e70bce92b44114e08170b0b9199a986f0bc33cb65d0de95a2089104538205c2c2e4766ac1bc78f415a608b33e3395f5aa06f0a550eb28799418ca45d7216b9c75cbbae4ad0abebc2b4c3da608b305d182d8ab7af1e453e0a5af5e13921e3d05698b51411660c692d1682d8abbaf08010b008740412ce0aa70e70996228baf080104e4855c43ae21e49044b5c75e100209c90f1e82b4c39ca156704ab825bc13de15b70b1287894121215810b6c87bc42a7a17451d778552285af0ad30bd9878f415a608b305b18580c810164d78fb28759c2aae4ad0ac6bc572414aa1e3d0b698254c2aa60b130bf19f95c3dca09e50ffb8227c18be095f0b2782abc179e0b112eab8799418ca156f2d66857babaaf1e3d2ecb855bc18261ebd0449857bc13b20b250a838741c3eb614db0fbd8231c84cd7e57860082954127a5057050c858643c321da704cb82a3c29ee1f77057b82c4488ae42578adc9f15e3ef608fb0fad8536cdee61dfb0a8a9e81288af0a550f1e8799418ca1ef72d66857daa0af0c010ae4829543c7a69970620853c42c6e1d370ecb85e5c782a63970f328319414ae5acd0f2b58e5e3c7a5d972d0b8295abb2f7d890f4c8781c120e1f5b0a6d87d1c11f62f91162c5a65ee32e174ea4cbd259c3c7971978abf82954127a16d3344b82f8c2a2e0b17049b8597c165e0a6f05888204c2dde1e650f4c858543b8a1e07048387d6c29b609bb051d881e448d22c690b3f9519c177d68978f1e9385c11ce1ce70fab85c7c3f9e1eaf144a95c5cb42e0b6eab8bc29543cca1e990b0a9345c822e207904dd876ec3eb60adb0fbd8781c140e7116a68bc30ec1476163b0fad8536c15b60c070483853ece22f1dc50adc827642a89411792348b1a439be5467046f5385ee5ce75e7200b875fc16227c16bd0bc276cfe255a17860988142d42f246927288bc043d860cc304dc8c322f82f1d9f2c0b87e9cc4ce1ee70ff1878f43d7a16031c9e5605e3c7a47510f1e8580c727a7a6738b35005e14aa1e6506329779cf7ce4be70f1e825bcb59a09eebdf3c78f42cce5acd04b352f9ee2ce1e3d0b0187af418260c930f375779e3c7a0c572d668595aebcf0c010ae482954132215910ec88785c10ce0a67058887ec418760a3b0fad8536c17f61f470efd8be4466c616d50eea87c143d721cf8b973c30042b92) (ReplayFast.packedGroup 6 0x6b550eec87c0c19061eb1061d8b0243eb60999042385d1cf2ba1ead0fca85e5429b9c90184008cf6c3cea1e5d260f91ffc2bd615b50a798b1c43cd60b6b06108ba433c0368ef7b0085dfc84be735f06177d806127a58ef0b69758063d6a162323ffb48044471c601860082954127a0a190b0c878643b4e09970547853dc15ee1511212b748062bd61deb1cde853cc15e61f9d0f35855ac3f1a154cce00c329cfbddec01e200b9005a80244b30bdb8325d7001d40184538239d7001e40184b887d5d7001c40184d385a5c896608b6dc00c2954d5fe1eb50b1192ffc154e09770f3b82ddc3aee16b7055b8225c2d4e0b6528c69bc648ffe0c773a2f82e84fd26090ca3ffccf6c3cea0beb1b388303297ff080104e482954fefe6d7f3b7f8224419221e91040b8585c2e2e0c670fd38579c3a9a0b6528c69bc643d62156b340f82bcc17420c6b04865dbfe100209c92259855c43ae2179d1efb5abfe14aa7cff05b285c5c166e44b305bb5f3feeafe6d7f3fbf9ddbc89660ca70feb828dc166e1f9705cb85b5c13ae518d21c49e5bcdb7d7f7f84008272467b61e750f2e857ac17d614f30f79823cc16d6081b05c5829ac8bae5b4d054887a443c596d7f8a8b824dc8965757f8ae48295412ee1e7705bb875dc2d6e0ab70b53821dca31a6f19273f82e84983e4e1ea73fdc4544506567fa33f82ac49d41467f86008572411620ab10594909fc1332244923f7509fe14aa515d2a3f9e812d8ff1d332cdf9677ca0fd547f8e82824142b7214fb23c882b6c2ee61f072d50541feff7e4f3f0aab9ee7aff7f47bf27df8593c9e7d4fbf8a8893cfc2aae57df0edb51efe14aa4f3f0bb382d5cd5dd4bbf8a7f87bfc2bfe092f043f826fca9de1faeb6dfdd6fc2a5e535ebadfc24f42da64c37388a516fe18026cdf049e566fe100209c90f1e85e74727a09230b1e857ac3bd60beb0a7982bcc3de608f3051582cac1036160b0ba5874ac2ad60b9b0aad829ac3d7a3c0b0b598780c3d461603048187834181a30d904da8584c16a20bc91979856043c8a0a210a9253cfe100209c90f1e855b4b3be563f0bce8e4f41246163d0af5877ac17d64d1f0a7982bcc3de608f304758206c2c160a6b0f5e855d43d46160306068c364136a0b5105e4825b42b020a212637558fea07e0ba1260f9247ca47e5aef270f854442d4d523f852a8253c2f4e1d970fbb8753c196e59270fc782d3cdd1209d10af487ac418da70450bad540feabbe7b9f2bef85d3c14aa67df2b6f943bc2e6d57dfa0599247acfbf0c010ae4829543f02084104c88564417221e17058b87c5c13ce08670ef382d94f1dd55df84b88329c2b2e7c9f2b6f5677e100209c9064882a443d22441f3bb78cf6c3cea1e5d0af58a5143c5956dfb6cf9ebbc95be16970fab9c874fbdd4adfbdcf8300414aa093d0af49237ccebe6cdf850c858643c320a8f0a7b8243c15ee1d0f0f589e6ca91bf16d30eef85f7c187e08df0f578737c8cde5c930431975841875675fb1af830bc2e5e092f0a9782cbce6bf0a2f29afda5bc3d9d635f852a824f42da66a5f0f3f82ffc3ffe17bf0b37857fc3d624389238c8274418761f5b05fd8249c2a661f9504319e574150a09990eec8a12410fa1f2323765a97e127a16d3347785dfc986e425fb78c9c454a8be0abf0ad79d17e3d62681eaa2fd33cc45061daf04589ad5476b608c30fa38231c52622e090fad8536c3aa63431160485c1c167609d917245ee7e3c7a33db0f2e857acf1e214f30f5e879ac16d6178d3e525b67e14aa1e3d044b825dc3cee17b705bb875dc2d6e0ab7045b821dc16ca696f04e89c454a31a0c770fd88cf6c3cea1e5d0be8857acf1e214f30f5e879ac16d61ea3176c5f27e100209c9052a87e24923e40b30630855c43ae216970fab87f5c146e0937041482cdc8bae1f9705cb98b447bee0b650ac5946342f3a71150a7985b5c8712090b0f3582dac13ae09310bc69be9a9a3f1e3d0af582fac29e61ef3040d829ac4b021ebca48fc7e24a83e45d7316885e2c2aea09f30b35878329c3f0a550a88831dc10ee09770f3b85edc16ee1d770b5b82adc116e4b8905b285d6ca31a62f8a60fccf6c3cea4cd4aa0fd60ccd1666510a20fc5e74124624950b1e5a07e2b920a55388a924543f620b290e6885e548fde1f7b23c887d6c10c6795ca3f7c300444b63b5b046185b0c158e418d0aed85764a7e17def860087f5c146e0937059b87e5c172e6b5518f79c45476b608c30b6187d1c158e1f5b0aed8776c3f761f7b05238276cfcaa2f6520c65ebbed5120a54ad77c5444192d6aef8ffb8227c18be095f0eaf8567c3d3e0bcf0b2782abc16ca54ef8636827443d62603cbc77c31b4d77958ef85e1965bad1df1eff049799d74119d50ef85b29d974192d40efb63790e22fedf08010ac082ed416ea0c0cbbb7c2954112208a704d38759c11ce08170b0b8545c2e2e0c670fd382e9c3dce15e705b287ac4d2de518d21e09e5be76224b88acb7d4d742a5d696fa45a9be64ad2a59eca8b7c295429d23c39064b8292c2eca1ef3050d99a94518a765ca337c300414aa093d055a85ad411be1fcf0f578737c170a77a6ae37dabf4cd5d6c6f8a889c45298df1e3d0b758206c472216eca237c2b4c3da61dd728375a1be15a617550559858f2a0df080105699fabc3ed214e905f38f0e4a32231dd1a7e8212c18960a4b0a71853cc15e61ef304598288c2b56086b0af58262c3dd61f1b0b79873ac1436648f0fee825b414027ded1ec89316411117eafbc1982f9cd5fa7ca13357888142c7966afb26e969f42f6e08b7064b95ef2955f080104e49773cbc5e0c910f4885804ee5e0953042d8316c14b6165b0a7982bcc3de609f3040d876ac3d36166b0a718238c12460a2332475dcbeb25e0a9b0b4d87a6c29e60af30f798206c3b56156b05358296c2aa61e3d056982ccc2e661fe305a687af4176a5c66ac97c78f415a614e304718580c16660a23160c8554abc5f4a2f04a98554c15a6462f05998538a8c5f0a9b0a798206c938e1e3ca517c272415a6))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x163b4a10743861802f961049e78386127a16f50f7a821f5f6c230590fa377d86100215810479853cc3fe6158b1adb7dd862b161f8b0a79877cc10361e5b19888204c84c9fb618600bad841279db61842d9aba418b5eb618fda85ed45411cb61a72a82ca316c30c01049e82c4546c2e4617cb0830bb46c3c561051770d871cc2ba610f79821742dba7b93054ab59835ac35151103c826ec3b761f5b056d87dec39b60cc717bd715864706398314be7e586916a569537cca25843f721fb50bda8f2a312c30c01049e922d4ad2a6f99043caf9843d1a16f50f7a8e8537cc30a550f4392fa415b609e90b1d9978b1cc30a1b052d8cc4484c9d66184e48b514145214f3052593e4c3de63b7cdd30d9734b39a42651c458256b54c3080104e48286c3c361ef30ef98292c2be6bc60d130c2004139208f30425af186db661580ee30c78f42b161f8b0a79877cc10361e5b0f5e87c4ca66994618b1d94a4bc8c323831cc18a9748ece1e710b588f5f3b0c333310512661873e82c6c158d082935ff420bed264287e242e220923189d87efd00c35afd052a7fe87e3421dd775d0878f42f3a092316de858f49ad2313b0af5877ac29e60af30f358206c2ad61f8d0f5e879f42a99eba1911c857ac3bd6bda10a7982bcc3cd6156b0bce8248c74161f8d05e69b6337b4315eb0ef585fac857a14f30579827cc1036160b0ab58556c13361e3d0bce8248c9ad21ebd0f3e859f4677a174d2ce68285416a1f1a18eeb9189b63431dd750909abf551420bcd2756a628417da518370508d38c14ee741d2be085afcc32a45ed0b6487b258d4285c10b1771a861802093d0f2e858bc187a0b9d725087dec11f61cfb1db187d6c29b61edb0ec3854ec3f0e1fc70b1383134adda64d96a50826342b9a09a10ac187c8c5869d4a18bda874cc3a25e4a18600821e43f7209990acc87a844a260a40cc50d71bcd59a2038d450f7c8536420b11705091d34a4ce54050405782862b920a5524d39f68c2c521729375377c86b8de0bed053b85c4414aa162f0b5f87efc108a086d42e0876342b1a17b50b7a87bd45869db218ff682ddb36435e112c7e890e417429321699082fb4bb61d321b3d1829db264363a7053b827242d7e1fbf0fbfb308410da7a89224482f95ac426b27060f873c477b608950f8a828a5bc420a7704e4a68842d7e1fbf0fbfb3084f512448905f2b588439aa0c1f7090c22544a89a121f21085c45d8425ba74a60b4883bc430a510f548792c129614f305798242c1616401ceb10c2954f03a329f35fc85b2479921e89451087b5582819a21e61082ebc194a6667060f6288697ca1fb90bec9bf93a443dc210b5f64886117616bb0fad87b6c2eb61f470e7d8bdebb8430a550522ab083d843a4217a106b0862bd27a92e610c53bcf5121f7efa10cd38cf839b421866293fb415899421903c94a4bc8437e695410690866622081b050d853cc3de615eb052587fb48565a821f4e082fb49d2690213d32b4086ed663310c810e1f04fb220a550f1ebaf043cba39450af582914f83a14f30f3582dac2f1a57911af1829f412fa1f630ed19a7330f831fa57de0ccc4414361ef3052598133d7830a550b5f87efd3b820a452b4a9be64916a2f7b3f4a9f3a4175e71a921b08307bbb83081d3ec86770614aa16bf0fdf829142cda6a5137cc922d4ad2a162f3f4a82f9429dd85c18b438561c3eb615db0bad9b3f3d383e1c119888286c3de60a4b053b87e942c3a604cf0e0c7dfd7d8216bf103c859b48909bec19a71829dc2d7e166d28a8943f4c10a0baf0fdf859c43b4639450be88f9938d8309c90bb487da411d214e90e7485d5411aa0b1172608775c14520a4b0f798286c6622fcc1053b60b0612462b0efe60e330529820a55052297b3412463faf0fdf63307298216bf052a82914f52594c18a8e87dfbc9831dd704e4828a4f24e31dd04258292c487214f30f798d38c1536085b050d8538c518a66a55fa09f0b4a4a252f12e786fd0610ee6267055b67d063f0609c317c89a0543e8e0cc7056387d6c15b615db045d876ec13b69d417ea0a2d0429d208973c9394c6410ed8b41d9a09ae9c112db341b57e87fb52a8193418f4c858542b7209d905ec9c273fa830b77059b853a4d5f99d418fc48b8ec3efed94105f682a343baea5414aa0d4644bb6266aed2a0c2954f24e3c393e6682914ef8dd941a42c95f04183e1dd70f528324cbb9a09532d938f0e322830c1d50a0785062fdae040d0a0c550dc081c1418436ab9042dea09930bec8563440b234bad720c300477d26fe50520826ec3f6a3058cb20c272574821f69047482f9c3bae0a28dd20c58f4147a080104e48295415a65c3348208220411220c910b488229c134e1d6704738205c2c2e15170b0085f24942a0ba70f7382ed416ca0a453437822cc2ef21fa719ed8579c18da6a5105d097124141a1f6d0b24825242b4a1df0c820c775c8565e041e34087d5411aa1e550eaa82f9c3bae09c90569b4605b7020c9d054e8c844fc2a15eb0bf5853cc13e616eb04cd9f19411c5db81f8c08767c15a6de81121c8ae14440a70590b1e828f49f46742104e4878f41536169b0f4d853cc15e61ef3048585b2c3f96081b0bce82f2c3b560a6b0f5e96164fede0c0d05819a99c3c060a790b02859a48125f18185698574c8d21d181cf408788c29c6099b04f985fac64221d9f3ec877a06d9265c6ecf40e5a04133609f30bf58c8442c7a1d9f0bce971bb2d0325bd04bf8767cb8ddc681a557825fc3b3e0a550f1e911bc2d0a1e8504c2856143b0a14d504aa82d54d8fe153d063eba2043ace17670aab82d5c3fee089f062f8257c3abe0bcf0b2782abc16ca44b36b00b24043b6e1e9f0acf857a481dde8818ba7bb0043f127aef6300855b414aa15110af4a7c05d60209710453b58059202765ccf80c3004127a0cb50b5a8239c3eae1fcf0f57b5805920208df0e6f9237c18da5c9304e88228cd339eb01ce009677c14aa093d0e6eb5805920267df25dfbd8053c021fff0bdf859bc2e5e688f0f3f831b47d22) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xe3e104e88fa44870a0a3b0a6d821eda562b4210e78832a41752cb60e958c5ccc15a592b18400878f57fc215430bf4830642dee081320ac672c759628411065f6b2c6183a161d0fdb632c6147e0b5f060ea42c3a963dc114858be2c410be165f6198bfcc3f163e8b105ff87ffd8662d330f458fc2c5a162098f4458eff84117df0b18b47aff842e7dd0b1fa98bfcc321630b1f051f82d7cb42af9312f467fcc7de62bf318efb8557d7fc20c9ef798f4cc5ee621f375ff087edbee630b0f5ff0820bcbb9e1f8319888c25473062383040d8286c29e61ef30af58292c447272cd1d3ea8d83a6631d8f065f82ddc842ae040e198c29543b3ef5310ec7828fc197e172f0b37b81042bd2be30fa98c20043c7ab131059a85cd416be5a150606be4c610d60a6b0b35853cc3de609f30b8d8596caaee0952d898c29542bd2a1310587aff8342630a0f04d7820bcbb9ebe318fc19ad53bc630a5b0f7982fac4471ae31852a878f415a60cbd055e8738c15c616e304f182f4c2fa609170f1b820fc3bfe1d3d0bff831bc3a5e1fed0f298216c18b60a5b0f2d853cc15e61ef30ef9823cc10960b2b0ba5874ac17d61f8b3e0a858f4147a0aef0f3287a6510621f3f3cca855dc2bd22c090eac827646a5d883184e491d9cc4ce2f011234876fc72760a7ee018e9c4417ea0b7f0fbf825fda7a2fbd163e882f9c10020a550ecfb8f443d0209376de8b17838fa31ea7054bb8f43f7a308e70fabb8f43b7a308a50eb287994112e0c570a7485875eec245d6e9e8c585c146ee3d18ecfb53442ed21f690474853a439d215550baa823547872084b06258292c29e60af30f798282c3b960a9b0a85820ac1436b1d105d685f7415be1d7f5b68b414363a3dad160e882b7c3afeb6d13e667074614aa8ed10e9a82f7c3fbe14df05db87d7c14dad350c768c75fd9022b6d1852a8203c131e1f372058823dc3c1e1d6505229899bb5a30801052a878f4149af4d1056fad3443fd20819040785a3c131e17010f9b902c42a1e08f70a9887594148a0805350b873dbe9a3092337e46d34666222f3cea68e234549a194d1cc68a90850021a4d18587b634415bea4210ff6a0043b1a31fed4c68d464415bea8d1998888d64447188d18ad6876b4175a1fad056f875fd46a20a550b6fb7d443aca0a76efa8c5dfd43c19f5184e4878f415a6155d041e85ccc156608b30aa98735410b60a5b054a821a429e61ef3047585bac2e361e9b04b685d8c70920aece9a8d0c643acae3518522b438346a3161d0fd282c3c13920ad35f88b3245a0a2fc510ee48c3cdeca216550f34821a4152a0895041e85ccc11668e610f798782c2f96089b0f4d9b54c3c7a331174f085d8c18b68a5105d182bcdeec2db610f78854f42e961d2b04a485d44c8a5f65184e482b4c39aa0ab30f9987f94107a8e61063487bcc3d368a5174f08206c29e66d92c528c200418b61e5b0579877cc15161f8b0f24906541291fc5184e482b4c14521ed30f1e874cc10ba0a15041eb5a45db22165d5fc88842429e608eb0b758206c12da1ebd064987425b8c216ed0f24853d544c1d05184258292c29e61ef3054d8216c1436e9e0dfc8c20043c7a1729050a87355ad22b5910a79823cc121616cb0fe5828ac16561f2b040d87914132aed910f5eb71843e2609a331328316db9c20af30a918252c18f2dd910ac0a8985d921dd91943c9024c59e5ed918ff18288d1cc216b30f798756b6b230a5505698562c1536085b0aa98254c2fc60813059982c4d13c2d7110bb18306c2d460af30455826555dc208ed1a718792569221cf1061f8737c3f9e0b6f2047858543d3246730be275a4610021d6304218cc4410360c1b0b0d8786c29e60af304f9877cc2b161e4b04ad87eac3dd60aeb0af985acc12da1f93324c854242b02aa617648c55243c821ea8e648c32ac2d56ef110f556d246127a16d350f082f8c177e167f0b778547c165e7d892279a6384ad2a1e071c77ad383e1230c01049e832d42d6a08df0fe782744bb463f050b666fc462bd60beb0bf5bbc4629e61ef304f98206c14b6099b74f075c4614aa1e650632879bb4e230b7f4e08bf045c4221d9f55888763c147ef3e0d588c78f5b82295110fc1968542a8608430b218283c2e7e08bf0bafb94443d7a081b050d853cc3de60cab0af58256c1496d110ca88ea4442a7de511846a8f0e410960a4b0a7987bcc1536085b050dbc443522317ad0587b90457fc1f111850782d7dd3c1d111a159829542b5a1dad05d68758c127e1e3f0522922d4df3256957b0882295f421f61197bd9a944f9d24e9504d7820bc2fde7c930bb77e84613920a550f32831942ede17ef040987f942d66e1210e6a74846197e17ad5208788463e1e1edf0e9faff8413fdfc11840085a05e821dc118ff695fe338230801064082a0415cebfe10b8b7d04610021e810e6baff84166de411ba9082d7b48230a3f5bf0832fb08230a1d05bb7e0462da615332f398c07b30231cf10f247a046127a0a837ff07204610960a4b0a7987bcc1536085b050d87fb5d3c1c0118b2dba78300235db12e377ff8619061da0dff0c5eb52281dfe18b52906233fc32e3b2244876ec4e123b5ac7f0c2fb4c74eb7e1f02087e0c3c86210f040d8286c29e61ef306458562c3b9615ab0435857ac14969640f9f0e4f842a7e17ad70a064f863f06c3e0f1f0c78fc18da093ee1f0c54fc2f5a1e4310878206c143614f30f798322c2b161dcb0ad5821ac2bd60a4b0bf6a59038bc30bf54c30856b43b5a0bad50f066786ef8e8b60f4f0d4cd46622155344f0c78f415a61fe3059987af42c061762d0f0f13845f226815066382b6c3b7694e0cf70c73542ff21d78d770c27243c7a0ad361b087f8c2e66dc616e708254c3e261ebd040d8286c29e61ef30ee5832ac2bd60a9b052587354107a1763054a823b42ff20a290f2487ca42ef1dce18f1e8216c14b614f30f798206c3d366472da70c300526820a54ca70c2954148a20793be37138614aa0a45058885afda1c21fbecc70c7dec29f61f5b056d85d6c1376) (ReplayFast.packedGroup 6 0xa55053287d242e9216df0b5f95a5455020c3b051d87d6c29b60bdb57e48216c2cb614f304f9823cc1596c0290b2082b443f6a4b82e014c300414820821065887bd5cf921d5921266bf2612a6cfc986498307b1f93bfe10a9f7df2614aa16d30ad987acc2a69e7c984008216c2cb614f304f9823cc15963268cde4c24f4137615bb0edd87d6c29b60adb0eed879ec3af61d0705038331c3f82091930c1b172414b2087d0bfe8b7a441deb5c9846582b2c29e609f3040db00438b93093d152c82514137a0c7d049c82c94162609530a91b7383e39391c92753b47262b0a174ec8e4c56b43b5a17ad0fd685d3c2b0a1d430bd2afc459922d0510ebf82f5c2dbed6c8db64c7c24ca4dd6c98b5f82954127aa8c90b1a857a413d216e9103c87edc3aee0c7725f4826ec2b7647192b4a87d6c29b620c3061d85e1c188e94c93eb085ed43f6a087d29c287c0c19620aad0a66831c329930c01049e85bd43dea35a905208c26411fa2d390f96831c35193153f0ab6a032311931e4b04a5ac32629e60af3040d85a6c18b6e9e0e064c5974107980c98bbf85afc2dbe0a770400829543f7e8549041a8775414ca09652b4a8aa04183e14ef061d8324c3eb60953042385d1c10b60c5b0a7982bcc11e616cb047585bac1796096d2683858bd1a9216412fc1856042cea1f090b76635261802fb890520875243dea0c8971d8a1e249f8985498400be924ad2a2a816bc4830ec2c760c1f0fad82b6c192609bb055d8254c2d921ec924f88216c2cb60a090e78853bc29e609f30479823ac2dd60acb04b699c142dda1e2130ac98383f4930c0104e48295417aa1f85062282ebc2c5ed289060fa5125f7126ea30f4485ca414820a290bad8736c152a1f5b056d873543f761dbb05f29ea5429dd94498ae487ed415a2c0490544bc124d64e1ec9045d87d6c13761f473d1382ca3e0931cf10ff8853bc2a320be504099d19b809315c95cc4a36242d920bf10fad82aec13760adb0594858ec2d620870ebc4cf1fc2d620cb1184c976b463fd87898fa69849bf7130c01052a824f5cb120a410f7a832c51b121f5b0bed87d1dbb12083536e9af985d022168d0a7e821f3bb1316c90b5d87b6c130e96890ac66362614aa0c3b045d8aa04106a16c8f2c4c29542eb656950fad820d46ad1b989860082954127a0cc9045d832ec157616bb0fad8536c15b61edb0bad87d1c17b6163b04c38aa04418608354b4485bd43dea087d052082b44ad0596898600824f42d1a14fd0fda821f414820a8306588bc63d51377a3052a6aa2614aa0c45267962a26165614f30af58e493a5135eb33b6364a262ed214e90a6a8f0e5e112084b052582fb42fba14f30f799f33415360a1b1461ad344407269ed18ee85a8c8cde0bd72456b6c83b1130b3905eba4223d1135dcf2e376a226175aa8d12ee794643e11308d50a6ab414478719089e01885a143d0a09850ec28535412aa0b550faab5fc42b5a1dad05d685eb53012162f0a9f82954127a16d34304a642414de15af0ed7a0fc533c277c704e8af984916a5695163498cec146a16d50eea8759441860c3b051d858ec3cf21f5b0a6d82b6c124e17270efd8251c39f21ef9346a8566411464a83043e6642794120a550bbfbb1c507e299e13be39a10c2daa1fbf049e873743d622469061d858ec3eb60adb0bad87d1c29f609474e0485c7439a22ca10ac6821d44e3d8609849e85b4c178617c30fe1856fc5f720c7ee504c5dfc14aa83f13421a6784ef8e16d5410487ac43f7d82098b38830ec3eb61f476a04670261802093d05209e5742bb21fa313ad82ee3a813093d0b5f87efc15ea1e8d0fda85ed4f2ba1fa3043e660261802093d0b69832d42d6a1fcf0f578737c11be175f0f5882745e1220c71061d828ec3eb614db04dd87e1c40f21ecd04d99237bafe3ae3175f8874d411ce1f57040785c7c2bbe163f4df8c7fb52761ebf1ded882fd57be2081d69f8a4fc4a209d3f18ff6859bb27e3db2161f88ce15d8e1c3f18ff687ffb07e30a55061a91d9b7be30a554bd88763c147e155f059b827fc2e2e0bff0fff85cbc2cdeec7105bbbadc4186a16d50eea8799418ca1eef0e8fb3bc4a6322f910bdf87d1c3eb60c3b1234879fdfde3daf1111c90bd412926f010eae968cb9de384f120c487424728a15eb05f5853cc3de608f304258552c17168cf0ed78c2004139222390af5877ac17d614f3057987bcc11e6084b0aa58252c17168cf10b048212414420a296fb08254498cd8cf18400827243c9209410b788560414520c213633613c613921e7f6ff08742414da1eb112349033418760a3b0b1d8293444721f5b0a6d82b6c2bd60beb0bad8761c108e1f470493877ec29f614f30f79821341216084b0aa582e2c91aa775d179b8597412d244f4f5b8df99c8ece6267350b85efc3cfede31111c9ab342bd60beb0a7987bcc11e608eb0b758206c1716096d52b89c0550ce209d904a490bd43a3da57184008896c3ef61f5b0bad85f6c2a0ece710f2eb25c722e21581143c878842a121cecc8b8c20041802164105208576411621da11a6182824a5ea09410f24739c614aa16750f2e873b429da0a090e8482c4ca86a1d1ec338c200418022f91380a87d1c158e15d904dc87d6c2bb62f010eed8276c95fa0a410f868590439a215810fe0828853021ec71852a875942bd2cbb13f33ae1c45f227015054682b1c137215db17809e85b70e34e51112d87dec11f61f5b0a6d85d6c2fb60bfb05ed92bf42e1a1d0d7fd8826645a21ffb18600829042bb208b10ed0895c43f623a631ae883224160a3262cbd8c2b7d37621f0f1908857ac29e6081b19889773b37630be70eeb8767da761cbb197d88a54444b638d11b7974ec6161e93b1e8109773bc76315c904e88b1a418762ddf051d6f6c6139215c9052aa7045f822e2116a58830d43baa1d650f32a32c57e629cb16998a4ac43f6e0a0f045f820bc2edef76136fb8590c2ac63311184a95a3410360a1b0b0d82e7429e61ef304f982d2c2a5615eb0525824ac75de22393966878fc127e)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xba5318c99dd43ac6096372ac853cc12161fcb060282814152a1530f2acc282c3b961d79040a92653f2b308010f1e87e0c158636210fa38231c198e0ac70fad8536c15b615db061d822ec2f8e0c270f93876ec2a4e09db1e64aa9642fd21fe9040c881e5fdd208f7752c822e4c6320aa50f9b827dc2a3a4858f52cdd5442995aa5984e48295415a6f399056faa16411ca14e505728255c3f92169f04cf856dc8e32fee90a7482e943f0a1dcf1f058a1a4195e0cab0b5587d6429e61ef31ee4823cc39961d1912b96a1663bae0a770a7482e9520b1b059b8e385d8ba0b3151932a86416640f2fee9040ea21a43de60a4b0b5582fac3d36162f43ccaee651f330c150e6a85c5413920a9505148217581925cc6c3ccc307d1732bb99f5cc82afdd51215aef5ccc2954a5261f8505d762e66182a6432f9ccc7e242a3a2e3b40b485b243d9248590504873c4cb82f1990bab82c7c29be1d6f0ef7bfba5d51217cf0b5782f942a321f1505ac822e411961ccb0a7987bcc109616ab1e1c87353e333080104e482955fdd21d9f13e087e156d320b7121d38595c3f2e0c5705f287c5416b2d86135496da679932b2990a7982cad953215cf0f6787c5416b215250589874cc3a261f52e54cff264183e5eb305d76ca661956dc997e4c82f9439aa0c1f0f8a82ebbf9331e6f3b6387cbbb93309cf0ae787b3c3e2a56dae64cc55547872084b05258592c29e61ef304f98232c3b96152b0b79878ac2b96c8994b8c858bb91331e6f327987cbbe133aee9041e88d6445b190998600829542a3a15e97e74af3a4c10a7223359387b442d0e16c905f8821c43eb60ca115ad65c6617ca6a72f38cc295416720b6504e1855fd6c320a4d04bf8295562320a450b36a6384931aad610fdc87565ba321d9f4b0c87a14130a1eceee8cc200413920c81054082a442d221e91048bbf8643f4e0c6704c28768c140a1fcb0415830ac29e60af30ef982a6c18361f6b167e6c4662b5a1dad470cbf865bc32168504c2a2d83fc330a5571a88579bbc331d9f570cb8d4414a9ae198a878537d8bc18e19852ab8d4414fdb619852a82915cc31961985bfa6863cc33a5e90ad6bc86416fe0be704bf8767d34330adf0587a618354330aa70b3b856dd83d1f2198f428261429aa1f553f33881e414da0b7f04bf8767c17ce1fbf0587ae064b9227e59053b830042d9220290fdcb92843d421ecf0eec8d053703316bf4df482b7c2c5e0801040e8775c175e1e5d1ca2b7704f1e2de31112d857ac17d61f7b1db1853cc3de61f5b0589823cc11d616eb05c585d6c2fb6096d1b4f853b42a12167548b88560337d3080105f6874342c5e0adf0eeb82ebc3cba39456ee09e3c5bc62225b0af582fac3ef614f30f7987d6c11e608eb0b7582e2c2eb617db04b6b25c34bd31d9f04bf82dfd73d1f9e9856fa618373d391e90f4282614fcce162f05d79c45444b63f317f74747a62d625384c8f4c2f9c161e0adf62f0707a6176e1f3762f07fba640f27f12df74c55fd3dd1dee9dff082cfb3dd3d88904bfb2ba35dd314e944348b9641079f6e9840d8286c2c361e1b0a7987bcc13e61df304658772c2a5609cb0495857ccd4e5cae98ecfbcba315d365c70f5e7cba759d21f7ed974c29543f0a1eb12e4998cec1876167930d27f3a6c706bce98ac68d705c1c19ce985bbbb3a6d56668fcd674c2dfc15bef4e8c674c32c49189f4e98400878f5c2d217e90ff4820643d4e0a970f4b8203c2d1e098f048085ddc2b0a1d430bd29149c119614cb0e6582b2c29e60af30f79827cc1096160b04a582f2c2d560beb0f4d8596c78721fed04a98554cfa1e0b130bf1856b43b5a0bad0fd68543c3c1e09c90ae48295415a692290649877242e5209f716a2874ccc31a0b330f998204c107a08f70fa885d8c2dee165d062287aa42d461615043291c64ad2a1cf12047919cd551243850be2830ec16521f5b3c02785a617cebe68d0b4c2c643c460b78c0b4c295412ca49f0df34c775d8cd1de698f1e87a6c3de61ccb052d85ae41572155304a985df43a06203ed334c53a43c91c669c944ac1a42c3a1fa568e493a9d7e22cc916828876b59f5292294e3485d3b24d3158b05c587e2c29e61ef30ef98206c3d36c868ce34c200510d21ef30f4dae1a528d2f0691642929a328d308f30af9853cc3be6085b0f0dba78370d3158b0fc5853cc3be6081b6434c796dd3c188698b7996053e0d30861143c6c1a63fdaa88978e4856c417ae8fc905fab7ea42f4a174eefd4c29559f528fa90af4829db9f531d430ba763ea7a3924ea70ad6876b43f7e1d7f5f88b3245a0a288c96a5485d3db8520a77048e85b7c2efe16bf0400827242b920a554914877242e52e2a90b1782744188aaa89227990e14c67647192b4a830ec2c760b290fad82b6c2d6217db063d82fec124e0abb4b548307d9f920953042d8596c29e609f3048585b2c3f9608eb0b758206c15968a2904b682ebc2f2a43bb73e4adb24157196a98600829543b2a0a893fb4be04411921f5d0e8a8228c3df215f90f3c8770414823c45041c87683c5530979040ab7ca439aa0baf0b8ab4a24183ea8a97254821c42f22d129058c8a9e3a9531dcb586482f2bc95315c9061d87d6c13760c7b049382ca415121d337c086a2a62b9216b10658aa8a41652538504dd859043f6af0490fada6f2418762a80ef94c572414aa1f85123487ac57cc2633b238c830ec14761e3b0b3c87d6c29b61edb04dd831ec2af60bfb06038541c104e092705ed8221d9a52922967e485ca412a670f30594875642f2ae7c9041095bab9a530c01052a824f42da615951fc087c14190a1d81056887ed4187208631cb4821f42a6656837be487a342e5a3eb8e894fb8a43eb209a30f898254c10b6e7c90a79853d412361702f714c78f43d7a1523042e8206db9c21ea90a798554c19161dcb040987de43a3215f0ed14c7d64134638593e636a8a62d620cb1184c628a7a5121f1505ac831e4fee5922984e4828a42aba083d5e1487a553ea1bc29a0e482b4bb8530a55041a829dc1002) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb7e0d242c295416cab88505fabe7a3710b0adf79f07621614aa16850f42826143eaa990505b2adc159e0a80856d82a8216105ebf0504d7602162f9e16af5f82dbc64a31a9f05b88abbc16e8be8f056f0273c1617eae718c782c5724acfe0a54db82c2e85f60a45492b4682c442ac674b305af7ec17360a0bf56d82ded258d019b0593f29f9a414aa082f04d792e24de32518d0bad8236c39b616db04ed87d6c29b60adb0f6d8576c3ef615fb0b838741c2a4e160705638f32476b6725504a2b7f84ca2281050bf7664173dd20ba16882ac4142a220b1169986c417c20a9104e882c2c4519619105d444ba223c20b15430ab195a344fc98105850485654e821be059af98a2a3bc0b16630e6e859c43f6222830e68879b45ec647eeeb02f9c64141d9605853b8272415a6f205560282274193a1fe70beb87b7c39fe1f4f0ac2bc263e40b156704ab82c7c14be0a4f0ac2aa1e47c158205840d8286c29e61ef30ee58272c9a0dac05856fbffe43b0a1fad6802b10143c6e1ccf05b09ccd3880b080104e49de342ae21d710f0082f242b2e45d71efba8be42f3ab1f8e802c2e9cae4e096705b085c2c3a123e04fffcc5d3c2b0a0b7f0eeb82f9dd9d21dad279dbdfe6148622d9040d8306c2c361e1b0a7982bcc13e61df30ac587eac3dd60aeb0af9bc1a439ea096d16429064d54c21548d1fcc25fdbbf2174ec1fcef984ad2a47192b82777e62b0a0b7f76fce89e5b5f20b0f44fc853a43b3e63a705f382b7d73f21dd71e1c90f34f24db9f9d4fc922b4172e539d0b6b6a7e6156e5b1d043b627e63b3e1dd76f7c6c7e6112e0b6136348762c17160af30f798582c2e1678fcef7cc2f9c15beaef8f77cc20744471aef9d67c829dc2a3a6547116c8206c29e615eb437c94ab42d7d86f9937e858bc888a1fbeed7cc2c3d02f2ccf90a74b8be42ace0957058f8f82c7db244ccf17cc775d39f1a2f98ac582e2c29e61ef3040d87a6c74f19cf985f382b7d59f34eb3357e733e63b3e0adf50bca25e501f284f9044b92545c6f2f378c27cf23e4b922e8f90553b8de42ccde8f99e1ca19e5c141c8f985f28546521f25c915fbc829db21f3080104e4832442d221578c07cc772d62f20bcadfbcc29555af2e0a10fc188b6410360a1b0b0d853cc3de609f30ee58272c12564d070f229aa4c533e1cf10bf18a46c3d92093525f87cde6100209c90ab882dc48f4de379bd449e7646c421f47066387d6c15b608bb0edd99a235af3080104e485da42eaa3c390ab882dc4d5260c5736849e7646c421f47066387d6c15b608bb0eddb49e312f3152b0e95ac5e629e60af3040d85a6c74f1a17985259f73448718179846a82e94154a09a5453ca69e5acf2c67904f7856dca9ba096eeb3cd6544154e096729ec8599b8cf36547433cc7e0c14ee151d3d44853bb34f30897062b8595c92a253d8c53cc2edc3ade54dd0ef7749e6112e0c5724a8a05a344f315ad0ed682eb43f5a0be74c3c771e798f2081b0a798772cc525cc79916cb91e42caa15230bbc8ecc560b1e4798f1eb68a43d7aa16905e582bcc15566162cc3cfe5643b3e9078d43cc32ac2d5614f30f798206c45b28868c83cea2e547720a550b5f82ebc3f7e162f0fc291c657cc21eb104e89f7e48d2a0c71319d90e1418760a3b0f1d87d6c29b61edb0e9d831ec108e1747049385c9c12f61f8705938221c7992e2b8d1dcc77e43f7e16bf0b178572414aa16d30622827448e3256955f3091254c6763e9121c2879e418760a3b0f1d87d6c29b61edb0e9d831ec160e08470ba38249c2e4e097b0efd87e1c110e3cc9535c82b542a2a1d150b0a82ca42a66777b0b5887d7416d20989397d950834d730c010ae4829542da6153524f69e31c8b761629306387e6418aa0a410ab9875cd19d1e2b9852a85b4de9720ad50fca85654f18e15333bbd83174122608a30ed97d2e62b920a550b69854d42a2a1d150b0a82ca42a66777b0fae8218c3d260b72d45cc25e57bb2e7d9761c82e943bae0801052a878f4127a16d3599c85fa43fd208190f078543c39ee1eb10fc291c657cc287390b8aad0e5c6723e90c39cf2ce411721d63060a873543af23449055572ce629960af305e598633667316bf0fdf82b7d7271e339d9749d91c18760a3b0f1d8218c3f461f5b0a6d87b6c10fa09271fc087e1c110e17b50a9982b443d1af7c90b9687b3372739139589c88b64182a1cd50b5587bcc103a8868d89cc206c29e67cc6c89cc27242e2a16554d1c8758c45b2081b050d8786c29e61ef30ef98282c2b161dcb04e5857cc14f22c850ebc85de43a3217510f948f1e334730a5505d787e143d6247195f30ad0e4103a7647443487bcc139617cb0f4d829e54072d0590a777b0e614aab039716c831ddc0721daeda1cc2954127a20790b74826ec2b760bbb0fad8536c3db60c3b0bfd827ec18e2167925dd8c26360730a55043b856bdc0731f851302680e6127aea895974830ec147616a30fd187d6c29b61763043e8fe043d8e0c230bdaa5b63cfb308e90a7485d55b5b2ebd90f078543d21321f36f5eccf0e41096164b0a79827cc14161dcb0ae5829e42a4665510bbc874642ea1bdd9d5aca9b659db214e905d282b7da3b21dd7060ab57663c7a1cd51434832ac155616ab0f5587d6429e60af30f79827cc10360bcb0e658266d15d1d1d98b2a8548c3bae081d3c8aa21a413461ef3446c85f2c2d560b194f7073b662d7ee2d90fdf7db6614aa1e35049a8fa432db31513052c82ff34db31d6305218250d31b2aad96d6cc275c2dae9099044b6ab662d7e92d91e1c8292c3de60a1b25e064b6745b2e2d9c84c829db45b30a550f1e8537c18ee1ebd0a8e9ea242bd2081b0b0d9c88c11de14f304f987b24134a0be50a8c97acc2a56092b0e788dcf331b314e905d28775c15be88d98f1e87af410360a1b0b0d8786c29e61ef304f9877cc2b16152b06558766c12b60a4b0495857cc182a1cd50f8a82a5413922c850f22828a4f85216b3185b9aa4c2c25ab598400878f42fd21fe9040c85c043c1e150f752ca42643e6e) (ReplayFast.packedGroup 6 0x1fdf057f875dc143af4c4e8f2c78f415a686e54e58b1b95edca0ae30b7185f4c122e1e370bff855dcbe6a1e52fb72c75fd3822fc114858afcc4161ebc84e372c73fdc42186e5852a875fc16ca3b5b145482c4c2fda92e54572c7c3c3dbe1cff34a4be31325cb1d9f05f3878f415a6b4e5065e87b8db9cb1e370abb831bc3a5e4733141d90e2414fdb4e58ebf82c3c3baed884f272c75fc129e1e4f0bbb82b3c2b2e0ba70fa785e9c399e1d9704678293c2fdac984e872d4854edba094f0f2785ddc3eee164f0acb82e9c3e9e154f0fc785e3c2f4e1d9704678293cc9521d111d1b85d6c39b61f5b056d830ec3b762079040ea33143b5a0bad05a790e243a9d9365a2f68dccbc6cb0a1d7c6268d9614aa0b650eb282e3c2c3a08b6eeb2c7bcceb999d65e35285b3bdacbb565051fafba4183a171105af6d5962fda0b5f0b88b3c13cacb17690fb4823a429d21755046a82b7dd2c99965ff5282d7bd2cb15c9052a85b4d3d4a0b396d32a11943dca15e50aab8f0e410960a4b50bc853cc3de60bcf054d8286c188a22d914629e49c63ba69ed0acf87a7c2d460aaf0f589da93b4cb15c9052a85b4c3d3a1d9d0feb8f0e410960a4b50bc853cc3de6092f054d8286c188a22d914629e49c29c669ed043f826fc18461faf063682744139a48a121c461197df4a0b17049b874dc3aee3c3904258292c29e61ef3046582a6c2de60a1b116c9e49c29c65bcd05d09fc85334abee8f7d2c30042b920a5574d28f0e410960a4b50bc853cc3de608cb054d85bcc143622d914629e49c63ba14e334f685a8c18465bcd05d09fc843afec5a504c8856443b2216e705338779c10ce0b851234830ec14761f5b0a6d82fec3bf63164e2d2efba4a2de99a50fdb9724553f199a5911d922b3d34b09710653828dc112e91a55f7487445e82191a5852a85e4c2ecabea505fabfa963a22ddf8df52c735dbd4b17ed6cc267a9614aa86a504b88329c2aae1fd7051b824dc2b2e08970eb2b1a978bc2f3e0c352cf0e410960a4b0a7987bcc15360a1b05cfb7294142e0c370a7f87bfc3cee08cf0a88afba59e0add25059f7729614aadd25799296bc5f14abee9058b85b9c3e2e17a7198882914d3da24393af37e296180215c9052a85e4c2ecaff25479287dc411e216370ecb82b5c119209c3052285474fcb1ff25858b82b3c117e09c30a8e983c505824efcc792c5f9d364a0a4d3c93a0b043f06f3e10a8eb6c94299e8061063f76c976c32a3f8cd92c75fd964a151d47f072c96915acf0579f07cc9614aa16a7064b875dc12ee0cb70fdb9dca554320b655f74774962fdae484ce92c5d7c8aa209c330339d8242d0e09870ac387d6c3db615db049385aec2c4e0afb1e6487b2439a62c590e7885f8ce1d1f1258b6f855fc2efe1d7f5e4278496184e0a270fad82b6c2eb609bb4a3077897dc4a94d10eaf7b8978c4a0b397242b58942dceaa255e12758977dd2aa25056b85d7d8989c625a75387c5c3ffe173705ff857fc2c7ec984d512c5c45044ac2256a4287ffc2e6e0bff0aff858fd7909c2258bdbae313044b1f176a4285a9b784bbee94a6887c5b384b0c01049e85a143d0a09850ac28761412aa0b550faabbf14143216190f0c8769c132e1ff7054782bdc3eee14f74fe2a809459c615116962822db404b0a5505dc856e43f060b65488282e3b3f8b7c57052a7bf17218a92c50b6fadf131f8b166d340c87a336f8b15c9052a85b4c2fceb5c50b728579416ae0c5f04af8593c3b6e0bcf0557b4b14153e93c505b2b8f13278ba3c571e2e6fc43abda3c5860085e4c1386264326c68896c11621f7b0fad85d6c1482099918146d7177dd2a0c55c62b4b15738a0a555c6282d95b389b9c5856bb1313b38b09c30bbf855fc17ae093d0b69b9c642f8608230a97821bc714a3c830f0f881e5bfc28ec50adf859b458d298e13d5e63b161002eef90af582fac29e61ef30479828ac16560b8b179b825042b020821395b8d6d42c8a24697f78831fba58b42157c6264b161742a8c55662a33142f4e16a7058895a342dce15637c626b316129e8985144a63317418af4c5dc6295a342ac6f8c51e0a82c45898b173f045fad913f18b0bf570206e3163aee0c9704bb879dd7909a8c58b27876dc1622568d054f8558dc08190c58fc4a26157e89a0c585678533c3b2e08cf64c26fd1618020a552d78b5d1410820b170b7385e9c2bd275e6eba2c29558c8afd450bb2a8d15e68aab45472282b3c117e09c36ac26ad163bbe094f71a285d7be68b15c90e948765c15aee34584e1ae113468b0b57044f8257dba89fd45df74a44143abddd4586008572414aa093d0b698598c2f261765472285b942bca0c5f061982a7c2c9e0bcf055785474138615e929ce8896c4c864d8d491087b243ef608fb045887d6c29b624e30bad8771c137a0a4106518c4e31c8bd6450b9fad916167ee984eb22c55fd708ae98504e18533b8c8b1f835d22855fd7089ba4586008572414aa16d30b728579416ae089f062f8257c153e164f05e782abc3aca15e949108896cdca21f7b0f4f87d6d51a2175b0eaf8990c2a3a08b10f648290413821dc110716e11618020a55049eafba42f2617656ac2a8e14196a0ab50a6b85f7c129e175f22a887abc474e098d0af49aa942d0e1e8704c38561c3eb60adb0f6d8576c124e163b0b5d8589c15f63cc9123485b243f7214d30e6f828243ab20b130f2ea2a242a49a38586008572414aab5850fb8823c42c6e1d97056b857a42a3a45ed04646d6163afee984eac2c24f42da61fbd0ef1874dc159e08bf0a8e8958bb30b0bf505a1b8103d30bbc85056fb2617630a898585fa9ed25c081b185e8e4b86142f264ea6f0c2e8a15430bd6850a9fa061614aaa3f90452820d4186a0a350b6a877542aca17650b32a5813ad0b0ba10ba79819445b2ece90fc18206c143678f10a7987bcc195615eb0525858f4b92268ad2f34822948719a285cf7485b3c197e1d114e746f2161672d8855242a7ba415bee4855a4282c45a421b48593f2b52163f4afbc1357e7921617ea))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1d115f747bed614aa1e3d0569875fd156a0bed62da832f4157a1ce3057185b8c13c609170f1b855dc48c2084b0525853cc3de6152b042d85bcc3ca617ff1e8d854743e7e17ad2cca8733cac920a45245a8ed6cad2a98e1043c93a5412321f450577716d61002ed350bc9bc6d419020a812ca882b9c2f5ad98572427c6d614aa1d7f555a85d942a3ad6b55b1a96124152e098f050785ddc2f5a0a45245a8ed6cd4a26771047b75ad6100209c90f1e9de25356a17e90ff482a5c8fe608b8cd5af95942f5a223ad55aefc542f5a5c90c55ae4ad5da6a179305f3bdcd3256b1e3d0569832f4157a1ce3057185b8c13c609170f1b855dc48c2084b0525853cc3de608cb0a95821ac10b616f3545a85ffd7dd216530ea195923516b0a550bc985d95cc6a1f3f0bd6b02d4ef1217ed27e7702d614aa1d7f0e6795924148a48b522f68ed6c3d926d09188f7dcd6100209c9052a878f5c66a17e90ff482a5c131e1f37051485d941096e6350a798282c11961dcb531a9de241171e335f2b285eb42a7e0a77052a874442eca9d358bbfbed53da6b09c95f7482e85526a1d110a88a7045f8220a290425853cc1196677572b285eb42fbae511065f6a4d77e2a1f37055382ddc112e0bb70beebc223c26b0a55049e85b4c2eca1d11731a876342bc61de3651a6b8d7cf2a64a97992983c5f6a9b635f2b285eb416bef3e0f31ac7445f6a9a635852a875fc131e40b10bbb9612411ee0a452c9e6a8d62f2a3098e51ac2954130ebe610f6d878d42c4e1f52f11ac29543afeedf9041aa0fe3f86b16df0bbfab0d57dd21d116d906b0d62f260a77461ac29543a221765452a750d61002161d4934b79a56b92154904a482ae42d7208c10590a51a42b01c835860082954127a16850f42826142b0a095505aa87d55c7aa1de9050c858643c321da704cb85fdc151e1f77057b853dd3f8adbd50b0785eb56e2a1d65630076f5614aa0bf50588856e4186a1d6551b2bb6543b5a0bad22df78f5617ae1d9f058782b7c2fce0a5554ea8239c102e151705d38319c3f4ee5d54e0882d954ba9e5d58ebfb32534bab1d7f0573a70442f5ad315378c946342a229f04d4eae275417428e14c4eac29557dd2179370ea82d942e9de1d5849e85b4db5aa1fbd0ef1878cc126e0acf0597b9b54117e17ad4e12a0e5417da879512b179b575b2a09c305f6a70943b5a0bad28de76b5618020a55049e875fd81aa0cb5055a87d5c3bbe094f0fe7b835417ea09c347e28237c175a9c2541ca82fb42f6e60671be5857a42d0e09870ac3a74943eb61edb0aed854ac124e16bb0b1382bec29e63cc90b6487ee4165640670a69783562ebe17ad61ca703563afe8f550feb8233d44aacf05502a82fb42f5a9c24c7aac75fdf6aa9b550acb8735c172e518d3ef785eb5a629fb558ebf82fd59e0aa3f8cdaac5d3c3afea255504282fb42f5a9854d9aac5eb5b0a9d3558ac2a8d5326abf155053cb416346ab83555eaa82b9b06abb6550e6baf5562f5adea4eeaac272510d21ef3052585f2c2d561e9b0ead83055abb20a950514821742a4616b33c8aac1653dc2081b058c853cc3b361612f8aac2f94f0e6f6e90a91ac1641536169b0f4d853cc15e61ef3047985b2c14560bcb0e958732d2e31b655cd2a854fbacab17ad0bf6bcc53ccab0971045387a5c11ae1d97056b8561534ab17ad39cabcc54101a6fbac52ac2fd43afe0bd70abfa8fe324ab0b3905eba8956173e8254e12ae7095bc4982558ebfafba42f26cf05502a85eb5fe2a097f0ecf875fc161ea4550fb3bb5958d29a455852a82915d0aa08170febb61562fda9855ce12adf83d0ab1d7f4ff082f9c3afec6a50f4282615ef2a9c014e126815614aa1d7f059fb58143a7e0c9f05af82915e7c21e8504c2a8213ef2b1d7f678285fb4167ea084f3cac295416ca1765065b61e57372a1d370567ab654b5499b95d5ca85f9d6729ab958ae4875fc3a5293650ecb6ce562e9e1d7f678285fb4a1d2a084e1cac5fb5384983958fc4b7654173e9d94eecac2e7dfe299d95840ebb6562e1ec594d6cac2954127a16d30ef182c5c1622bee905b28270c4ac5c59585f3820041392ea95059c856142dbec695674a875c42ee2089705d29175c2b160b8b0a7987bcc2dd6081b0b8d82fac3d3622d9365973a563afec625767485e4c2d4e1d77064b879dd4309c6958ebf8539c2eae08d704ef87f7dd309ea958ebfa8a543a6a14e70bab8235c13be1fdf5e428793b452b1d7f7a4aa709412e20ca70fab824dc2b2e1cd7664ac2c459e0abee8fa4ac5b7d812a17e704008272414aa1d7f504ab825412e215710eb887f5c126e08974c308229416caa669493482cdbc12b0bd77892682562b2ea0c4e04ac5b9c39aeb9c4ff8ac2fd56e29bf158a7485354154e17b70f9b856dc2cee08b772b26dc57262a17ed798abac55a62a0cb70f2785ddc2b2e0ba70527b4b13d62b1de904d385fdc181efe14f98ac2b7c161ed984e98ac2ce5062993158f8787b7cd292e3650b3b60c5614aa0a450bf68767c10020a550ebfb045419020a8104488229c11ce08170a8ba7045f18ae48505b287e0c3d0a09850faa8319c3f4e6f1928c6b84541742dc14f08ac75fc9ca2ef04e08ac2c3c15befe15fc62b921418861e430faaa7094c5a20896c70af439417ea17ad450ab70543bd209a70b4b85fdc181e0c8f0ac787ddd384a1511050e822db142b1f650eb38555c17ee1f1f0fcf8797c2c9e9c250a88828743b6ddc15f2728578418221511480ab5054107e16ff77f275057302a1d35047387d5c101e171f0aef85edc143aacc4cc0afbf943e3a08170feb8223c2f3e09df63f2879db202b089106538569c16ce14e7060b8745c2d4e0a1d4e127bf9773ca87e504b88229c3d2e1d57046b820dc2a6e0c9763f2c2875198987e58600829042eb61cdb04ed87d6c15b615db061d876ec158e207968f282fb515ca1e3d0569ab794197a16e30f718245db9c9ade58569bdb942f2615d32cef820043afe0b0f5e4287a048bae5fc97c626e79639c61517049b8263c2cbe) (ReplayFast.packedGroup 6 0xbee905d0a18b42d0a1e8504c28561429aa1f55470a618b6161ecfcd7e1687d9c163e1edf04ef828fd445a1dad05d687eb429beeacd0faf688b7cacac695060e8c37bf85b982d04ff8557c2bfe0b370b8bb10b5cacade2505f6874442a2268ad2ad285b3b885b1dad05d687eb43cfeeacd0bdf660b62b62bfb50e88854457e629c117e08aff85bdd2154f4ea68750d5f9a15ad0ed682eb4127ed54d0f1f6bf37caca5182e7e6c7f7c3ffe1d1144586df3614aa17930bb285dfd8f99a7cdf966b92138f9b0a550ad8857a42afe9bccede6c535590699bcdf31ab3735959a17ad69e68535412fec834e9e6c2c3c15beddcd0acb82e9c149e1f4f72b2acd53bb9b097f05f3875fc3b3ec6a4e6e6c78f43afe0b390ac2bb1d43ed208e90baa82354ef1289cd0b5e87d9c163e1edf4cb285eb5cac989cd8400878f5f59adecd0bf487fa43d4e0a970efb822e4b2c23c38ef66fbb35b59a0ae6f766f1b342b5a1dad05d685eb42fba0c9f0f1f824fde36a8ab4e366fa595359a0c9efd66c7c3c3a7edacd8bd6a6b362fdac680f566c2f3418dab2cce566d6bc540aa154ef966c2fb524a9b2cd8526b5534114a08d504bfa0b33859be5d50fa760b363b3e0adf05f382dfc161e1d7f4ea6aa3343f120ba579f0b93343ffe9d64f266c24f42da6e8cd65ba8578c3bc60acf04e18e0f3d19b9a8d48866a337a69ac0cd5066bcf8417eae635571a8270c159da0cdeebabcc93819b1d7f055282695a6aa0bf55ba6875dc3d6efb551d1b97244f3b1b74d852a824f42da615e90e88b98d42a3a1de305f18fe642a3e1e896bc4a36243daa1f5b0a8385c93a69b1d7f5f7482cdc3ffe0b7705d0a75943a227395065f675362f2617a50fd2afba56a9a0bf55ff06d536b5e2f324eaa6e41d51d1abee905d0b463417ea0b110e888e8dc3bc2175b046d8736c3eb614db056d830ec2bf617fb0edd87bec40f2a84d6c26b39342cee0aa705dbac1339c9b09c9056985875b49a089d064e87f9c2fae1f0f0f6f873fde1321f4eed26c200415be904d06408245c100209c9052a875fd209a0c91054885a44174ec7750ea1b79a56b9216b9055c824643ab2bd8d052a875fc2cf21fa76e3c8319c3d626b95551a87c13b09b09ff051f85c5d6099a84d8efb856dc2abe161d79026c137209a081d7e1a6413610021e3d0569aee34157a0ae30b71878dc2ffe1ccf0abb8794c3a86085b0b2d8796c29e609f30ef9823cc15961f8b2cac6ee3614aa1d7f6cc6b26343e6e772905bb8750dbcd2b5c90b5c82ae412321d5956c6831157b1b09d121c4ba4342c2a5410d6c6c29543afe1679055b82c643a3295f51a0c85adc136e1f850f58856543e09d98d840085a04166e926925d372636fcd20b0f7bfcb50d43efdd18d856fa06342a220b7f6eba854fb031b0b7f7e08a7044161ece8d0b67aff842a9dce8db9ca854fb1d1b17937abab8dd417ea0be7634685dfd96e9c68d85bf82b7c161ee10d4c86a6a3618020a55049e85b4c2cc61d7f0af18778c17c615bd05de87f4c14660acf05b28291413860b11319d95a547d2298e17092af9842ada0c3b051d821e43f7217530fad8536c2baa1fd50e9d855ec17f61507042385d1c178e153b04bd877ec120e1f8705a38771d4e1a09d11ada832c42b4215d90f46879e414c6461b0f7c69c36180215c90b31873743afe16790551b8c341482950d0be082b442e4a1dcd1aac87623c61b0c010ae48598c39ba1d7f0ec0832c42b4215d90aac8298c178a1ead0404858a429b9950d8600829047d721d390be097f1c190a172d0f4666437cbaa174ef486c75fc14223a370ef085d6c3eb60c3b3c5d64436fcd2fb54f086c295416728c0d0f1a820d4188a1f855e7aab03414ee1dd77d0682fb5eff288690f798272c2f96162f46ba82ebbf41b9d350ebf82e84746e175b04ed87d6c2bb60c27056382075b81afc0d3cec8d8857c0ab2f4fe06c24f48f0a16d2ee06c75fc3f0666e92f346b0361392940d05696303613920ad3319dbe035281b089d064e85f5c2cee081d784c7e03739eabcf50bbf875fdf6aa0ba105088e8dc3bc2175b046d8736c13b61f5b0a6d82b6c2bb60c3b0f3d857ec2e0e16c70ebd85fec138e1f270a9382b1c79923621437a82fb4161a088d5cfaa6dd43afe1679053b8775deff288690f798292c139617cb0b5582fac3d36162f052a85b4c3afe8f99053cb416429de0baf1a9ea97d32beb17590fac8b7a34beb15950a9a83214122a7c3adcfac75fd83ea1679053b8775deff2162f060fa2e6414aa1d7f05d78d4f54de9c1f5852a824f42da61d7f04e8901542c2a4e8921c4854d4cdc2087d0f1c855cc3ce61782d37adae55546a686ac37ac75fcf3b2be050eeb90154990a5e69597a826dc890e1eb6d97ae21a43de609cb0be5a0bd526aa14eec17ac573cc50e09cede7ac56dc103af204ce7ac29542aca1665787a8255c2cbe3e0b0adb827bc12def205065585aac17da14f30f79b88d410361ccb05d088b64ce09f0f58bbf875fc3bae4a7b116cbfdd417dadf7540c27fdd63afee2356fbac2844746e1de10bad87d6c18761e7b0afd90154183e162f4102853bb8eeb0a55062287e143f4edc79063366dd613a243c13063b47a396eb0a55061a827a42dd2fb550508930ebc6eb0b7f6eba874fc3f6e0c9f0507a75d3baeb17ad7f8a675d7072a17ad05afb4d55e7c18d75c9aab7553eaeb0a550fc4857a42eca0b7f05f3824f42da6b4754e3a874442a3ae6350af18778c126e098f0b2f87f7cd686ca355f3a87e0c1386ae7505676f9d61802e1350ac687ed453ddae75852a875fd54ea0c3b0b1d87d6c15b609bb055d8289c90b249f10fa98547c2dde1e3523a36a9d75512f6d9754482cbc3ea60a6f06138789da5121f5b0aed8547c13761ebb242c671d718eaec758587b4d55acaa0b5ec63ac2c3c3b3eb884da3ac272415a6089d064e85f5c3e1e1edf057fb98d43a7e17ad061e9a524ec42f8c50fa782fb42a229254c83ac5da43ed208e90a7485d5412fedfb4dfdae7ed58dc9dfb58ecfbbed33f6b)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0xbf156eba82c3d095a1fe70beb820dc3dbe0aff0e9f8c8442ceee5d505f5b75943e9d84ad84e4ba2b418520aa7040eb1653d15bef2d445682c7d3e5988adef968255c2cbe15b7064fb9754149e44cd05d2853cc19563e0aef96e0e5414ed9f2dc1ca82edbde5b1d57041ba0e54192d8f2d8600857243f12ae2d04b887dc411e21d29045387a5c3aae08d7041b874ddb79a0a550ebf857a58a5a15ad05d685eb43dae0ad70e88afba42eca151d0464822ec2d761ebb0fad87b6c2bb61f4704938261c3c4e6ba2e296c2955cacafe2d0b9b85d95225ab12d056bbc4b41672e654f896e9f343b2db12d8a8ea49551869912d85d0874442a220ad7261a8765bfc5b17935f74b09543a220c1d056b6b8b76f9a) (ReplayFast.packedGroup 1 0x2e7c2e1e17e70b6f82dfd1e5af2ad0ac285355b79add75041b82bfd859a1d3ef956ff2b43b5a0bad0fd682f5c2afe16bf756687efbf95b))))))

private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check : (ReplayFast.runProg 8 (ReplayFast.evenMask 8) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = neg 32 ||| pos 42 ||| neg 43 ||| neg 48 ||| pos 53 ||| neg 56 ||| neg 62 ||| pos 64 ||| neg 72 ||| pos 106 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 32 ||| pos 42 ||| neg 43 ||| neg 48 ||| pos 53 ||| neg 56 ||| neg 62 ||| pos 64 ||| neg 72 ||| pos 106) :=
  ReplayFast.finish_target 8 8 (ReplayFast.good4_fromStore2 (Replay.init h0)) pr check

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  C5SharedInput.rootMap_claims (Replay.init (Packed34Bank.Shared0.bankLink m sz extraU0 extraU1)) _

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 32 ||| pos 42 ||| neg 43 ||| neg 48 ||| pos 53 ||| neg 56 ||| neg 62 ||| pos 64 ||| neg 72 ||| pos 106)) (b32 : f 32 = true) (b42 : f 42 = false) (b43 : f 43 = true) (b48 : f 48 = true) (b53 : f 53 = false) (b56 : f 56 = true) (b62 : f 62 = true) (b64 : f 64 = false) (b72 : f 72 = true) (b106 : f 106 = false) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [65, 84, 87, 97, 106, 113, 125, 128, 145, 212] := by
    by_contra hno
    have : (neg 32 ||| pos 42 ||| neg 43 ||| neg 48 ||| pos 53 ||| neg 56 ||| neg 62 ||| pos 64 ||| neg 72 ||| pos 106).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 65 : Nat) ||| 2 ^ 84 ||| 2 ^ 87 ||| 2 ^ 97 ||| 2 ^ 106 ||| 2 ^ 113 ||| 2 ^ 125 ||| 2 ^ 128 ||| 2 ^ 145 ||| 2 ^ 212).testBit k = false
      have h65 : (2 ^ 65 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h84 : (2 ^ 84 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h87 : (2 ^ 87 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h97 : (2 ^ 97 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h106 : (2 ^ 106 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h113 : (2 ^ 113 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h125 : (2 ^ 125 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h128 : (2 ^ 128 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h145 : (2 ^ 145 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h212 : (2 ^ 212 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h65, h84, h87, h97, h106, h113, h125, h128, h145, h212]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 84/2=42 by decide, show 84%2=0 by decide] at ek; simp [b42] at ek
  · rw [show 87/2=43 by decide, show 87%2=1 by decide] at ek; simp [b43] at ek
  · rw [show 97/2=48 by decide, show 97%2=1 by decide] at ek; simp [b48] at ek
  · rw [show 106/2=53 by decide, show 106%2=0 by decide] at ek; simp [b53] at ek
  · rw [show 113/2=56 by decide, show 113%2=1 by decide] at ek; simp [b56] at ek
  · rw [show 125/2=62 by decide, show 125%2=1 by decide] at ek; simp [b62] at ek
  · rw [show 128/2=64 by decide, show 128%2=0 by decide] at ek; simp [b64] at ek
  · rw [show 145/2=72 by decide, show 145%2=1 by decide] at ek; simp [b72] at ek
  · rw [show 212/2=106 by decide, show 212%2=0 by decide] at ek; simp [b106] at ek

end Packed34Bank.L0Data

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
theorem Packed34Bank.L0Proof : Packed34Bank.R0.H1 := by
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
  have extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48) := by
    apply CertH5.posOk
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (48 : Nat) = CertH5.slot 47 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := u1.mpr trivial
    exact ⟨i, (coord (q i) 47 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p, hs]⟩
  have result := Packed34Bank.L0Data.last (CertH5.Sinz.extAssign p w) (Packed34Bank.L0Data.link m sz extraU0 extraU1)
  have b32 : CertH5.Sinz.extAssign p w 32 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (32 : Nat) = CertH5.slot 31 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b42 : CertH5.Sinz.extAssign p w 42 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (42 : Nat) = CertH5.slot 41 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (41, true, false) (by decide)).mp ⟨i, (coord (q i) 41 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b43 : CertH5.Sinz.extAssign p w 43 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (43 : Nat) = CertH5.slot 42 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (42, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 42 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b48 : CertH5.Sinz.extAssign p w 48 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (48 : Nat) = CertH5.slot 47 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (47, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 47 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b53 : CertH5.Sinz.extAssign p w 53 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (53 : Nat) = CertH5.slot 52 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (52, true, false) (by decide)).mp ⟨i, (coord (q i) 52 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b56 : CertH5.Sinz.extAssign p w 56 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (56 : Nat) = CertH5.slot 55 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (55, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 55 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b62 : CertH5.Sinz.extAssign p w 62 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (62 : Nat) = CertH5.slot 61 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (61, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 61 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b64 : CertH5.Sinz.extAssign p w 64 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (64 : Nat) = CertH5.slot 63 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (63, true, false) (by decide)).mp ⟨i, (coord (q i) 63 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b72 : CertH5.Sinz.extAssign p w 72 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (72 : Nat) = CertH5.slot 7 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (7, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 7 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b106 : CertH5.Sinz.extAssign p w 106 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (106 : Nat) = CertH5.slot 41 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (41, false, false) (by decide)).mp ⟨i, (coord (q i) 41 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  exact Packed34Bank.L0Data.block (CertH5.Sinz.extAssign p w) result b32 b42 b43 b48 b53 b56 b62 b64 b72 b106


namespace Packed34Bank.L1Data
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def s0 : Replay.Store :=
  C5SharedInput.rootMap (Replay.get Packed34Bank.Shared0.bank) (C5SharedInput.unpackIndex 32 0x1cf02cf43a781a7b049e009e838f018f70d1e051e808f070f60c3c07dd0eee0ceef00ee0f6e83b701b761adc0add016e066ee04dc18dd006e0faec36b816ba035c1d5df06ae02ae8657005760e5c065d0d2e052ee025c0c5d022e002ec3f381f3a079c1b9de199c099d0f4e074ec1938093a0f1c1b1dc16381a3a051c0e1d868702874043be1c1c1fed05f60ef6c1bd813da01ec0eedc15d819da04ec18ed823b003b40ed836dbc16d806da1d6c0d6d815b065b43cd81cdb819b069b414d804db0e36043687eb03eb7c0f58175a03ac1dad836b016b43d580d5b82ab072b41958095b04560f9682cb074b7834b014b41258025b0f160716828b070b702160fe683f301f360bcc03cd0ee6fc1b980b9a19cc09cd87b301b343598159b80b30733401983e9b03a60da682d300d3787530153412983c9b01260e268113001370fc607c687ff03ff607fc1bfd05fe01fef877f037f40bf833fb04fe00fe87bf03bf7037e0d7e82bf00bf61cfc0cfd03c60dc6f0ec606c68663006361e8c0e8d03460d46e048c188d00460f86c1e18361a030df0e8602868643004360e0c060d05060e06e0c0c040d04060006c09f831fa0ff407f5e1bf40bf5047e01fac3be81bea19f409f5c03e83dea0ef400fd80bd033d409e831ebe08f41f7507ba01bac1ae832ea09741e75c1ce80cea1a741f7d829d071d408e830ebc3f68076a1db40db5816d066d41368036b87ad01ad43568156b015a0e5a832d7f025a0c5a822d002d61f340f35039a0d9ae03340d35029a0c9ac1268026a1e340e35e0a3402350e1a041ac00681efa1dd419d5c13a803aa0ed406d586b502b5405a839abe0cd418d5046a006ac3ea81eaa1b54077dc06a83aaa055419558255005543ca834abc14a804aa1c540c558215001543f281f2b81e506e541728072b0eca06ca86657c1328032a1e94069582a500a543928192b812506df416f8312b004a0f8a83c501c5786c500c543a281a2b028a0c8a8245004570f0a070a80df068561d7c0a15010a0e0af83050105410281fcb06be03f286f902f9701f20ef281790679609e401e50f720772f03720d7280b9073960ce404e50c720472e00e41f6507b203b2c36c816ca0365f87590159432c812cb00b20f328399019970d3205328099071960c64086500320fd2f03d20dd282e900e961da40da502d20cd2e09a401a50f520752c05480afa0ca418a5f079201928749034960524192504920092e1e240e2507e203e2c3788178a03c41dc5e0dc405c504e20762c0d88358a02c41cc5c1988098a18c408c583d1065f40e8be097c1b4505a201a2c3288128a01441e45c1c880c8a1a4402458711031141088008bc07083b0a0d8405858661026141d080d0b82a100a1402f8090b0c420442802107c17c1e08160a0304050586410241402083c0b8381018143408380b0402000287fe03fe781fe06fe417f007f30efc06fc817e067e704fc00fc87be03be606f81af9057cff0e7c067c813e02de603780d7902bc0cbce097801790f3c073cc0cf034f202781c79e08780bb901dc0edcc1b700b7219b809b9c03703d7202b81cb9832e022e401701e73e1b380b39019c0e9cc1a700a7219380939c1c70147202381c39830e079f40fb037b3c17b007b21dd80dd981760676413b003b387b600b6439b019b3026c0c6c83d67c16b006b21d580d5981560656412b01cfb83960196434b014b3012c0e2c8116019f78216001643f301f3303cc0d3e8366016670ccc04cc806601a6600981f19078c038cf86c602c6406303a33028c0c8c824607867053e060c810602066027c00190ff407f4f03f40df482fa077a60de805e90cf404f4e01e80ee90e3e0d74c19d009d208e9f803a03da40ed036d305b401b4875a015a7063e04b4805a039a602681c6906340034f023e03d486ea02ea603a81da906d402d4e09a801a907540354c3550155202a81ca9f06540254862a022a60f2807290d940594e0328052904940094c3c501c5206281a29e0228042904140014c0f9037921dc80dc9c0b9013921ec80ec981b202b240593e04c818c904640064c3e901e9207481b49c16903a920d4805498252005243c901c93c0c9034920a480249871203124109030fb87e203e240f10171301c40ec4836201627c3310131201880e89821f06a2415101913801f062243f7811130e8406848142064278242078240c103413050406048202000270ff807f881fc06fc60bf003f102f8fe1af002f10e7807dec19e00f7a04f008f1c01e03ee207701b7182dc06ef41ae012e3c02e01ce206701a71829c009c438e030e383ec01ec43760176301d805de836c066c7c156005621cb00cb1812c062c41160077b802c03cc40e60366301980e98864c038c7828c008c43860186302180418800c07f4707e80ede86f402f4603d01dd106e8f817407b441da00da30d68016881340234700680fa883d401d461b500b5106de02def06a802a886540254601501e5107280328e1a500c5102280428c00a01f2207901b91f05c80cc8866f026f601bc1e9107480348e1a900a9101480e48c192036220b100311e1d100d110f5e075ec12203c2206bc0a11c042038220c1004118204000443fc3f0d5e07f081f802f8603e01de106f00cf0e09e001e10f70055ec0dc015c202e01ce1e08e000e10fb007b0c0ec032c209600161c0578397a04600861801807e840f401743e0cbc03a1025e0ed0c31781b4205a009a1c034039420ca004a186280228411780e43c3640164203201d218348064843c401c43818806884384000430fe007e080f07c3b801b820ec006c1802f07304198009838230003043e783e8307a00da082d003cf780d0075041a80328304a0072081900690701200e2083100110608401f8107c003c0f80e0076040b0033030740034086a002a0701400e408320012061880088107800580f01800e80834001406190009010f000700e06000a0101000e00c080010020001ff).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xf3d055c842841f8d1795850d8316c15ba09cd06d145656157a0bd28ccac26341166096a8f4ac377414360e1b045982acc1e3608eb049e8230c1a991715855c832e413b21fa08e8ac790416060f1b0459836ac1ed60cb50526448561076093b079d830ec1a7608bb065382e9c144e1ee48ef2c79041fda19e5878d8478413b91ee585ee8294c26c21261050983f8c10a60f3d07b182d4a2ecb0a0105ee8294c10c60c63067782e4c194e0aa7061d82cec107609070c32c6ec414811065852083e641e7917a5861d8329a374b0995064282a1418dd15a587eb8344412ad11a5868d836cc12b613588d52c35241bba0add064e82f241e16088b0645822cc156609b304cd8316c1dd60c9b06d187904197a0f8d04c182df41059102586ee82bac1e361799041644f1615820cb48ee2c32d41c9915c586ee8240c1e06093d078d822cc14360c5b09ac8328c210910c582008274421320f8105b082ac23a8b0ed30cfc4551608020ab10594836241a820de08d22c377412d60aeb078d83a34127a0b7d051645e1614120fa88dc2c2b7418ba09cd06a683dac11d60ceb045982acc1b660f0b06cd83f6c24b1108586ee83c0c127a0f1b045983dac113a09dd057a8781615ba09cd0526468161a920f0b044e82b7418ba09cd05e48293412520ceb05e9857e61b660fda8cfcc2e7415b911f98200835241bba0a1b070d8246c1a3608b30559826cc1b660f330785825ac15d60f1b05ed82e6c1de6095b07468790419621f9904a08208c19460f8104c183884157a0c2d062e82f2433d2092905e944ae608020ddd048183c0c127a0f1b074d822cc1f6608f305d9822c4196209410b1cc31841f011a3986ee8208c1946093d075e8227416991fd9844e82b722fb30d4906ee83174139a0bc90645826cc1936093d075e8227414991cd986a48756418ba0bc9078585d6611660c5b09acc2b0c1b451d59856e83134109a0da3071684ba418b51a5986f2821e224b30d4905e4867a417ca1a9904ee47e663c320ddc8bccc2df412791b99820083ccc12d60aeb07c083a341c420b9d061646a661bba0ca305e98224c157a0982884cc10041a9209d105e887d2226330fcd0e8cc2a7415b91519871182e741c591119885082a1a3c330a2d06d182df4197a093c8e0cc27cc1f660d5b080cc377417460fa30411862a227d30d4904ee838a4149119e986a483c2c3dd30a9d05e445ba613da1da88d74c79a4156112e9845982baa39d30e850662453a614020b49072382d1c18760b3b041d829ec10f611210520445a62d620f328f34c308411611669820083ccc1f0212b10610842a230d30c8d04a482d1c1676087a8dd4c5ac4341113a98769827723b530b9d076e456a614360d1b0459836cc1e36095b0a1444aa62bc204008e54c5804193514a98611862a61e86093c8854c22c41ab60fb304f946ca610ba0edc8994c100410c20d6107c0464a63c420a408894c30ec198d1e298200825841f420f808914c23a419d208288a14c7904256118298643838ec140d1fc985be835f416d91bc9850d822cc1e361dd10ca446726189211c984d98242a3d930d1b0b64c36cc12b612b08964c280415720cb906cc8376414811f4985e4826441f011b498fd88265226930a01070883f841481194986ee8246c1a3609b306d98392c12b61d888a24c377415e609f304d983ecc1c960d5b0ec4c2ce41e720fa305d182bf4177a093c8d44c27cc321112898200835241e360c9b074d822cc13660fb304798322c17661909865882ac41b220f910c684682608020ddd079983c6c25620e5b04d98392c1e720b39050c838641f020b59049e47bc614360d1b0459836cc1e36095b0c78c7744256110f186f887dc613da0c488bb8c26d414811b7186a48316c14b608b3055983c2c131615b105e48294416511c718500826541b820bc10fd8c2de411aa0d788dd8c3a64157113b1863a83fd23b63089d04ee456c61a92096906b482f223d630f0b0b58c22cc18b612b1876183e8a39630aed04ee452c619ca041904aa822ac155608b304d983c6c1c961dd1049c444c613261351072d458c61a9208cb0455821e412aa09b9068a83d2c17920db3054544f46116608aa8ee8c37741a0618108ce8c2acc11d511d1850d8386c11660ab304b5823ac131a0d4c8c68c2f2415a20f808fa8c47841e351751850d87b841a35135184d982b6a3aa30ae30429455461b660d1a8ca8c26cc12351151842e82f223ca30c8d0b28c30ec1c8d1a518724836841f760c3b065d4614614a61261042983e4c1ec6041305a94764608020ddd06ac82564127a0f810d48c3a6c25230fb305d9472461a760ba709304624617ba0f3b0988822ec144e0f3c8988c294c1076093b09b0830ec1a760413065382e9c16a60f630429460461106093c8808c2d241c920949058482dc410511de184598316a2bc30a6107b083e0223c308b3050d47b8611660db3078d8256c2c411ce185cc8366431c30f3d07ec829023ec30eab07d1836cc12b51361841d824ec18760d3b065382e9c2cc3126107c94698610a6126184ca8294c16660d3305a94418618b60fa28fd0c280417ba0e9904cc87686148215a1879e866861e7608bb051347a8618760fc68b50c24f4354308b3078d44a861f72087904e18254231430407065c44286187604068f90c22cc19b5172185a48265414f60a87041482a54080911218724878861a1208288b10c4d041bb91a2187ec83cf224430bdd052183e0c1e791821820083774081a0ff50ce0833f41f0208b5049e467061bba0f3305d9822cc1f660c6b062d83a6c1fea0ba307d1833f41b7a093c89a0c2e8c1f4608230461824f222830ed9065c479061bba0e030581824f224830d49062983874123a0adc8820c3774127a0afd069c82ce41c4a0c988ac0c3524157e0f9f05e447a0617ba084306c183cf225030b2d04e183e8a29030c4305c183cf221030b3b048347c0617ba083b079d830ec11760407051382ae418860f3c8b00c26cc19151a018200835241e660f0b07c0820fc1791) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xc3b045d8269c1d4e1a608bcdc4ca419611b9b8b4d867e227370e47065383e9c1e1a1261047683e4a2d370ddd070d8246c1a360b1b0559826cc1b660fb304b9823ac17b60a7307798256c13561ecb0a158368c2f961c6b044183af4149a0b4d05468373423aa0be506f2853ac08020e510d19832c41e020de08a75c2e44106d18eb87a3843ae11760d068fb5c34441ead176b87ca84daa36d719d1052d44dae31560ab3047582f6c28560b7f06ee8565433f21c6b86ee8286c1a3608b306d983c6c12b6192a89d5c5aac149a08eb05598386c24821a8a8b55c2a3424960e1b055982f6c17a518ab870d867e221570ddd07b5823ac11660ab3078d8296c3257093d04118368a3c570fa30b15c256c1b660d1b0cfc470ae1d8a08a48a15c10041bba0c35071a829322f970d490629829941cca09548ae5c1004149a0ac106a647b2e08020d490588832441a991ccb844182acc14b60fa28865c2f4419611f4b8709862422e971e0506d146d2e132a0c8509f94752e14020a1105f082902229708b30561841822c9708e107c04692e25520f388925c10042b8a1a8b0ee88220c1e3608b306d583dac36260ca3044e85e543c0a13c506a646a2e3d6608230651868cc3e161a0b069b47c2e08021e41078d822cc1ed6089d0dc285e543c0a0ac10e8a4682e1bba0d130dd983af4157a1f13045983dac113a1e0489f9c2b6419711df385ee820ec1e761361061d822ec080e0a27065c853ce1ffa0f3c8c79c2f7414f6097b05bd830ec1a7608bb06538309c1f4e14928f39c1004132a0bc50552824bc1a2a0ef1056283ea41a420f588dd9c3774127a0983078d822cc133511b384f683b723d67089d056e83174262512b384ca82a1411ad14b3855c860a41cf110b3820386bd4120d173385ee8294c10c6176507f782e4c1db20aa70840832e23467040106a48377410460ca309298286c1c360d1b045982acc1b660f3307858362c1e3608eb05ed83bcc12b6093d0d1c82274172210990428847541f020cb105e485f641b2a0a2107d44494e1bba1593049e83af4157a1f13045983dac18b6089d08864564e1e360c9b0459826cc191612630c0687f62392709ed04874524e1e7a1261050983e4a3e271a05044e86e1236271759078d44c4e173a1aa48e89c79043ba2086e8c89c784c12fe12e28f09c2d2414a60d6505b283d9413ae10e3059784f8c34da09d90be644f8e1b860999055c860a412f111e385e98503414b516e386298316c2b9912e38bd18638c106d14e3850983cf231c70aaf0871c7744339a0f1b064d83a6c116609b307d9823cc19160bb30f664698e23f208b08931c418c1a911c6385a98498417c60f928831c2f4426320bc88bd1c280411460e5d061c820dc28fa1983078d8226c19360e9b045982acc13660fb30639823cc1d160a1b062d83bac19160b6b05d983a343a860fc30651861b41ea6188d04ec83b6434da171506e18101c140e0e07061d838ec1a76083b046382b1c138e0a4106c682ab41ea20bb504664750e08020d490629842741b460ed304e982b7413ba1de5062e82f243eda0cb10458828b41c42094106f04660e1bba0c530f2086db41f7e1303049e82df4285a096b057583a34173a082c8981c100414020d4905a4826541bba08bd065e869b41b4609d9062d8256c1ab60cb90459836cc1f660407079983c2c1a3609f3061d863d4366a083b05e88274421320ced05e483e0415620c290720878a410520a4107c7823d411d212cc8a3ec344c36da109d0b66822cc1e660f0b06ee82f7414a60f530b9e83f74117a166d0d36837f41a460cb90c1682d4a2e7b04010500835241692099506ee82f7414a608a3072e824f4348a0e7d05e88274434da0bc907c08370c13320c29072082ae43e02082905208101c140e0e07048382a541db20c3b071d834ec1676188d0b90832ec118e0d2704d382b1c178e0c4704e382a9c1e460a3306c6849841f260d93043e826741e9a0ccd0556829e4141a0fd5043483682213b0d4906ee8314c1e36089b064d83a6c11660ab304d983ecc18e608f307458286c13360c5b07758322c16d60bb306d183a34197a0ed304e98260c15ba09dd05be83174145a0bc90fb6c2744213215448db6c3f0c1046166d078d822cc1336168d04c1459b63d1a0ddc8d36c2f741e7a1c55082683f1a30db0a01078d822cc1bb60f530c46827641db217150e2a87e84080e0a0706e183ad418760e3b041d8231c190e0ac70713829041b1a0a7d07a88333414c60f79078e8239417a5142d845986b32305b0407061d8269a3f9b10c5095c45f3619721119020244f361e060903049e457361da60da28ce6c7744352213288f66c6134196116cd862986b3614361ccc8966c342434a11ccd862d875141b4518cd876e8277418ba19e88ba6c2d4c1fc60f9289a6c2f7414f6097b0fea830ec1a760407061382ae4197209990d104613621320ab08826c30ec1db218a08bc6c388c17460c5b0459825ac15d60e8d0a8c47a36127a168d87a9822f4311a0ed904ec87152311b09950529832e4080e0c3b05438269c140a190d874a82d4a221b0ddd0bca8368c149a0823075e824f2281b0ab305ed4603611e60f6b050d822c410a21cd904118328c2fb119f58b8a83cc4080e0c3b055d46bd618760b3b04d382a9c2cc118f582008352418b60a5b072d8256c1ab608b30559826cc1b660fb3079983c2c12d60aeb04b982f6c14e60b9b068d827cc1d1a0cb10458878a412820b5106f083d241c420a2d041184962216b0c5b045986e622e6b089d0cfc46cd61dba0c5d0c9a474d61c760c8707bc464d618b618d50f1ac22cc33d1163584f883ea412da0d1506f1450d617920c5d076e440d613e20fa88feac280414f6097b061d834ec080e093b0c32447561bba0f430aca83e8a35ab089d0c6a44b562b620edc8e6ac230c32a914d5856183e8a31ab0c5b04ad822cc1b660f0b068d856c413b915558bd2829ea32ab0f0307d1445561caa15b1092a82e8a34ab08b30505449563bc20f0a8e2ac2f743f42) (ReplayFast.packedGroup 6 0xaf3048d82b74554209f906588355a55430b9d04914ca861da60c529150c26cc19353ca1862486bfc1db934a194908257408020d4906ee867a4113a0b15068a826a415520e8d07568e4841fba0cd90450830b46f8139218eff837725243040106a482b7417520bc90b6d83e041d820cc105944c88608020ab10658833046501342182008352413620db105c482cda40430e49080882224148137c186a48225417523b41075683bb41bc60f6c96e0c35241bba0c53049e86f241e860fa3062d8256c11660db3078583aac12aa0dd305f28454415b934c1862982aac1cb609551860c274c1f4520c1820082fcc145627009ba0c106419ca08449da0c35244502334185d483b7246830a0105a483f1c184e0a27061d834ec11760fbb04bd83cec12920e490784832247b0208289120c77ec1db93c4185ee83eec18f60c3b045d83f1c134e0ea7093083e4c30a20e13079e4ee0612920e4906448b6047b030b7105204b60614020b4907848322410520a41053d82dec31e60c3b045d836d427352a818ebd83cf265030d2107c048a061436091b068d822cc13660db307cd8392c12b60b3905d183be4124527018422831141d8209709980c10041a92117b0658836a415a20add07c08286c11660f329f00c35241d5609ab06d983ecc1de60b1b06588f0061b520adc9600c217415b9340187308592a480308f3062d832c41f9a0ba29000c100416820f188bffc30ec160d1bff879083e0227ff08b30785477fe127a0efd04fe83db223ff13cd06ee47bfe109216ff84ee86bfe32a2090a897fc10041a920ddd09ef8332415920c9d0b1f82e041a020881041e85cd41c36091b068d82acc13660db305f28262c175608eb05ad82f6c14e6090b04ad82f4c1f461d3f051783fb41e4a0a830641832d4169a0a2904288278414911d3f8689878fc1652085106ab478fe14e20b628b1fc577c1bba1735096d871ac2ea20ebd055e8220c17ca13aa89efc775c33be15df8ec385ba233bf0d4906ee8314c3abe0e1d058e8273c24821751070d871ac15660ebd0475829323abf040106a48377418a61aaf0774827a41bd208e704a7834041102083d051e85cd414360e1b048d8346c163608b30559826cc1b660fb30729822741e160d8b04f583fac1eb6097305f98332c175608eb05ed829cc12160e4b05cd83bcc12b609ab08d282f2434b20fa3062e876bc2cde0a2f07f683c941906136f05e98365413e20c4907d482f4413c1136f86a48314c15a6096304aa835c42d5d166f86898260c17da17af0bad835341b9a0ead0b1a45ebe15c20ef5072882d323b5f0d25071c83a0c19c20e510fad45abe155208488d57c352418a617b70632829941cca0965050b83edc169e0d9f052f8257c16be1e77046f840bc1a5e0d250f0386a84240d102f8ae78309412aa09ab07d982c6c2dd115cf844f84b3c299e0f1b04598286c2dd112cf850185d442dd114cf8fa783bbc1c461e4e8fa7c2654192a0c85056c87a3c1f3e0bed0e278793e1b46095b06d98346c2dd11c4f86ee8208c127a0f030e6a83cd42ea20e5b076e826cc179a0e6b06fa47a3e14020b4904ca8377417ba16e9070d8346c16361c6b0ba882acc1b660fb3045e826f41996095b04d5821e41b4617cb053783f0c124a0e1f054c83f94117204070703830ec1a76083b054383e1c1f8e09a7062385bec140a0f3d093083f541c260c6906e282a8433e91e77879282554240e0eab0459836cc1e36095b0f2083e8a2f6f0d4906ee848dc25b61735050d8386c38d61751045982acc1fba0ebd055e8220c113a0f0b06c5823ac275611a505e4829341b2a17d906e6840d2246f040106a482c44192216e906ee871ac1fba089d0f4a4775e0802099505e284d5c15020e81086b82b9c1f4a0857087d84d9a21af089d0f65823ac399610aa89abc265421ce16e70903822cc1e160d8b0425824ac1e360f5b0ecb87a5c129e089f0f03832941a5d1d9784ca8273c1d3e0aa50ed347a5e1a92099505e4831742e6a0e1b068d82acc1b660bdb04ad83e8c1b460e2305118208c113a1417072782a94194a1d5a8a0bc265438d61e410ee8847541bc60ee50cf383e943ce519e784ca8744c1d4a0f1e8b73c2654193e1d870ed882a941fda0b3e8873c471c3ace0b3f0ec384d9e1fda1db08eb3c481c11660f3307858362c10960dcb049583c6c284e11070ed386a9c11be17cb0f2087d823b4f0d4906298387413fe12410ef285d42354f0d4905e4831741a2a0ef107d4830c41062173506ee82c6c38d60fb307ee826ac1eb20955046283b941d0914278200835241bba09e905f48253c139e0bc9068a83bc4118911c786a4826541f4a0da50f238253c139e0a4f090385cd411660b1b078583ecc1dca0bc904d58696a3c8f1e8702008267c16020c810ec38227428560add07b58317411661a008ec3c386c1566089d0475850aa3d0f0ddd0903822cc1e6611070697838bc2e6a12db0e3585d44113a0ee506b183af42755110789548681a3c0f17cb0ee887d82340f1bc90b9a4481e143617348e03c2804132a0bdd064282ae4197209d9076c841923bf70a1b0d3d825b233f70b8707c383614138916fb85008244408220a408e7dc227430f514fb85a4848a4132910fb8e3582c0c2ea1177b85ce83bb41db9137b820e832fa3af70a53075383e9c38c5117b85c882ac23cf708bb051387a0234f708b307f5449ee1f8a0ce504aa451ee15da1da88c3dc436c3d76142b047582acc1c360a5b04ee83e8c13ea16ba8f5dc2b3c367516bb820083774186a0a350a15823ac15660a6b057682fd236770b7f0b15837741f461cd50aed8240c2d41163b8a4082f7234770401062d8356c11660fb30799827cc1f0209d1065844f6e1de61551056e4576e1ed60a1b0ba582bd413b916db84ac83964112912db8f2d83c0c29b717510b9a4636e22821714886dc2b3c32b51f5b865a82d322eb70d4907a48432c1ca11d5b851782a0c109d195b8f1585dac2cb51e5b8e3585cd22cb70b7f0dcd4696e1a2a0954892dc3eec18f6))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8529bdcca6e417aa14fb053d825ec16f60c3b069d822ec194e0c271cec4a6e66c72126115ec890e417ba0fbb0653880e410a6097b05bd8338c11c60d3b045d8309c550128b9849d8724457b120b984298555429f52f39850082f7410de0bff062b837fc19be0f1f0a7d829ec12f60c3b069d8101c12760c2710ec4b8e677020a009b1cc269c174e0fa7061d834ec11760fbb049d82dec40712439861d829ec1f8e2ed9101cc280416920e4904a4823c41ee2192895ecc2f7410760f3b061d822ec194e0a271cecccd2410a529d98ad287dac195d21d9855c8738419712ed9863d822ec769126d9878d8326c116609b3050d8322c25a92cd987b4820da69b30ddd065e826f410f128d98200835241bba2869054182c0c1c060c83190c825a41ad20b6907b48215414aa3e9905e483c2c11160c8b045982acc13660e7305c58232c1ed60ddb02058106c19362599049e828d4126a0b0106408f66416ba0ec305e9850ac12c631189eccc39b46f5209e304844966608020ddd0774837a41a0212a09f4cc10041a92098106c0826c41b620bb107d8824041e0215a90f2083c6c113608b30559839cc171608cb06158376c10d6041b1f0c825b411ba0b13062283b0c113a3119844c8254418f13e1985ce82d7412ea0d6d076182c4c17a5321982008352418a63f6904c08360413620db105d883ec412020f010ad4879041dba09dd0bbd83c6c11360f9d045982acc171608cb0615822ac18b6086b020d8216c1d860de50669825d41b460d6d049183c4c12aa0c45067c8226447513f6982008377446d20bdf1cb483ba41bd223a891b4c232c199608b305598386c44d1396986a483774127a15a9064d83b7413ba09b3042e8322c3dd13269876182f4a44d30edd042e891a258d309e507c883ee248d319e904ee4e1a634aa0f1a9434c2ddc67522069985484ac27f5308fd067e835b26f53040106ee828d4126a0a6c99d4c7ac42b6123a98761869627b530b67020e8215a6b530b37020e8103a73530d4906ee82174179219e905f283b0c23aa0da304be824f265531fc906ee48aa610460e7504164b2a6080213290820834e451530cc105584c2a6625218d49054c377418a60fa305d183b4c1e8608d304ee824f4123608fd04d98a4a24a530ac30d6a83e8a52530adb06494c4a618b6095b0459836cc1a360edd042e867a2545335c904ee863541436091b05d1822cc13660f1b07358bd224053137b05474ff260802040907d482c8416d93bc982008352413220a2907c0824841f1135c99c5883b741436091b068d822cc13660db3078d839ac12b62f4905d14cb2640e20d1b06d98256c65420fa29264c10041a920991051483e041be20f8897a4c4ec430413749867e823f414d93b4985ee8496c669308e306718aa027a9308b3078582f226a930da906584952608020a1b048d8346c116609b306d983ccc12160ef30524843c415623c49846083e0258930c7d0a794d1262562244982008352418b60d5b045983ecc1e660f0b0d4449e2616c216389dc4c3e8c36d6094c99c4c10041a9219cd0bcd82ac422f608510c684a6261a920da906e88e4c415b92e8985588da261e3608b304794ea2617920dd305d48255245130ddd056f856043952093c9244c2f7414a60a8704d38319c24c20b5305918fc44140a0ffd04994cc2618b60e5b0459826cc1e660e4b1c84c3ce464420b389884c265419aa09d50a7d8bcc41ef1260986ee83ccc176608b307d98312c1d360939057e824f270130b3106848dcc26013040106a4828a41ce20ab107c0824c419412bf186ee8312c18b60b39057e82e8a6be30c5307298354c66e20fa3062d8296c1cb608b30559826cc1e660f0b042582cac12d60aeb04f583fac1e360f5b04c58392c2b620f39059c8b7041b2a34a099b8c377418a60f4304e983b4c127a0f1b044d8326c1d3608b30559826cc1f660e8b0625822ac1e560c8b05d983ce4167215b11438ca48412a93071857682afa40e338b1076e4fec61a920c5307698374c1f46095b0c9a836cc1d560d1b19a0825524b63340102004e6c608020ddd0629830d4146a099f06fa831ac1cd608b304d983c2c12360e5b0ad8892c627520fa29c58c314c10ba19351058c3b4c1f453f318776823fa5e632091053d4dcc61f76088704238391c5a622e309198c286c4ba21bc89698c26541ede088505f74e4c618a616e31898c394c12452131847986a8428912e3185f78280476220e3b051d839ec104e0da70520853ec1c8222d115e84a0c618d60e6b0459826cc33d2091b04ee49f461c4a0825050f4af46132a0bdd07bf83cf424c229d107ea4974611660f3309944a74677222451042f82dfc16ee0a9f0557820946ea20ee1041b48b4614020bdd05298250c1a860c7f0477871c41ea2094904e0835e26ea3099505ee83cf424c208bd07ea891441ede0b4904ca81054105208a905ef82a7c155e1d910de483a0c16720c4b041b822cc1ed219e90e5849146132a0b6f045f82164142a0fe5020a83d441b8627109dc8c28042692094907e0835fc10fe0a7f0f40832b41919299185a48265414a60f6504f7839bc4d231b4904428c2425523099519888fc441daa0f55043282bbc083e0f791848c838441230c3b04434fc4611fe0f7f06bf89c467bc20cbe9d88c37ec1d0e2f609988c2d24132a0b0f06878221441c20c3b044383de419aa38110502820e41bf60bfb07fd838ec1a760b3b073d823ec177633e09c08c2d241d0e098706c3838ec1a760b3b073d836ec19f633e1841482a2414d13de184ca839744cc20bef043f829fc1ede08850656883841876088706638371c164e0ca707bc8267415aa3761056683ad4121a1d509070c27ec150e2f61841c828126ec30a011eb082814107209fb12b0837ea7ac30a01054383a1c4ac30c3b071d83eec198e0a3b04a482b341f820a409330c265419aa09d50a7d829ec1cf60d7b061d838ec1676088706fd83a1c1e0e0f79041c836e4080a0c6e95d0c10041bba0ee9051e83ce418960e4b0459826cc1f36) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x9ab072982804169209950629867a41ea60be504aa8385449da0fa305d1894a4168608d307e18333c108a09930527828bc1d4a0a9907f28390c269a0ab904148101c140e0e07061d838ec1a76083b05838269c190e0c47093083de412f20fd507a882ee418d20a41076c8623249db0a0304c188db41b460bd31c3682c4c173a0e2307568890417e2089491b6c265418a60b4304698211415260a4f04f183a9415320fe5044a82ae411f204070503830ec1c760b07064382ee412f1386d84ca8328c12460bd3047c827e4122a096304588393c149e0e91065282a641fca0ab90a598101c2ffe0bb890d6cbab413da2aac9756c286c495a08b30799878a2555b0a9d04ee4cab608020ab1158a8264412420f809256c10041a920a1b048d8346c116609b306d983ccc12160ef305588ac5413220a2907c0824841711392d928a8a4b61a9209dd09f4834a412160ab104d982bca745b323504f68f0b4445b08ad041b4f0b61a920aaf044b85bec6e1a0837145c83d2450ca254904928347a4f9b040106a4830e411060d030ee883c6c11360c9b074d822cc156609b307d9823cc14160b8b0625822ac14360c5b07958216c19160bb3041b822b4562a0ab10788833441d22370d19c48438c25120f4906148264414520929069483e0415ba08210490834841da20d9d1a26838941a4a0a8f068f8a2e42691344d86298255417120e39070a830cc1fd20c99044a8248c170a0f5304a28368c16860995052982a3c14fe0f6f05f784d24110a2489049d83cec26c20c3b069d822ec1f76088704238391c174e1d7b1718828cc16a53f0d859b834946841370d82008352467ea0a1b048d8346c116609b306d983ccc1e160f1b048583bcc17921dd11806822b4562a0ab1065482b441f0208c1055783444151e09ed07c44c0363ed639d5123a827c413da28b906248249419ad33f586a48a754646a267505e483c2c191608b304d9823cc14160eb3107a891d413da093b09b08a2e41a760ba7093087d2c19ae0ad704928dde241eb08ad158a82ac46cea093b09b08a2e41a7609ed05d3849843e963175061282494143d3175820083124149209211e244d9d62df60aae933accf54766a0b9507ca83094124a3875102a891d62df60f569c3ac22b42366040106a48377418a60ea906d48297418ba095d158a823cc19e60af304f983b4c11660ab304d983ecc10960d4b04e583e6c17e60ccb04858356c1f120da306b8825f412460e0107608230411b20df9063c83ae2766b31350b7d84d241eae090f04568a4d26a6b2b1506248472415e52935842e846ca626b093b09b0834ec1dc60ba7093087d2c786a3235854783444155d3c3584f68af5410ba09f1076e831241a5a0a0b04598362c1f560feb116282b5a57ab08ad0d944cf5610ba0add066e822b43ed609ed1ceac5694121d29d586a48340c3ba20f1b044d8326c153608b30559826cc1b6608f30505822ac1bb6041b042d8236c19160beb05e4889545aaa085d056e83374115a09ed1eca4b5561076093b145c830ec1a760ca705d38498410a60a63160082a8c17a60ee5068f489565b2a08ad06ae83d747f2a0e2506928f65440ab28b9066b4fe561a92389504aa8345415520f1506f183ab412d93d9589a48255a5b2b0c53154a824ec26c228b9069d82e9c24c21f4b13e882a7c1a2a32c4954ac35242692289504ab83494712a331504aa4e2561ba60c52944ac314c21c62b150b7183744626137159dfc88c541d060cbe958ac22b419613315855487dc2462b29451762822b4582a0cbe928ac286c1a3608b306d983ccc1de62e1586a4832c415623bc9069485bfa642b0ca905688f1241f112c1582008352419060f03048182fb477ca0a81074082c44172e3c449df2c10041a920b7f1ae28879413020d8104d8836c41f12386908ff48796744a3ee58200835241bba37a507a482b2450ca0a1b070d8246c1a3608b30559826cc1b660f3305b98272c17560b5b05ed8242c1cd60ef3065882ac449920d2904c8821441452092904f4837a411020ab5052482fd4172a0925043a82d8c1a620bf9065182f4a50cb0d4904ee834a415621e3504794de9618a60d53020083524454a0a1b070d8246c1a3608b30559826cc1b660f0b05f98242c1de60bc9065882ac410ba25c49152c10041a920ddd076e8277428f6085d07ce82f241e16088b045982acc1ce608f304658316c10b60cb105588ca841b4609231ba28227415f20ee9068088ea416a13a258200835241bba0c35051a838f4133e0b01064082fd418d60e6b0459826cc15e6091b065882ac41dba09dd06d4834a4340135c584e7882124b8b0ca91e5083e24124a08c106b84fb166a920edc9762c2dfc112e0d571c62832fa558b0cdd1962c374c12a922c5842e834547f920b6d1954825d2718b0f2d05f68821414ae0ed705ef8dd161a9211ff078d8326c4db208b304d98286c1916254584ee821743dd12945855782dfc106e040106a4822b4588a0a81074082c44162e3c459744847fa588b3f85078783a3c1c1e088f059b89c14191d3f8584ca82e9416ee0acf11c24ee161a920a29049482912470b20851d8283194169e099f04af83e7c3a960c8308ff824ec11be0f1b069d8a2e426c208b305d38387c115612610be583f143e96089e9042c20fc157e12410fa8847fa4e0b090311824ec16197e090305ef88c161a920c53095c847fc1e36089b064d83a6c11660ab304d983ecc11e60a1b062d8216c19160bb3055887f345ff20da906e882b746542313106d14bfe61a920bc90694872c277f3096906b482da41ed23cf906ab824dc14ce0a57137c8326c13660c8b061b83b5c2b6126f9997c856941bae11fe997cc32bc1e5e11fe9e7cc220c1a060e8306df82c5c119e09771144483e6189213e9075482f226ef30bf1062449de629f620389dbcc26546f720bdc99bcc2654150a134d054c8bce4157204070483830ec1676083b043d880e26cf3099505ee82f5413aa14fb053d825ec18760d3b02038329c184e0ab9065c83e4c5892) (ReplayFast.packedGroup 6 0xdb3079983c2c12160e6b05cd83bcc12b60ba306d1832f44a160c3d1af98260a4a170ddd1f05828f413063ee506ab4f82e106e2e0b8200835245c2a2b1505588c8541791220b85ef82b3c57e608369a05c8fcc4db20b0511f986f241e360c9b0459826cc14160c8b10594afce1e0a387299f9c79041d2523f3861c82c143ba22f329af9c10041bba0c35051a82fd263e7097b09a6834ec184e12209b79ca4d4179126f392d88f3ca75e70407049d8309c24421c069e79c3cb41d063f329a79c1074537124f39b3c8fff271e70c3b07e3858ea61e7094105a8483ce08020d4906ee83a0416220f11049e8da241161237386ee820fc24821f51049e495ce1366091b11344a5ce5d060da298b9c352411e60a1b1f624b9ce1a920f1b064d822cc136608f304558322c562a095504d482f2270e7392d1c7e4a1ce167e0c83056f481ce17da37449fd9c23f412792fb389548a80a6f6712210cd085bea7767189117594aece1f4630bd0dd948ece14020bdd053d825ec18760d3b0203824ec184e327d055c4bace788234fc9b59c2f7415720cb9096482e6417b215a09e59c107476f12cb3901483e3a696720a91fd88635271670f2504c94a2ce6e920ddc9859ccb2413b920b3907c835227e670c391799cf30c19da2f4304ca8dc8c78660a1d04cb82bdc179e0e5f051f833fc1dfe124119218c30c37920865071282094163e27d318384f0ce4aa6097f1ee982f14164a0d2507128209478a53fd38a54837725fa70aef1be9c347c4fa72d43054f4ef4e17a22b15047986a8438313dd38de4884c476a6083692e9c2f7446821e81090a8b8e41f76087b063d8496c18760b3b045d8269c168e0ea7093083c341f26087d0a714c34e13da0a8e9069c2ce41a3209190ec84dd4e08323a53079c4ed4e1a92350319848ac5417920fa319508f0024aa70d4907a4830a47d260bc50592834941c4a082511294e94e1c9609b3072d84ac244a7097f1e29c317c1eee0c971c294914e15da0fbe9c29c3b3c151e0a9f05768d64a7f270ba707d3834ec1176093b05bd8990a67270a5304d383d4c16a52d9386a882ca26b270cbf07ef835fc1efe08ff16a18347a7d271bc910988746412ba0f9d02008377418a60be51af8839f457e208b30799821cc16e60f0b06e5824ac16561a09057683bb41b5a0b9d05d683eb466c60ba307d183f0c15fa0c2305a182b0c11a60b3905258392c156609b304c5828ac69820e15044a82514198a0e8518048391416520fe9048c83a441f02082106508334453c60f771d714a78e14020b4904ca8310415220de713488279a75c70ecf05008265417ba299104bf8d98c1a6a0b3504ef83b7c1bbe0def06b7832b4110a20e108948233266c70a5b072d8256c156609b306d98262c1c960eab079c82ce417ca28709b31c10041bba0c530799821cc1b96092b078d8406433d20add06ce820cc66e209ad0576827b41b5a0bad07d683d4c13a60ac304698d3041cfa0afd061183854112a0b3904a28331414960e85055982e1460120a2b0594839141d220cc107f483e0410420ca106688aa426e47040106ee82ba41dd209e90673832dc1a9e0f4f04e78373c1f9e0c2f069c8312c1c9608b304d983c2c12360e5b05d183e8c1dda0a2f1411827b41c1d282386a48265410ca29c305e48f70c1c4a082505278393c5a8631c29ee1c314c4b860ed3056e4970e1a920ba91a604a70e438631c385768233a43873ac3071282094149e2d4307274eb0e18a60e53054e8ae8469813cc38200837746e860ee904f48ed0c1a7130c38920827fc164a1bc897a1c354c18a53743873f8217c58853b4386298392c1366091b072d892c25a873a4309a48ede43d020fc70613830ec1a760fbb04bd8990e29f634fc9d21c3cec3cf628b89921c3a3c24820d250de44b10e50860d250de48fec413b9284386ee8c2a417460fa317418286c12361bc90459826cc104a09eb07f583c6c1c960f43154183ab4127a085d1ba44ba0e27520c529b41c3f1c134e1e810d304aa0e08020ddd050d8386c3de208b3055983fcc13d60feb078d83e2c1d5a0f43049e8410411fa0cfd0700824241ad92d03878d840626a070f0b0645822cc13660eb313014840e18b6240107d18ca8415b9260384798312c72112a0382008242c1c960a49062483ce416720ec10dff4a00e1852247c9801c3eec3d4227fc9ffec8d04242a2e3913fec2f741f76087b063d8496c18760b3b045d8269c120e0ea7093082ae419722c4907c94dbf608020e09063683e041e820df4917ec36a41db93cfd820083d04156934fd90108280249fb278902004e3f61a923d7d05e483c2c191608b304d9823cc14160eb305588c5d456293d7d86a48f9f41dba3ca1068d832a41b660ef3158a4f9f61a920ea906d48d4d24cfb0999074c8638254fb0a83049c4c9f619720bd906ec8419258fb0b8905a28255248fb335d05e283e541e4a0d25061282494777a0ae9179e4eef6657a0bed05708bcf408020ddd041783404107a0a3d14188a1947dca0e1b020682acc17562529055a4caf61bba353d051e8bcf2597b1c190d1d82644156138bd8761891241b4530bd86ee8368c12fa0fa2979ec27b4555a0a1b068d822cc1b660f330779878a45c29353d8200826541bba09ed05bf88da461522aad050d8386c12360d1b045982acc13660db3078d867a413160bdb05cd83bcc23aa093d04c183ba41bd20ce7065b83d3c145e084f07278293c119e0fa311d48390c16860c4f054282a641fca3f5d055883a441ef208870643830ec1c76083b050385bec25913f5d85d08262415720b29050383a443a69335d820083774435a0ae90774827a41bd20be90673832dc1a9e0f4f06e783f3c105e0c2f041e828f440ba0ce1071c8392c1366091b04f68a4b240bb084f06a48265413da236918548b1a4189e0a851b4e8a4b412360d1b04d9836cc12160ef30524828a41561369d862982e8415c208cf15568286c1c36091b068d82c6c11660ab304d9836cc1f660b2b04f583e6c14560bdb05cd82b6c1de6)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xfa304ad836cc1a361241042f8c2a251cf21bb17ed4c39e66ce095b06d98346c248209dd042f822745fb533678e6a839fc10be2fda96b3c39fc10be2e671cb3c3c14106d2967820083e04156a0a7506fa4b99e18a60e5305bb8100418a622a704b482da4112e15b1129484554326a0f0b04458322c1f4608b30559826cc1da60f4306d5831ac1436040b020d8216c1d660deb064d8d49c11ba0ead0700885ac304236fd048448a9e54f60897159d8fec45db61ec904ee4a29e120a0f05072a83154186e0a67076b8295c478e08b317e38c49c704e09929a93c3774127a0ab5067e837d2624f0ddd06298d09c14360d1b0459836cc1e36095b04698398c7f660ea29a13c314c19a609dc9c13c336c15b608b304d983e6c4f8d2fc78749895cc15b527c7848d8396c13ba18cd1ce348f1e18a60a1b066d8277419a609929ce3c377418a60ed313a38314c1ca60ed3049183a8a758f040106a4826c41b620849059b4b31e14f6097b18f9830ec1a763af306374831e44b61b4a9fa3c10041682094107dc49d1e11fa0ea29da3c362c1f5219e899a3c26dc19ca31ba9ea3c3bb451b12d4787928951a6a8f2029047f4951e1dda24469ca3c3fc415a20fa898a3ce91c15061d13057383abc156e337a9d23ca61c488e0f25059282b9c156e34479f838a2ea488f0c5311c3827744f0e08b3062d8336c4d560fa293c3c314c1e360cd30898882a2470f0a1b068d822cc1b660f1b04ad882a2530f095306294c61e08020d49058883c44116136878f9083c2a4d0f0a0104a4861a41f76087b04da830ec1676083b05a38290416ea088c9043c2c9454f93f078596894a25e0f13291f994dc1e1e5a08ad07eb4ec1e0832277b12554cc1e164620e09183c280416920995052982a541d2a082905a983a7417860fd3079483d8c7d553a07879682bb46db5320786a482f2414e20ae511fd887ec12320d190ec882ce418960a4b045982acc33d2097304c58b64a47f712a907b083ccc11660e73074583544153a0b2890fdc3ce414960e4b04a582acc13660db3051582aac1a162c7d07c24d3ee1e160c8b0459826cc18960eb30d2584aa441a5377b863882f224ef70915052c852c256f709ed1cbd4cdee1e360c9b0459826cc14360c8b173d4e5ee3ba20d251a0583a6c252212a8973dc35244a8a26d8933dc3b741f3a216a953dcfeac3b61327b862982aac12362ac4963dc21747b75347b85ee8294c475625d307dd831ec24b60f75061d822ec1e7a09a7075383d8c2e993dbb84f8839b25b7708ab04d5822cc1f660b1b11344c6ee08320f8490ddc2bb4615214d4975dce4ac080136bb850083f1c144e0c3b045d8391c1e76177105864d2ee1a922aad0a1a4e2ee1dda28bb946c8bb6a61770fc107da482ee7ad60ba11f998a7626e770fa31dc48665418b52b3b84f68b0ea66770f3305d9822cc1f662a5a9a9dc3f1c1a0e393b850082f741972267d055c4f8ee73b60d48971dc2d441561363b8739823cc7bd53a3b86a48ef4c7a922102911dc452c1e653c3b8b6483aaa5877252910348e0ea4877283b156d4e0ee159e2fda941dcd76c13ba203b850d84ffc42952fdb98598314c1a360db304ad83e8c1da6083711158f66a6bb70d4919ad8e76e1e92280294edc352417920dd11ef54fb6e083a2d42976dcab6c106d36db862989bcc68560f32956dcf66c153a335a916dc347c11fe0e431dbc4d36e14020bdd041d832ec1f8e305b052083cf41ffa0bfd06d04ed6e29f631f307b74cd6e1a920c53076983e8c14b6095b06ad864d415660db307d9825cc1a3609f3117e8f7aa54b70c5b074d8406244b704070483830ec1676083b053d821ec4c85305b850082f7410760fc70493829041e7a1221047a83f6408053d9b84ee8635414360e1b048d8346c16362dab07d182e8c11660ab304d9836cc1f660f3305b983c2c1b96092b059583c6c1f36097305f98262c1f160a2b0725834ac1de609ab1fe98e3ac4152211a928dc100411620ab10610834c24237040106a48377418a60e5307a18234c13a60923057e823f459522deb05e48f7ac15a209a9065483e0412aa22eb07e282614148a23eb85a08a2a27bd7336b02004b7ae08020d4907a482ca413220f81078c8f3ac55d609550722873a411292aeb85ca8d3ac45d70e850e154f3ae08020a2119564d3ae770a24eb87e28261271d7040106a48ddac1f020971051486ba26ed704010700823046ad608b099b5c22c461e60cb09eb5c2e847e6639d49ab5c10041f020e3114b5c350411820ab090b5c37741f460ba3080c8ff4c7f5209229535c3eec71e630029135cf6ac1f453c6b84ca8294c1cf20f7907ea82ee41786190c9035c3f442f193fab868d836cc12b614d493d5c23441ea20cf095d5c280443560bdc91d5c48545c713dab9fe982e8a5b570a1b068d822cc1b660f1b04ad8406243570fbd1f55c2f0418b12eab85768a8a26d570a031b8a49aae11a609929d55c8a843ba12aab87768d2cc7f6219e49e55c3acc1936352a9a55c379464d124ab84dc8fa2a7157095b0aa886cd261570e2306d18316c1166096b0575867a41d1a0c5d0618838b27a570f33078d8d4ae3ba212a917994e4ae18420a309495c257433d20dd1058a83ea25c570b7f18e58a8ac40d212b29515c972c12de222b86298a0ac1e16342b84598286c18b624b09415c314c429609dd076983e8c18b60e5b06ad822cc13660fb307998242c13e63c4a92e5c2f7c689211690f144c72e17be0ddd06298dd1452960f0b04458322c11660ab304d9823cc11960a1b042d83acc19360edd0f20820dc3c522e8b0658825f410660fcd0dd98248c137a0af91f4583dba5297083716258852e1436091b068d822cc13660db307998242c1de63c4b8f148b82a58970d4904ee82a746de5384b8ef2879041e3626d90459822ac5315378b95f9878a41e660eb30459826cc11560a1b0645827741dba298b86a48314c153a3a889f45c341447512e8b9105831541a4a0f2511458ca2e615229729145c37741436091b068d822cc1366) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xcad16bb99c029e0324f311a08375468f567018646822341d6a0d7505ba8715296030eed07c75cc0668923c3b0f5882e847176354705478352410fe0a7f047f8bfbc195a3b791b3c833946a7e2687054f821c424f60d15048a82f2442fe0a8f06a48f0fc10fe0a7f047f8bfbc76f2367906728d4fc12aa0a9f068a87ba298030ddd1fc783a241a223b5f1ea38cf5c106e263f043f829fc11fe2fef06568ede46cf20ce51343821c46a7e0a9f07e28f1fc44fe2aff04ae8c2a45b762269093d822cc122a0a9d17418fcfa55ff09dd13bf8245424f608ab065583aac11660ab306d983c2c1e360bdb04ad8e6a24eff0d49042e885fc17920ec30785822cc13360c5b06ed8368c617a1a9890bfc3e4416520e8b04c5822cc15660b7306798946a44ff3dbf056e4f1fe1a920a1b068d82c6c11660db307d982dcc1e160ef304d5849ec1a2a091505e483e444a353dbf8200835244e7e0a9d145f822cc1e660f0b06c58352c179209b9068a8e51c24f60f8106558364416320ab3066583ee2517f0ddd062d83b0c7e7f1631185e826f43765273f848a849ec115608b306c5867a41ba217849a9fc265444b63c411fc98392424c20889141f82d545f2d263f85ce8ff7c6fbe0add1c1f8f0fe5fde0bef07e28831c153d383f87618c2aa507f23b3065c82f6477653fdf9adb82a74669d37df85ce82b747ebe0ddd047f8bfbc6cf22a6b06728252410e23adf0dd9825f4689e08b3062d83b0c1b453adf86ee832f4137a0abd0722830ac1c5608b304d98c2ac1a960acb1c274fd7e132a0c8505f78ca8461553b5f924782d24132a0bdd041b8b0bc67ae2fef043f829fc11fe0f6f06568d9e4150a134d13438a9ac10e20e4905788d67c1852082906848ae7c1a7a0d750ef9822346d760f4708758e4ea573f1c550fd083ad4157218eb06464d67e1a920c53138f82f241e160c8b0459826cc11e60b8b06158316c1bb60fcb1ff78100418a60ee508ea86ecc617a08d314278800451520f18938fc35241bba085d100f82b7414360e1b068d822cc15660db307858212c1256097307798f7ac53b60ad104d482fbc31b6225b085982a7c1dc6204f07be83d62403f0c531ff7c394c4fdd2fef868f8ede411fd27ef86298374c1da60cd31a77825744bde33d7116d497be1bba085d0cf4864d4116630bd06d1839cc11e60df3061586ecc5c5e222f04de8a13a69df040106ee882bc11660f3307858362c10960d4b04e58372c1f3619e9075c88ebc58de30bd06d186ecc62ee092304de83b74162a0dd11495837e41e4208d906a283d14419d2c6f82008296c1ab60ab307d9825cc17e60a2b04f98f7ac445e0ad1142788fac1f0123af93578368c14b60d5b055983ecc12e609f314ed86e94598e14fb109749abe08020ddd04be8c5dc12460edd058a8374452560df907908282411b120af86ee839cc11e60df306158286c18b616e3076e8c2f419da1bb304de888bc5c5e284f116d484be1a3e34f3047f4b8be17960fcb0559826cc10b60c8b163b488be0802296b04b84b0be1d9a0c5305ce8cd3c1ba60ed3054e8334c615635b70dd28b31c1dba0ced12e7822cc6c760cd111274973e1bba0dcb04b582bac33d20e8d05e888aa4185a1bb30436826f4768e0b95068a82614419e2fd31be98cde41e3d20cf8422883041c560ab304d9833cc1ae63dea99a7c377431560add05598286c1a3635b706b582f6c11660db305f283a3412b611d50dd9825f42049224f843f83dbc32260bee9a27c25ac1d1a10249c27c26e469b1284f8522893ac1c89204f87e282b127f1f270f05d085bec14760e3b07638c8d4691e2c8f0676838341a1a2e8b07e1820dc407616e9076e889a414fe0d9d0459824b411e60cd1158a4b23e745a08fe9a47c3fb45eed248f8f2083c6c193608b304d98286c19160eed173d49c3e66ee0ced1e878b2cc66f61e409e87c10041a920ddd17bb88da4106e203b1f1d8de2c65160edd11348a4d42dd20f950492830941f86097d07ce822cc17921bb304798222c191608bd0559826cc10d6041b042d8236c1d660deb04918378c3c520ead158a8334415f20ed11a6c825d41f020d6d072082bc469b60c3b0203826541a3e0a9f07b782a146d652f77879287904193609b306458e12a66ef34770547827b461512d77872383d1c187608bb041d8d4ea62ef0a1b070d8346c6b6e08b30559836cc1e160f9b04b983bcc58ef29db04914d1de6f6e1e41064d826cc19160a8f079283fb4709537b7847f82654106e3db705428af5c151d3db785478f8ec4d6d35b786a48286c1a3608b306d983c2c1de60bc905e88698a4d6f040105008352413da378b0612880ec1dba22690b748a4d45d06328b07ce822cc179230bd07e1823cc11160c8b0dd982acc136608bd04358106c10b608db0759837ac3be6092306f1878a41d5a0cb1066883b441f0209750720835b414820af11a6d830ec080e0cb906ec82a7a57af09ed17154cf5e083a08fe91ebc280c1c8612211bd983f1c184e0a27061d834ec11760fbb04bd83cec62ae2557166b82da41ed20956966bc935c5a8e0b36926bcacec1dda3446946bce8ec420608b3078d8b2f45a05375782008536c250209c306288dcec18b60f410459859a24aaf0f8f020782da4567531578744853ec11fe2a57067682ddc59b23446952bcd3f47e620a9f05bb8289413c62aab07498da1c2b61305786f68fe5a40af0aed114b4fe5e1906229697cbc32b47b2e0d75070982f64111a16510cfd4f65e140218911dd98290414f609b50f284c65e1a923a9704b4835a4112e0b7705e44ea5e652e20f305334ca5e16ee2e7a914bcb59c18aa0a5505ca83e54112e0b7706a48314c55ce2917048e8347424822373050d8346c11660db307f58256c51660ba2948bc9b9c10be0c53147387ac422d21ec9127e827741dba34bb1058835241bba0c5b052d8396c11660ab304d982dcc1a9609cb078d8227419960bab0735824f479fa296706fa827f47e8e0cfd04dc83fe41b522eba9373c314c1aa62a289573cc39c1986) (ReplayFast.packedGroup 6 0x8f3042d8322c17660ab1065883a441ede0a7f14c4832b417926a9104c88391c128e0d4705a383d1c1f020c3b071d834ec167608bb041083b4410760a7b05838269c1ef60efb06438219c188e087b052082fbc29f6126108089e6428c634d11358887742b46310e3199d8bc1a94630d25041283894e72278513fc89d0c41e1e7031070f5d0c6b06208373c18934444875783199bd87742b0630ced05479ad441a3d7031820e9ad42a0630acf29289774416d247d1020b82edc133e17cb09e88f4aa8fa30b7731e85ef461416090b0459826cc1e360e5b0c7858f46112e0bdf3ee8cadec56755dd1842f82f7c94a2565125689a744166e35a935a899d42d3a36ed110149074416ce6b5105f350746e0a2116925c886ea2dda30ce5020c91b44405252d1054751b4608020d490588822441f714ad1846591944199552d184ca93544eea20a030ee883c6c19360a9b0459826cc1b6608cb05a5820ac760e098518dd8dd0410e20a63092d8252417aa20b8bba8c45a497223752b3a8c10041a9209b105d88cd1ad6a33b791d2187a041f8e0c27061d834ec1f76097b13bc5354608020d490734821542b6209b105d88c6ec136e29b91d2187a041f8e0c27061d834ec1f76097b21c85594618560a2b2328c22cc15660f1b052d863c294a30c8b1d5587ac2a4a30a550692820941c4a73913fc89e144ef22089f07878fb6c1c3d78519ed482d9c1fce2d4305f35c14614060a8f020e8ede41a3d7f91859b826dc1b6e35a916a15de46b7220a030ee8828e425125290adc8c45a47e664b918994820dae723088f048f8fb6c193d4391859b826dc6b524c10b6c8c22ac155608b304d983c6c3ba27fe0bcc8c2654110a519106aa88c1c78d55191850082d24132a0a5307ea81054142a14e90414875ec16a6084105988cc1ad5230c8d044683ad4cd41529184ab8f2cc19ad4291868a8c81af9236f11066e87d443ba14c9184ca830e41f4a097f042f96242f1230bdf2f90562461cfe0b7f1cb38225c159e0bdf24d05024612fe7f11b3f0839fcf6216f1185b49ff8432a20cdcab88c3da4115a2331056e5ec4610be4511047f5ac461e360c9b074d822cc13660fb304798322c17663388a688cbccc44761328aa88c27b41f1d65119cbd8b0ea8a230b7f05ef810041bba64110774827a411ce08b7042782c1415060b2510438312c1c96094b0459826cc1b660f0b048d83b6c2b620eed04c98d09c115a0d56a608c2654134a2038aa08c2da410916411966c9bf8288230a0b048582c2c116609b307d983c6c1cb609db28d05ff861d662fb2aff0c298421e16fe18776888b4628e57e1858282abacfc30c3907bb9cf82f7c328a717ed56f86165a50e11453894a2e7c3396731f054f8640e62296b1f0d038416fe08ff073f96b8483c251e1044b81004132a085f2570836041bee5ee124d05478611ce08b7257050786122e0a77257057b86178a0ba5075282cdc136e0b6907f69ca84758d5ae186cb83bdc95c3085f367083da414aa15b106eb8355cf0c16ce191169538299c348e112479fe82a9c30acf347082f7c491e0eed3fd05a3861dda48e1929482f7ca1c31e410fa8876c281c30b7f3130929848cc2085f23b0828bc167e73a0a3b0c3774a4c2456114398320c1c060b0304679e584127a0f1b064d822cc13660a1b0645999828ac35e61065f5e58614aa15b107858322c116609b3062d8336c19367660af30c3cb4159e44612fd05d986119e0adf28d0599866e0e2e7aa330c273c107e0abf2fd0827fa94c3040104c093182a4c30eed12295898608020a81074082c5cbf420856a630c10041b0209772fd08103a88c339b1056f5e1861e160c8b0459826cc18b60cdb064d83bb4a3417fa1946c8bf6abf430f2d182b5be86452e09030781847fc1e360c9b0459826cc14360c8b18cb5ce8687420cbf07968815a87430cbf07968240c1e0611ff078d8326c116609b3050d8322c15da3196a4d0c33d4445a5f20a8d0ccfcc3c82099306ee8314c1cc608d3049e823f4134566a185ee835d416ea0f3d3a50879441f8d72a1850582c2c11660fb3078d8276c3c8209631c595d28614020bdd04da83ad43b4178a182008352419360e9b04d983ecc19160bb31bbd83e02be4323d7166c9a504171a5ec106768c34c1d120d111f988344c9282367905bb82b0c132a0bdd0529873ec14fe0837381083dbc150a2d771535825241c926d8102038281c1c0e0907112d842cc18760e3b069d82cec1f8e08a704d38291c188e0aa709308da0c14c66821069e822f412260e3307ea82394113a11e315d95a08614027fc105ee5c086b3820c51044e847449f817fc1879e835d461760f0ca7e0c10041bba089d06f282b7410ba79c10dd9825f4617a38bd062d8296c36e208b305598350412d60bab0475826343b8979c1b4e083772b38337571a245a706137a0abd06288379418f234ab0afc83b2abd83594105bb953041bba089d056186b5413ba30bd0e7d8286c1c3608b30559825ac1e3608eb04c6824f41d7a0a4caa60c76c414360e1b37a0822cc1566096b047582274158615cb04c683b3425fd6f41850d8386c1a36203b045982acc1b660f1b04b9823ac17b6095b06ee82274158630bd049e83af4157a11d505a68d2ac17ca0e50aca0c2ddc7e0d694185bb9450292833679278082652a2834c01159d992041d9a2dab199d9d20419da7a4105d08a35c41757a41a4c096604151e3b5b1f98821fc69e62a6b072482524e8822d7707b75d10614020bdd05ce83dbc15ba0f1d36c08101c140e09070859830ec1c760b3b0463826ec158e0f270553836344f5636833ec083c34199a09a105fe8370c38a97d81875a83d4c15c56d81850082ae419720e9904cc83a843be60a40acc0c4acc40d61ba4a4c0c10041a921eb1041b84ac468920c5b052d8356c11660ab307d98352c199609f3364083644168208b107e882f4413722c6905e45b2062cd21099085a5d2065fb638ab095859206f1027301041b5e2065fb60ced054783444132a0f6f043f829fc150a))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xd7f274c5ba661eee7698a74cdb3a4cf517699862f835fc81220d132648835fca9320f0504569fea4d9320acf044b82f7cd9d16c99854b8273c107e4268aa4cc3f5c1e5a0e7f042f835fc159e6099070b99b248c316099a774835fc99220aed07eb5bc661d1279e9062f827b41d9e0897020083524a4320c39058283f7c8c32411906d883ec4166e0d251d638282c121608b304d983fac1e360f9b048d8396c3ba2267aa08cc35fcb1926511068983d9c171e0f3704c7986228c330d7f068b831dc1cee0c3f049f99622a4330d7f320c820d41a2e0c77073b830fc127e58890797590661afe7fe937a483ac41ace0a7706fb82adc12ee4c9120485ffa61fbe65e9064b810041a92099506bf957a4ebd20eb104d8836c419ee0df7059b97c84178a0fa52a0891044081d75e987bb9cb22abd30ab728a4597a61e2e09772ea45e7a619ea71e93f745a7a617be0acf2ac45c7a6139e083f10429bea41d1d7ee9842f9cba417be4ee982009eba415020a6707829be82f5d30acf37d083c1414ae6f48b974c2fb41c1e088f07878255c1e0a73a0b674c3f7cfed20eb1067b963a48ad20ae125b4563a6132a0c39067083b84166e0977043297bc2fed36b69061c833841dc20f7704bf82654197e5ef1043282a3ad6d36d6922b452da61a926d6907588372419ee09f73dd482cdadad324fd05d983ecc1d360b7f2fd4515a6a2d25e6905fb834fc1b7e4c9105d7545a61d620a7704bb93244156d5e6987ef83ddc10be09952d3483e9499220ebf2564569a6132a09af28a4832bcbde208650e49509a61a9208f7057b828fc19fe0eff07648272424820a1b045983ccc1e1624fd09948560499220eaebfd4c39fc9f515fa988ff8815adf530bed114b53ea6112e0b7f056799ea610be0b7735d45eea6132a6ac9055b5aea6fe520bdf275483b3c132a75a907d282e94899209ed25805d6a6d35244c93cd483bb410dd79a99f9982a0c11fd69a984ca82194151e0d491f1d82f2419160aaf04d98f2aa9d530c972954833b41d9e0fdf062f83dfc12fe0d7f07bb99622a5530f7f062f83b3c1fbe097f3854830e479e63f33050182a0c1afe0cbf07bb942a411fd70a987bb982a2a15327cd2f78582a61afe4ac905575fca61a920f4905ef8325c1efe0ecf07ef8317caa520ced22648c5cc1a2608b3078d88fccf9926fa12ea481074ec524548aa94df8a4178a7c293fa483bb4132a512905d295442a2530eed04379bf24c0517e29b7148fcc4fe916e29868983ddcac517629901d8a4d2ac53097f06bf968a4bf920cbead14c33d4c4520c391f99908a49de16229a4d082aba84530a031b865f0a6132a0bdf06bf83b3c1eee0fdf064b83dfc12fe0c5f30149bf24155e0fa52564580a67c026ec92be482552bf93270517555bf2618a623f306e98b9caaf930c5307298274c1bca53c90779836cc1a362c00a9e4c35241962330134e4836a44e0a0add2b888346c1b66095b185e8c5dc1b4569c986a48314c19620da9056e8346c1b66095b18605bb261a9209a905d484f6c562966c9a04882bb499220adead64c2bb4ab116ac985d292b26934273a0b964c3f7c12fe0f7f06bf96222f9936fa1077383ebc115e0daf075b826bca31144c9bfa49338419bd58c998a38315c1ffe0a0f05ff837fc1e7e7988bfa4d024499c20c56b7a4c3814120a0d05058283c1416ae494907ef8325c13ae409128a491524a7c26d492ea4c35dcaa916d4987bf83ddc1c6e4c90aaa4c26fc177e6048a2a4c2e3c1e6e0d8f04c79622292930e892cc497922a2930faf06d783adc135e7988af24ca7641cce099527c49612410ca64492e2498924e0920faf05df8390ca7116249871f822bca8920edeae24c2d241f920eb706bb951261c866788b224c21dc173e0f5f24245612681227b09066f5212613ae7049a024826fcc0930ebf32c45012612fe678932c48390c1b5d4f8985018275c12fe678984ca9024410ca538905eb8395c1afe6588a9c4c2f7414a60b3d063183fdc1f5e0bbf020e85ccaab130e83114b59626b1120bdf3cc4da624b3133745114b5a626afc2518906898c51aa3137f1130c4d9a24197e09952f7882f141b4a0865055296c22cd130ba105578bccc3ba26511050183c6c193626d90459826cc11560a1b064582774405236ab13e682f1453155889861c97c24fe22099507d29fc2419ea7890bf84c2f7ce7415f09878283154fe224c9106eb83f5c6e8a2d66bd84d6f84f7c15b0985478352418a66509288483874123a0a97047b820fc15fe0eaf05829f242ca13041705db8267c1abe0d2f05829b6442f95510985ef9e0241e0a08ad36049982413ee0baf06708afcacc13040106a48de2c13620db1048082324156e3ac70f7f9ef44113a72f0b604c2b9c630e0fe7067082bcc17e219c8bc04c2abc160a0b7f05bb8225cca220d2d05969cfc4ffc20cd7056b826cc69f60b4b05658ec1c640e4291042e8c9eae7e30d030ee883c6c11360a9b074d822cc15660db307d98282c10d6041b05f582eccbfc20975075684aa458f678a1052457bc61cfe0aaf2778c2c1416fe222d281882b3c59b24a31042f82ddca9e172f1859b833847e1a0e0b048582acc1366097305798b8eaa9e3089705ef9f744106e23311014968c48c620a8f35a89f1c414060d830f408fccc1f8e0c27051384ca418760d3b045d83ccc1d660bb3075d83eec15f6088704bd83cec116609b307d9853ec18b60e9b1a7e825241c920fa3113582e8c57560b4307e182d24132a0f6f043f829fc17de27ab04428d3041ef20e15020a8e02410517c71b1588fccc26520f33065983acc176608b30559826cc1f6608f3062d8376c1ee60f2b074d83e8c44d60ba305a183524132a0c5307b7821fc14fe0bef06568394c13a60ed308ea8d304d5220add130482ea41c8e094706a383d1c1fd2251b044a830ec1c760d3b045d8ce4c1d220945053d82c1c134e0f7b077d8321c10ce0c4706998c424f32162b18200828041a920d030ee8867341e36089b064d83a6c10fe08b30559826cc1f66) (ReplayFast.packedGroup 3 0x4b59b1ac9ae641bee5458b1acdbc6412ad435987db82bdcde320f36b6acd256412ce0cb7073b82bdc1fee3967072b83da48f314959a048826541a26086507bf8e59c159e485905ef96964186e0f6904569e966d9327fa8ad2cc88b4d8b20a6707b49fea417425d993acc9ba6415cd6c59aa2c99164ef320f56aa2cc3da4df316459966c9d664bb320ba13fd4820da90b30a1d074b830fc146e396707b4822b4df3367a905d097a62ef330d7f042f92b22cf330f2d3cf451e66115a67a905d09a662d7330d7f045683f7ccf526f1905d082e3cfed15d9986bf833d499225ef0baccc2c148b325999058b51666e33209772cccc3cb4b5916999a0488344cbd317199865f83cb479e669e904fa8e81abd33)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x68d904cf820fcde32088ebc6cc30dc1dae6358b46cd02441a2643593fac9ed64f4b20c36bfacc35fc1f2e0a6705b382c5cff524c91067082b9af6b34b5905af97a641dad) (ReplayFast.packedGroup 0 0x317c1d9e0c9707ef82dfcdab2396711168b364cf320acf3c6c9fea41742)))))

private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check : (ReplayFast.runProg 8 (ReplayFast.evenMask 8) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = neg 32 ||| pos 42 ||| neg 43 ||| neg 48 ||| pos 53 ||| neg 56 ||| neg 62 ||| pos 64 ||| pos 72 ||| pos 106 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 32 ||| pos 42 ||| neg 43 ||| neg 48 ||| pos 53 ||| neg 56 ||| neg 62 ||| pos 64 ||| pos 72 ||| pos 106) :=
  ReplayFast.finish_target 8 8 (ReplayFast.good4_fromStore2 (Replay.init h0)) pr check

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  C5SharedInput.rootMap_claims (Replay.init (Packed34Bank.Shared0.bankLink m sz extraU0 extraU1)) _

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 32 ||| pos 42 ||| neg 43 ||| neg 48 ||| pos 53 ||| neg 56 ||| neg 62 ||| pos 64 ||| pos 72 ||| pos 106)) (b32 : f 32 = true) (b42 : f 42 = false) (b43 : f 43 = true) (b48 : f 48 = true) (b53 : f 53 = false) (b56 : f 56 = true) (b62 : f 62 = true) (b64 : f 64 = false) (b72 : f 72 = false) (b106 : f 106 = false) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [65, 84, 87, 97, 106, 113, 125, 128, 144, 212] := by
    by_contra hno
    have : (neg 32 ||| pos 42 ||| neg 43 ||| neg 48 ||| pos 53 ||| neg 56 ||| neg 62 ||| pos 64 ||| pos 72 ||| pos 106).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 65 : Nat) ||| 2 ^ 84 ||| 2 ^ 87 ||| 2 ^ 97 ||| 2 ^ 106 ||| 2 ^ 113 ||| 2 ^ 125 ||| 2 ^ 128 ||| 2 ^ 144 ||| 2 ^ 212).testBit k = false
      have h65 : (2 ^ 65 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h84 : (2 ^ 84 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h87 : (2 ^ 87 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h97 : (2 ^ 97 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h106 : (2 ^ 106 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h113 : (2 ^ 113 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h125 : (2 ^ 125 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h128 : (2 ^ 128 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h144 : (2 ^ 144 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h212 : (2 ^ 212 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h65, h84, h87, h97, h106, h113, h125, h128, h144, h212]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 84/2=42 by decide, show 84%2=0 by decide] at ek; simp [b42] at ek
  · rw [show 87/2=43 by decide, show 87%2=1 by decide] at ek; simp [b43] at ek
  · rw [show 97/2=48 by decide, show 97%2=1 by decide] at ek; simp [b48] at ek
  · rw [show 106/2=53 by decide, show 106%2=0 by decide] at ek; simp [b53] at ek
  · rw [show 113/2=56 by decide, show 113%2=1 by decide] at ek; simp [b56] at ek
  · rw [show 125/2=62 by decide, show 125%2=1 by decide] at ek; simp [b62] at ek
  · rw [show 128/2=64 by decide, show 128%2=0 by decide] at ek; simp [b64] at ek
  · rw [show 144/2=72 by decide, show 144%2=0 by decide] at ek; simp [b72] at ek
  · rw [show 212/2=106 by decide, show 212%2=0 by decide] at ek; simp [b106] at ek

end Packed34Bank.L1Data

set_option maxHeartbeats 1500000 in
open Wedge Q7.OrbitH5 CertH5 in
theorem Packed34Bank.L1Proof : Packed34Bank.R0.H2 := by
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
  have extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48) := by
    apply CertH5.posOk
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (48 : Nat) = CertH5.slot 47 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := u1.mpr trivial
    exact ⟨i, (coord (q i) 47 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p, hs]⟩
  have result := Packed34Bank.L1Data.last (CertH5.Sinz.extAssign p w) (Packed34Bank.L1Data.link m sz extraU0 extraU1)
  have b32 : CertH5.Sinz.extAssign p w 32 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (32 : Nat) = CertH5.slot 31 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b42 : CertH5.Sinz.extAssign p w 42 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (42 : Nat) = CertH5.slot 41 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (41, true, false) (by decide)).mp ⟨i, (coord (q i) 41 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b43 : CertH5.Sinz.extAssign p w 43 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (43 : Nat) = CertH5.slot 42 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (42, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 42 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b48 : CertH5.Sinz.extAssign p w 48 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (48 : Nat) = CertH5.slot 47 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (47, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 47 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b53 : CertH5.Sinz.extAssign p w 53 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (53 : Nat) = CertH5.slot 52 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (52, true, false) (by decide)).mp ⟨i, (coord (q i) 52 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b56 : CertH5.Sinz.extAssign p w 56 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (56 : Nat) = CertH5.slot 55 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (55, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 55 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b62 : CertH5.Sinz.extAssign p w 62 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (62 : Nat) = CertH5.slot 61 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (61, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 61 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b64 : CertH5.Sinz.extAssign p w 64 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (64 : Nat) = CertH5.slot 63 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (63, true, false) (by decide)).mp ⟨i, (coord (q i) 63 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b72 : CertH5.Sinz.extAssign p w 72 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (72 : Nat) = CertH5.slot 7 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (7, false, false) (by decide)).mp ⟨i, (coord (q i) 7 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b106 : CertH5.Sinz.extAssign p w 106 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (106 : Nat) = CertH5.slot 41 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (41, false, false) (by decide)).mp ⟨i, (coord (q i) 41 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  exact Packed34Bank.L1Data.block (CertH5.Sinz.extAssign p w) result b32 b42 b43 b48 b53 b56 b62 b64 b72 b106


theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.H1 :=
  (Packed34Bank.R0.main Packed34Bank.L0Proof Packed34Bank.L1Proof)
