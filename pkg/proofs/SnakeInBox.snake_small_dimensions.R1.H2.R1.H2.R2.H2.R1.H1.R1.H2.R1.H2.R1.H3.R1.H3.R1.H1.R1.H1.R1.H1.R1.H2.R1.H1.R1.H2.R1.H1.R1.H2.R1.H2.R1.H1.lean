import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1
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
  (∀ z ∈ ([(59,true,true),(7,true,true),(7,false,false),(11,false,false),(25,false,true),(21,true,false),(31,false,true),(44,true,false),(41,true,true),(19,false,true),(38,false,true)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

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
  (∀ z ∈ ([(59,true,false),(7,true,true),(7,false,false),(11,false,false),(25,false,true),(21,true,false),(31,false,true),(44,true,false),(41,true,true),(19,false,true),(38,false,true)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

theorem main : H1 → H2 → OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro A B s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 jall
  by_cases en : ∃ i, q i = (fun h : Fin 6 => (59 : Nat).testBit h.val) ∧ (s i == s 0) = true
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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (.fork (leaf 738238467) (leaf 2348851203)))) (.fork (.fork (leaf 4496334851) (.fork (leaf 738254851) (leaf 1275125763))) (.fork (leaf 2348867587) (.fork (leaf 4496351235) (leaf 1275158531))))) (.fork (.fork (.fork (leaf 2348900355) (.fork (leaf 4496384003) (leaf 2348965891))) (.fork (leaf 4496449539) (.fork (leaf 4496580611) (leaf 638797008801739530532833755139)))) (.fork (.fork (leaf 10939834499) (.fork (leaf 10939850883) (leaf 13087563907))) (.fork (leaf 955748349207967563039883952259) (.fork (leaf 7147429601283) (leaf 11545476112387)))))) (.fork (.fork (.fork (.fork (leaf 20341569134595) (leaf 37933755179011)) (.fork (leaf 11545744547843) (.fork (leaf 20341837570051) (leaf 37934023614467)))) (.fork (.fork (leaf 20342374440963) (.fork (leaf 37934560485379) (leaf 78582687194285503361908741))) (.fork (leaf 77524764762243) (.fork (leaf 81922811273347) (leaf 90718904295555))))) (.fork (.fork (.fork (leaf 108311090339971) (.fork (leaf 90719172731011) (leaf 108312969388163))) (.fork (leaf 1105927) (.fork (leaf 8246941245443) (leaf 12644987756547)))) (.fork (.fork (leaf 21441080778755) (.fork (leaf 39033266823171) (leaf 12645390409731))) (.fork (leaf 21441483431939) (.fork (leaf 39033669476355) (leaf 21442020302851))))))) (.fork (.fork (.fork (.fork (.fork (leaf 39034206347267) (leaf 39035280089091)) (.fork (leaf 78624276406403) (.fork (leaf 83022322917507) (leaf 91818415939715)))) (.fork (.fork (leaf 109410601984131) (.fork (leaf 83022725570691) (leaf 109412615250051))) (.fork (leaf 1122313) (.fork (leaf 13745036271623) (leaf 22541129293831))))) (.fork (.fork (.fork (leaf 40133315338247) (.fork (leaf 40133852209159) (leaf 13745036271621))) (.fork (leaf 22541129293829) (.fork (leaf 40133315338245) (leaf 40133852209157)))) (.fork (.fork (leaf 22541666230281) (.fork (leaf 40133852274697) (leaf 40134926016521))) (.fork (leaf 79791760605869319544422404) (.fork (leaf 110512261111943) (leaf 110512261111941)))))) (.fork (.fork (.fork (.fork (leaf 118482109704489460334379140) (leaf 1138699)) (.fork (leaf 14844279480323) (.fork (leaf 14844413698051) (leaf 23641312026627)))) (.fork (.fork (leaf 1155085) (.fork (leaf 15944059559941) (leaf 42332338626565))) (.fork (leaf 42333143965709) (.fork (leaf 81000834017453136196747268) (leaf 112711552966797))))) (.fork (.fork (.fork (leaf 1171471) (.fork (leaf 17043571204103) (leaf 25839664226311))) (.fork (leaf 43431850270727) (.fork (leaf 25840603766799) (leaf 43432789811215)))) (.fork (.fork (leaf 43433863553039) (.fork (leaf 81605370723245044522893318) (leaf 113811198828687))) (.fork (leaf 44531361898509) (.fork (leaf 44531361898505) (leaf 82208726765350394861289480)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 82209907429028706310520840) (leaf 82209907429036952849072140)) (.fork (leaf 82209907429036952849072136) (.fork (leaf 82209907429036952849055752) (leaf 1204243)))) (.fork (.fork (leaf 14844816416771) (.fork (leaf 14844950634499) (leaf 28039358603267))) (.fork (leaf 45631544647683) (.fork (leaf 1220629) (leaf 15944596496389))))) (.fork (.fork (.fork (leaf 29139004497941) (.fork (leaf 46731190542357) (leaf 29138736029701))) (.fork (leaf 46730922074117) (.fork (leaf 46732801155093) (leaf 46731190509573)))) (.fork (.fork (leaf 46732801187861) (.fork (leaf 83417800140907063963435012) (leaf 99516339626117))) (.fork (leaf 117110136348821) (.fork (leaf 1237015) (leaf 17044108140551)))))) (.fork (.fork (.fork (.fork (leaf 30238650343447) (leaf 47830836387863)) (.fork (leaf 30238247673863) (.fork (leaf 47830433718279) (leaf 47832447000599)))) (.fork (.fork (leaf 47832447049751) (.fork (leaf 47832446984199) (leaf 84023517546408279781031942))) (.fork (leaf 118209782210711) (.fork (leaf 118209782145159) (leaf 122712686017380005652349062))))) (.fork (.fork (.fork (leaf 84626873552489231146975240) (.fork (leaf 84628054144109948558278664) (leaf 84628054252200188107210772))) (.fork (leaf 84628054252196339615170568) (.fork (leaf 84628054252200188107210760) (leaf 84628054252200188107194376)))) (.fork (.fork (leaf 26) (.fork (leaf 154) (leaf 2080612379))) (.fork (leaf 1946378251) (.fork (leaf 2080595987) (leaf 2080595979))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1812094987) (leaf 3959644179)) (.fork (leaf 3959644171) (.fork (leaf 698225385127853240133640929290) (leaf 10671595675)))) (.fork (.fork (leaf 12550627467) (.fork (leaf 14698373275) (leaf 1015176725534081272640691126410))) (.fork (leaf 1286173) (.fork (leaf 51129505521691) (leaf 15944730714125))))) (.fork (.fork (.fork (leaf 33537051025429) (.fork (leaf 51129237069845) (leaf 33537051025421))) (.fork (leaf 51129237069837) (.fork (leaf 51131384569883) (leaf 85837127663781805736230924)))) (.fork (.fork (leaf 86322065875085) (.fork (leaf 121508719730843) (leaf 124527476834463938610626700))) (.fork (leaf 1302559) (.fork (leaf 18144022454295) (leaf 52229017165851)))))) (.fork (.fork (.fork (.fork (leaf 17044242358287) (.fork (leaf 34636696870935) (leaf 34636696870927))) (.fork (leaf 52228882915343) (.fork (leaf 52231030431771) (leaf 86441664369572614550765582)))) (.fork (.fork (leaf 87421577519247) (.fork (leaf 122608365592731) (leaf 125132013540254747425161358))) (.fork (leaf 1318945) (.fork (leaf 35736342749209) (leaf 35736342749201))))) (.fork (.fork (.fork (leaf 35736342732825) (.fork (leaf 35736342732817) (leaf 35736342700049))) (.fork (leaf 123708011454623) (.fork (leaf 123708011454621) (leaf 1335331)))) (.fork (.fork (leaf 54428308889603) (.fork (leaf 54428443107331) (leaf 54428711542787))) (.fork (leaf 54429248413699) (.fork (leaf 124805644050563) (leaf 124805778268291))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 124806046703747) (leaf 124806583574659)) (.fork (leaf 29139809902597) (.fork (leaf 55528894308389) (leaf 55528088969221)))) (.fork (.fork (leaf 88255274378863047984037892) (.fork (leaf 88255274414894044026257412) (leaf 99517413531813))) (.fork (leaf 95119098552453) (.fork (leaf 125905692598437) (leaf 99517145063557))))) (.fork (.fork (.fork (leaf 125906229469349) (.fork (leaf 125905424130181) (leaf 1368103))) (.fork (leaf 25841275035655) (.fork (leaf 56628003282983) (leaf 30239321546759)))) (.fork (.fork (leaf 56628540153895) (.fork (leaf 56627600613383) (leaf 88859811084653856798556166))) (.fork (leaf 88859811120682653817520134) (.fork (leaf 88859811120685952352403462) (leaf 100617059377319)))))) (.fork (.fork (.fork (.fork (leaf 96218610196615) (leaf 127005338443943)) (.fork (leaf 100616656707719) (.fork (leaf 127005875314855) (leaf 127004935774343)))) (.fork (.fork (leaf 127550160291368085226799238) (.fork (leaf 1384489) (leaf 89464347826477860678582280))) (.fork (leaf 89464347826477860678565896) (.fork (leaf 128104447385737) (leaf 128152926073696271925018760))))) (.fork (.fork (.fork (leaf 128154696997159993552978084) (.fork (leaf 128154696961127348041973896) (leaf 128154696997156145060937864))) (.fork (leaf 128154696997159993552978056) (.fork (leaf 128154696997159993552961672) (leaf 90068884532266470469812234)))) (.fork (.fork (leaf 128759233702948603344208010) (.fork (leaf 128759233702949702855835786) (leaf 129361999467265690067828876))) (.fork (leaf 129363770408741611182047396) (.fork (leaf 129363770408741611182047372) (leaf 129363770408741611181998220))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1433647) (leaf 61027123585039)) (.fork (leaf 91276186993368266130636814) (.fork (leaf 91277957943850287122169894) (leaf 91277957880799342247591950)))) (.fork (.fork (leaf 91277957943850287122169870) (.fork (leaf 91277957943850287122137102) (leaf 129966536164050399005032590))) (.fork (leaf 129968307114532419996565670) (.fork (leaf 129968307114532419996565646) (leaf 129968307114532419996532878))))) (.fork (.fork (.fork (leaf 1450033) (.fork (leaf 62126769446959) (leaf 62126769446953))) (.fork (leaf 62126769446929) (.fork (leaf 106114751783081) (leaf 106114751766697)))) (.fork (.fork (leaf 92487031319405306755432466) (.fork (leaf 92487031319406406267060242) (leaf 131177380490088539141456018))) (.fork (leaf 1482805) (.fork (leaf 33538661834773) (leaf 64324987412501)))))) (.fork (.fork (.fork (.fork (leaf 64325524299813) (.fork (leaf 64325524299797) (leaf 93091568025198314593337380))) (.fork (leaf 93091568025198314593337364) (.fork (leaf 93091568007182266614972436) (leaf 93091568025198314593222676)))) (.fork (.fork (leaf 131779851142528144019587220) (.fork (leaf 131781917195880447467733156) (leaf 131781917195880447467618452))) (.fork (leaf 1499191) (.fork (leaf 65425170161687) (leaf 65424633159703))))) (.fork (.fork (.fork (leaf 93694038668630720082395158) (.fork (leaf 93696104730989123407855654) (leaf 93696104730989123407855638))) (.fork (leaf 93696104703966975552176150) (.fork (leaf 93696104730989123407757334) (leaf 93696104730988573316399126)))) (.fork (.fork (leaf 135801968320663) (.fork (leaf 132386453901671256282251430) (leaf 132386453901671256282153110))) (.fork (leaf 1515577) (.fork (leaf 35737953558581) (leaf 35737953558553)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 66524816023607) (leaf 66524816023605)) (.fork (leaf 66524816023593) (.fork (leaf 66524816023577) (leaf 106115288719541)))) (.fork (.fork (leaf 106115288719529) (.fork (leaf 106115288703145) (leaf 136902151184553))) (.fork (leaf 1531963) (.fork (leaf 67624059232283) (leaf 67624193450011))))) (.fork (.fork (.fork (leaf 67623924949019) (.fork (leaf 138001394393243) (leaf 138001528610971))) (.fork (leaf 1548349) (.fork (leaf 35738221977629) (leaf 68723839311925)))) (.fork (.fork (leaf 68723839311901) (.fork (leaf 95509714816837451367415836) (leaf 106115557138605))) (.fork (leaf 106115557138589) (.fork (leaf 139101174472885) (leaf 106115557073053)))))) (.fork (.fork (.fork (.fork (leaf 139101174472877) (leaf 139101174472861)) (.fork (leaf 1564735) (.fork (leaf 35738356211759) (leaf 35738356211743)))) (.fork (.fork (leaf 69823350956087) (.fork (leaf 35738356146207) (leaf 69823350956079))) (.fork (leaf 69823350956063) (.fork (leaf 96114251522628260181950494) (leaf 106115691372719))))) (.fork (.fork (.fork (leaf 106115691372703) (.fork (leaf 140200686117047) (leaf 106115691307167))) (.fork (leaf 140200686117039) (.fork (leaf 140200686117023) (leaf 134804600693310393056346270)))) (.fork (.fork (leaf 64) (.fork (leaf 4362592317) (leaf 4362592313))) (.fork (leaf 4362592305) (.fork (leaf 8657575999) (leaf 4362575929))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4362575921) (leaf 4362575905)) (.fork (leaf 8657575997) (.fork (leaf 4362543153) (leaf 4362543137)))) (.fork (.fork (leaf 8657575993) (.fork (leaf 4362477601) (leaf 8657575985))) (.fork (leaf 8657575969) (.fork (leaf 792320313167227029817276104736) (leaf 12953575613))))) (.fork (.fork (.fork (leaf 12953575585) (.fork (leaf 17248559295) (leaf 12953559201))) (.fork (leaf 17248559293) (.fork (leaf 12953526449) (leaf 12953526433)))) (.fork (.fork (leaf 17248559289) (.fork (leaf 12953460897) (leaf 17248559281))) (.fork (leaf 17248559265) (.fork (leaf 1109271653573455062324326301856) (leaf 1597507)))))) (.fork (.fork (.fork (.fork (leaf 54430456635395) (.fork (leaf 54430590853123) (leaf 54430859288579))) (.fork (leaf 54431396159491) (.fork (leaf 124807791796355) (leaf 124807926014083)))) (.fork (.fork (leaf 124808194449539) (.fork (leaf 124808731320451) (leaf 1613893))) (.fork (leaf 46734412161093) (.fork (leaf 55530505183301) (leaf 42336097181701))))) (.fork (.fork (.fork (leaf 55531042054213) (.fork (leaf 46734143692805) (leaf 55530236715013))) (.fork (leaf 97926681079912863791333380) (.fork (leaf 117111747322053) (leaf 125907840344261)))) (.fork (.fork (leaf 112713432342661) (.fork (leaf 125907571875973) (leaf 117111747289221))) (.fork (leaf 47834058006599) (.fork (leaf 56630151028807) (leaf 43435608825863)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 56630687899719) (leaf 56629748359175)) (.fork (leaf 98531217785703672605851654) (.fork (leaf 98531217821735768159698950) (leaf 118211393167559)))) (.fork (.fork (leaf 127007486189767) (.fork (leaf 113812943986823) (leaf 127008023060679))) (.fork (leaf 118210990497927) (.fork (leaf 127007083520135) (leaf 1646665))))) (.fork (.fork (.fork (leaf 40136939708425) (.fork (leaf 99135754527527676485877828) (leaf 99135754527523827993837576))) (.fork (leaf 99135754527527676485877768) (.fork (leaf 99135754527527676485861384) (leaf 110514274869385)))) (.fork (.fork (leaf 128107668906183) (.fork (leaf 128106595147913) (leaf 128106595131529))) (.fork (leaf 128107668906121) (.fork (leaf 137826103698209809360273604) (leaf 137825513366366805143617672)))))) (.fork (.fork (.fork (.fork (leaf 137826103662177163849269384) (leaf 137826103698209809360273544)) (.fork (leaf 137826103698209809360257160) (.fork (leaf 99740291233316286277107722) (leaf 99740291233317385788735498)))) (.fork (.fork (leaf 1679437) (.fork (leaf 59928551710789) (leaf 51132458639373))) (.fork (leaf 59928551661581) (.fork (leaf 59929625468941) (leaf 100344827939109294114947140))))) (.fork (.fork (.fork (leaf 100344237589254090412032012) (.fork (leaf 100344827885064449117683724) (leaf 139035177109791426989293708))) (.fork (leaf 1695823) (.fork (leaf 100949364581849158054887438) (leaf 139639713752531290929283214)))) (.fork (.fork (leaf 139639713815582235803828366) (.fork (leaf 1712209) (leaf 62127843434569))) (.fork (leaf 62127843434513) (.fork (leaf 62127843418185) (leaf 62127843418129))))))) (.fork (.fork (.fork (.fork (.fork (leaf 62127843385361) (leaf 114912858317001)) (.fork (leaf 123709085573325) (.fork (leaf 123709085573321) (leaf 123709085556937)))) (.fork (.fork (leaf 102158438020456222074355730) (.fork (leaf 140848787191137255437123730) (leaf 140848787191138354948751506))) (.fork (leaf 1744981) (.fork (leaf 64327135158293) (leaf 64327135043605))))) (.fork (.fork (.fork (leaf 102762974726248130400632900) (.fork (leaf 102762089264516544363790356) (leaf 102762974708232082422267924))) (.fork (leaf 102762974726248130400518164) (.fork (leaf 141453323896930263275028676) (leaf 141452438435198677238186132)))) (.fork (.fork (leaf 141453323896930263274913940) (.fork (leaf 65426781003847) (leaf 65426780905495))) (.fork (leaf 103367511432038939215151174) (.fork (leaf 103366625961301253300994070) (leaf 103367511432038939215151126)))))) (.fork (.fork (.fork (.fork (leaf 103367511405016791359471638) (leaf 103367511432038939215052822)) (.fork (leaf 135804116164759) (.fork (leaf 142057860602721072089546950) (leaf 142056975131983386175389846)))) (.fork (.fork (leaf 142057860602721072089448598) (.fork (leaf 1777753) (leaf 66526426882133))) (.fork (leaf 48934106603545) (.fork (leaf 66526426882073) (leaf 66526426865737))))) (.fork (.fork (.fork (leaf 48933972287513) (.fork (leaf 66526426865689) (leaf 66526426767385))) (.fork (leaf 123709622509769) (.fork (leaf 123709622493385) (leaf 136904298930377)))) (.fork (.fork (leaf 138003542139035) (.fork (leaf 138003676356763) (leaf 68725718556749))) (.fork (leaf 51132995575837) (.fork (leaf 68725718556701) (leaf 68725718491165)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 105181121531399715726917660) (leaf 123709890928845)) (.fork (leaf 123709890928797) (.fork (leaf 139103322218701) (leaf 123709890863261)))) (.fork (.fork (leaf 139103322218653) (.fork (leaf 1826911) (leaf 69825364418591))) (.fork (leaf 105785658228184424664186958) (.fork (leaf 105784551419033653416149022) (leaf 105785658228184424664121374))))) (.fork (.fork (.fork (leaf 123710025162959) (.fork (leaf 140202833862871) (leaf 123710025162911))) (.fork (leaf 140202833862863) (.fork (leaf 123710025097375) (leaf 140202833862815)))) (.fork (.fork (leaf 145080544100153216969933008) (.fork (leaf 145079400388508748315492512) (leaf 145080544100153216969932960))) (.fork (leaf 145080544100153216969867424) (.fork (leaf 145080544100153216701431968) (leaf 145080544100152117189804192)))))) (.fork (.fork (.fork (.fork (leaf 98) (leaf 226)) (.fork (leaf 6913040483) (.fork (leaf 7181475939) (leaf 7718346851)))) (.fork (.fork (leaf 6778806339) (.fork (leaf 6778806307) (leaf 7181492323))) (.fork (leaf 7718363235) (.fork (leaf 6913024067) (leaf 6913024035))))) (.fork (.fork (.fork (leaf 7181459523) (.fork (leaf 7181459491) (leaf 7718330435))) (.fork (leaf 6644326435) (.fork (leaf 876496006111077417330701516834) (leaf 15369789635)))) (.fork (.fork (leaf 15504007331) (.fork (leaf 1193447346517305449837751713954) (leaf 1876069))) (.fork (leaf 64328745918563) (.fork (leaf 59930162520133) (leaf 59930162520101))))))) (.fork (.fork (.fork (.fork (.fork (leaf 64328209031237) (leaf 64328209031205)) (.fork (leaf 55531981545509) (.fork (leaf 107598678076773038304034852) (leaf 130307766132963)))) (.fork (.fork (leaf 134705812644067) (.fork (leaf 128108474425509) (leaf 134705544192165))) (.fork (leaf 125909316706469) (.fork (leaf 65428391780451) (leaf 61029808365639))))) (.fork (.fork (.fork (leaf 61029808365607) (.fork (leaf 65427854876743) (leaf 65427854876711))) (.fork (leaf 56631493189671) (.fork (leaf 108203214782563847118569510) (leaf 131407277777123)))) (.fork (.fork (leaf 135805324288227) (.fork (leaf 128108608643271) (leaf 128108608643239))) (.fork (leaf 135805190037703) (.fork (leaf 135805190037671) (leaf 127008828350631)))))) (.fork (.fork (.fork (.fork (leaf 146893563953245979992965286) (.fork (leaf 1908841) (leaf 66528037642343))) (.fork (leaf 62129454243913) (.fork (leaf 62129454243881) (leaf 66528037642341)))) (.fork (.fork (leaf 62129454227529) (.fork (leaf 62129454227497) (leaf 66528037642313))) (.fork (leaf 66528037642281) (.fork (leaf 136904835915977) (leaf 136904835915945))))) (.fork (.fork (.fork (leaf 128108608430249) (.fork (leaf 136904835899593) (leaf 136904835899561))) (.fork (leaf 128108474212521) (.fork (leaf 136904835670185) (leaf 1925227)))) (.fork (.fork (leaf 67627280851043) (.fork (leaf 67627415068771) (leaf 67627146567723))) (.fork (leaf 1941613) (.fork (leaf 68727060930661) (leaf 62129722662989))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 68727060930637) (leaf 110016824868412175078228012)) (.fork (leaf 139104127590605) (.fork (leaf 130307497500845) (leaf 139104127393965)))) (.fork (.fork (leaf 1957999) (.fork (leaf 69826572574823) (leaf 62129856897103))) (.fork (leaf 62129856897071) (.fork (leaf 69826572574799) (leaf 69826572574767))))) (.fork (.fork (.fork (leaf 62129856700463) (.fork (leaf 110621361574202983892762670) (leaf 140203773452495))) (.fork (leaf 140203773452463) (.fork (leaf 131407143362735) (leaf 140203773255855)))) (.fork (.fork (leaf 62129856913489) (.fork (leaf 70926084186193) (leaf 70926084153425))) (.fork (leaf 111225898279995991999184976) (.fork (leaf 111225898279995991999184944) (leaf 111225344864161882050265136)))))) (.fork (.fork (.fork (.fork (leaf 111225898279995991998988336) (leaf 111225898279995991730552880)) (.fork (leaf 111225898279994892218925104) (.fork (leaf 1990771) (leaf 67627817787491)))) (.fork (.fork (leaf 67627952005219) (.fork (leaf 2007157) (leaf 68727597867109))) (.fork (leaf 68727597867093) (.fork (leaf 68727597867061) (leaf 66528306045013))))) (.fork (.fork (.fork (leaf 66528306044981) (.fork (leaf 66528305913909) (leaf 139104933028069))) (.fork (leaf 136905641205941) (.fork (leaf 139104664461493) (leaf 139104664330421)))) (.fork (.fork (leaf 151125025727869210456785108) (.fork (leaf 2023543) (leaf 69827109511271))) (.fork (leaf 69827109511255) (.fork (leaf 69827109511223) (leaf 66528440279127))))))) (.fork (.fork (.fork (.fork (.fork (leaf 66528440279095) (leaf 66528440148023)) (.fork (leaf 113039213249465437307715638) (.fork (leaf 140204444672215) (leaf 140204444672183)))) (.fork (.fork (leaf 136905775440087) (.fork (leaf 136905775440055) (leaf 151729562424653919393988822))) (.fork (leaf 151729562424653919393988790) (.fork (leaf 151729562424653919393857718) (leaf 151729341059218685667492022))))) (.fork (.fork (.fork (leaf 2039929) (.fork (leaf 66527500640313) (leaf 113643749955258445950943320))) (.fork (leaf 113643749955258445950943288) (.fork (leaf 113643749955258445950812216) (leaf 113643491687329514818043960)))) (.fork (.fork (leaf 113643749955258445145505848) (.fork (leaf 113643749955257345633878072) (leaf 152334099125940578825207992))) (.fork (leaf 152334099125940578019901624) (.fork (leaf 152334099125939478508273848) (leaf 122)))))) (.fork (.fork (.fork (.fork (leaf 250) (.fork (leaf 8523849851) (leaf 8389615731))) (.fork (leaf 8523833459) (.fork (leaf 8523833451) (leaf 8255332459)))) (.fork (.fork (leaf 8255332411) (.fork (leaf 8255266875) (leaf 935920755438411884356153589818))) (.fork (leaf 1252872095844639916863203786938) (.fork (leaf 2072701) (leaf 68727732084845))))) (.fork (.fork (.fork (leaf 68727732084829) (.fork (leaf 68727732084797) (leaf 68727732019293))) (.fork (leaf 68727732019261) (.fork (leaf 68727731888189) (leaf 114852675792886373586534460)))) (.fork (.fork (leaf 139105067245805) (.fork (leaf 139105067245789) (leaf 139105067180253))) (.fork (leaf 139105067049149) (.fork (leaf 153543024963568506460930236) (leaf 2089087)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 69827243729007) (leaf 69827243728991)) (.fork (leaf 69827243728959) (.fork (leaf 69827243663455) (leaf 69827243663423)))) (.fork (.fork (leaf 115457138711701987074490430) (.fork (leaf 140204578889967) (leaf 140204578889951))) (.fork (leaf 140204578889919) (.fork (leaf 140204578693311) (leaf 154147487882384119948886206))))) (.fork (.fork (.fork (leaf 2105473) (.fork (leaf 70927023743041) (leaf 70926889525313))) (.fork (leaf 70926621089857) (.fork (leaf 141304358772929) (leaf 141304224555201)))) (.fork (.fork (leaf 141303956119745) (.fork (leaf 4210947) (leaf 4235779))) (.fork (leaf 4243715) (.fork (leaf 4268551) (leaf 4276483)))))) (.fork (.fork (.fork (.fork (leaf 4301323) (leaf 4334095)) (.fork (leaf 4342019) (.fork (leaf 4366867) (leaf 4243717)))) (.fork (.fork (leaf 4227337) (.fork (leaf 4227341) (leaf 4243725))) (.fork (leaf 4210959) (.fork (leaf 4260111) (leaf 4292879))))) (.fork (.fork (.fork (leaf 4227345) (.fork (leaf 4260113) (leaf 4292881))) (.fork (leaf 4309265) (.fork (leaf 4342033) (leaf 4243733)))) (.fork (.fork (leaf 4210967) (.fork (leaf 4227353) (leaf 4260121))) (.fork (leaf 4276505) (.fork (leaf 4325657) (leaf 4342041))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4210971) (leaf 4243739)) (.fork (leaf 4292891) (.fork (leaf 4325659) (leaf 4342043)))) (.fork (.fork (leaf 4227357) (.fork (leaf 4243741) (leaf 4210975))) (.fork (leaf 4227365) (.fork (leaf 4243749) (leaf 4210983))))) (.fork (.fork (.fork (leaf 4260135) (.fork (leaf 4309287) (leaf 4227369))) (.fork (leaf 4276521) (.fork (leaf 4309289) (leaf 4210987)))) (.fork (.fork (leaf 4309291) (.fork (leaf 4210991) (leaf 4260143))) (.fork (leaf 4292911) (.fork (leaf 4210995) (leaf 4243763)))))) (.fork (.fork (.fork (.fork (leaf 4276531) (.fork (leaf 4325683) (leaf 4227381))) (.fork (leaf 4243765) (.fork (leaf 4210999) (leaf 4260151)))) (.fork (.fork (leaf 4276535) (.fork (leaf 4325687) (leaf 4358455))) (.fork (leaf 4227389) (.fork (leaf 4243773) (leaf 4211007))))) (.fork (.fork (.fork (leaf 4260159) (.fork (leaf 4227393) (leaf 4292929))) (.fork (leaf 4325697) (.fork (leaf 4243781) (leaf 4211015)))) (.fork (.fork (leaf 4260167) (.fork (leaf 4309319) (leaf 4227401))) (.fork (leaf 4260169) (.fork (leaf 4276553) (leaf 4309321))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4211019) (leaf 4227405)) (.fork (leaf 4243789) (.fork (leaf 4292941) (leaf 4211023)))) (.fork (.fork (leaf 4211027) (.fork (leaf 4276563) (leaf 4325715))) (.fork (leaf 4227413) (.fork (leaf 4243797) (leaf 4276565))))) (.fork (.fork (.fork (leaf 4211031) (.fork (leaf 4260183) (leaf 4325719))) (.fork (leaf 4342103) (.fork (leaf 4227421) (leaf 4243805)))) (.fork (.fork (leaf 4211039) (.fork (leaf 4260191) (leaf 4211043))) (.fork (leaf 4243811) (.fork (leaf 4276579) (leaf 4309347)))))) (.fork (.fork (.fork (.fork (leaf 4358499) (leaf 4243813)) (.fork (leaf 4211047) (.fork (leaf 4227437) (leaf 4243821)))) (.fork (.fork (leaf 4292973) (.fork (leaf 4211055) (leaf 4260207))) (.fork (leaf 4292975) (.fork (leaf 4227441) (leaf 4260209))))) (.fork (.fork (.fork (leaf 4292977) (.fork (leaf 4309361) (leaf 4358513))) (.fork (leaf 4211063) (.fork (leaf 4260215) (leaf 4227449)))) (.fork (.fork (leaf 4260217) (.fork (leaf 4276601) (leaf 4325753))) (.fork (leaf 4358521) (.fork (leaf 4211067) (leaf 4243835))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4292987) (leaf 4325755)) (.fork (leaf 4358523) (.fork (leaf 4243837) (leaf 4211071)))) (.fork (.fork (leaf 4407683) (.fork (leaf 4432411) (leaf 4440451))) (.fork (leaf 4465183) (.fork (leaf 4473219) (leaf 4497955))))) (.fork (.fork (.fork (leaf 4505987) (.fork (leaf 4530727) (leaf 4538755))) (.fork (leaf 4563499) (.fork (leaf 4424073) (leaf 4473225)))) (.fork (.fork (leaf 4473239) (.fork (leaf 4407707) (leaf 4440475))) (.fork (leaf 4489627) (.fork (leaf 4522395) (leaf 4538779)))))) (.fork (.fork (.fork (.fork (leaf 4440477) (leaf 4489629)) (.fork (leaf 4407711) (.fork (leaf 4489631) (leaf 4407719)))) (.fork (.fork (leaf 4424105) (.fork (leaf 4456873) (leaf 4473257))) (.fork (leaf 4506025) (.fork (leaf 4555177) (leaf 4407723))))) (.fork (.fork (.fork (leaf 4489643) (.fork (leaf 4506027) (leaf 4424109))) (.fork (leaf 4440493) (.fork (leaf 4489645) (leaf 4407727)))) (.fork (.fork (leaf 4456879) (.fork (leaf 4489647) (leaf 4407731))) (.fork (leaf 4473267) (.fork (leaf 4522419) (leaf 4424117)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4440501) (leaf 4473269)) (.fork (leaf 4407735) (.fork (leaf 4456887) (leaf 4473271)))) (.fork (.fork (leaf 4407743) (.fork (leaf 4424129) (leaf 4456897))) (.fork (leaf 4489665) (.fork (leaf 4555201) (leaf 4424137))))) (.fork (.fork (.fork (leaf 4473289) (.fork (leaf 4506057) (leaf 4538825))) (.fork (leaf 4424141) (.fork (leaf 4440525) (leaf 4407759)))) (.fork (.fork (leaf 4456911) (.fork (leaf 4473299) (leaf 4424149))) (.fork (leaf 4473301) (.fork (leaf 4407767) (leaf 4456919)))))) (.fork (.fork (.fork (.fork (leaf 4473303) (leaf 4424161)) (.fork (leaf 4456929) (.fork (leaf 4489697) (leaf 4522465)))) (.fork (.fork (leaf 4538849) (.fork (leaf 4407779) (leaf 4473315))) (.fork (leaf 4555235) (.fork (leaf 4407783) (leaf 4456935))))) (.fork (.fork (.fork (leaf 4473319) (.fork (leaf 4424181) (leaf 4407799))) (.fork (leaf 4456951) (.fork (leaf 4473335) (leaf 4424185)))) (.fork (.fork (leaf 4473337) (.fork (leaf 4522489) (leaf 4407803))) (.fork (leaf 4440571) (.fork (leaf 4489723) (leaf 4522491))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4555259) (leaf 4424189)) (.fork (leaf 4440573) (.fork (leaf 4407807) (leaf 1204235)))) (.fork (.fork (leaf 1138707) (.fork (leaf 10200743947) (leaf 10201686040))) (.fork (leaf 286731) (.fork (leaf 1335307) (leaf 1138723))))) (.fork (.fork (.fork (leaf 1335435) (.fork (leaf 11543085067) (leaf 11543863340))) (.fork (leaf 11677319179) (.fork (leaf 12214255627) (leaf 483339)))) (.fork (.fork (leaf 1531915) (.fork (leaf 1138747) (leaf 1532043))) (.fork (leaf 548875) (.fork (leaf 1597451) (leaf 1138755)))))) (.fork (.fork (.fork (.fork (leaf 13422362635) (.fork (leaf 13422911560) (leaf 13690830859))) (.fork (leaf 13691347020) (.fork (leaf 14362001419) (leaf 1794059)))) (.fork (.fork (leaf 15033171979) (.fork (leaf 15033524320) (leaf 876555))) (.fork (leaf 1925131) (.fork (leaf 1138795) (leaf 942091))))) (.fork (.fork (.fork (leaf 1990667) (.fork (leaf 1138803) (leaf 10200743955))) (.fork (leaf 10201751576) (.fork (leaf 286739) (leaf 1335315)))) (.fork (.fork (leaf 1204259) (.fork (leaf 1335443) (leaf 11543085075))) (.fork (leaf 11543928876) (.fork (leaf 11677319187) (leaf 12214255635))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 483347) (leaf 1531923)) (.fork (leaf 1204283) (.fork (leaf 548883) (leaf 1597459)))) (.fork (.fork (leaf 1204291) (.fork (leaf 1597587) (leaf 13422362643))) (.fork (leaf 13422977096) (.fork (leaf 13690830867) (leaf 13691412556))))) (.fork (.fork (.fork (leaf 1794067) (.fork (leaf 15033171987) (leaf 15033589856))) (.fork (leaf 876563) (.fork (leaf 1925139) (leaf 1204331)))) (.fork (.fork (leaf 942099) (.fork (leaf 1990675) (leaf 1204339))) (.fork (leaf 10200834072) (.fork (leaf 10939990040) (leaf 94568200896536)))))) (.fork (.fork (.fork (.fork (leaf 95667712540696) (leaf 100065759117336)) (.fork (leaf 10201030680) (.fork (leaf 12550602776) (leaf 10201096216)))) (.fork (.fork (leaf 13087473688) (.fork (leaf 109961363914776) (leaf 112160387203096))) (.fork (leaf 117657945423896) (.fork (leaf 14698086424) (leaf 123155503644696))))) (.fork (.fork (.fork (leaf 10201423896) (.fork (leaf 15771828248) (leaf 10201489432))) (.fork (leaf 16308699160) (.fork (leaf 11543085091) (leaf 11544059948)))) (.fork (.fork (leaf 11677319203) (.fork (leaf 11678277678) (leaf 12214255651))) (.fork (leaf 12215148598) (.fork (leaf 483363) (leaf 1531939))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1335355) (leaf 1532067)) (.fork (leaf 1597475) (.fork (leaf 1335363) (leaf 13422362659)))) (.fork (.fork (leaf 13423108168) (.fork (leaf 13690830883) (leaf 13691543628))) (.fork (leaf 14362001443) (.fork (leaf 14362632278) (leaf 1794083))))) (.fork (.fork (.fork (leaf 1794211) (.fork (leaf 15033172003) (leaf 15033720928))) (.fork (leaf 876579) (.fork (leaf 1925155) (leaf 1335403)))) (.fork (.fork (leaf 1925283) (.fork (leaf 942115) (leaf 1990691))) (.fork (leaf 1335411) (.fork (leaf 1990819) (leaf 12550766636)))))) (.fork (.fork (.fork (.fork (leaf 11543273516) (.fork (leaf 109962706092076) (leaf 11543601196))) (.fork (leaf 11543666732) (.fork (leaf 11677425710) (leaf 12550783022)))) (.fork (.fork (leaf 11677491246) (.fork (leaf 13087653934) (leaf 109962840309806))) (.fork (leaf 112161863598126) (.fork (leaf 14698266670) (leaf 11677818926))))) (.fork (.fork (.fork (leaf 11677884462) (.fork (leaf 12214362166) (leaf 13087719478))) (.fork (leaf 109963377180726) (.fork (leaf 112162400469046) (leaf 12214689846)))) (.fork (.fork (leaf 548923) (.fork (leaf 1597499) (leaf 1531971))) (.fork (leaf 1597627) (.fork (leaf 13422362683) (leaf 13423304776)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 13690830907) (leaf 13691740236)) (.fork (leaf 14362001467) (.fork (leaf 1794107) (leaf 15033172027)))) (.fork (.fork (leaf 15033917536) (.fork (leaf 876603) (leaf 1925179))) (.fork (leaf 1532011) (.fork (leaf 942139) (leaf 1990715))))) (.fork (.fork (.fork (leaf 1532019) (.fork (leaf 13422362691) (leaf 13423370312))) (.fork (leaf 13690830915) (.fork (leaf 13691805772) (leaf 14362001475)))) (.fork (.fork (leaf 1794115) (.fork (leaf 1794243) (leaf 15033172035))) (.fork (leaf 15033983072) (.fork (leaf 876611) (leaf 1925187)))))) (.fork (.fork (.fork (.fork (leaf 1597547) (leaf 1925315)) (.fork (leaf 942147) (.fork (leaf 1990723) (leaf 1597555)))) (.fork (.fork (leaf 112163608428616) (.fork (leaf 14698479688) (leaf 123158724870216))) (.fork (leaf 13422649416) (.fork (leaf 15772221512) (leaf 13422714952))))) (.fork (.fork (.fork (leaf 16309092424) (.fork (leaf 14698512460) (leaf 123158993305676))) (.fork (leaf 13691084876) (.fork (leaf 13691150412) (leaf 14698594390)))) (.fork (.fork (leaf 14362173526) (.fork (leaf 14362239062) (leaf 15034179680))) (.fork (leaf 1794155) (.fork (leaf 1925339) (leaf 1794163))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1990875) (leaf 15033262176)) (.fork (leaf 15033327712) (.fork (leaf 1990763) (leaf 1925235)))) (.fork (.fork (leaf 112) (.fork (leaf 97) (leaf 9329221763))) (.fork (leaf 9866092675) (.fork (leaf 13087318147) (leaf 9329238147))))) (.fork (.fork (.fork (leaf 9866109059) (.fork (leaf 13087334531) (leaf 9866141827))) (.fork (leaf 10939883651) (.fork (leaf 13087367299) (leaf 10939949187)))) (.fork (.fork (leaf 13087432835) (.fork (leaf 1089541) (leaf 37935634227203))) (.fork (leaf 81923079708803) (.fork (leaf 108311895646339) (leaf 79187223900077411688054791)))))) (.fork (.fork (.fork (.fork (leaf 91819355463811) (.fork (leaf 109411541508227) (leaf 117877573070759544562450567))) (.fork (leaf 22541666164743) (.fork (leaf 40134925950983) (leaf 22541666164741)))) (.fork (.fork (leaf 40134925950981) (.fork (leaf 85221614641283) (leaf 85221748859011))) (.fork (leaf 94018647187587) (.fork (leaf 111610833232003) (leaf 95118293049477))))) (.fork (.fork (.fork (leaf 112711552835717) (.fork (leaf 119690002524450360552145028) (leaf 119691183116071077963448452))) (.fork (leaf 25840603750407) (.fork (leaf 96217938911367) (leaf 113811198697607)))) (.fork (.fork (leaf 120294539230241169366663302) (.fork (leaf 9346855575561) (leaf 44531361882121))) (.fork (leaf 85222151577731) (.fork (leaf 85222285795459) (leaf 98416693764227)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 116008879808643) (leaf 122109329903209914249134212)) (.fork (leaf 30238650327047) (.fork (leaf 100615985488007) (leaf 118208171532423)))) (.fork (.fork (leaf 122713866609000723063652486) (.fork (leaf 122713866717090412722577554) (leaf 122713866717087114120544390))) (.fork (leaf 31337759301653) (.fork (leaf 31337759301641) (leaf 3959660571))))) (.fork (.fork (.fork (leaf 3959676955) (.fork (leaf 10537361555) (leaf 10537361547))) (.fork (leaf 12550643867) (.fork (leaf 14698127515) (leaf 10671579275)))) (.fork (.fork (leaf 12550660251) (.fork (leaf 10403078283) (leaf 12550627475))) (.fork (leaf 14698111123) (.fork (leaf 14698111115) (leaf 88521223397525)))))) (.fork (.fork (.fork (.fork (leaf 88521223397517) (leaf 103914386186389)) (.fork (leaf 121506572230797) (.fork (leaf 88521357615255) (leaf 88521357615247)))) (.fork (.fork (leaf 122606352326811) (.fork (leaf 125736550106432867944038544) (leaf 88255274414894044227608610))) (.fork (leaf 125906229502117) (.fork (leaf 125905692565637) (leaf 125906229436549))))) (.fork (.fork (.fork (leaf 30239724216359) (.fork (leaf 30239724199943) (leaf 88859811120685952419553314))) (.fork (leaf 127005875364007) (.fork (leaf 89464347790445215167578120) (leaf 92919941079177)))) (.fork (.fork (leaf 97318121824393) (.fork (leaf 128104984289447) (leaf 90068884532267569981440010))) (.fork (leaf 103915460059301) (.fork (leaf 129363770354696766184784012) (leaf 61027123585067))))))) (.fork (.fork (.fork (.fork (.fork (leaf 61026049810447) (leaf 61027123585063)) (.fork (leaf 61026049777679) (.fork (leaf 105015105904807) (leaf 105015105904783)))) (.fork (.fork (leaf 131404458746027) (.fork (leaf 129968307051481475121987726) (leaf 129968307114531869905174670))) (.fork (leaf 106114751783085) (.fork (leaf 64325524299827) (leaf 93089501971846011145191444))))) (.fork (.fork (.fork (leaf 103915996995749) (.fork (leaf 134702859460787) (leaf 134702322573477))) (.fork (leaf 134702859460773) (.fork (leaf 134702859460757) (leaf 131781917195880447467733140)))) (.fork (.fork (leaf 131781917177864399489368212) (.fork (leaf 65425170161715) (leaf 135802505322675))) (.fork (leaf 135802505322663) (.fork (leaf 135802505322647) (leaf 132384387839312852956790934)))))) (.fork (.fork (.fork (.fork (leaf 132386453901671256282251414) (leaf 132386453874649108426571926)) (.fork (leaf 35737953558569) (.fork (leaf 35737953542185) (leaf 35737953542169)))) (.fork (.fork (leaf 35737953443865) (.fork (leaf 136902151184567) (leaf 136902151184565))) (.fork (leaf 138001260109979) (.fork (leaf 138001260044443) (leaf 4362592289))))) (.fork (.fork (.fork (leaf 12953575601) (.fork (leaf 12953559217) (leaf 55531042086981))) (.fork (leaf 55531042021381) (.fork (leaf 125907840311429) (leaf 136617030286623793684693124)))) (.fork (.fork (leaf 136617030286625992707948676) (.fork (leaf 1630279) (leaf 47833655336967))) (.fork (leaf 127007486173319) (.fork (leaf 137221566992414602499211398) (leaf 57729259987013)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 57729259986953) (leaf 57729259970569)) (.fork (leaf 57730333810761) (.fork (leaf 99135164195684672269221896) (leaf 99135754491495030974873608)))) (.fork (.fork (leaf 119310502125705) (.fork (leaf 119310502109321) (leaf 119311039013001))) (.fork (leaf 137826103698205960868233352) (.fork (leaf 138430640403998419151503498) (leaf 100344827939109294114897932))))) (.fork (.fork (.fork (leaf 130305886871693) (.fork (leaf 139035177109791426989342916) (leaf 139034586759936223286427788))) (.fork (leaf 139035177055746581992079500) (.fork (leaf 139035177109791426989342860) (leaf 100949364644900102929465358)))) (.fork (.fork (leaf 131405666967751) (.fork (leaf 131405666967695) (leaf 139639713815582235803861190))) (.fork (leaf 139639123456720932223631502) (.fork (leaf 139639713815582235803861134) (leaf 139639713815581685712470158)))))) (.fork (.fork (.fork (.fork (leaf 51132995625029) (leaf 51132995624981)) (.fork (leaf 64327135158341) (.fork (leaf 46734814781461) (leaf 102762974726248130400632852)))) (.fork (.fork (leaf 102762974726246480931749908) (.fork (leaf 121510330785989) (leaf 134705007206611))) (.fork (leaf 1761367) (.fork (leaf 65427317923927) (leaf 65427317907539))))) (.fork (.fork (.fork (leaf 47834326425623) (.fork (leaf 103367511432038389123694614) (leaf 135804653068487))) (.fork (leaf 135804116066455) (.fork (leaf 48934106603593) (leaf 48934106505241)))) (.fork (.fork (leaf 136904298930391) (.fork (leaf 136903762043081) (leaf 136904298930389))) (.fork (leaf 136903762026697) (.fork (leaf 138003407790235) (leaf 1810525))))))) (.fork (.fork (.fork (.fork (.fork (leaf 139103322218709) (leaf 139103053652125)) (.fork (leaf 143871470688569400049107100) (.fork (leaf 52232641437727) (leaf 140202699579599)))) (.fork (.fork (leaf 140202699514015) (.fork (leaf 144476007398866557538582686) (leaf 123710025179297))) (.fork (leaf 123709890961569) (.fork (leaf 123709622460577) (leaf 7718396003))))) (.fork (.fork (.fork (leaf 7718330403) (.fork (leaf 15504023779) (leaf 16309379299))) (.fork (leaf 15772442819) (.fork (leaf 15772442787) (leaf 16309313731)))) (.fork (.fork (leaf 16309313699) (.fork (leaf 59930430972003) (leaf 64328477483107))) (.fork (leaf 57731139264581) (.fork (leaf 57731139264549) (leaf 134706081079523)))))) (.fork (.fork (.fork (.fork (leaf 130307497681093) (.fork (leaf 130307497681061) (leaf 134705544192197))) (.fork (leaf 146289027247455171178430628) (.fork (leaf 1892455) (leaf 61029942616163)))) (.fork (.fork (leaf 65427989127267) (.fork (leaf 57731273482279) (leaf 135805726941411))) (.fork (leaf 62129453998121) (.fork (leaf 108807751456828358694338600) (leaf 61030211084387))))) (.fork (.fork (.fork (leaf 67627146567755) (.fork (leaf 138004616012003) (leaf 138004750229731))) (.fork (leaf 138004481728683) (.fork (leaf 139104127590573) (leaf 148707174052606756505026764)))) (.fork (.fork (leaf 148707174052606756505026732) (.fork (leaf 148707174052606756504830124) (leaf 149311710749391465442230446))) (.fork (leaf 1974385) (.fork (leaf 62129856946281) (leaf 62129856946257))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 70926084202601) (leaf 62129722695761)) (.fork (leaf 67627683438675) (.fork (leaf 67627683438643) (leaf 138005152948451)))) (.fork (.fork (leaf 138005287166179) (.fork (leaf 138005018599603) (leaf 68727329300565))) (.fork (leaf 68727329169461) (.fork (leaf 112434676557187077582389300) (leaf 139104933028053))))) (.fork (.fork (.fork (leaf 139104933028021) (.fork (leaf 136905641205973) (leaf 136905641074869))) (.fork (leaf 69826975031351) (.fork (leaf 65427854778423) (leaf 113039213253971786519593046)))) (.fork (.fork (leaf 113039213253971786519593014) (.fork (leaf 140204444672231) (leaf 136905775308983))) (.fork (leaf 140204310192311) (.fork (leaf 151729562420147570182111414) (leaf 136905775554777)))))) (.fork (.fork (.fork (.fork (leaf 136905775456473) (leaf 152334099125940578825339064)) (.fork (leaf 8389615723) (.fork (leaf 8389615675) (leaf 8523833403)))) (.fork (.fork (leaf 17114833147) (.fork (leaf 16980599019) (leaf 16980598971))) (.fork (leaf 17114816699) (.fork (leaf 16846315755) (leaf 16846315739))))) (.fork (.fork (.fork (leaf 16846315707) (.fork (leaf 16846250203) (leaf 16846250171))) (.fork (leaf 16846119099) (.fork (leaf 139105067245757) (leaf 139105067180221)))) (.fork (.fork (leaf 140204578824383) (.fork (leaf 141304358969537) (leaf 141304224751809))) (.fork (leaf 4309251) (.fork (leaf 4227333) (leaf 4260103))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4292877) (leaf 4260127)) (.fork (leaf 4342047) (.fork (leaf 4260137) (leaf 4358441)))) (.fork (.fork (leaf 4292907) (.fork (leaf 4342089) (leaf 4292939))) (.fork (leaf 4227433) (.fork (leaf 4276585) (leaf 4227445))))) (.fork (.fork (.fork (leaf 4243829) (.fork (leaf 4227453) (leaf 4260223))) (.fork (leaf 4292991) (.fork (leaf 4358527) (leaf 4407687)))) (.fork (.fork (leaf 4456841) (.fork (leaf 4538761) (leaf 4424077))) (.fork (leaf 4440461) (.fork (leaf 4489613) (leaf 4456847)))))) (.fork (.fork (.fork (.fork (leaf 4424085) (.fork (leaf 4440469) (leaf 4473237))) (.fork (leaf 4407703) (.fork (leaf 4456855) (leaf 4489633)))) (.fork (.fork (leaf 4456871) (.fork (leaf 4456895) (leaf 4424133))) (.fork (leaf 4473287) (.fork (leaf 4407755) (leaf 4489675))))) (.fork (.fork (.fork (leaf 4489677) (.fork (leaf 4489679) (leaf 4407763))) (.fork (leaf 4424157) (.fork (leaf 4489693) (leaf 4456927)))) (.fork (.fork (leaf 4489695) (.fork (leaf 4440547) (leaf 4424165))) (.fork (leaf 4440549) (.fork (leaf 4424173) (leaf 4489709)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4456943) (leaf 4456953)) (.fork (leaf 4489725) (.fork (leaf 4456959) (leaf 4489727)))) (.fork (.fork (leaf 11678081070) (.fork (leaf 12214951990) (leaf 1597579))) (.fork (leaf 14362435670) (.fork (leaf 1794187) (leaf 1925259))))) (.fork (.fork (.fork (leaf 1990795) (.fork (leaf 16643981323) (leaf 16644137080))) (.fork (leaf 11678146606) (.fork (leaf 12215017526) (leaf 1532051)))) (.fork (.fork (leaf 14362001427) (.fork (leaf 14362501206) (leaf 1794195))) (.fork (leaf 1925267) (.fork (leaf 1990803) (leaf 16643981331)))))) (.fork (.fork (.fork (.fork (leaf 16644202616) (leaf 136349643374616)) (.fork (leaf 16643981347) (.fork (leaf 16644333688) (leaf 95669054717996)))) (.fork (.fork (leaf 100067101294636) (.fork (leaf 11543207980) (leaf 13087637548))) (.fork (leaf 112161729380396) (.fork (leaf 14698250284) (leaf 123156845821996))))) (.fork (.fork (.fork (leaf 15771992108) (.fork (leaf 16308863020) (leaf 136350985551916))) (.fork (leaf 100067235512366) (.fork (leaf 117659421818926) (leaf 123156980039726)))) (.fork (.fork (leaf 15772008494) (.fork (leaf 136351119769646) (leaf 12214296630))) (.fork (leaf 12550848566) (.fork (leaf 117659958689846) (leaf 14698332214))))))) (.fork (.fork (.fork (.fork (.fork (leaf 123157516910646) (leaf 15772074038)) (.fork (leaf 12214755382) (.fork (leaf 16308944950) (leaf 136351656640566)))) (.fork (.fork (leaf 14362828886) (.fork (leaf 1925307) (leaf 1990843))) (.fork (leaf 16643981371) (.fork (leaf 16644530296) (leaf 14362894422))))) (.fork (.fork (.fork (leaf 1990851) (.fork (leaf 16643981379) (leaf 16644595832))) (.fork (leaf 117661166649416) (.fork (leaf 136352864600136) (leaf 117661435084876)))) (.fork (.fork (leaf 15772254284) (.fork (leaf 16309125196) (leaf 136353133035596))) (.fork (leaf 123159664394326) (.fork (leaf 16309207126) (leaf 136353804124246)))))) (.fork (.fork (.fork (.fork (leaf 16644792440) (.fork (leaf 15772418144) (leaf 16309289056))) (.fork (leaf 136354475212896) (.fork (leaf 16643981419) (leaf 16644923512)))) (.fork (.fork (leaf 16643981427) (.fork (leaf 16644989048) (leaf 38387613732))) (.fork (leaf 38521847846) (.fork (leaf 38656098346) (leaf 38790381618))))) (.fork (.fork (.fork (leaf 39327498320) (.fork (leaf 39595999320) (leaf 5374525))) (.fork (leaf 44834103871) (.fork (leaf 45639508545) (leaf 46444913219)))) (.fork (.fork (leaf 5751477) (.fork (leaf 5833407) (leaf 5915337))) (.fork (leaf 49263829579) (.fork (leaf 6095583) (leaf 6103631))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem bankLink {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) bank :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.pinC 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 4] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [2, 4] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 8] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [2, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [2, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 8] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [8, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [16, 32] (by decide))), (sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [1, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [2, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [16, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 5] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 9] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 17] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 17] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide))), (sz.lift (by decide) (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 9] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 3, 17] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 17, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 2 (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 6] (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 34] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 34] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 10] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 10] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 18, 34] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 3 (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 11] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 7, 19] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 7, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 11, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 0 [7, 11, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [7, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [7, 19, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [2, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 19, 35] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))), (sz.lift (by decide) (m.sepC 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 5 (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 13] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 1, 37] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [7, 13, 37] (by decide))), ⟨(sz.lift (by decide) (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [13, 21, 37] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 6 (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 14] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 2, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 14, 22] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 14, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 0 [7, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [14, 22, 38] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 7 0 [6, 5, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 7 0 [6, 3, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.sepC 8 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 0 [12, 0, 24] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 40] (by decide))), ⟨(sz.lift (by decide) (m.sepC 9 (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 1] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 41] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 1, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 0 [13, 1, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 0 [13, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))), (sz.lift (by decide) (m.upC 9 1 [13, 1, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [13, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.sepC 10 (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 2] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 26] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 26, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 0 [14, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [2, 26, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [14, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [2, 26, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pinC 12 0 (by decide))), ⟨(sz.lift (by decide) (m.pinC 12 1 (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [13, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [14, 8] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 4] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [8, 4] (by decide))), (sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide))), ⟨(sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 1 [4, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [28, 44] (by decide))), (sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 13 (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 15, 45] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 5] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 45] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 5, 29] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 29, 45] (by decide))), (sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 29, 45] (by decide))), (sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 14 (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [15, 12, 10] (by decide))), (sz.lift (by decide) (m.upC 14 0 [15, 12, 46] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 30] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 6, 30] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 30, 46] (by decide))), (sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 30, 46] (by decide))), (sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 15 (by decide))), ⟨(sz.lift (by decide) (m.upC 15 0 [14, 11, 31] (by decide))), (sz.lift (by decide) (m.upC 15 0 [14, 7, 31] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 15 0 [13, 11, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 0 [13, 7, 31] (by decide))), (sz.lift (by decide) (m.upC 15 0 [11, 7, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [14, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [13, 31, 47] (by decide))), (sz.lift (by decide) (m.sepC 16 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 16 0 [24, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 1, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 21, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 25, 1] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 17 1 [19, 25, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 1, 49] (by decide))), (sz.lift (by decide) (m.sepC 18 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 26, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 22, 26] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 2] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 22, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [19, 26, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 26, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 2, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.sepC 19 (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 19 1 [17, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))), ⟨(sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 22 (by decide))), (sz.lift (by decide) (m.upC 22 0 [30, 6, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 23 (by decide))), ⟨(sz.lift (by decide) (m.upC 23 0 [22, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 0 [19, 31, 55] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 23 0 [31, 7, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [22, 19, 31] (by decide))), (sz.lift (by decide) (m.upC 23 1 [21, 19, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 25 (by decide))), ⟨(sz.lift (by decide) (m.upC 25 0 [24, 29, 9] (by decide))), (sz.lift (by decide) (m.upC 25 0 [24, 9, 57] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 25 0 [29, 17, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 0 [29, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 26 (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [30, 10, 58] (by decide))), (sz.lift (by decide) (m.upC 26 0 [18, 10, 58] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 26 1 [18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 27 (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [26, 25, 31] (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 31, 11] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 0 [25, 31, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [31, 11, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 25, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 1 [31, 19, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 28 (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 28 0 [24, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 29 (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 13, 61] (by decide))), ⟨(sz.lift (by decide) (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 13, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 30 (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 14, 62] (by decide))), ⟨(sz.lift (by decide) (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide))), (sz.lift (by decide) (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pinC 31 0 (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [30, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 27] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [29, 23] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [29, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [27, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [23, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [23, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [15, 63] (by decide))), ⟨(sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [30, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 15] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [27, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide))), ⟨(sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))), (sz.lift (by decide) (m.sepC 32 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [36, 48, 0] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 32 0 [40, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 32 1 [36, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 1 [40, 48, 0] (by decide))), (sz.lift (by decide) (m.sepC 33 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 49] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 37, 1] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 33 0 [35, 41, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 41, 1] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 49, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 41] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 37, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 49, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [37, 41, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 50] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 38, 2] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 34 0 [35, 42, 50] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 50, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 38, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 42, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 50, 2] (by decide))), (sz.lift (by decide) (m.sepC 35 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 35 0 [34, 33, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.upC 35 1 [34, 33, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 35 1 [34, 43, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 1 [34, 51, 3] (by decide))), (sz.lift (by decide) (m.upC 35 1 [33, 51, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 35 1 [43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 37 (by decide))), ⟨(sz.lift (by decide) (m.upC 37 0 [36, 33, 53] (by decide))), (sz.lift (by decide) (m.upC 37 0 [33, 45, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 37 0 [33, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 0 [45, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 38 (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.sepC 39 (by decide))), (sz.lift (by decide) (m.upC 39 0 [38, 35, 55] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 39 0 [38, 55, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 0 [37, 35, 55] (by decide))), (sz.lift (by decide) (m.upC 39 0 [37, 55, 7] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 39 0 [35, 55, 7] (by decide))), (sz.lift (by decide) (m.upC 39 1 [38, 37, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 1 [38, 37, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [38, 35, 47] (by decide))), (sz.lift (by decide) (m.upC 39 1 [37, 35, 47] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))), ⟨(sz.lift (by decide) (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))), (sz.lift (by decide) (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 41 (by decide))), ⟨(sz.lift (by decide) (m.upC 41 0 [40, 57, 9] (by decide))), (sz.lift (by decide) (m.upC 41 0 [33, 57, 9] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 0 [40, 34, 58] (by decide))), (sz.lift (by decide) (m.upC 42 0 [34, 58, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 42 1 [40, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.sepC 43 (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 41, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [42, 41, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [42, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 43 0 [41, 35, 59] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 43 0 [41, 35, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [41, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 43 0 [35, 59, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [42, 47, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [41, 47, 35] (by decide))), (sz.lift (by decide) (m.upC 43 1 [47, 35, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 45 0 [41, 37, 61] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 45 0 [41, 37, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 0 [41, 61, 13] (by decide))), (sz.lift (by decide) (m.upC 45 0 [37, 61, 13] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 41, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 1 [47, 41, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [47, 37, 61] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 37, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 45 1 [47, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.sepC 46 (by decide))), (sz.lift (by decide) (m.upC 46 0 [42, 62, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))), ⟨(sz.lift (by decide) (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))), (sz.lift (by decide) (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 46 1 [47, 42, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [47, 42, 62] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 42, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 46 1 [47, 38, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [47, 38, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 62, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 48 0 (by decide))), (sz.lift (by decide) (m.pinC 48 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 52] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 56] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [49, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 52] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [50, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [50, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 16] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [52, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [52, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [32, 16] (by decide))), ⟨(sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [50, 16] (by decide))), ⟨(sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))), (sz.lift (by decide) (m.sepC 49 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 33] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 17] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 33] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide))), ⟨(sz.lift (by decide) (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 57, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 33, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 58] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 34] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 34] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide))), ⟨(sz.lift (by decide) (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 34] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 34, 18] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))), ⟨(sz.lift (by decide) (m.sepC 51 (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 55, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 19] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 55, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 19] (by decide))), (sz.lift (by decide) (m.upC 51 0 [55, 59, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [55, 59, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [50, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 59, 19] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 51 1 [50, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [49, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 59, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [49, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [59, 35, 19] (by decide))), (sz.lift (by decide) (m.sepC 52 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 52 0 [53, 48, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 0 [54, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 0 [48, 60, 20] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 53 (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 61] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 49, 37] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 53 0 [55, 61, 37] (by decide))), (sz.lift (by decide) (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 1 [49, 61, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [49, 37, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [61, 37, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 54 (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 62] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 50, 38] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [55, 62, 38] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 62, 22] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 54 0 [55, 38, 22] (by decide))), ⟨(sz.lift (by decide) (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))), (sz.lift (by decide) (m.upC 54 1 [50, 62, 38] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 54 1 [50, 62, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 1 [50, 38, 22] (by decide))), (sz.lift (by decide) (m.upC 54 1 [62, 38, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 55 0 [54, 51, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 0 [53, 63, 39] (by decide))), (sz.lift (by decide) (m.upC 55 0 [51, 63, 39] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.sepC 56 (by decide))), (sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide))), ⟨(sz.lift (by decide) (m.sepC 57 (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 61, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 25] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 49, 41] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 57 0 [59, 49, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [61, 49, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [61, 41, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))), ⟨(sz.lift (by decide) (m.sepC 58 (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 62, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 26] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 50, 42] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 58 0 [59, 50, 26] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 42, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 42] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 59 (by decide))), ⟨(sz.lift (by decide) (m.upC 59 0 [51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.pinC 60 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 60 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [61, 62] (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 56] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [62, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [62, 52] (by decide))), (sz.lift (by decide) (m.upC 60 0 [56, 52] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 0 [56, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [52, 28] (by decide))), (sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide))), ⟨(sz.lift (by decide) (m.sepC 61 (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 57, 53] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 29] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 53, 45] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 45, 29] (by decide))), (sz.lift (by decide) (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 45] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 53, 45] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 45, 29] (by decide))), ⟨(sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))), (sz.lift (by decide) (m.sepC 62 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 54] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 54, 46] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 54, 30] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 54] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 58, 46] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 46, 30] (by decide))), (sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 63 (by decide))), ⟨(sz.lift (by decide) (m.upC 63 0 [62, 55, 31] (by decide))), (sz.lift (by decide) (m.upC 63 0 [61, 55, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 63 0 [59, 55, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [62, 47, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [61, 47, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 63 1 [59, 47, 31] (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 0 (by decide))), (sz.lift (by decide) (m.conC 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 0 0 1 (by decide))), ⟨(sz.lift (by decide) (m.conC 1 (by decide))), (sz.lift (by decide) (m.bitC 0 0 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.conC 2 (by decide))), (sz.lift (by decide) (m.conC 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 0 4 (by decide))), ⟨(sz.lift (by decide) (m.conC 4 (by decide))), (sz.lift (by decide) (m.bitC 1 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 3 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 0 0 (by decide))), (sz.lift (by decide) (m.bitC 5 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 6 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 6 0 1 (by decide))), (sz.lift (by decide) (m.bitC 6 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 7 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 0 1 (by decide))), (sz.lift (by decide) (m.bitC 7 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 7 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 0 4 (by decide))), (sz.lift (by decide) (m.bitC 9 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 10 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 0 (by decide))), (sz.lift (by decide) (m.bitC 11 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 11 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 3 (by decide))), (sz.lift (by decide) (m.bitC 11 0 4 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 12 0 0 (by decide))), (sz.lift (by decide) (m.bitC 12 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 3 (by decide))), (sz.lift (by decide) (m.bitC 12 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 13 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 0 1 (by decide))), (sz.lift (by decide) (m.bitC 14 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 17 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 0 1 (by decide))), (sz.lift (by decide) (m.bitC 18 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 18 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 0 3 (by decide))), (sz.lift (by decide) (m.bitC 19 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 19 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 3 (by decide))), (sz.lift (by decide) (m.bitC 20 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 20 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 0 0 (by decide))), (sz.lift (by decide) (m.bitC 22 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 22 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 0 0 (by decide))), (sz.lift (by decide) (m.bitC 24 0 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 24 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 0 3 (by decide))), (sz.lift (by decide) (m.bitC 25 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 25 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 0 0 (by decide))), (sz.lift (by decide) (m.bitC 26 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 26 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 0 3 (by decide))), (sz.lift (by decide) (m.bitC 26 0 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 29 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 29 0 1 (by decide))), (sz.lift (by decide) (m.bitC 30 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 30 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 0 (by decide))), (sz.lift (by decide) (m.bitC 31 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 31 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 0 1 (by decide))), (sz.lift (by decide) (m.bitC 34 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 34 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 34 0 3 (by decide))), (sz.lift (by decide) (m.bitC 35 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 35 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 2 (by decide))), (sz.lift (by decide) (m.bitC 35 0 3 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 36 0 0 (by decide))), (sz.lift (by decide) (m.bitC 37 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 37 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 0 2 (by decide))), (sz.lift (by decide) (m.bitC 38 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 40 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 0 2 (by decide))), (sz.lift (by decide) (m.bitC 40 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 41 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 0 1 (by decide))), (sz.lift (by decide) (m.bitC 41 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 42 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 0 1 (by decide))), (sz.lift (by decide) (m.bitC 42 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 42 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 0 0 (by decide))), (sz.lift (by decide) (m.bitC 45 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 46 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 46 0 1 (by decide))), (sz.lift (by decide) (m.bitC 48 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 2 (by decide))), (sz.lift (by decide) (m.bitC 48 0 3 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 48 0 4 (by decide))), (sz.lift (by decide) (m.bitC 49 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 50 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 0 0 (by decide))), (sz.lift (by decide) (m.bitC 53 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 53 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 54 0 0 (by decide))), (sz.lift (by decide) (m.bitC 54 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 54 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 0 0 (by decide))), (sz.lift (by decide) (m.bitC 55 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 55 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 0 3 (by decide))), (sz.lift (by decide) (m.bitC 55 0 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 58 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 58 0 1 (by decide))), (sz.lift (by decide) (m.bitC 59 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 59 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 2 (by decide))), (sz.lift (by decide) (m.bitC 59 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 59 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 0 (by decide))), (sz.lift (by decide) (m.bitC 60 0 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 60 0 2 (by decide))), (sz.lift (by decide) (m.bitC 60 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 0 1 (by decide))), (sz.lift (by decide) (m.bitC 62 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 0 1 0 (by decide))), ⟨(sz.lift (by decide) (m.conC 6 (by decide))), (sz.lift (by decide) (m.bitC 0 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.conC 7 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 2 (by decide))), (sz.lift (by decide) (m.conC 8 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 0 1 3 (by decide))), ⟨(sz.lift (by decide) (m.conC 9 (by decide))), (sz.lift (by decide) (m.bitC 0 1 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.conC 10 (by decide))), ⟨(sz.lift (by decide) (m.bitC 3 1 0 (by decide))), (sz.lift (by decide) (m.bitC 3 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 10 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 0 (by decide))), (sz.lift (by decide) (m.bitC 12 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 3 (by decide))), (sz.lift (by decide) (m.bitC 12 1 4 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 13 1 1 (by decide))), (sz.lift (by decide) (m.bitC 13 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 14 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 1 2 (by decide))), (sz.lift (by decide) (m.bitC 18 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 19 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 1 (by decide))), (sz.lift (by decide) (m.bitC 19 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 19 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 4 (by decide))), (sz.lift (by decide) (m.bitC 20 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 20 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 1 3 (by decide))), (sz.lift (by decide) (m.bitC 21 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 21 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 1 2 (by decide))), (sz.lift (by decide) (m.bitC 22 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 22 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 1 2 (by decide))), (sz.lift (by decide) (m.bitC 24 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 24 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 1 3 (by decide))), (sz.lift (by decide) (m.bitC 25 1 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 25 1 1 (by decide))), (sz.lift (by decide) (m.bitC 25 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 26 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 1 1 (by decide))), (sz.lift (by decide) (m.bitC 26 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 30 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 0 (by decide))), (sz.lift (by decide) (m.bitC 31 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 31 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 4 (by decide))), (sz.lift (by decide) (m.bitC 35 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 35 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 3 (by decide))), (sz.lift (by decide) (m.bitC 35 1 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 37 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 1 1 (by decide))), (sz.lift (by decide) (m.bitC 38 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 38 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 1 2 (by decide))), (sz.lift (by decide) (m.bitC 41 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 41 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 1 0 (by decide))), (sz.lift (by decide) (m.bitC 42 1 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 42 1 2 (by decide))), (sz.lift (by decide) (m.bitC 47 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 47 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 1 2 (by decide))), (sz.lift (by decide) (m.bitC 47 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 47 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 0 (by decide))), (sz.lift (by decide) (m.bitC 48 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 48 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 50 1 0 (by decide))), (sz.lift (by decide) (m.bitC 50 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 50 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 1 0 (by decide))), (sz.lift (by decide) (m.bitC 58 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 58 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 58 1 2 (by decide))), (sz.lift (by decide) (m.bitC 59 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 59 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 3 (by decide))), (sz.lift (by decide) (m.bitC 60 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 2 (by decide))), (sz.lift (by decide) (m.bitC 60 1 3 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 60 1 4 (by decide))), (sz.lift (by decide) (m.bitC 61 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 61 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 1 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 8 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 8 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 11 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 11 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 16 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 21 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 28 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 28 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 32 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 37 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 11 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 11 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 16 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 16 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 21 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 26 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 37 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 47 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 21 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 37 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 47 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 21 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 26 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 28 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 37 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 44 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 47 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 28 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 28 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 52 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 32 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 32 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 35 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 47 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 56 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 42 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 47 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 52 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 32 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 35 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 47 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 35 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 37 0 47 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 42 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 42 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 47 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 44 1 56 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 44 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 47 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 47 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 52 1 56 0 (by decide)))⟩⟩⟩, ⟨⟨extraU0, ⟨extraU1, (sz.lift (by decide) (m.upC 0 1 [1, 4] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [1, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 4] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [2, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [2, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [4, 8] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [4, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [4, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [8, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [8, 32] (by decide))), ⟨(sz.lift (by decide) (m.sepC 1 (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 33] (by decide))), (sz.lift (by decide) (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide))), (sz.lift (by decide) (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [2, 11, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 11, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 0 [1, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 20] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 36] (by decide))), (sz.lift (by decide) (m.upC 5 1 [1, 13, 21] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 5 1 [1, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))), (sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [2, 14, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [2, 14, 22] (by decide))), (sz.lift (by decide) (m.upC 6 1 [2, 22, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 7 0 [6, 5, 3] (by decide))), (sz.lift (by decide) (m.upC 7 0 [5, 3, 39] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 1 [12, 0, 24] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 40] (by decide))), (sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [14, 2, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [14, 2, 26] (by decide))), (sz.lift (by decide) (m.upC 10 1 [14, 2, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 11 0 [10, 9, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 11 0 [10, 3, 27] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 28] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [14, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [13, 8] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 4] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [13, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [13, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [14, 4] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 1 [14, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [8, 4] (by decide))), (sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [8, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [4, 44] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 15, 9] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 15, 5] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 5, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [15, 12, 10] (by decide))), (sz.lift (by decide) (m.upC 14 1 [15, 12, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 1 [15, 12, 46] (by decide))), ⟨(sz.lift (by decide) (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))), (sz.lift (by decide) (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [21, 25, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [21, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [25, 1, 49] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [22, 26, 2] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [22, 26, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))), (sz.lift (by decide) (m.upC 19 1 [18, 17, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 19 1 [18, 23, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 19 1 [18, 23, 51] (by decide))), (sz.lift (by decide) (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 21 1 [20, 17, 29] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))), (sz.lift (by decide) (m.upC 22 0 [20, 30, 54] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 22 0 [20, 6, 54] (by decide))), (sz.lift (by decide) (m.upC 22 0 [18, 30, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 22 0 [18, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 1 [20, 18, 30] (by decide))), (sz.lift (by decide) (m.upC 22 1 [20, 30, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 22 1 [20, 30, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 23 1 [22, 21, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 0 [24, 29, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 25 1 [24, 29, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 1 [24, 29, 57] (by decide))), (sz.lift (by decide) (m.upC 25 1 [24, 17, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 25 1 [29, 17, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 1 [29, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [24, 30, 58] (by decide))), (sz.lift (by decide) (m.upC 26 1 [24, 30, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 26 1 [30, 18, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 1 [30, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 0 [25, 31, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [25, 31, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 28 1 [24, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 1 [20, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 15] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [30, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [29, 23] (by decide))), (sz.lift (by decide) (m.upC 33 0 [37, 41, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [41, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [37, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.sepC 34 (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 42, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [38, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))), (sz.lift (by decide) (m.upC 35 0 [34, 33, 51] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 35 0 [34, 51, 3] (by decide))), (sz.lift (by decide) (m.upC 35 0 [33, 51, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 35 0 [39, 43, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 35 1 [34, 43, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 1 [33, 43, 3] (by decide))), (sz.lift (by decide) (m.upC 35 1 [39, 43, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 37 1 [36, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 38 1 [39, 34, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 1 [39, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 41 0 [40, 45, 33] (by decide))), (sz.lift (by decide) (m.upC 41 0 [40, 45, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 41 0 [40, 33, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 0 [40, 33, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 1 [40, 45, 33] (by decide))), (sz.lift (by decide) (m.upC 41 1 [40, 45, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 42 (by decide))), ⟨(sz.lift (by decide) (m.upC 42 0 [43, 46, 58] (by decide))), (sz.lift (by decide) (m.upC 42 0 [40, 46, 58] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 42 0 [40, 34, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.upC 42 1 [46, 34, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 42 1 [34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [42, 41, 35] (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 35, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 1 [42, 47, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 35, 59] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 47, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [41, 35, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 1 [36, 60, 12] (by decide))), (sz.lift (by decide) (m.sepC 45 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 45 1 [47, 41, 61] (by decide))), (sz.lift (by decide) (m.upC 45 1 [37, 61, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 0 [42, 38, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [42, 38, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 46 1 [38, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))), (sz.lift (by decide) (m.upC 47 1 [46, 43, 15] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 47 1 [45, 43, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 47 1 [43, 39, 15] (by decide))), (sz.lift (by decide) (m.upC 48 0 [52, 56] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [56, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide))), (sz.lift (by decide) (m.upC 48 1 [52, 56] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [52, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [52, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [56, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [56, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 53] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 57] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 57, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))), ⟨(sz.lift (by decide) (m.sepC 50 (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 54, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [55, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 52 0 [53, 54, 48] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 52 0 [48, 60, 36] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 1 [53, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 20] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [49, 61, 21] (by decide))), (sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))), ⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))), (sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 55 (by decide))), ⟨(sz.lift (by decide) (m.upC 55 0 [54, 53, 51] (by decide))), (sz.lift (by decide) (m.upC 55 0 [54, 53, 39] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 55 0 [54, 51, 63] (by decide))), (sz.lift (by decide) (m.upC 55 0 [53, 51, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 40] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 24] (by decide))), (sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 24] (by decide))), (sz.lift (by decide) (m.upC 57 0 [61, 49, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [61, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 41] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 41] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 41, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [62, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [50, 42, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 42, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [62, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 59 1 [58, 57, 43] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 59 1 [58, 51, 43] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [61, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [61, 28] (by decide))), (sz.lift (by decide) (m.upC 60 0 [62, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 1 [61, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [61, 52] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [62, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [56, 52] (by decide))), (sz.lift (by decide) (m.upC 60 1 [56, 44] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 60 1 [56, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [52, 44] (by decide))), (sz.lift (by decide) (m.upC 60 1 [52, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [44, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 29] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 53, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 1 [60, 54, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [62, 59, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [61, 59, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 0 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 1 0 0 (by decide))), (sz.lift (by decide) (m.bitC 2 0 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 5 0 2 (by decide))), (sz.lift (by decide) (m.bitC 14 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 14 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 1 (by decide))), (sz.lift (by decide) (m.bitC 19 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 20 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 4 (by decide))), (sz.lift (by decide) (m.bitC 36 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 51 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 51 0 2 (by decide))), (sz.lift (by decide) (m.bitC 57 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 57 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 0 0 (by decide))), (sz.lift (by decide) (m.bitC 62 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 62 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 0 4 (by decide))), (sz.lift (by decide) (m.bitC 2 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 3 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 3 1 4 (by decide))), (sz.lift (by decide) (m.bitC 5 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 5 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 1 2 (by decide))), (sz.lift (by decide) (m.bitC 6 1 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 9 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 1 1 (by decide))), (sz.lift (by decide) (m.bitC 9 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 10 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 1 1 (by decide))), (sz.lift (by decide) (m.bitC 15 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 18 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 30 1 1 (by decide))), (sz.lift (by decide) (m.bitC 33 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 34 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 1 0 (by decide))), (sz.lift (by decide) (m.bitC 36 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 37 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 1 2 (by decide))), (sz.lift (by decide) (m.bitC 40 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 45 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 1 2 (by decide))), (sz.lift (by decide) (m.bitC 46 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 46 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 1 (by decide))), (sz.lift (by decide) (m.bitC 49 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 49 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 1 0 (by decide))), (sz.lift (by decide) (m.bitC 53 1 2 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 54 1 1 (by decide))), (sz.lift (by decide) (m.bitC 59 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 61 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 1 1 (by decide))), (sz.lift (by decide) (m.bitC 62 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 26 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 32 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 52 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 26 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 28 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 59 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 22 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 32 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 47 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 47 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 28 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 44 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 42 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 32 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 42 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 37 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 37 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 42 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 42 0 59 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 44 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 47 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 47 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 47 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 52 1 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 56 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 56 1 59 0 (by decide))), (sz.holeEC 5 (by decide))⟩⟩, ⟨(sz.holeEC 6 (by decide)), ⟨(sz.holeEC 7 (by decide)), (sz.holeEC 8 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(sz.holeEC 12 (by decide)), ⟨(sz.holeEC 14 (by decide)), (sz.scStep1C 5 (by decide))⟩⟩, ⟨(sz.scIncC 6 1 (by decide)), ⟨(sz.scIncC 7 2 (by decide)), (sz.scIncC 8 3 (by decide))⟩⟩⟩, ⟨⟨(sz.scPropC 9 3 (by decide)), ⟨(sz.scPropC 10 3 (by decide)), (sz.scPropC 11 3 (by decide))⟩⟩, ⟨(sz.scIncC 12 4 (by decide)), ⟨(sz.scPropC 13 4 (by decide)), (sz.scCapC 14 (by decide))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
end Packed33Bank.Shared0


namespace Packed33Bank.L0Data
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def s0 : Replay.Store :=
  C5SharedInput.rootMap (Replay.get Packed33Bank.Shared0.bank) (C5SharedInput.unpackIndex 32 0x53a013a871d418e808eb043a003a87ed03ed703da0dda82ed00ed61db40db502da0cdaf04da00da87ad41d680d6b0d5a055a80ad072d7065a025a822d002d61f340f35039a0d9af82cd00cd43a6a0d340535864d024d402683c6b838d018d43468146b011a0e1a830d010d7820d000d43faa0fd407d586f502f5407a83bab83750175433a813ab00ea0f6a83b501b57e1ad40ad5016a87350335604d418d5046a006ae1f540f5503aa0daac16a806aa1d540d55e0554195504aa8055079560e5406550d2a052ae02541c55062a022ac10a800aa1f940f95f03ca0dca82e5407283b2b06ca02ca86650265700ca0f4a83a501a561a940a95014a0e4af064a024a8225002561f140f15038a0d8ae0b1403150e8a068ac0a28322a09140115fc3c281c2a06150d0a050ac0428382a0c140415c1028002a1fe40fe581f906f9417c807cbc3bc81bca05e50cf204f2c03c83dca0ee406e5c35c815ca02e41ce583390139431c811cbe00e41f6507b281d906d960b6403650eb206b2e0564196504b200b2c3cc81cca06641a65e0a6402650e320632c08c810ca00641fa5c1f480f4a1ba40ba580e9076941b480b4bf0cd204d2806943d481d4b03520d5282a900a970e52065281290229600a41f2507920392f0d92059280c943a481a4b02920c928249004970f1207128189068960a2402250e120612f810902094004a1fc40fc581f106f141788078b8771037140b88338b04e200e287b103b1781b106b141588058b0e62066281310231700620fa283d101d161b440b4501a20ea2ff06a202a2865141288028b0f220722819106917052201228711031160444084500220fc2f07c203c286e141708070b0ec206c281610661704c200c287a103a1606841a8505420142f872103214090a0884008587c103c140e08360b82c100c143a081a0b02820c828241004178781038140c08340b0502010287010301702020402800107fe60ff807f90dfc05fcfc07f03bf20df902fc0cfcc13f003f21ef80ef9c0df035f20af802f9873e033e409f031f3c11f001f21f7907bc03bcc36f016f203781d79c1af00af219780979805e079e41cf00cf3e1a780a79013c871e031e604780879003c0fdce0fb807b90ddc05dcc07703b720db805b9e19b809b900dc0f5cc1d700d721ab80ab9c057039720cb804b9822e002e43e701e73f81ce06ce4167203381d39834e014e432701273804e078e41c700c730d1c051c808e070e7830e010e4107200381fd983f601f6437b017b380f6077641bb00bb30cec04ec807607b67c1db00db21ad9056c016cc39b019b204d818d9c11b001b21f580f5981d606d6416b006b3c3ab01ab2055819598256005643cb01cb381960696414b004b30e2c062c811602167e00581f9907cc81e606e660b9803990ecc06cce0598199904cc00ccc3d301d3206981a99e0a9802990e4c832601266089800990f8c078ce07181b19058c018cc3a301a3205181919f048c008c878641c300c330d0c050c808607067060c020c8206000661fe80fe903f40df4f05f401f4877a037a605e819e904f400f4e1ee80ee903740d74c15d005d21ce80ce9ff02740c74823a401d03ed307b403b486da02da701b40eb4835a015a61968096900b40f34f07340334869a414d004d30e340634811a021a700340fd483ea01ea61ba80ba901d40ed4f836a016a4335209a801a987aa03aa40d50355382aa00aa43950195302540454802a07ca783ca01ca43650165301940e94834a014a70c940494804a078a60e2806290d140514fc045038520c2902140414c00503f920fc807c9c3790179203c81dc983720172433901393c03903d920ec903640d64c159005921cc80cc9c0990119200c81f4983d201d2436901693e03481d4906a4815206526094801490f240724e06481a4905240124c3890189204480849e00481f8907c403c4c3710171203881d89c1b100b1219880989806207a241d100d13f86a202a2405121c880c8981220222401103e1383c201c243610161301840e8483420142786420242402121e080e09818206824141004138702030240810101300040ff883fc01fc7c37e017e203f10ef806f8c0be033e209f001f1c3de01de206f01af182bc00bc439e019e3c09e031e208f000f187dc03dc40ee036e382dc00dc43ae01ae302b80cb8825c005c7e1e700e710338869c029c602701c7106380238e087000710fd807d8c0f6037620bb003b1e1db00db102d8866c026c601b01eb107580358e1ab00ab101580e58c1960096208b000b1f0f98079881cc43660166301980e98834c014c70c980498804c078c60e3006310d180518f01180e18830c010c6083000310fe807e8e07d01bd105e801e8c3ba01ba205d019d1fe09d001d10f6883b401b461ad00ad101680e68e0cd004d10c680468c01a03ea20f500751e1b500b5101a88754035460550195104a800a8e1e500e5103280d28c14a004a21c500c51f02280428801443f201f2303c80dc882e400e470ec806c8816406646099001910f480748f03480d4882a400a461c900c9102480448e00901f1107880388c3620162203101d11f8344014443222091001118784038440c2034238284008443820182302080408800407f8783f801f8437c20be003e18778037840bc033c38278007843dc01dc303700d7082b800b87c39c019c204e10c700470c01c03ec20f600761c36c016c203601d6183580158432c012c3c02c03cc20e60066186980298404c038c383180118410c000c30fd007d081e806e87f05d001d0876841b400b430cd004d0806807a870750035086a802a8602a01ca106500250f0450005087c841e400e430d90059080c8074870690029086480248601201e2107100310f86880288404421c200c2181080208400403f8383f001f043780178301e00ee083700170786700270403803d830760036086b002b0701600e6083300130608c000c10fa007a0fc0e8036820b4101a00ea0c1a800a8219400941c02803c820e40064186900290404803883c18800882084100200fc0c1f000f021b800b81c07003b020d80058186600260403003d03e0e8006810d4082a000a061c800c8102400440e00801f0107800380c3600160203001d01e0d0005010c800480c02003c020e000601c3400140202001c0183000100410000003ff).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x93d079e822f412c63b2916988d8a47c52084106d087ed418360e1b048d85fcc14160e0b0fdd82cec177629289d94c354c2ffe0bf3060585fcc1416093b075d831ec525308a31894c214c1b660bd29f14c200414023ec89b14c354c2ffe27c90bf98332c3f7627b105e9837c4169608cb05058342c167617bb0451836cc10a527c986a985ffc1296093b075d837c41146085313d8836cc1b9631c985e98342c1cf53ec986a985ffc48922549186485fcc1836093b075d831d43f6a08a3042983a345d1130c98bf8821942ffe0ccb0bf589ec41e1209c90fd885f9413d60a0b070d8a5c24a93086506a985ffc16520a3105f88252c169617f3050587eec13d60b3b05e985f9410e608a29224c5fc410ca0f6515c483e2418920bf105e08352c10160b0a95c4c354c2ffe3b0904518268c1d1a22890bf98306c1d761fb504298ba26185a0db3059a82f4c3fd6080b043d48a262fe20d53066585fac18760f090fe187ec41b660b35042987ed444a20bba9d84c34ec5613080b1984c23ac13892309840085fc418ba1fdd046d82b6c13b617f305058342c12960ecb048589ec45a62320986f882fc478130931173883c22681317f31204c3aec6e213809843285ffc1e4a0bc315f84ffc664020be3048c4dfc618ba0d53121885ffa57e30c5d0bff828e415560eab0bf98202c12760ebb066d8228c7de30c531778c24f43fb936f1862e8354c127a086305e988bc610ca17ff079282f0c11460a39049d8c3c62fe60aaa9078c378c74e13f71862e8354c2ffe0ccb07658372c2fe60a0b0685824ec1d760adb073d8b0c252e30c750fda83a3416693e71873187f725ce30bb11b38c2cc41081267187648f98274e30c6305e94a9c62ffe2ab104e18f1c61aa617ff04a582d2c119617f305058342c3f760b3b0bdd8fac24f6317f1043282ca412520f0891d8c354c2ffe0ccb06e585fcc1a16093b075d839ec7d6308a31758c214c18a609e31d58c20cc17a52ab1862e8252c71220c5d04658fb441a16093d0bdd8314a616317f104328354c2ffe0f89042485f941e4a0bd30431885827a63093105f84b4c6100208e104f08210272630c5d06a985ffc17e60c0b048585fcc14160d0b049d83aec18f609db1618c314c3fba2431849e8218c506308a31818c2f0c17a520318ff882d4c1d4e09a707bd833ec140e0c87068b8359c67022c0105ce85fb417da0e89111085f4a7da30c5d06a985ffc12960b4b046585fcc14160d0b046d87eec167617bb0fee8228c18a60bc317a8c218c17a53751876589d4614160ada9da8c29746e4208231e8848d462fe60a0b046d87eec167636209ca8c20041ac20ce104204854610ca17ff045483e3417c20df1063a8c9461e96225187058246a78a308650bff822a41f1a0be10751837c45a220b3a9fc8c7f745f230e6306294de4610ca0eb90bff4ee4614ba0b59067e8316247232d910bff4f64612620f0896c8c3e3417c225111d08831d2532309eb18c8c282c1b75219187c68da427d2308db0fee4ba46169a0bcc9b48c850461823ac11548c362c189617f306858236c3f7608bb1b104e2463fba28918bf98236a61230f2505e94824611463f119070836ea5e2317e30fee4dc4618c60c529388c219411520be112888984417e13d11857e82dca5a230a0b05a54d44611aa1fdc9288c21942ffe08a905f083e341da13e1186c78204c129d361187688984654220b4a9d08c386c54230a0b07c54c846682209ba9108c5fcc1d753c11875d8b0462fe60a6a9a08c202c17352411842e82fb45ec1281185a982dec15f60f7b077d8259c1e2e386110304af8616a60a07058383dec2ff60e2704b38325c152a085d07ce82fb46cc12ee18ff8830a44cc20a9505f682c9c10ba17fb04734b38610ea34e1859d8282c1c3538e1864e828a251c31fdd07218268a41c30a0b059d4fd865e020e8897b0c22742fa537618ff882d4c120e0d2705b383c5c40c20e8907ce830a4153a0a95055985f4a42c30a4305994f9861eb20a389730c7f041281366186b985f4a4cc31ff105a982a74185217d3054a8345c1ef60e269230c3bec1a4d386187ce82fb460c30a9d0be94818616ce0f171600821726f430ef906e385f1c1ef60efb062382d1c19b20ad89ad0c20042fe20865042083c241d420d2907684ba8610ca0e2506428201275430f5917004aa86100217f104888344419a12ca197e08269a69430a9107844928615b60a0b063d4a286192a2c0104ce8fc861a2e2f2187bd8259a6e43089d04118323276430c5d06a985ffc17e6312118604b48618ba0d530bff8332c428231218bf982e0c1f062d009710c3c941071362191408df024c430c5d0fee82cd449020cda9110c5e9414513c2184008d0042fe13421840083d84610138218bfa827d250430801074082adc6f813fc18bf482e625f830cfb06b34df0618ba0d531ee083e0c7d82268105e94f70610ca0c5d06a985ffc19460ea305c18870619e60bd29f60c31741aa617ff07c18be02758308010bf8821944a82084107c883d841da22d81079483c2261830865062e8354c2ffe0bf306058242c2fe60a0b0685824ec18f609db1c20495062fe20ee11cc08b6041e1121418432831741aa617ff066583b2c1b9617f305058342c12760adb073d8e10645020bd3067989a041d462f8184e187f726f030c9d074449e067d020a589dc0c32742fda0e8899c0c7fc419520aa907444b60610ca0d29062883b427303086507948224413a12181960083e727d030a5d054183c0c14792681843285ffc19e60a4304d148a0610ca17ff047982f0c1d452481840587faa71030ee1056a831d261030ee10420482062fe6085a9f80c3d6410712f0187bd8281a6e031fdd04208276c1a16090a9980c5fcc1d7608529e80c220c1ab12d01849d8328a6a0308650bff826141a060f989880c2194158a08850bf24b80610ca17ff065c87f627403086507928c8062ffe0bc3071c4f006193209409600c900416a5340194008210248030ef304f985f4a50030c0b050583b2c1e11) (ReplayFast.packedGroup 6 0xeeb06e58ff5278eb08010bf8831741aa635b504c08344416220f370fee8e02411b60adb0bf98282c1d760c7b16dace9c418a535b5995a896d610020c5d06a985ffc10820bf31c9885fcc17060f83049d8228a656b08010bf88219418ba0d530bff83e54147e2b95101a8318c72ca17f30515822ac15561fbb05e983c94178638350bf283e24198a3ef905f883d6410a60d4b07a5820e417c6080b07058246418560f2b07b483e62706b09eb05058c0d616963d30901ac318c6fa93fd5878482c942fc937d58bf88354c43aa0bd30fdd839ec2fe60d0b04a583aec1b960df11df28214a43ab08650bff83c94178639551f7c82fc410a6094b06a582d2c1e960be30bf98202c14160e0b0515822ac155608eb04f583cac2fca0f59041c824641f320e7904e24e55610ca2e550bf983dac1dd634e4972ac5fc4199608ab055583c242fe20865182a85f9413d60a0b05a5899c41be130558bf8825e41eb20a390764837c456120d4a95cac5fc410ca0d530bff8314c1d7609bb06dd85eec7df217f304058282c1a160ccb045582aac3f760b9b04f58232c1be20931078482c941d9217e5138a82f4c17863e60938acf4641aa53b1586a985ffc742a0c53075d826ec1b7617f304058282c3f760b9b059d8268c45022b1905e94e8562fe20d5306318939447ca17f304a5824ec1d760df111408214c17a60e7b06858372c77cb0f090bd88cf963f6229c491f2c5fc410ca0d53066587eec1e120bd3059288a041a760b3b079d8202c14160e0b047582d2c1bd60bf11a72cb0642fc924e58bf8821941aa639650bf987eec17a60f25114082cec1e760a0b070582d2c1bd60bf107c485f9272cb094b1e984a59613aa09ed1ca2485962fe20b3b045d8282c1a160b4b062582fc444cb0b8904e84f19610023b2104204d196149a0ade9232c31741cba095d06ae82d741eba32f91558837c417e236c5040085fc416020c7104388c2941f123ca5062983aec13760dbb0bf98202c14161fbb04bd827ac61613ca5862e8218c127a3e4516cc8a71410a530a5840082c04176227f89792c2dec15f60f7b077d8259c1e2e21809192c20042fe20865062e8354c2ffe2ab106f882fc4146209c113fc82c941d9217b10fd88a094127a0a4317fc8314c701230689412c5ffc598a08631f228214c538a0bc30451824ec167617f30505828ac15560b2b07cc8ffc2538b0d5305e98304c10f6080b055d4db167c0a2d849362c281c120e0f7b077d87e9c2f4e2e909662c200418a632450bdd827041a163df89062cad1467022061077d85e9c10ce254495a2c281c120e0f7b077d87e9c2f4e254585a685f32728b1fcd1d2c87e9c5e0233809f22c3aec1b7617f3050587eec167637f09922c314c157a09bb04058376a688b0a5d04ea827b451420e9d04b382d9c1ef60efb06338339c114e0aad051e83df41ee92d85840085fc410ca0d5304548d2141c8a09450bf283bac13d617f3050582fcc169608411642c2cc417e13485840085fc45562393106f882fc410820cc1051889fe41d9208d106c583e2c189617f305058342c3f760dbb045d8dfc418a53e05840085fc410ca0911068882c44161208a904688362c1f1617f3050587eec1b7636f106294ffe61a1608ba97fcc3174127a209893fcc5fc47ee20f0895fcc5ffc18ea34e104d14f7e611960bf096fcc202c1e3535f986a985ffc17863ec118fcc928417a521f98bf9824ea7df30ebb0bdd85fcc1a160ccb04658fde265f308010bf88360417a217d106848383c161e30e8987cc8ec478e23f7993d882fc25ef308010432831742ffe08a907c682f846eb20995141c8fee41eae0dcf050f8387c13de097711848c7a445d2247904208e164194208751d088944248f3080106e083b0417e2261104e84fee6100217f10bff886e455720d11058882c241e6e0ab7155089f641f1609c318c88bfa243730f91128889c441f160a0b06dd8e36255730c5d06a985ffc7c720853062985e8c72720bf104a582d2c2fe60a0b046d87eec16760ea304d188a041f063ec10419820bc17a53939840085fc417a20dc1136c4f8e6100217f106dd85eec14160d0b07c58232c13a20df105f883b042fa226d8941cc31742ffe0f3d069e8bf6618a637d99f888268a4fb308010bf883a041a220b11058483cdc5542380906c58312c2fe60d0b046d87eec11762820936cccb6475b317f3156cc3aec71b132d9840082fcc1996084104178a36471b30ccd06294a3662fe20dbb050583e2c5eb32d811ec84dd66100217f111c8831d41a220a1b070d8246c10160a0b07058322c1f160f4b04e882fc417120cc107484e96640c21fcd192cc3bec10cd2259866a8210278b308711a2c4b166182608529a2cc31c418252459873182af270b30801062e824d41b421fdd06f88de6611b627998bf98252a77330ebb17c84ae661542083899ccc27ac14160dbb1b884b66610ca17ff079282f0c1146093b079d85fcc1c160ccb06f589ec42fc92a9986a985ffc11560cab0bf98382c12760a7b14184a2661aa60a33104cc314c1eb20ebb0bf9822aa4e3317f31d8cc22ac1eb12b1986a9820cc1c660acc9e8cc34cc15992d1986a985ffc19960dcb0bf98342c12760ebb073d8228c18a63a1985e1828cc17a53219872483b32443317b107844f06658020a94960cc25e4138934198fdd8e9c2483317f1043282c9418ca0f09042482cca5fd30c5d06a98214c18a60e7d04f1830e415560eab0bf98202c7cd2087b1d584c7a61aa60bf3060585fcc14160ebb1f34831ec5d6132e98bf982fca45d308010bf88317419ba20e905e8825dc61d32a7104f8483a618ba2d690fde8214c1d7617bb0bf98342c199608cb12b44b5a647623c7112b4c9ec41be1396984e485f9252d3093118b4c210417620f089f34c31742ffe093b075d8228c3f7a08529934c31741aa617ff17d48228c3f7a0ac304298c1a617a60ebb1fd4c5fcc3f752fa986a9824ec167617f3050587eec1b760bd304f18214a6b530ec9051c496a610020c5d06a985ffc10c6)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x27bd14704ba8e18ba17ff06c58c7f42fe60e431f4848a8e10820f9905608274269470a5d05fd8a48c2ff60c83058183b9c14792f23840582eac1771272385f985fcc1e152b238bf98cc8e19960f089191c2d4c5e4a37bd10304d48e1ce20f089291cb0443ff13923905e83e7252470b7b057d8bc941ef60efb050b83c5c417a20609511c7ee41ef60ac69111c200419b60edb04ed8202c1c160d0b073587eac1216084105dc821c42ff13bc39dbe8386a57870b030641828f247870f63051e4f70e19960ecb0bf98282c1a560c0b18e1cd30c173121c38748823427d8708010bf88317414020ac1068c8234412fa0e7d05e482cb269870801062e87fa47f821fdd101e821027e870df105f887ec463792743862e85ffc1006367c99a1c342c468709db0fee4f50e18ba0d530bff82e0c1f060aa294a1c335418e9314385988335473793e43862e85ffc5bfa27bd063a821d413460d3d1efe4f10e1b720ece9621c20043ffe0c910760833041dda0dcc9021c20042fe20865062e85ffc115230830bf98362c12960c1b049d8944413a20c75043a83a841d8208411e108242c1d920a510685837c413b60ee51dfe823541d46087d13104c20e2fe20c5d0bff82fcc199608db0fdd83c244f7a3a0307c58312c63fa0a0b06858386c11760c75043a83a8c6c070d3d043e87f72740708010bf88944413a20b910764821041d820cc1063a8c94415e1200387cb836dc5ffb3691127e8b7f24ffb0c4d065f4eff618ba0c75043a823547bfb0e350fee4b7f618ba17ff050187ff43fb929fd85c883c2263fb17ff06c58312c2fe60d0b0fdd822ec74f92afd8600829743f520869062c4b3f67f520c1a9a7ec29441da124fd846d82b6c13b617f305058342c1b160ecb04858eb0276fb2a1104e84adf62fe60d8b04e848df643f20cca9ebec5fcc1b152d7d852e82d4c1c260d130be9828f41e2e0efb05734b9f6189a0cae9b3ec380c3fb9267d85d8837c274fb27bd04d14a9f61df60f16993ec25b4149d227d844e82e7278fb0f170be982d9c69b9247d855587eec74020bd2983ec300414ba1fa90534833e26f7b1fed17b049ef610ca0d530bff823cc438123bd87bd8261a7b7b0b19049c4b6f6176208409adec24c43f620f089cdec31d464a20bf098dec31c416623c209f5ec28d410812ebd877d8229a6d7b0b53050382c1c1ef617fb07138259c192e0a9507ce85f14163a17d2985ec90441f3920bd85a98254c1ca608b3073985f4a767b0a0b159ec36ec10a5333d84f4828f2467b17fb07734f4f611c60b4307594d4f63fe2090705438e3841d11313d854a826942fa53e3d8ff685f4a5c7b0f9b05058226a4c7b17f1043283ca41a520f08911ec200457320a38961ec31741aa617ff05c183e0c1145303d873182732407b0d6907cc4ff761dc6085297eec29341b3d37dd8bdd8342c11953bdd8573828f257bb17ff16708268a47bb0b591dc883a0c147935dd904083aea4bbb0a6d079a82ab418ce0a6707bd833ec12ce0b1710c04eb7613da308c956ec2194115238dc916ec21747e4217d2966ec220c147934dd844e83e7249bb0f7b068b4e37610020c5d13ae8240411020f5d076e8a7324ebb0c5d06a985ffc453a3b9d1e2e8c2741f06084304ae8237411463b6d049d82cec2fe60a0b05a5837c417e20a311d564f176100217f10bff8344416220f37070082c0448ca29cd04e1882445fd13b9d840085fc418ba0d530bff82e0c613a0911068882c441c020b0112328a73413862fe906dd8282c1f1608d0914ec200418ba099506808320416ba0add1e3a4c276100217ff1538837c417e23e1d05188919476da09c318f48210413420ca11cb285fcc15563b19061c4f8761aa633ed1a0e8f0747cea2d9905e98318c71593c1d944c8aa641eb1341d86a98efb412660f59045585fcc1ed60ebb04e2825e418a53bed9f3a89c6463d933ed8bff885b455da3e7518f685fcc755a0a4315b64c7b610ca0d53077583aec2fca0c5307928eac255db0801062e8354c12662b6d0bf983aec18a6093d1afc82cc476da31e917f489db6194208409db6cf4b44b692b6d8bf8831741aa60ccb0fdd8eab41e120bd3072e83b247011216d840085fc418ba23ad168c83c2417620ec90bd887ec445e22fad0bf982fcc755a0841072e8370446492fad86a983aec7cd208530629828cc538923ad84328354c7cea2d9905e98e2b410c63aad0bf983bac7cd217e5059289fe2755b17f104328332c155608db07848fb04164a35a89c56c219418a60ebb04dd836ec2fe6080b05058332c12f609eb120c85f927a5b0801062e8354c2ffe088106408e0b417060f8305698228c12760b3b0bf98282c19760b4b06dd837c478b208529c16c200418ba1fdd15388236c19b60df10bf98202c13420c710438832841d760eab055d8e80458b129cd840083174689a09951e66896d41b520ba90fd78f034421a3f4c9e66c200418ba0e81079b87f7454e208db1d6c82fc27e9b08010432831744b6a0da905d487ebc781a290d07928354c12623ef905f88314c129617f31a0c4b9361aa60c53075d826ec2fe6080b0fdd825ec16660bd29a26c200410ca0c5d0fff8f1d41b520ba9062b8395c10ee0c2f04d782ebc3f5e086f04b78f034421a290d051283c94791a17f304a583aec17e20c53061887e8c108a3f0c9e46c354c3f760bd306318314c511b09311f7c4c2361cda09d510624fc361d9e0dc506dc823a41df22b0d86e382f1c1ef60cfb05038345c124e33811e0c4a43610ca310d9c1a85f92421b17f104328354c2ffe0c6507c483b1417e22f7504a54f0362fe2086511fa8314c1d7617bb0bf98342c19960aab046583c241be20b25076487f6247eb17f104328354c2ffe2cf505f88252c169617f305058332c15561fbb04f583c24164a08391d0c85f9259eb086506a985ffc18c633750632825e456ea2f758bf982aac3f763031041c4add61ed609c499bac21941aa617ff1f3a82f4c1e4a0bc30bf2820e461e20eea9f3ac5fc410ca1fbb073d85fcc1a16) (ReplayFast.packedGroup 6 0xea29b5dc354c2ffe094b049d83aec1d46085306d982f4c10f60e7b04058342c1cd60dcb13cd8dcee2fe2396506f883c2459c633e4919dcc4ec2fe60f6b1b35825844716396504e24c4ee4f36395a909dc21944a6608a90bf887fc410ca0d53146d82a346cd6096118ed85fcc19961fbb1ecd82f4c152a0e2707bd8281c1d1208c907848c4347bb70d530bff85ecc10e608531f8883a8a63b717f104328354c2ffe094b0775824ec1d760df10bf283a8c10a609c906fc836cc765528db8bf8821941aa6279b1cad85fcc12960eeb075d837c42fca085304e4837e42f663b2a9cadc5fc43fe20d53066587eec17a63d9b054a8389c164e0f7b0bfd8281c11ce0e8907ce823241e3a0f090557824c41bc63ef9042949e6e12c2366a9dcdc28942fc92b9b86f585f926737094b156c82fc27b370a2505528dfcc2f9d259b8ff88af841d120da5177089e4a7d37085306d983a8a6d370dcf156e8d26c6ec20efb0767823a45f962cea9a4dc293459d5249b96f58354a713737cb14b58d9ac1b9e2add1f8589ec479d608af129983b3c2fe21ff1043285ffc4bd60a9505128c06c1d1208c9075283c242f9e241b07628250c2fca09a306f58382c1e75241b91f982abc14da2cea980dc281c120e0d0707bd83bec1bf6098704a382b9c1c8e0cd911754b7ae15561fbb1bd9497ae1c4e0927069383dec19f60efb06238339c1a8e0b87066c83b3c45d72f4b052e4f3ae1c9a2ceb85f082cba69d721f90751493ae1b7a0f7d051e4a3ae3fe20a5d050382b1c19ce0e8907528d64c3f720efb05c385f1c77220b59057c826f41479296b9f1582cbc17c2366b1735cab741b9d366b9d3583b3a4cd729910bf24e9ae3fe20a5d05a98371411d231ab06d282e94154a0e8905038241c160e0f7b077d85fec130e0dc7076382b9c192e3b910fdc85f4c147a29ab847182be263570a5d054a8ac341c4e0d2707bd83bec158e0ce705c38316477220b59058c828f43f7209bd057c482ae2fe20ebb1f7c85fcc1c6233229d95c21941aa60bd30fdd821ec5a5717f3040583bac15d60ca50bf24c4ae2fe60d8b07684f8ae14da0aaf16158fbcc1d9e0dc5047482a5448c22fca9615c7fc41d9e0dc504748bf2c1df609071ac983a225f972ecb052e4df2e3fe20a8d1ba589b2c1d122dcb07674f72e118617d296e5c29742ffe0f8d05978371411d23593077d8bb2e170e0ae711ee49b2e14ba0a0704838341c1ef60efb06fd8261c128e0ae70723833641d9e0dc517a5c23a44725374b8ff882d4c2ffe0f8d05c682cbc115e0a6d05578fbcc1d9e0dc5054a8389c164e0f7b0bfd8281c190e0f4706d387f9c1a2e0997047383a24193a0d5105ce828a417da17d3071182dcc76a20f3904828324a47170d6307988f3ca5b170d5306658372c2fe60d0b075d839ec18a620f104294da2e2fca08530bd98329255170b730be94ca2e140e0b0707bd85fec12ce0c9718454e22e1bc60bd29445c202c1a95308b985e82d4a411708250be94fc2e1aa617ff0665891cc2fe62b0b849d83aec13463d0b84198314a5a17093b04d14d42e1e2e3e3d10304e42e2fe20a250ff288ecc69660f089705c2d241529360b86a985ffc1a560b2b079585fcc14160e0b0fdd82cec17760ea31805c268c18a6085306d98eac26fe70d53053587eec3ff20be305e948fce10ca0d5304098fe4c1d7617f3053587eec79c61ff89f79c2894154a39330be749bce1c4e08c91fb04abce152a32f38be285f4a45e7237314794f3ce18a60f7904dd8202c18d538f38530824e251e7086506a985ffc18a620d306dd8268c1416093304f585f9246e717f1043285ffc14ca0dc906298834c13760dbb04d18202c14160943064583e2c1d220ad09139c21941d0a0a630562835e248e70d5305658372c10160d0b0755839ec6f670bd313d9c21942ffe0bc317104cece1b8a0a9491d9c21941aa617ff0628834a43fb20aab075585fcc1016088b06c5824ec10f60ad104d188a0417a6094307484d2ce1aa617ff06658372c2fe60d0b049d839ec13462281062182f4c12860ecf04578264413b135338bd682cba4a670dc507674e4ce7f260813129183aea42670d5306e983cdc1c1e2c3d059d8db4c14160ee1066a8386c18e93433862e82734132608d517884c0ce167620d305058378c567937d38fde87f724fa70c5d06a98214c18a60db30fde8318c127a28d292e9c20041d760dbb05dd85fcc14160e0b15294db4e1002093b059d822ec2fe60a0b068582fcc19960e1b06258b14a51a70bd3125087f7241a70d53049d82cec2fe60a0b0fdd836ec5b693353855083b4246a70c5d0bff82fcc121617f306858306c127609db0bda8268c1a7a1fdc9329c248412813a5386a8828a254a70bf3066583e2c12362c5384208d0844c7a0875075083b4260a70ebb11a8836ea7f27086505428204c10a5279387ce82a5411ce17fb059348e4e77220b59164983b626b271ff105a98291c168e0d2705b383c5c19b20ed9054a830a42f4a0b9d065985f4a7927081306964b24e1d7a0a3c9a49c297411ea08fd077a4a24e2fe20ccb1509831441e112f1398f48e4c26e2721910bff49c4e2ffe0f8d10014ac4e3fe20b53057d8bc941df60b1d048383c5c40c23e3d07444844e10a60ebb0bf9836ac14d60bb90ffc4a84e11560aab1d504884e2fe2086506a985ffc1c8a0af30bf24a04e3fe20afb077d8241c1e2e2323074449f8e14e2081306f88df7410a523e3840082d8415c208409af1c20042fe20bf306658c78e53fa084090f1c31742ffe274307cc8c7f41d460b991971c2cf418fa1fdc9e71c349417a52ce3843285ec4124a17f89c71c3e3415bd28e3866583b2c2fe60a0b069582b6c4e860f989db1c31ec4f792b63979183aaa66c7098705c383e1c1ef60efb06fd8345c16ce2061048b8e48a7cc70d8b042585fcc1c161fbb06f589ef42fc92263862e85ffc17e60c0b048585fcc14160d0b0695824ec18f609db07cc89ef43fba0b3d04d148e8e17e60c0b048585fcc14160d0b049d831ec13b6))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x9d1043e8d9be18963ff907514e9be6a5e0ee11a3785fcc1996263d10374d1be2ffe0c1b049d88fec71023ace9037c31741aa617ff046d8fabc18ea0e1b048d8282c1c160b3b05dd83a8c10a60c5306d987ef461ed3eaf8400831742ffe2839076087f7413a20f8b06258282c1a160e1b045d821d410fa0ea29057c3e2c73013f2f84328263c11520be106c28d4bc5ef2247906488ef0c18e9352f862e8354c2ffe25d31b698314c13460ea30419824f45b1d3a2f843283614150a0d8e9117c5ffc1d760dbb0bf98282c11b61fbb059d880be779e0ea29fe7c34144e9e0b129be7c7f7415860ea29de7c31741aa617ff06e183b0c17a626810fee4973e18321fdc9ce7c27b43faa17cc98e7cdd84439f0efb05c38abf25d9f26cf05e94db3e7d020b589367c250c13453acf96c783a8a559f0865062e8354c2ffe0ba30bd183e4c15e637d89467c21942ffe0af310698268a5e9f0e23059c4dd3e5f820e9693a7c2d4c174a0a730739834e41f3a2f2107a34d53e100208650bff82b1414c60c5305c98340c180608130bdc889cc16f209c105b44f13e18ba204f0bff4d13e17c617b105c983bc414f208049027c300c2ffa1fdc97c7c9bdc1b6d378f87bd8261c55f93b8f84008fbe41be220ab06988b6f25b1f0c5d06a98ea3c17a61fbb063d85fcc14160ebb056d8df4c10a53a8f862e8354c2ffe0ac306d987f74621e08529247c21941aa617ff055587eec17a60bc30792828e24e1f0ae9051e4ec3e1aa608db0fdd8a1da461f0c0105ac8356414423c009287c21941d0a08529487c91f41aa5310f91088236a421f17f106a9835142f71360f8bf8821943ffe091d056485f242fc93c0f8531823e2581f0c6304e64d03e2fe2086506648e5a2501f0c5d04658f1c41a161fbd0bdd8214a4fef0c5d06a985ffc12960b4b046585fcc14160d0b046d82cec2f76207704294fbde1a3208531108828aa4def08010bf882f442fa20ef0917bc252c119617f306858c3dc2f762456947bc2cac1f3130f7862e8354c11b61fbb1e5b4ddde17c63eb693bbc29c41a593b77840083aec2f7617f30685828ac11962c77070c4e5de10020c5d073e82fe43fba08db066d85fcc1016094b0715838641e420df0963bc3c8413420df0923bc258c79e53877870e831ca50ef2cb705e94c1de536e0800903bc36cc13c62ef104514dede18ba0d530bff820cc10c637d304514f6de16a60d1704cb8aa2a4b6f2b13078e8bc92536f0a3104a48350417e13eb7862e8354c1d960dcb05058342c15b60e7b1e5bcbd443fb92cb7862e8314c10a6096304f187f72616f0865069282f8c660237f29b9bc200418ba0ea906d482ea42f520c570bdb824bc3f5e0901044083d741dba2ca704c4821145fce08650bff821e4178a0eb9060085fc410ca0d53182b8e15c1b9e38d705e98971c3f76087b073d825842fe6080b068583bac1d760e6b06e58214c4f620f09077185f9459c60a250be782a5463560b190713823a41dd22c169c6bc5fc410ca0b5304d98c95c152a0e27049383dec19f60b7b0fe38345c1d2e17d30ff68945c2fe60ccb155389ec41e1217cf045282c644cd62496992bcee5c154a17f30be783aec48af0be304294e15e48e627b119ba4c15e10ca0c65150b826cc672e3c171dcbcf66c49360dce99cbc2d4c152a0e27049383dec19f60b7b0fe38345c1d2e17d30ff68945c2fe637f3124d85f3c1b9e0b19124b8ac241375249786008314c10a61fa307718378c1d660b0505578310c1b620f711b148250412c20ee918d54945e1aa617ff049d83aec18a608530fd1836cc1d660c4304514a85e1aa60bd30fdd8f05e2fe62b74960bc3dec16f60c4707a387f1c128208d91c7982c125fcf086506a985ffc1ea61fd305e28b99c16ca0f650632824cc1466397b062983b3c1d760dbb0bf98282c15560c3b155382cec2f9e08a3187382a941b9e332714e64c39e152a0e2704938349c1ef60cfb077d8311c19ce0d4705c38c59c1b9e0cd914e68258445d531678bff82f64131a1fc29733c5fc410ca0a5d05a98de44754e17cf120485fcc19960ceb13d883c24673217e5051282c94152a0dcf071382c641ef60c4707a38339c1a2e17d31b53823a413d208d9051e8308c1a7136a798d5825845f0d3aa79a048aa9e2fe20ccb05358b38c1e112ca7843285ffc1d723f269c53c2d4c1a4e0f17104582a527e4f084511938373c55ba09611c4d8da6a664f0f51170048c9e3fe20bd919438e26c12c23a4712e38b71c118a2027042982f8c1bc617cf055782a94152a0e2707bd8281c190e0e8905b883c7474a520278bf887fc41d763ef90bf983e2419963d9b078489bcc15292dc7966382a346e9525c786a982f4c3f76087b073d85fcc10160d0b04a583aec1cd60dcb042989ec46e752cc784328354c2ffe354713d88c76c2fe61fbb05e98f76c2fca09eb06f58282c1c160dbb079d8fa6a6a8f0d530bff8332c1b9617f30685824ec1d760e7b189483a8a748f0d5307a98801c6e96397b11fd85fcc19960ceb13d883b3c1b8a08e917c3cdc442fe2086506dd85eec7df20a0b0685830c413d608cb0bf2837c4144a09c9054a8ac34194a0e27067c827e45445328786a98f9ec1ea620071bb083bec2f8e290717838841c171a17fe9783c5ffc47f609a30bf982cec19960a0b1b3589ec41b7609611b038314a520f17ff04a18841e1d9e08af06e28966a6c0f0d530bff87e8c106609a3059d83b3c14160dc5047482d2c1df20c3105f84801e151a397b1b358258447f617f3066589ec45bf523fb86a98ac2c2ffd2dfb8bf8821941aa617ff0665833ac61f60c530429820cc13460b3b079d8282c1c160b4b06f5837c42fca0df904e48329261f717f10432836ec2f763ef905058342c1f1609eb046585f941be209c9113283c2272f70d530bff824cc14662fd89f3dc5fc43fe2086506a985ffc427608c507b288cec151a36bb0bf98332c3f763d9b05e982a541c4e0f7b050383a2411920f0907c483b3c74d6096105f88fbe4169608530505836cc1676) (ReplayFast.packedGroup 6 0x76e1862e8354c174617a306c95eb861b860bd2ad70c5eb4177d6ae18bd6826fa95c30c5d06a9829ac3f760d7b050282f4cd9c30c7d06395338618ba23a30bff5538610160e8ab270c200447c60841073483e62d1c30a4d05df52386149a0df6b870c5fc410ca0d530bff8332c2fd6085b0fdd835ec1e120bd304928307418e60b2d06e1834d2e6c30c0104fd83e1c12820e9906ac5758618ba09dd1099826faeac30a9507138349c1ef60efb06739c582d2c30d5330b085ffae2c30b87070b9b982c2c30c0b1eaf8282c1b866ac0b730c29747d024ca10729835641dfa0a3cbd30cf7fc13455a618bff8268c121a2df9069d5498610ca0ebb06dd85fcc14160ccb04f5898f42fc954619b0782cb2c8c30e83166e51186473e76a0bc30cd0845285586184748371415f14861878482494620150618be98de3c1a2d4061877d8349c1e2e313cb7d0c7fb4149a2060bbd0c371411d20cf8b3d0c37a4128147a1843282614e3415ba19a10883bad7430a5d05bd82fec1ef617fb050b83b9c95415da1852e82dec17f60f7b0bfd8285c1dce2bc30729566861c2e7aa105818394ae34323e305cc5468610a20f910fe15068610ca0db706c29da84501e56a0bb50dc2841aa556a184548be3acd430d85043251a86b9420864bd50c297415ce0e172550c28f41ca609bd052958a861ef60ce6a150c32d412817ca1845482b42b9430e0505328301299430a5d1b678fa04177a0952a250c219417c208a905785a28610ca0c850bfc5c286dd820f53062e8b67c2ffd7f2184008317417e61ff306058242c46a617f304058282c1a1608a1075d87fac18f609db13f787f72ba430c5d06a985ffc17e60c0b1eaf85fcc14161fbd056183aec18f637eea890c5ffc445e58210761830d440be3d5f0751821d412760d3b2f4085fcc10160ccb0fe58346c15360b5b046d82f6c3f760d7b078d82e6c1ab60ddb04bd8aafab0434ac1381088d4cbd8170218400831742ffe0bb5051a820d4c382205f1eaf83a8c1082093b069d82d042fe6080b066587f2c1a360a9b05ad8236c17b61fbb06bd83c6c17360d5b06ed825ec129a1fdd155f824f4139961c18bff8370c9d825ec196988313add83329f1ccf53b061aa60bf306058f37c2fe60a0b1f3f9ab0618f60bd2a560c5ffcfe820dc33660820d4c98270c11e6f5b30618ba2bdd043a8e97c463d64c18400828d4106a084138608335457f170c184328b47c7ffe0a851ccf5fd0610020c5d0bff8817c7abe0ea3063a821d412760a350bf98210411b60ad50fee58d0618ba0d530bff9190417060f830651824ec167608bb0bf98282c1a160bf306658386c18967e40a0a0d390410017e4184009990418ea4e41931e8db4c1d8209d0b320cb4c41e9d464184008219418ba0d530bff82bcc78fe6c0126c087eec18f617f305058306c1b3617db049d83aec18160e9b056d83a8c97021fdd194f834f4127a0a850bda8264c114222df06d982104743e0b411a1952e0618ba0d53072e821f43f7a099304198957c1a854d81a940831741aa617ff3f4087ef415860bd304198264c1d7617f305f98d082fd033d5f1a1057a06100217ff061a83b0c40be0ea30bda824ec118217f31cf78346c704152818400831742ffe4701102f8f57c1d46093b069d82cec2fe6080b050582a6c11b60b9b06dd87f741a7a093d0bda8264c114222df042082d0413994701840085fc410ca0c5d06a985ffc3ffe5201046a8290c1c86093d05e98b07c1b66087305e185ed4132608a1075d826ec1b7617f304058282c17e60b9b06ad827ac5a62084105a0837341dda0d8907248abbc2fc95201862e87f7413b60d0b04858d082d8033a5f1fff8b7fae8030c5d06a985ffc10fa1fbd0561821d417a6091b04198382c177609929fffc5ffc3f760c7b0bf98282c1836093b056d8f7fe71de0ea296ffc31741aa617ff197f821d41836091b102f85fcc1c1608db05dd8acfc3fb932ff84008317461fe0935043e8817c7abe2259063a4c3fe10020c5d0bff87f7411b609db0bf98342c1b160c1b049d83aec12160c7507518335410820ea1153f4f9fe10ca0d5307a988fec150a2d1e953fc21944fa60ae507684f1fe18ba17ff1e6f8268c12760d3b059d85fcc10160a0b066587f2c1a360a9b05ad8236c17b61fbb06bd83c6c17360d5b06ed825ec1c360dbb155f831d47cbe3510955fc200418ba0d530bff890fc2f6a0d55066a8235413ea08410fee8348416420f21169f8acfe15861fbd05e98318c13252d3f8bf8821941aa61fff06be8e7bc13c617e305e98a33c143a0c630572829941aca0b330fe4833b41e11243f840085fc410ca0c5d06a987ffc176a08a104208350416820f41122c87f7410fa0c35071a829f41bea094d0429824341d9a2c0f053283bb417a608091c3b48b7e105a094c9e6fc5ffc17e60c0b0bf98282c12763b5e986fc5ffc68420ee106058db4c14163b5f9db18268a56bf17f1052482e241b993d5f8bff82fcc48be0c0a92afc5ffc12860d550bda8fc7c40bd3e5f84008af7457f20935112c4e97e18ba17ff0521834f4127a0c75160f8817a48bf17f30505824ec18f6339e902fc5ffc18360e1b0bf98282c3f760b3b19cfc9ef41d45239f8bff8bea4759d2d9f8fee8b63c69d608da9ccfc31741aa60bd311fd85fcc11b630f70fee8314c7e222680994fc31742ffe1fbb063d85fcc1416093b075d82b6c7de209a29f8fc31741aa617ff043e82b0c2f6a2cfd05e948c7e3fba2891060d4b47e18ba0d531d0f87f7419b60adb04058282c15760c7b06098dfba743f0c5d0bff8290c127a29c504c94b07e1aa60c1b048d85fcc1c161fbb05dd82f4c1b6609929bf7ceac4132527ef862e8354c2ffe0e5d0521824f4166a0bd306f18264a73df08010bff83a8c127617f305f98326c10820d2107864abbe131e0acf046782a3c1d1e3a2f05528cdba71df0c5d063a8d80c10e920ef8400831d47ade0ec115be8236a76df1fdd056182f4a66df0dc504748c6aa7adf0801062e85ffc18ea08751c4083b043fba)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x7ae104a850d2610ca17ff0579985241c520815050a8ce04561a0e070647833ec1b0a2e6b041392922c293086534c4830541c2a2c01158682c5c19f6082736c48323c11522e6b2524c2f6410f26c4912e38c2dc2f9e0b1938245b1261aa617ff07a98250c72f6360717268afe463fa1ff504e85c1261aa625c7166395e2410a60ee306d982c141b623c50abc4c5fc413763ef9040583e2466116b89852e823a477220b59062c828f4163209bd20985b626e3120864a6c4c21942ffe0f05068a82c54188a0af328c45a62610ca518938c4c3614191d51899b9b8323ac3130aa51c535062665d2093abf44c5fc410ca0d530bff96c241c8a094505bb83ae410ca0b8f05f0822a485120ee5304450a2610026df1060d8386c123617f305058382c17e60f8b07a58944413a20df1064889db2c113086506c2821942fca0eeb04f585fcc14160bf3070d903c2f6132a7d160056c26100217f13f0482f442fa20db72184c21942ffe0eb929a85b4262fe60c1b36f85d42618024d31052e594261c864810a284c37c417e208010bf8838c41a623168a884c37c4100248090bf85f826100208650bff83ae48de234212904973c4a0120c75043a83d54e4130ea104205482610ca0be513de87eec1cf617f306858362c18360dcb04e8821d415220c911ad05202617e2314314b4540262ffe4df1131e8332c1d9617f305058306c12760adb3d3051fc6189a0e4ebdf8c219417ca27bd0fdd831ec2fe60a0b06c58302c68420ed0b6f8c355418e94df1ba3883b42ebe345f10bff557c62ffe59f122f8da58414863cdeacf8cb4c49de169f1860d8386c40be17f305058236c3f760b3b1de75bbc667360c74a778c200418ea0875056a8faf28de317ff1e6f8250c1aa617ff0605933847abe0a0b05619ab02b9e30c5d06a985ffc18360e1b102f85fcc141608db0fdd82cece1e309a307218250c76dd40f184008b4c418ea087505aa83d5470b20840b3b8c30d46e014771861a87f72f6e308ed070656dc6100217f1043285ffc1d02098104888344416120eb90432945c417ca27bd0fdd85fcc1b160ad0b4b8c36e41aad497187cb9c5c6f9420864a8b8c3e5c10ca17ff0454999c415a16e71852e90d441d0617bd077a599c61b160f8b06258c7f42fe60a0b06858236c18761fbb06dd822ec80e16c7184a19c8c417a574718bff8362c1f160c4b18fe85fcc14160d0b046d8386c11763dfea038cd8841d463bcf37d8c219418ba0d530bff8361497621fdd0fde82b0c95614bb1862e8354c1cba093d0fe1836cc1b255db18bf987eec4f794db186c583e2c189617f305058342c11b60b2b045d8878ae363085d28d8da6441f3961b1862e8354c2ffe0c7d056187ef417320d2b079585fcc1c161fbb05dd92ac617a6083306c954ac6189a5291265850ac61f3a089d064e9b2c6d2620e88a658c34741f3a096705b383dec1df60d17070b8394ce1630953052e82d4c14260913218857cc618e23670b798decc4152a1ff105a983094169222dcbd98c2d4c1c4e0b2707bd85fec1a2e08e70be987fb410b95d31a28883562da630f3104e6534c61e3208992488554c6139a0bf1144582e6af26317b106f8564c671c617feb498cd42c16a54931863c82ee2e2630bfb119e828f2c2630871070c504c61d8e17c70fdc82be2dc630b9912e7820041732203d3048518c62ffe0ccb241885fcc1c862d0ab918c5ffc18962ea3068582b0c11760ea2b618c2004e34223e319a983462c8630801062e836a41752249ab418c313465154831862e85ffc19960ecb0bf98282c12760adb1be753f46100209d105688348412a147d18454833c2f7a30865069282012d7a308650bff9134411720cb9055c827941bca0e650672825dc14ee0db717c78252c169608cb0bf98282c1a160a6b059d85eeca5a208e92568835dc154a0b1919b783164580224dd04c352b46100a3977345054b4618ba0e5d062e8354c2ffe08530629824f461ee0db307915134614ba635123a882254580241a1068b83c5c1c7a0f7b077d8261c15ce0a3d1dc8823a414ed4751a0d0838f4a8a25150b5a8c5ffc2f860e51071c54d4617c24e50b1a8d194410c9435186008297415f60b87045382b9c147a3493044182bd4136a09fd04a08388412b15151843285ffc1b6e0af306c28a0e495214e518432836dcf4a24a512328c3b94cd217a51843282bc415ca09f0a528c5ffc12960b4b07a585fcc14160e0b046d82cec12367a60aa28c5ffc151a0db727c8921441f1a0df6a428c30042ffe0c11040882504171a2813140885fda9f2308650bff96e441bee0af306c29ae42b7230f8d0bff5ae4614ba6d91077d8229c15ce0a3d1a498255495216d918bff8241c16ce0f17103083e74d3220b8d0bfb5a6463fe2789105a95c646136a0940a8c8c354c3ffe0d2d071682ecc12396e91855a83ad4147a17d504a059a4610ca0be513de87eec4f322f8ea548c398c91220c52a948c7fc416a60ce7057383dec1df60967048383c5c40c20f9d3c48c5fb417da30610744522466422303cb848c28f42faa42a0b048c20641081409186a98374c1e6e0e0f161e88df44f6157119e988fd0ace232bc3052e51c4618ba0853062985f8c7ce14b11852e82d4c1a260e132188c28f416c617d2ae88cf0448d416d1184d6821b4129d75118432822a472a20df0a288c300414ba0a99064c92446cf420a3cb888c29741dd209e92088dcd8414797e1186858242c72a16e118400831741aa617ff04ca83654193e0a3f056f85ed440be0c1b070d8246c2fe60a0b070587eec16760bbb18055904610ca17ff075c9e1844ba5681186f18c7e29023094322305c04614ba0b8705738bf2c9dc2270eaff0c2004e34223e3040c88a8aafc309ad181959f8612fe2c3d044f97b84167608131d9e5cf8610020c5d06ca83e5417be091f04d68204c7f2635dd06965978612860b32a2f0cd08469f979e1862e99384e34223e3050c83e6412d21fdca0f0c293410b97ee184d6838dabdc309ad04bf5bb861e6a08aca770c22647a01) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb152efcc225458020d17078b957e61ef60efb079395ba2f3f30b1d078e9b2c2d3f30e4d29489c36491f20efb0453935e2fdf3099506ca82e541f2a0d01064082b74ccf146f985bd82bec17f66ba107bd83bec2ff60a17078b83b9ce1615cf984f68275417994cf98686913e41d4e24dd1600513e610ba2ca10686563e64eda0cf0b47cd9ba491f30afb179283bec120e0f1734c888182bef30c0104ea83dd41e6a0cb517308eb728ef30a5d04f68275411ea3493079a828f4169a09bd05e65f5e614ba66e93230935e618020a5d077a82bd41baa0bd52cbcdc64414796979851e822d414460dfca8bcc7fc415f62f25077d83274120e436937d083a22acf30a7139f0599e6ded26a78a33cde96413bd7a79877d969e615f666e8b53cc21942ffe6ad90427822a4b5b20bf5376c83934a52270d9077d82bec17ce0c17070b97b6415e60d85058697ee2c0f30ccb1aa385fcc47f55fb9b4189aee413a20f1134dc954e4199617f3044583a42d7730d530bff8362c1f160c4b0bf98282c1a160c3b06dd822ec1d46086d195a8214c1b661fc2b4dcc5fc43fe208650788954e41e1208c9074485fb410ba096706b383dec19f60da707838269ce1720b3b079d822ec14160e0b068582d2c1bd60c4b076883b241b920cf10bf2830c4118a0f48b85cc300414ba17ff04d183a8c18860cc30686837541aea0c21053a828f41282086d0bd082184656a0c8d1b90837f417de0d1d379882a94112555398bf887fc410ca0d530bff8202413120c4905c483a2411de0c9d07ce8259c1ace0f7b067d8369c1a8e4fd907688362c17160f8b04258312c63fa17f304058282c1c160d0b0725830ec3fb60b4b06f5822ec1a860cf105f885f941d460f5305d6957643f854fd9843283644cbb2093b059d83cec42ca17f305058382c175a0a8b072582d2c1bd60951067885f94abb30e2506b859766180217ff04d183a8c18860cc30646831841282082106e283762bdb367113a6c5bb6615be086506c2831b46eb166d98bf88292417120eccad6cd716413bd6ad98bff9596413be42d9048182b7a85b30c0107269c3641df60afb2a745d366b34209533fac8219414ba0c85048f8344c478570d9848382d9c1e2e51b110305fd66a5625d6905ef83bec1b5a0e172cd08254c1dc61fa33aac85fcc10b60d2d0516829c4103a091f07ce8fc84962175598fff8362c12960d9b04ad827441be20acd15af829c41dda091f0fe983d8c5af96e59ac348394462560c9aab2cc2194f4b208a904275e966ded25c58ad2cc21942ffe0d8504819b842a4b30931047683b3284b30bf11ade837c2b8b30c010bf8821942ffe0b0d30f483ab4eb320a6d32cc82f7c109e0961257482bcc1b0a75e904779006410220c1105f79506412820b7b057d83dec1df60e27048390464b43217f3078482c6c9ed17599856f9aba4d9d16599843285ffc14da0bdf042792ba415e60d853af4823bcd1320bef3e4c85fcc1ed60eeb058d8366c9ed2729904e28358cda61729984328354c2fca3e7518485f2661aa60a2b04558216c3f760f5905e98926c1bc62777048c5a2662fe20d53380883bec120e0d27208c85fcc12960f6b077582c6c9ed25519078482b2c1b96080b06858316c1eb60e7b28c882f4c14e209b330c48247aaa331ff10432823243f620e89077887f141e620a9504e28ee6a82330d53042d87eec17a609b306f18e29c1a5a0aa505388247ab4331ff1046487ec41d120df10fe28252c152a17f305528216c7926091eaa0cc5fc419960acb0bf98202c1b16094b074583b44fb920df0a00cd35a419960acb04e585fcc10160e0b06c58252c1dd60b1b049d838ac1d560cab0768837c489d20f590538824644f6575e98bff837841a063b1513f18b62c6c16776905cc8378c7ded61e9a374907a6149a74693374975a49dd30efb3b74c229cadd36e7117e559ba6a9d20c00a374c2b7c81d20adf3574c2f84109d4ae987b68318c85d22e3d056650ba62ffe094307b682832d9d317ff056f8240cfb5154e9840883044128144e986a982b2c1b96080b0685828ec1cf66a6905e9503a62ffe09030bd69f6a2ded30db9047753da615227b70bbb4c354c2ffe0bd326b487eec10f617f30405824ec14761fc3075150da678fa0b52beb4c3becbad30b671a6e9e1a29ad317f104328354cdf520d8b05c58212c2fe6080b0705822ac3f760f1b06f582f4c1e4a17e507ac8923c18a20f090548839241c196a6984328354c2ffe0f5304a18283415460d330fe185f642fc97469857d8bc941df6089d3c34da4c46ec158698bff839442f860f0cb834c20042fe20ed104e883244152231e2b7d4c5fc45b0234a104e855ea61f320801062e82744bfc279e1361882b041cba0f68b1d4c20bc193e7e88bed4c200410ca0c5d0bff9fca4132a0d9507ca833dc193e0d010640831d418360a1b070d8246c2fe6080b05058382c19961fbb052582e6c1f160b3b05dd89ef41d72086506a985ffc57ba205f04a182f4c45020db3131e82744181a0a9120548943c1b0a0ab10766502a6fe92084ebf94c200418ba1fff3f4483aa413520da90bd48395c2f6e08770417830bc125e09af05d7821bc12de0881076e8f10c10ca17ff075c9362486920df32ee492b2415ca0ecf0647832142f9e08e906e2988a4163247c919c08281c120e0f7b077d8261c15ce2780b114de0a41df60a4705a38336415b20ed907888310c63fa09d0bc14c300414ba0afb05c382b9c6d9e3e81052c8326415320941051e85f043f820f631bd051f2616320aa5054a8389c1a4e0f7b077d8339c170e2780bee4c3b2412a15dc98bf8821942ffe08f305f289ef43f76087b073d85fcc10160d0b06c58306c12760a3b06e5827441da20c750548820341e120ca305288b6043f854ac98647821942ffe08a924648373ce99209433684990c2e99317f10bff8268c63fa093b10b28b604564548c985ec83554fe9150c986f891a845822094abfa4c5fc41aa617ff063a88e4457f22151060d8817c12860ec90bf982a2c3f76) (ReplayFast.packedGroup 6 0x17ff04b09c554fcaa51e50579826e4aaaa1fe50be282f146ec20efb05c38309c1cce0c17052c825d48eaa0eaf13f18ff3c3f9d47558ff882d4c6d7a0e89078e83e7412ce0f7b07a38345c127217d3041489d3c15595555a2aa9f5a42f8d4555857c8c1f43f460c3121e28314ae2ab0f2f050894254cc8a0806bf2ac260c66c60a59272ac36e4139d7655b71883172acab0ef5057a9a9541c4217bd2cbc5a95618026c55072c83984128162559fc98204cba217c5586009a15414b96c55852e961541dea0af5072c85f5413fa0a3cac2ad918414b96855845a9c24290ab0913237c5c15610ca0c5d06a985ffc17060f8306e983d3c15e64ae4abcac3614149d679585bd82bec17f60f7b077d85fec142e0f1707738fa0412a64b1107295b65613420e18a6cad1894bf89759586008297413d20ee938225e6561b0a7e14accac2becd32b0b87057394652e32b0821077c546561ab2750905ac506563fe20d17064b83dec2ff60967058383e74c34a085cbd4ac2a947b795a9584329aa561b0a0a8ea54ac2fb4173a374f1e9e58a5618021fa1043082c12b92b0d0b076188d0a992b0875277891dc2a92b0801062e85ffc1d1a69f1280a957c4cee20874a84ac295cddca0caea04ac31741d760bbb0bf98382c11b60f2b3bf287f728e2b0d5306298214c8e220c6334085cc56ba2a6314a98ad88542ffd6315862e8242c63d23342ae8ac317417e6090b0bf98342c12760ebb04ed8214c18a637b7049e8eca2a22b17ff310a8393a822b418906515f856aeca2d31178982fcc63d217f3118483aec18a60c5d072e896a2942b17bb1fc85c85612620ced0766588561b1a7e88a10ac5fc43fe21fe5075283a24131217ed078483d243f620c3107785a056188e0f472c325c05615320a3ca80ac5ffc1d1a69f13d725ff963fe208890bf6889f43f4977e5850c82e62afcb0e61057a59f961e6a0caca3f2c3114eac17be5956e87fbab7cb0b311f7c91794bbc973e584f6839b413aa17cd192c88182bbcb0c5d06298398c18c61fdd16c78c3e28bcb08db056d85fcc1416094b07658fde2a3cb08650bff82f3c15e62adcaf72c347451416ee58bff83634fb5176e58ff88217465164c84a372c306cdde17ae58bff83a34146a0874a572c20042fe217ff04519024412760b3b0bf98282c17e60ccb05a58c82289cb08010bf88219417ca27bd0fdd831ec1cf617f305058342c12960c0b06e58c822aecb08010bf89959418a60ebb0bdd8fbe42fe60d0b0598824c417e60ccb0465821041e1227b1133e59596100217f106318398c5b1e230918f48c3e447623c0910745f9961aa67c6537fc8314c596e0a6305e98ec3c18f60e7b0bf98282c1a16094b06058372c8a117c65843283aec2f7620ab0bf98342c12520bf304658ee3ab0cb08d9049c5a1962fe2086506a983aec13760dbb0bdd85fcc10160a0b06858332c1b560a6b04bd827ac119627b132d282f4c1a4a0be30bf2833141e1217b10778924c4100965a58bf8821942ffe0a6305628250c16660aed2430586961bda3780a0d2c5ffc1f1a0b8d065f5ba96100217f104328354c2ffe0f5305628c404124a0f090658833b412923c0f172682b0414860b68a652c2c1c651617fb064b8b002894b6d113c52c5fc410ca0d530bff97f14df8a6079075d826ec1b760bbb11178c14c8c4a263d0bf98202c14160e0b05f982a2c17d60b9b06ad83e2c13d60b3b048d83b4413a209a332089eb1410120dc91af185f9412662c42b092c2a3ccdd20a4ebf12c7fc416a6090705b38ce041ada0b6d074e5189618ba0d530bff83aec1b7617f305058236c3f760b3b387883a8ad84b65090bff5309618020a5d077a9ba4415e94425847a83754147a0f7d21625209676422a9116908e544c489402584369df14bf8b0c5337e2c318c1cc64460bbe2c3aec1b7643c50bf98282c1662093105f983e2c6bc63951076850f161d763ef92ee2c5fcc17e63950a6e2c7fc416a641c506b682db4e38a698504ce82c54c88971c5864a83454c88a0e9ca0e2dbb141a2a538519c05bb1614ba4845282283bec11060e831dee5eb162fe20c5d078493f4411222b5f069e83b52858b0d1d37705f31611b61fbb1de75b31610ca17ff057982614e40a4545131e827441da2708527a2824ec167617f3050582fcc16566d44a7a2c31742ffe0ea304d1986c444c66d45069583cac2fe60e0b046d830ec17764bb10fee5b5161002350123d082b0415420840a2a2c332c1d960dcb0bf98282c1a160d2b049d8302c15b60e7b0bff89ef41d46464504d1599161df64844a322c317451c632e338d05a9161c9a4444a522c2d9c1e2e2c011845589162fe20ed116c083e441e1278051cc08f13c78c96445a77482d9a888b48f92422961161df6684584539a212908b0f1739c25c116e2620940a822da7e491f22c01068b83c5c1ef60efb079382b9c9af16785847a83c9c114e0f7b077d8345ce70b2c01386c54e16140e55f9048350e1691f26a84bec2c362c55226d858bf98236c789d7585876590a145a41658585a9838bc1b5e0b6f28305a6163fe20b5306b682db41b5e08ff057f87efc1b3a0e4d04b382d9c1ef60efb05bd8339cc5096a85aefc9c364a5220efb3142c229cfaf1428593a88f13af90b0801042089c8c3fc14c859dc083e72e90b0da705d383dec19f60967058b8c22ad10b0ae73ebc5221613060f74b842c200418ba17ff39029081413a20ed13f028294410a2780513a1974141d863bcf0fee8898c16760841050582cac40795d05840085ffc1d463d5f059d8210414160ac1147b564161e8e08c707bd833ec12ce0e07058b9c6c2fc0b1fbb043d831ec2fe6080b0505820ac1a560e2b060582b6c4e8657a8b902c362cbb624db0b102c36e41edd4205876885fc45b020f913c0289d0c7b863c651cc083c22f00b08010bf882b6c13b60a0b068583b2c12160f091cc082102dff308db056d8276c2fe60a0b06858252c1d96090b228452fe63ffe0b4eb9fcda3e4d3f153f984009fbe418b943f99c4582e4afbf3))))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x7f20a976d23b418b962ed843282f944f7a1fbb063d85fcc14160c0b2876593b61b160c4b0bf98342c1176524ca476dd00474be1fdca876c362c1836556ca076c200418ba17ff066582b2c1d960dcb0bf98202c14160d0b060d824ec3fd60adb073d821d4ea5a3e430751821f41d420b34aab6c31d4ef5a0874a2b6c36e415dd796da2a2898f2b2db0c5d06a985ffc17060f8307078328c12760b3b045d8db4c2fe60a0b068583b8419960e1b06259050418e9726d843285ffc15e63a6ea136c2194114a0c1d0fe45b1b6132217ed0fe283d22a8db43852c2a92f5288db17ff075d826ec1b7617f304058282c17e60ccb0fed83e2c167670693cd65deb6100209d13f3a83b428f5b08010bff8262c1f160ecb041d838ec16760ed11d609c1a41a860ca328d087f0c108245e131da5e6b61a8609a2acd6c2114fd5969ad85178367cfaf2179ea8d6c3bacbb8a544ca0d6c3934dd897ead840085fc4ab1a0a8d2e9682584f95a0bd10be887f4410620d090fdb82bdc1c1e0b0f35e85f2b6895a74ad05c782f845fb974adbf968333c17c268e0a256c219418ba0d530bff82e0c1f060f4f075c9045472a17f2d843285ffc1d72632d30a65dcb62fe2086506a985ffc2fca0925069283c2417a60aed32f058cb672a20be1237890332ba5b08650bff83ae4d459752da64a83172aa5b08010bf8958b417e20df1043885ec410820a3107848332c2fe60ebb04298314c3fc63776ab16c232c1a1617bb04299aed418a56a2d840085fc4985a0bd10be8834241c1e0b0f272892382985b0865062e8354cc39a4acd05d185e8c13a60ccf045491f341dca62350bf982fcc189a0a4d053f82efcd06a5dcca3e6d2f3417e617f3075d8264a979b68e104328313414fe683506c2977361002623505f8837c42fe6788d066583e2cd1ea0a0b04208386c1b420874b0e6c219418ba0d530bff82e0c1f060f4f0651822a4127617f305f9836148c994acd84329353415ca0ee530a692334149a0c4d3fc6533362ffe0bf3048585fcc1a160c1b049d8276cf4c148cdb0069fd34819950cd879783934195d40cd852689ff2fe9b0d530bff91bc4e69a17f306c5824ece0d209a306e5918c4128631c8b9a6c332c3f766a34b1a6c29341e5d434d84858f57cebe25c94b6a6d2154bb414d4daf2698532ea9b263d066583b2c1b9617f305058342c12760adb073d880bac29b47f1052694c54149d5e4d8432822a4189a0a4d3fc696e32cc9b0a29074451936167608bb05058342c16960c4b3026549362ffe7cc50751509362fe20b3b10b28282c1e120b4b3c98551361dd609eb06f585fcc14160e0b05f982d2c1096604d86f89e23417e17f8d86cf98ea42f3d6f8db11a85fcc17e60ccb0fdd89ef4b46a0ceeadc6d88d42fe60bf3066587eec4f7a6a352d1a832fabb1b17f106a9825144425758db3749c042ab1b63d5304685fc410ca0d530bff83914128a0b77054f82e3c1d7208a90579836142fca0eeb04f5837ac2fe60a0b070582fcc1696084b1ca89d44417e2788d249a82e341f1a0efb0bcf9cbd41b3d788d8400827441da20cc113b65c23618021fc138ca58236100217f1043285ffcfa1a0bd10be88383c161e0db731a883ae4d61b08a9298652c362ffe0f8d218454c3610ca0d853f9a83bc2fa1b08650bff977d419ca0ae5077299a84199e0f4f06278e8bc841a0a4f07c6944544e26590504c782a9413720b1931a0825849be20d91079c8330c1d46205f1eaf96e846da5420dae069f0361b720e8eae06dd034d81b0efb057d98dd2e81b0d2705b3881841f3a1ff105a99e1a46ec20d731705540361b720eeeb006c20042fe217ff07c6940246e26747125288810c13a208091cc082e24a92a44a106508210412a254e10ff9577d610ca0c5d06a985ffc9eea0ba30bd183b4c117e0d5d04698333c1d7208a93b7a8e54417e617f3075d83e4aedeb17ff297a924d4171a0f8d077d829fc177e72f5857d9a112a5eb62350bf982fcc19962acf07c9826ec1b76080b050587f6c1f16706906a15a3d62fe2247911c88854418ea0ec9070d83c24141620aea7bac219418ba0d530bff9a5d417060f83049f83d3c1d724375382a58dd6cdd276e8a1bac5ffc12c2395105f082fcc137e17f33762824ec18fe0b8d06515a5d610ca17ff2c3a8313c1d720af32f3a5f9d61d827208af3ad71d42ffe73152d3a8393cc4ea0a4f07c69e292b4eb17ff05c69b094c0f231fd3e3a589d6a522585539fc5f1d64c7a7068ae3ac25842ffe73151a108293cdd8a0e4f05c6941d2b0eb08650bff96ed41d7256d4a83ac21942ffe0af326ca5fed618020afb05c38229c15ce6e7104a096154afca0958addacde4497696bb58ff188bda976b59b50432822a4ab6963b58bf885ffc1e1208911cc082344131a0950aadac21942ffe0af33f9a8b212b36b08650bff822a4c36a0af3395a586d6100208db056d8276c8bca17f305058342c1b16094b07658242c1be242b504205cad6100273153d9a82102856b17f105d89d8d41e116cb58bf8821941aa60ccb067583c241f12763507c58212c14160e0b06dd837ac6d157f3584a58232c501e17f3068585eec18a627f7187b5ecd618ba533504658a03c1a164a14a99ac5fc418ba0bf106f8824c417620f09066585fcc1d763b99042987f743f7a23b0a49ac7fc4120e0b672158584d6100217f104d08210415827dc904685d8d6100217f105c4828c44eda08d0ad1ad2944a2116a3586a985ffce0d26c7118fe588d6100217f106c58252c13a20ed105f8837c417120cc1065083b247841683584a582d2c2fe60a0b066583e2ce0d17fd586a883a22bfab17ff04c68394455220ed0abeac300414ba0855062a823d41dbd6bd584dc85fba97ab41a539eac3bd4f8aa0af4b1eac300410ca0a5d0bff87ea410d20c69053487edc145e0c6f06b78310414820c3d054783ae411525a95216a9eb54adaa09b928f255b5610ca17ff05799cb52f5ab08650bff82bcca5aa5554b96adcc5472a152d585e28c73ac5ab0e23069c50b5610ca) (ReplayFast.packedGroup 6 0x897077d837ec15f60ae7337498d0e5f96585538885f50e16a60b7b057d83dec1df60e27078b8b00455e579438bff83e3486f96943bcca8219292870aa5058c96a0aa2870801070082c043fc22aa0af21c5ffc1206437ca721c2194d48617feab21cb7f4cc87289106c55190e13560a0b04b55690ec65a7242b521c3ae44a214a43b7be91fc2e4870df72ebe5490e3f8608a2b121c363c10ae0bb7242183bec15f60b87057399ba4b0aa5df933de83c5484194843848383c5c67022c0121065010e146e4a45077d8229c15ce5855057a83bd4116a6afcbdc1c3becfc4a4934b5c1c200410820e91055082342c707086505f98b4ac3fe55d83975e9f00adb0768f926c1c3254eb077a793f125560e1002086504549d444be620bf0b4c1c29c47925498384c19b534cdd15183860087e8411e14183b23e94ef2fd070afb23de57a0e10ca08db16958336aed070c5d06a99920c1aba08d33e4156a0e16a60a4706638349c1e2e08d92a3e82a52f90708650bff82bcc1b0a090322369db82c90708010bf8821945ffa7a0304b2823941dca27bd3df89d3f43f76087b063d839ec13a217f304058282c1a16088b04a583a2c15b60dcb16fe98df4ca06080905c48254419424bbcb281c2004ec0617f0bc81c2d4c1da209d106c883c441e720dd907118f72afc070d3906c88330c6cde2510bb01c3c241d220ec9066092ef2f40754030bff5680e3f5a600cb501c7fc416a67e252e019d032c4070def060f9f00efc4a4844ae01c35b410b96c03a26e82972980773151ca890572a8070903063690572880757fd3c01dc00c789e6803a3788e544fe997003846d82b6c13b617f305058342c1b160ecb0485977f2affb086504b2823941dca27bd3a7e831ec1cf60a0b06858302c1b965dfd9ca89c1a2dbfb17f104328354c10266ea505e983494a4c20cc50784839c484da0c1d257082e44e1c15efd86008297410aa0c550fef834fc1bbe6e1d076f56bf6135a52fcb57ec375414794afd85269cbf6bbf25c0ca97ec354c1ac66cfca17ec7ee417261fa32c305b3f66a9e43f8a67ec5eb4e4d974fd9f3182192a9fb08650bff9ab8415e609032eb05a3f62fc26cc4a47ec5eb4a77970fd8bf98282c1676524ca07ec2fcca4f97f7d868e8313451416f7dbf3e8b7f411b60adb04ed85fcc14160d0b06c583b2c121634213e3a58df6ec3a17fea1bec3cdc156e5b70aebec367c9c396d7d8436941d29afb0a5d05bd82fecbb420f7b0bfd83c9c1dce6711077a82bd41baa0afd051e5f9f6cbda46f11a105b9f6b722727ca73ec31741aa60a2b0fdd835ec521e0bd3048c839f4d9c1727d84368293aa4fb0ecb131e91eb284fb17ff04c6993b4fc3a23e33cb691872a8fb62d51979591f6149a447d8ff89fef41df6090705b383c5c58020f9d3cfc9b442ff7b0afb045382b9cb0aa4c25368855ef672a2446cb3ded74c416b147bd85c382b9c5f9658552e9852ef68fa20864b9decd88412a153bd843285ffcb35a0f73060a83854162a08951600837cc1de609f315868345c162e0f1707bd833ec1df60987079385f9c104e0ba7057d82b9ccbba0a8d075c83e34171a5d3d2bea972f43f6e546d06fb572f6e97a0c6f2a36826fae97b0865157e962f41b0a5df90527562f6817a7f3d34d69cc5472a2546d0527502f6a8da0bbebf9eda6b4fe6a7315043282974a8da0a4f3df2822a4aa5a0df134ca82c7c1b620b190582893ac18b15d3d86008297412c2643d389e87ea414d21fb7051796a548aaa0a8eb89ec20042fe2763d05e885f441a120e0f058795372ec7b463d3d1e99ba4177d463db374826faf47b086533748367caf2a731505278219411526c3cbe1ec27b4bdca3adcb61ec2004b7ca084130da9ecd2c87b0c0104328297410aa0c55072a82a7c127e08bf041e83b7c1bbe0f750627821641b0a08a93f9a82fc4186273e5057183be2e7bb0b19052c95774e11a0ef90508830c4c52a3ef91fee5577686ba0a5cb2eec31741aa64add05d185e8c1da609d305878357411a60993075d85fcc17e60ccb043285ffc1d72263d22368e544199d4add840085fc410ca17ff2c6e82f442fa20d09070783ae4a9bb0db7326edac3410c944dd867482ba4822158dd8432831741aa617ff39ae82e0c1f060dd30791824ec2fe60bf3066583ae44c7a0f4f04328361472a2464cb9aec21942ffe0eb93eae50d76137a0ae2beaec2194caba0b8f045483614a35a5d8cb2aedda74cbda485d222e94574c24a6b9d0bff5457610ca08a920aec21942ffe0d85156e9cc54fe6a51ad311a9d444fcca464d2a9682fc42fe66cb5292683a8c134608db061d87eec681e6fb11cbd95e2288bb08650627822a41b0a4024a42ec300414ba579d042a8315414aa0ddf370e83b7c189a651cabced667455fa709d0bff8293cd73b747128049333481da263d21ced43b4aada17f3070d8817c11b61fbb050582ceca5da09a2accec219411526585374e9803410ca0d853df29ae24df196e9d86da93874bbf1769d84b092c74be3a589d1ca882fcc3fe60c0b04858f57c76423cdf3f0e85fcc10160a0b068583aec14760c7b04ed9bec2b13b609d05278abf4e13b0e4f284ec3934faf1609d9a108c37cfc3a72ecaf8ec300414ba0855062a8377cdc3a0edf1a108c37ca24272eca58edf8248de2395132c29b4741dbe5d1d852695f52da3b0a4f30a6977e2ea3b4e552a8ec873ce819651db1769d1c4a0124ccd06c8903b4111a263d06618817caad97e1d862e90d342ffd6e1d872699e129c3b65ed20665d876bfda64ed3aa69187610020c5d0bff97f541da2085105289e014a03a17f3049d83a8c779e0ec3043d839ec3fba080b06859d7c41d160dcb2af65407610020bf305458332cabd95fed8400821942ffe0cf305f289ef4d2c25fd50fdd821ec1cf617f304058342c1b160e8b06e583b4410a20a512af6d8ed4108165ed843291bc4bdda0be513de87eec1cf617f306858362c1b967068af76c354c2ffe7f4d131e8332c1b9646310bf98342c12760e7b17675cbb6ba42)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb7d3bf98327413620e88bbf9ca284afe77485064659fce3fe20a5d05a9834744bba7f7d1a22880c4e90a4195075e83434191a0d49053994acc2fa61fe5254a5e7ceda220d1d26795a7ce14ba0b531ce7827b4f87a296520ca83cb410ba4cf904de8259c1e660a3d07bd85f4c16fa48b31edb5cbce14ba4cf31d6e97de452ca0f3504de8d11299e76d1106a699f92a9e70ead398a923cce9860acf042b97dca91e708650454898f45b165fa2a079d9ccc10da0bb6afb9c3ab414da731523b98365ce9860bb6a3b9c20042fe208652139824441a220b11052b82b5c17ae0f97071b97ccc8e2a4313075d836ec1a2a33810bf98282c140e0907055583e2c1ef60efb04688261c15f60ae704b09cb0cb0aa5195046b835641eae0be907128b80284e774c307c78313c151e5f333fd18345467020a0704838341c1ef60efb06fd8261c15f60ae733749615416b26c0307475dece3ffe0e950beb833dc1dee0d2f074f85f7c107e0e3f079f91acc1a2a0f1519c08213c120e0efb057d95acc1b6a76b3053682f7ce5866cc2a8d9c275413da0e9d068e822744d8a0ce30be95dace68ca6374ab59c2b7c18da4062a359daacc15be17ad20315aacefe660ead3a598213aa5671ff106ce8259c1ef60a0706439993299670f47079c5d2ce175a0bdf3259c29344b6e66e9223e562ce2ffe098d372c522ce16a609a50bd2825cca30625dcbf99dbda4a6655f33b4b882194f81a08a91e219330ace670d97043b83bdce62a0bb70432822a4e985533384329c18c1152753306cb821dc1dee4cc2ba99c200418ba4313074a826541b2a0b9507ca85f741bae0d2f06808320416ba0add2031836d4fb2642d3048f908cc1f0a72c3077d83c5c580273532e06508ce1aa60a6d106982f7c5b16087905c29274c17a61fbb043d831ec2fe6080b05058252c1ed60eeb075d838ac1cd617ab04298843cd7a62add068c8dcead7a71ff1043282584fd060efb04838349c1e2e2c01047783714152a0a25075285f941d12098904e25274e2fe20d530bff8318c18a60ebb04dd85fcc10160c3b05cd8b03ce42a0acd078489c5445e60e331c5682634a48542d384fc9414ccea609613c698277c835a0a6d366182f7af1a717f1043285ffc171a09432d30981e472f609a3054883cec1e120e0b04928ae6acea727e305ef829b4108a4e5331a98dc42e6a70a8d072696b62c6a717f1043283aec1b7617bb1f7c85fcc14160d0b066583e2c13d608cb294985f941be209c9078482e2413a20a8d2e065394e58020d17078b83dec1df60f27057d82b9c18c60c53075d826ec1b7617bb0bf98202c14160d0b066587eec12f609eb046594a4cee5a509d04ef5414e2fe20d5305e987eec1cf617f306858252c1d760dcb1fc982f7c14da539306f88e5944431539384b08211468ca72fcbec9c21941aa617ff07a99d24cb9260be306928214c1d760dbb0bdd949842fe60a0b06858332c3f760b3b046594a4c12c20de120d68277c171a686511408eddc422552938bf88fbe41be20f89110c5724e123e4b1307c2907a2e92717f106a985ffc14da0bdf06f195f845b160853075d826ec2fe6080b042d82e6c3fb60d2d051687ec43f660f090451949641a854b13858a8b0041e2e0efb396150c4eafc66d133ca187f5ada274cc307548200418ba17ff04d4836a42f52092f1b9b82cbc182a0e15058a827cc58020f8d05f08ac341a2e0b17078b981e48dca2e6b07bd833ec1df617f30ffd8261c2fce0827057387eec902617cf07679ae2411d2681387a69cf7290270d530bff8aa9c849a09a327f182f4c511a3d0aa7f1c354c1ea630b6abf1c36d49bc66be3226194ef2b7c76c0317e55af8e2ffe0a5705eb90df4151a0b8d061b9291491f25844a6f1c20042fe20d530bff87ffc14da64630740824441a220b11052b82f5c1c020c09070490df41c6e471505c6826341d7609bb06dd85fcc10160a0b06d5829ac10b60b5b0fdd831ac17d60b9b06ad83e2c11a2096106f09098c9ac609b307a98378c491e0eed07ab95d8c108a6362abb1c31741ac60f31326e8373414e20ed51087832f448ed636385dc9b58c11ae612329615b58e14e27bd0a6b1c31741aa61fff048e82f4c3fa60c632d318211417727a6333318235c14e20813312a82cb45d42097d1dbb5998e16a6406139615e98e1b8a0d56ad31c21941e620ac5326e82de414e2210ea131c2c54f8c72c012e31c3c5c112e4c63877d837ec15ce6342b231c200418ba4cc30754826a4125e7742b831c2a3c1f2e084f3fd15018eb2626e10bfd1c21149f455fa38527829b4129d4fa385db8323cb7460a4f23d1c5ffc1f1a726cadd1c36d410020865062e8354c2ffe53bd398a829b4189e0e8f04a795f845b164715131e83aec13760dbb05dd85fcc10160a0b070582a2c3f960a2b045582aac1b560a6b042d82d6c11b61fbb05858322c2f960c2b063582e6c3fb60f8b04f583cac1eb2642304d983d4c1bc64e23229187f74a646228105e183c94491e08a3111e82d4418a20f51059e834f4108227f9045882f02a647080104328263cc2460d8f06929448c1772211336ca9ef428a470c5d0bff8397464d2239f05c68350aa2470d6336fe5848e154a72c3077d83c5c580238a6a711c200418ba23e323d0909f4ecaa31c307cc969d4c26a542305009025415426b830731832f456be08d0aa11da08c1001642386a982f4c3fa60c6338115a08e10823ec3280e5c08e10ca0d993b618363c7c226ea505dc9370c144a0e2504c794f0c1de62c013ea183c5c1df6758ca9e1c5ffc66de79c304b091294131a51c2a6e1c5fc410ca17e5040283b146a4579c3843282894124a336f04b094072a38708010432825c4c4aa080505d083194a8c176c385a99cb0c1df60d27078b8b0042fa609a519d95cb0e15f65cc2a961c2a9492867d43077d9730ecdd247bcb661d59e4123d4cc3b98a9d30e72a26c3caa61c31c4ab6a0840a261c200410ca0c5d0fff83aa41352092f04d782ebc10de0b2f064783614ee873737058a8b0041e2e) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x69db06fb82efc15be5bdb0756908ec149e086504549e00cb4864825065f87fbc16320aa532ad508ee100217f11e2783a4c11b60adb04ed85fcc14160d0b04458362c12960ecb04858293c4c7a78031ca8827441da26503040482e24f00a0ca1067856f6e10ca79db1e278236c15b609db0bf98282c1a160ecb0485898f4149e0d851ca8988d2f3b708652bca94ccad3b70c5d06a985ffc120642db05ee82e8c2f460b0f06ae8337411a60cd3236dd6b8413260ebb06dd8974c2fe60a0b0770903f285b7565b226d831b4d9b76943266dc20042fe20bd10be892c3289b70db7386d5e36e10ca17ff3fd182b94873970db84329290c6d227e7d04c78393c16320aa532ad83ab4c6827fa307478258415ca0dc528049d1c4999a556d054a8364440be0e27066183dec9965655b8ff88ca2cedca0967047383dec2ff60b27054a83714178a7fd5340a5b96e18ba0ddd2a7e826faacb7084f332dc31b4b4b1465baf2187f5af4b70be13b415696e10ca17ff06da9cb0c1df6090704438291c168e0d2705b383c5c6702685b0fd7839bc15e6789ab42dc219418ba0d53324d9fa6cf1360bdd05d185e8c156e0b0f066783614115255ab07569df1417254b9bbb7083aec65d257bcb1cdc7fc416a60dc5047482a54ccc60aa50752833641d120ed9056c835248cd60f33077c96154c5420dc6bf4dc317413ba0f3707078f50c127608bb0bf98342c17e60ccb0625898f41e9e086506c28e5448c9a70690756831fc1c9a6a02b24dc219415e617febc4dc7fc416a6621b046283714178a17c5074485f4c119209b3288d83b3c100217f1298d9146c1302091106889f61492e1531b840085fc410ca0b8105e885f441b6e0d852a8dc22a410da6faaa28dc3a3c10ca0d850454823bce7964824a88dc94cc1d1e08650454821941b0a63832f419686c789e437d053b9a86ab437494305f75a86e789e39512a7993874d405621b8ff882194152a6663051282a941d4a1fd3066c83a2413121fed23f583d5c12ee0dcf05f78263c1b0a08a93c018207c1c9a620339e597dca8fd70801062e94bac17fa585521be83b9c2ff60bfb2af5836a4175217b704808e42aabd7086538f5822a410ca0d853bd99a1acc8d571eb8400830042fe20db704279d614fb0a263d07848b60418a20ad10788835041e927c8507588994aa5d70801062e919ac1d9e516b04ca83654172a0f9506eb833dc19020add042785fc410ca08a906c29cd4c8cf26a0305ce83ab414da081d05ef94dac1e12556b06288362c2fe64e7ca9b5c354c15960dcb04058342c18b60e7b1c45828b2aad717f10784831449cfa0ad10bf983c4412964214a8b5c3a3c100217f10432822a4d0d6646b048883444fb0a7170a335c7fc416a608e9056c83b641a920f33077c8371c178e0f7b067d82dec1b0e66e91187591aeeb0a7d853c0199eacc489686b840085fc410ca0bd10be883614df560ead20f05beaec9ba3c4f1bcc83bc2af5773cb2e5559eae72a20ce106b082fcc784217f306288222c1b160e9138b85f6ae14ba08e9076c83d0ce02a0a58aad5c2934d40565ab8775827ac2fe60a0b05f982d2ce35739512ac1546aebd560864b0d5c21943ffe0b4f2f55c22a417c25a02a755c5ffc1f1a4cfcab55c21942ffe0b8d04549a00ab5576cab1e2782b6c14160ecb131e87ffce7960b4eae55def2c10c96cab843287ffc84960b4eaa55c9ec4175a0ccb0bf983aec18a6085306f185f8c7d6d60abbb95988ac15ae0f77074f8de44ae55772b8617988aaae57472b07c7988aa8e571ff105a999a84c4560a89052282d141e8a0b5f066f9d4ac1ee60df33c955d4ae10ca17ff309582bccf25762cb1e2782b6c14160ecb13d89cf2ac25709830622935f49c560f152915538ae98560f27065382a9c1ef60dfb0bfd8339c122e08473730548aec40a47e4b115df0ac1e2a4dc4be15db0acd30a6ec4b615c22549b894c2b86009f12c1dea0af507bd82f54130e0941073083562e0570d83045b8243c10de0d5f071f82ffc6f2208cf2be5d6f2ccf97086523e5c3614f79708a93ce556f2e10ca6bcb845492f2e1b0a73cb84368f13c11b609db0bf98342c1296090b1ca882fc4166261b4a2e5df84413b579cb843285ffc15e65a0aa4e5c2674192a0e9ca8e5dc92c12cd61cb843285ffc8d960c9f051f82cfc109e0eb93365c3614ef6546cbb16583aa410ee0c2f04979cb2edb067a0b376258b2ee1960a45066b823dc153e0b8f246583254fc4a0efb057d8229c15ce69aca465c21b4a77970cbbea582f5c15ee09f704cf824fc117e7b4b2f7e95f54192a2ebd3f125ed2e10ca17ff04b08313c1b0a0eb90432822a4d4157d4b84329152c1e0a0d85054282a3c1f1e6242a2a5df92c156e088f06b78337c8c164d8329de821b4199d7e4bb62582b5c1eee0b5f2b255d92e8c960800ab25c21946f22624aa325c2eb4fe6a73153a888e544a985724b87bd82deccdd1624b87c79092e11525a0abe25c2dec19ce7d78b625cde44a0960a570fdb831dc18de484b29de821b4151d484b87149682c151d504ba6c597e2c1ba20d0f207957e2e8c160801054083cdcf4164845282283bec114e17a704338399c15ce477906a69c82cfdc26d8baf9994cca9b17658b06cb9360cd7c5658ba0c58343ca3160c953f1283bec15f6463ca8c5d4ef410da0f4ea0c5d3a2c1ba240f2af45c252ce1fa0b4aa745dbc2c13aa628b064a8ce04140e0b0707bd85fec12ce0c97310558a2e18024a45265294ef491f20efb06038229c2f4e0867073382b9cbef2420b1d6e83474e5e61fa104a085f04d3e56f0b860087fc414ba0b5326c192914994a53bd247c83becda2208a70bd38399c15ce0c17068e83cd41a9a79f3045687e8412820c210be083dd41efa0a3d075e933e42fda0e8905b8820a41e260ef3053995fca8c1741833d05c3c5483895a0b84369330ad417086d398a9b0f2e4170a5d079a91092c41751b305a95082e18021ff1052e87f0412820cb50fd085e84f3e609d504f697de4cfe60b4d2e7c826f4147a) (ReplayFast.packedGroup 6 0x5297a0d69060ccf0e4517040f83c7c13720f85257e5525ecdd20b7b057d83dec1df60967078b82934ee2e7f171600924d2fe2f1ff105a9835b416da49cabb8bc3254fc4957178ff8821942ffe0a8905af83ae411520a4d298bc21942ffe0a93057999e1c3f3e73cb31655d45e171a4402aa8bc2014c2621ff8a28bc21b4100217f104328f13c11b60adb076d8276c2fe60a0b07058342c12960bcb07758366c1d760ecb063d8266c121627b137f3821c414e217b10420825341e120a3122f282304d02e32190bf25a05e10ca0d530632834941bf2307705e9830cc17256fe7840085fc410ca0df1077882d0410820f2139f3824947b2173e7911185fc410ca0d531e278236c19b60adb0bf98202c1416094b077583aec1cd60ecb063d85f9462020cc505e98d13c1e116ee79e278336c1db6080b0705839ac3f560bb93573c29c410262ea0b973c22a410c952e793de9929c18f60a0b06058e542d9cf66e92c2a9d39e149a48e6aa73d45e4926a0efb045382b9cd1cf585539ea5239e18020a5d05c38229c15ce5654bfb3c20042fe257fd1ca8827441da2650305c48e604b1f15b678600829743ffe1fa904348255c18ee0e2f06d785ebc14de0b6f22b396a5480cd4567bb33821942ffe5e6705799261c1e5e0a8f2b5594334c0cd5e6786f983114e54e6266bb33d6a5410ca17ff05799261c1e5e0a6d054783abca9565a0ab133c21942ffe0a9305799261c1e5e3791043295e9cb0ce6a9520335619e2ffe606705c6997b412c2751cb033dc32c195d40679e2782b6c14160ecb131e9cf2c151d57a7878a9f894151e0efb33c382e1c195e70cb05fe82962c74f17ff07c69390cac86437cb6d3c5ffc1f1a61873d2d5569e176e66e8b2d3de9e41e2d45a7bac19a69af34f33813d3c8241ad34f34a333745269e3fe20b53054a82f141b8a17c50744823642fa60d5117a755a9e3ffe61ab075f51a9e3ffe4987075f56a9e11160d8b10e152a9e152678a6b953c2a34c69a6187173e50a9e100217f105e885f4497794ca79688837c2e94f361125de5529ee30e73bcb253c21941dca44e4bc53dc71c12c25fc72f938327c153e498706cf8bf74b8195f278400821942ffe0af3359383e04125e498720f482cbad64f0c5d3e9382f74117e498720f482efafa4f0c5d329382774127e498720f4826faca4f08650bff9889cd28e4a273d139789c15be0eb90bff83e34804d5e27a4c39189c10ca17ff052783ae4d7954627b93e94ef2f44f080104c09261c3fad4a27840082e04930e0df6b113c36d418020a5d20f483a5410aa0c5505eb82bdcaf0e0ddf07269872ce81a0bfd077d8229c1ee94027862e82d74a7f15fc786008219414ba17ff072083aa43f520869052b87edc145e0d2f0637835bc930e0af3079782a3cb52a67870657943348a96740d05fe83bec170e0a58b8e3d071c1a5e49872ac35071ebd8e092f32c357b1ee28e6947043285ffc1d7208650bff82bccf28e08a906c29551c930e09bf0feb837dc177e0d9f33c3832fcde8e1fef28639009417fa5995077d90334e81950c78546924d41df6734705fe96652de8f7d470546924d4a5220efb05c39db941ece0dfb29a39cd1edcfa53bca9a3c2ff416b26c0306775f51e904a7d853ac2989148b963c4eaaa3c2cfcb262665b056f5e51e109e498705275a51e1d2a4987076f5c51e1b6a08650bff9891c19ae0c9f054f8257c1ebe0b8f075c821941b0a08a920c197634789e289107755891e100217f1043285ffce08e0b8105e885f441c1e0b0f0579836dc1b0a0eb92a8d5c11e10ca17ff257e83a5417ae093f045f97bf415e65787862799e1e10ca17ff075c82e3411527802a5c3c21942ffe0eb936c382a34171a60ab061b5b61e86fa717133218f13aab0f634d2a8e5961e10020f8124c392bf4165d698785979261e1b6a6e86b8c3c252cbb625e8ab0c3c21942ffe0eb937be57a1e477a0b58b743c200410ca0c5d0bff87ffc15260af304819681c1d520da90bd48315c1cae17b7043b820bc185e092f04d782ebc3f5e086f0737825bc9c0e0e29040a828541a2a0f1519c08ac34191e0a0707038241c1a0e0b07075c83e3417c20d85063683dec19f60efb06fd85fecc0f21ffb04c38251c2fce08c7041382b9c1c8e0c97237285fcc10f241bb0fdd9204c2f9d4e07843285ffc191e0d85063683ae4db155a07862e8354cd00e0ba30bd183b4c13a60ab705878357419ba08d30669821942ffe0eb907c691b6ad00f4007043285ffc1d720f8d372d5001e9ff61fff05a78353c8bf54ffb84328361418da37910432822a4a7f55bfba9fd837dc3fae0d9f2d0554feedbf64cdb0bff83e348cb6726cb6fdc5ffc19ae0b772ec683e34a35945fb843285ffc149e5cfb064a834541e2a0f9706db82b3c10ae0b8f046782a3c176e0c4f07c783ae41f1a3713347e93aac10ca0a850742995ec745d5cfb87c7821942ffe0eb90bff83e5c1b6e0acf042b82e3c119e0a8f05db8313c91fa0ead07c68dc4c8f463f2f074783c14745e0db906e29d4ec58020d17078b83dec1df6098705739ae2412c2747126669e36acaf71ff1043282d4c2ffe587b06b682db4126e080f04d785f7c1efe0cff0579929ec157e090306a7821941b0a0c6d3936529ee10ca72c3077d82d9c1a9e0d852de58219411524c03223d83ab49395447b87269e00c3f7d587b84329696cc936465b3a9d838a4102a0a1519c08ac34140e0e0704838341c160e0f7b067d83bec1bf617fb0ffd8261c128e17e704638209c15ce0e47064b906ec1bee0bbf04df82cbc15be0a4f06c29cf2c804941bb84008219418ba17ff0481962ec1b5217a90bdb87ebc1cde0edd06478361418da0be117358ab74163254bb046c9f80cf52954bb84749ae24e0921fd33409562ee10ca0c5d06a99dcec17ba0ed305878357411a60ccf06c292e6aee77565b3d9d965b418da0f4ebd9dc5eb4d9b60db7288a8800c7e5e0e8f058c823a4d71209613a389e40aea770801062e85ffcdcb6613b04d4839bc165e09031a999a622c277)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xdc5047498e6c6b260ad90fdc83a241a9277a0bf97c2a4cef655f2fbae782b3c119e43cf06da8323cec9e6b2f069796d9ad65f084f062787ffc945e0d4f2c87994bc169d5d2f852e839d4116a75953bdb828f2ca5f08650bff825b41f1e0bb70579953cc1e0a3a2f3f279b8bcbc5f08953e315b8be1d1e4e2f86dc83714603672c3077d8291c168e0d2731cd528be12c20d4f043285ffc3ffe0a93057982d3c176e08650bff906dc16ea54f307c78e8bc1e0a0ae52ad382dec15f60bfb07bd83bec2ff6098704a38291c1dce0cd929e782e341c9e4b8f074754f3e5a422a91312250f3e10026dcf07c09a61adb9f764f04279c53aeb9f086504549d33c12c20be128e782cbc106e0adf38a75473e100208650bff87ffc999e0f8107548395c10ee0c2f0497826bc175e086f04b79cc3c1d5a096d057983614db160d153f275333ec09e67caba67db93ce19e086f071f9853c10ca0d8504368ab72e19f08010432831742ffe1fff272783e041d520da905d48395c10ee0c2f0497826bc175e096f24c382cbc149a0af306c28ab741d5a730f36c1822bc171a094312398926c7afa6fa8b8a7d6d9c6e266d8eb0a7c5ffc1a4657b6bf27c3c548aee3380b727d593c9c9f604f37c75d93e2fae508eab27c20043ffe0f81072b826bc175e086f04b79261c165e08650bff82a4c15e60d85156e83ab4b09e08af072691b2ab09f17ff05c68c7f41346237d37d45813e10ca17ff054982bcccd956f8f843283614f395778f8466834b2af1f0aa5058c9b65c66de0efb2d415ae3e154a49a6a5c7c36e41b8a7daaa9c7d763cd61d638fab539663ca3560aceaec7c25b4916d6d8f8fff83afc1dbe0dbf055f82fdc2f7e6e8eacc7c21942ffe4987076f836fc157e0f2f0feb83ae4dd1f768f20db53a3e911e0d4ebb47c3ab48d1e668fa4c38367a8d1f08650bff83ae4930e0df704df87f5cc91e0865045494b9ce91d6c8f84838ce046a79748f843283614b7f5648f843285ffc64fa0af322fd5a23ec74e0f96a447c219411526da6a847c3844172e0ed7065b826dc9e1d6f0f84659c6aa9e1f08650bff83ae410ca47cb042b5ec3e10ca4b0f06db5ac3e12da65b6a587c3614daf9730f843285ffcb21e0da3075b83c3c12de08df079f837fc1d720865240782b3ab21f1fff35bb9f83c148a0ed7047b9883c14bd7e0f8fff9e83c136e088f066f9883c13fd660f84a5882041a597a0f8fff9f03c196e0d0f05af83bfcc41f7df93dc1997daf81f08650bff82bcc981f76f71bc89403c1c220b97072b85f5caf960856a407c3614115257aaa807c7ffcd3ee47f7060782ebc107e08650fff96aac1b0a0b4ea3fbdb7dc1ba20877077b977dc3fee0bb70432836141526792aaefbd9e1c176d6df7a2fb938dce5fa0b152a73597de15f654f6a2fbc3ddc185e0e9f32db5a7de100217f10fff83a041302091106888365c1a6e4b8707cb5dbde11720f15044a87ffc1b720d57217b83744172e0f772a738303a85ef1fff227b8395c10ee0c2f2a7382ebaa9ef08a705739e6da89ef08ef073b87fc414ba1fff27bb90adcbeee0c89202182cdabeef1fff32db82d3a9eef0e7705ab91ddcb16e7fb6a3bbc7ffc13ae5eb7072f5adde3ffe0a8d31bb82934141d6377843285ffc1d721fff2cbb8293414bd7577852e82d649dc2333ca2bbc241c98c60d06acbbc7ffce2ee0a4d04ff5c5de3ffe4177052682eba82ef08010bf885ffcdf6e7c7704c0824441a220f3721be9b61c1a063c4f046d85fcc1e160d8b28a15f1de3ffe74770526820fa98ef0ae72df15d1de3ffe4477052683bfa88ef1fff343b82934181d6877843285ffc3ffe65b70579956dcff6f1fff33c382d3adf6f1fff052682cdaef6f5e87067355ede10ca0965047283b944f7a74fd0fdd831ec1cf617f305058342c1116094b06058372cfecd55b78426821facb6f41b730db82afaf36f5855247383bd4122a7fb50bea90d42c36f74b706a7506def56e0b9f2f5bc21948d6e0ae5335b9db5c1f1d66b7a89b83e3a8d6f4ab707c75eadec93662b705269cada956f5d37336b5cade149e6787206658adea96e42b784328361410ca08a939e59682ae96f5d373b6b552def16e0d15321b8293af16f0a4f2c5bc2114e86e7236a45bc300414ba1fff042a83154133e1fdf061f83b7cc9360c4f0432822a4866e0ddf072694cdc979661caa99bc37ccbb064884a19bc5ffc171a7802ae9bd3f5c10ca17ff0454944dc1efe593705c69f51ab26f1fbf072691caca3967f16a89bd926cc06e46373b1b831fcdc6f0e4d3965538de1a2a6436bb1bc5ffc171a47971ea1518defa8e0a8d361b83454162a7237a49a83beca2f208a7057399ba4d1cd6c37b21b9e0dce86f2c0132d3977e2c86f0f1536069dc5af06f4935077d945e4114e0ae73374951b2c06f0b5f043283614fa8e0a8d298b53f5e18ba0d5307698337c19fe0d5d046982114a01a08650bff822a415e608650bff9fb5c67024aa735228b00414fe0f1705c68361497360efb05fe82beccdd274e6bf6bc241c1df60afb05739b39aedaf086506c299b5e18020865052e85ffc82ae0855062a8267c3fbe093f045f9af54aaae0961075c9926cd6ae40d7062283e141a3e5787228b8377c189a62caa06bc2a4cbe4e578716008377c1a2e0c4d30e583dec17fa0f2707ba5ad5e67020a0707bd83c9ceaae578706ef83134c3960bfd07ba5d55e149a4884aaabda55c67020a0707bd83c9cba396957843285ffcbdfa0eb904549d45a82af4c57066f833fc1c3e09b9292b99ba415f60efb048383c5c67022c01392bc2934a2f15257b1cb9060c17fa084525539ec24b3294c578432831741aa617ff2b8b9525cab2e0b8307c183dfc143e09b9075c822a4c936639720d6831fc171a0aa323cbc24ec117617f3068582fcc19960c4b2efe58e5e1a2a3381048383becdb2f0afb057396154d3295597843285ffc832e0af3043285ffc1d7267870fdf839348e5541979bc89926ca52e0d15078a8ce04120e0efb05739dba4b0aa0e4d2cca99e1c103d) (ReplayFast.packedGroup 6 0xdb531c79663c17ca0f8d2bdb82b3b7503086536c7aaa041dcac280d540c21942ffe0af34e407ca061cae508ed940c21941b0a9c80c940c2afc1a9e6b0f4c4070a06152698817c407f20731020b4ede40e6204191ddc81cc4083e5b39030a933f979261de9025cab04677d207a9020bf742407520681e698815c407920613ee0d3f4c408313b0903988105277e206d0be475edc40da17c8ebe4bf8cc40c21943ffe0d856b80824dc135e1fdf05bf83dfc15fe0abf32db83ab414da0e7f2e558f13c11b609db0bf98342c1296090b38d575c0610ca0c5d0fffbe8041bba0f3705af824fc1bfe0eff04dfab80417fa4ab70756829b412fe08a904229d8dc18fe9e012b888252c2fe60dab0535915b49e7e66e905bd823ec15f60bfb07bd833ec1df617fb071382a5c118e0de7040b8241c148e0f1707738ce045802087905dc9d8fc113e6ae740008287c17d245decf00c25848ada4f3ed700cb0f412760b3b0bf98282c17e60b4b255b83ab414da71ab04bf7e80610020c5d0fff9ebfc1b5217a9062b830bc125e0baf04b782cbcbffe0845397391bfc1372e4010557829b4e61e66e9057d83bec120e0f1719c08b004be4de40185d69effccdd20b7b057d83dec1df6094707138241c148e0f1719c08b005000217cf055282c64c7365a82c000c29c4102650c8afffc219412c2730f0756829b4155e08a93dffc5fc41aa608453f27978bcedfe0a71040991a8414d60e6b05b585fcc10160d0b04a583aec1596087b072d83bc41726093104668318c1e12092d060e82f4aedff17cf237f826e4af1d46ffa7378373af5ff1fff397f834dc977d4affa2df939fae5ff0d99040085fc4977e0911068882b5c17ae0eb70feb821942ffe08a936c382e34186e6e37053697dcc1c6e17fd1e278236c19b60edb0bf98202c1c160d8b0715839ac3f5608d104b08211410f27e4f2f1782ee41aae0db906e2823a48aee2fcb077d8291c168e0d2731cd82a5411ae0a2537738204caa2d4e7f84008219418ba1fff25df820fc19020add3027829b411520bdf35df82f64db2e0efb04838291c198e0d27078b8b004b0ff087935c7976fc123e0c5b052d8396c14e2081304058382c1a160bab049582dac17720e1923505aefeb63e0beea5dfdf6fc15b60a0b076589ec4af557dbf9e2799f2abb7f0801062e836541f2a0bdf34c18247a8b7f08650714906fc1d6e0f0f046f83cfcde7e0acea0dfc21942ffe1fff215f824dc101e0c5f0bef82dfc1a9e65b7053682bcc1b0a0e7f39e59d92a857f0865325f8291415ae0f77074f9bcfc1f1d64bf8fff962fcfc9e0c0eac5fc7ffce17e7e4f052f5c2fe3ffe7e4f069b820fc169e0865379fc3614af554f3f8432831741aa617ff0fff827741b060f8304218374c1e6e0e0f05af83dfc1bfe08dd077f83d3ce61e0ead04b6829b412fe0af306c29f93c10f245772e31978bcec7e67e105fe9a8faec7f72c3077d8291c168e0d2731cd82bbad47f0865044f8204c14e208a93b1b8293418fe5bdf06ac8261c1b0e0b87057783dec19f60efb047483714188e0f4705138339c13ce1fe7074b8349c16ce0a9522ef9ff9451d55bdf843282fa4fdbe0b7b05fd83dec2ff6098707739d5dc143e0e25041c9190c140945df852e82d4c934e0ba50ff285f4c11260bed1e9e9a5e2fdbf0c0105a982fa4febe094105ea83ba45f960b59077d8261c1b0e084705238331c1a4e0f7b067d85fec1d0e0ac705e382a9c3f720cf5045a974bc133249a705d287f94535617d2bfafc219412420f19050f83894a75e2b63041c51d7e10ca17ff05678353c1f1e0c4f04278215c176e730f057983ab414da0e8f06dc9f17c108a5e2f22bb823a45f960efb052382d1c1a4e639b1d178f8449f460bfd1e2782d6411b6098706c385fcc1ef60cfb075d82b1c178e42fcbe2fc34546702639704838341c131e5f2f077d837ec17fa4c76b42fc3e3c10ae0bb705678233c109e4bf9043285ffc189e538f32db8353c16ea5fa33cd382bcc1d1e66e906dc82dec15f60f7b077d8261c1c4e0f1716009267ca9e6619f1e278dd444c79499f843283c14150a589eb0cfd7dcc789e08db066d82b6c1db617f304058282c1c16082b043583aec1cd60c7b0fd596bf417720845047483714b13e0a59054a8204c17d20a250ffc5627e1a9e79a706c783a3cab4e0db905bd82bec1ef60efb04a38389c120e0a47078b8b004c7355b1fa58f838fce7954b1f84008219418ba17ff0fff82bcc1a0617fd39e583a54132a0d9505ca83e542fae0ef7074f85f7c107e0f3f06808320410da696f05ef9c07c12c208ef06dc9287c123e0f853bd75287e10ca0e2505389a60c10b60c5b072d85fcc10160d0b04a583bac17560b6b077885f9492626ae6b80fc5ffcb166456f04ef9d5bc123e0f8536778248cddde0ccb05658272c2fe6080b07058252c1c560eab065582fc41be209190618824c41b623f010512823bcb54e0db906c89cb0c1df6090704439b23c67026c6cb777c5fc4cdde17f304a590962cddf17f1051582aac3f76091937b792dbc1c7209eb06288282c606a0f08b677c5fc486de17f30665828ac3f76091937b792dbc13d60deb05058382c1696084b17ac82fc2dedf17f104328354c1e4a0b2505e983c2418c609312a9852dbe10ca17e53e4c83b145125436f84458362c1b3609d1336c83a42eadf0a7104099983c1be1456f8bff82e3495d24018b4b7c29b4e61e66e9057d83bec149a771712db579be2ffe0b232bdb539be10020c5d0fff83e041d520da90bd48395c10ee0c2f0497826bc175e086f04b7822041dba0a4d043285ffc15e67189043293abcfc1e0ead05368323c155e08a929d785f3c1f0a6baebbd7dcb0c1df60907078b8ce0458024e2eb5d7df93cbc5e4e2f076754ebe10ca6ae707128204c14e20a6b04b5835ac16d617f305058382c1a16094b075d826ac10360e5b077882e4cd6a20d353bc753abe3fe266e905bd82bec13f60f7b077d837ec128e0dc707138241c148e0f1704e38ce0419b22c01042283b3c1b72)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 5 0xeeb04328361410ca17ff075c822a44425de21c71083ab4171e0bad32598217b1c4308650bff94ef414da0b8f042f836141d72e340c310e9085d4420e3f05ffa7f04119dea21f910834bc1ade9fc105477c887c4420ef70447a7f04176de2218fffaf08413fe083f4fe092fe3784308650bffa508598420f3f64107308768420da34fe082b3b68430865641085ffb284309b744108215b484308650bff87ffc1c220d97052b834dc116e0eb76410c3ae50f818821843285ffc3ffe9fc10beb83bdc1a5e17df041f838fc1e7e0eb9566067f066f221fff4be0b5f041b060cb70687b9f03af835bcb562065f0618de5b66f3e0c24fc1bfe94c1077f61f07a78209370407826bc2fbe1fdf07bf833fc9d1e08656bc085ffba783080141e083e042f6e0e6f7c2060f0618ba0d5348e082f74174617a3055b82c3c117ed5c124c382efbab8308650bff836d415e6d1c10756829b4199e0d7f06c282e4c1d7617bb0bf98342c17e66f0ee8e0dd2dc199d91c1840085fc559820a8104c08344415ae0bd7079bab104d11e1fd75160a4b041be6096d39878258410ca0c4533749260c1f2e6795071b8aa84115208d706d683e2c190a0a71265364b0610cace810bff68b062ffe0a8d0591b72041be6096d2607831148b4dacc1862eae30413ba0e0f049f83d3d2983498704dfa130412da74b6c260c21951d0217fedc60ea3041eee0e9f2be583e3b5183a0c106da9289da182084f24c3743062ffe488f0481af103418308010bf8aed0417020bd10be882bdc1beeac4106db821941b0a6d8504a5a1d041d5a730f04b090a9b0e830865045483bc3768308650bffbcd041d2a0edf29c782bcdc901f341c920a0d0415be57cb052778d0610ca08a932d585f930683ad413587be20410ca08a92f37a62035a8308010432831742ffe0c81056ebc504162a0895160083c5c1a060efb7c4082bec1b0a66e92c8783ab495fdf141843285ffd54820ead05368213c17be0d8506818219411526bbf05ec826e4108a4aff337482dec11f60afb07bd833ec1df60e2704638241c148e0f1719c0961fb5483730f337482bec1df6090719c09c95b2483ac41056f821942ffe0af35940be203788308650bff82bcd6502084ed620fca0548820dd106cb821dc10ca17ff642082edb4883a8410bdb821bdf0834987043285ffc15260af35e406a106e0568840e420c2bcd650188418fffafe04181e46a706da82a4c10ca17ff0fff82bcdf901bf81843285ffd2f020937040787f7c15fe598f06dab5e0615e69280cbc0c20042fe208650bffa660417a217d1048482bdc1e1e0f01050482a4c15e649872513a1605f302730f04b0836dc1b0a08a921538252c169617f3050582a2c11b61fbb059db1604171a7d4b0bfb71606a94e74a6c2c0c3ab4a9b9f981854683934f61e17f6ccc0f0605ed0217ff056b82f5c1d6e437d05c683e34186e6e370feb7060610ca17ff7b4083adc86fa598f07c6825b59d030f974740c2bcd3101f681843285ffd7502) (ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xe57043b820bc175e086f04b7b20836e4317f1043285ffc3ffeab2106e883424172e1fb706078243c1e1ec820d590c5fc41aa61fff4310829141c8a0945066b83b5c11ee0a2f064f82a7c18be0a5f04af8357c1ebe08df334782e3df24208650bff82bcd62423c4f6f107e48610ca17ff07148345467020907075c83becb4f242bed890c236c2fe6) (ReplayFast.packedGroup 0 0x10ca17ff0fffadc841d52))))))

private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check : (ReplayFast.runProg 8 (ReplayFast.evenMask 8) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = neg 8 ||| pos 22 ||| neg 42 ||| pos 45 ||| neg 60 ||| pos 72 ||| pos 76 ||| neg 84 ||| neg 90 ||| neg 96 ||| neg 103 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 8 ||| pos 22 ||| neg 42 ||| pos 45 ||| neg 60 ||| pos 72 ||| pos 76 ||| neg 84 ||| neg 90 ||| neg 96 ||| neg 103) :=
  ReplayFast.finish_target 8 8 (ReplayFast.good4_fromStore2 (Replay.init h0)) pr check

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  C5SharedInput.rootMap_claims (Replay.init (Packed33Bank.Shared0.bankLink m sz extraU0 extraU1)) _

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 8 ||| pos 22 ||| neg 42 ||| pos 45 ||| neg 60 ||| pos 72 ||| pos 76 ||| neg 84 ||| neg 90 ||| neg 96 ||| neg 103)) (b8 : f 8 = true) (b22 : f 22 = false) (b42 : f 42 = true) (b45 : f 45 = false) (b60 : f 60 = true) (b72 : f 72 = false) (b76 : f 76 = false) (b84 : f 84 = true) (b90 : f 90 = true) (b96 : f 96 = true) (b103 : f 103 = true) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [17, 44, 85, 90, 121, 144, 152, 169, 181, 193, 207] := by
    by_contra hno
    have : (neg 8 ||| pos 22 ||| neg 42 ||| pos 45 ||| neg 60 ||| pos 72 ||| pos 76 ||| neg 84 ||| neg 90 ||| neg 96 ||| neg 103).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 17 : Nat) ||| 2 ^ 44 ||| 2 ^ 85 ||| 2 ^ 90 ||| 2 ^ 121 ||| 2 ^ 144 ||| 2 ^ 152 ||| 2 ^ 169 ||| 2 ^ 181 ||| 2 ^ 193 ||| 2 ^ 207).testBit k = false
      have h17 : (2 ^ 17 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h44 : (2 ^ 44 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h85 : (2 ^ 85 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h90 : (2 ^ 90 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h121 : (2 ^ 121 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h144 : (2 ^ 144 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h152 : (2 ^ 152 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h169 : (2 ^ 169 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h181 : (2 ^ 181 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h193 : (2 ^ 193 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h207 : (2 ^ 207 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h17, h44, h85, h90, h121, h144, h152, h169, h181, h193, h207]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 17/2=8 by decide, show 17%2=1 by decide] at ek; simp [b8] at ek
  · rw [show 44/2=22 by decide, show 44%2=0 by decide] at ek; simp [b22] at ek
  · rw [show 85/2=42 by decide, show 85%2=1 by decide] at ek; simp [b42] at ek
  · rw [show 90/2=45 by decide, show 90%2=0 by decide] at ek; simp [b45] at ek
  · rw [show 121/2=60 by decide, show 121%2=1 by decide] at ek; simp [b60] at ek
  · rw [show 144/2=72 by decide, show 144%2=0 by decide] at ek; simp [b72] at ek
  · rw [show 152/2=76 by decide, show 152%2=0 by decide] at ek; simp [b76] at ek
  · rw [show 169/2=84 by decide, show 169%2=1 by decide] at ek; simp [b84] at ek
  · rw [show 181/2=90 by decide, show 181%2=1 by decide] at ek; simp [b90] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
  · rw [show 207/2=103 by decide, show 207%2=1 by decide] at ek; simp [b103] at ek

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
  have b22 : CertH5.Sinz.extAssign p w 22 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (22 : Nat) = CertH5.slot 21 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (21, true, false) (by decide)).mp ⟨i, (coord (q i) 21 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b42 : CertH5.Sinz.extAssign p w 42 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (42 : Nat) = CertH5.slot 41 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (41, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 41 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b45 : CertH5.Sinz.extAssign p w 45 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (45 : Nat) = CertH5.slot 44 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (44, true, false) (by decide)).mp ⟨i, (coord (q i) 44 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b60 : CertH5.Sinz.extAssign p w 60 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (60 : Nat) = CertH5.slot 59 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (59, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 59 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b72 : CertH5.Sinz.extAssign p w 72 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (72 : Nat) = CertH5.slot 7 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (7, false, false) (by decide)).mp ⟨i, (coord (q i) 7 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b76 : CertH5.Sinz.extAssign p w 76 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (76 : Nat) = CertH5.slot 11 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (11, false, false) (by decide)).mp ⟨i, (coord (q i) 11 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b84 : CertH5.Sinz.extAssign p w 84 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (84 : Nat) = CertH5.slot 19 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (19, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 19 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b90 : CertH5.Sinz.extAssign p w 90 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (90 : Nat) = CertH5.slot 25 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (25, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 25 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b96 : CertH5.Sinz.extAssign p w 96 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (96 : Nat) = CertH5.slot 31 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b103 : CertH5.Sinz.extAssign p w 103 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (103 : Nat) = CertH5.slot 38 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (38, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 38 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  exact Packed33Bank.L0Data.block (CertH5.Sinz.extAssign p w) result b8 b22 b42 b45 b60 b72 b76 b84 b90 b96 b103


namespace Packed33Bank.L1Data
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def s0 : Replay.Store :=
  C5SharedInput.rootMap (Replay.get Packed33Bank.Shared0.bank) (C5SharedInput.unpackIndex 32 0x29d009d43ffa0ffc07fd0dfec17f807fa1dfd06fe02fee19fc09fd00fe87bf03bf606fc1afd057e80bf073f7833f071d418ea04fc18fd023ac11f810ea00fd003a0fdae0fb407b50dda87df03df60bb403b503be876d06df7c16f81b6a037d02da0cda826d61d7c0d7d00da87ad03ad7035a0d5a82ad40af8056b0cbe04be805f43968196bc0968116a00b50f9a079a81cd61b340b35019a879f074d7069a029a864d412681cfb033e0d3e804d43c681c6bf053e031a868d41468046a1c35830d009f4086a08340035c3fa81faa07d50dea05eac07a838fa0c7d023e043ef0eea003e87ef41f781baa05d58675027540f7a1bbc0bbdc03a8077a1ed50ede076ac1b780daa1ad5056a016af8735033540b7a19bc09bd026ac037831aa1ebd075e035ee08d41abd006a87d502af602bc1cbd065e812f03d5781d506d5416aa03541d5506aac0aa832aa095500aa0f2ae0e5406550d2a8295009561c540c55022a821500157f0fca07ca81e543728172a0395876503654117a05941995c1328032a1e95074a034ac3528152a02950e4a064af024a044a802543e281e2a0715802f07cf41e7a1b140b15c06280e7a1d15068a028ac3228122a1b3d008a059ef80cf078541c2a06141a15050ac0428382a0c150e9e020ae08140015069e87f9014f60fe407e50df282f900f978779037940bca19e4193d049ec027813ca01e50f720f1ee0ee406e50d7282b900b960e3c1ce5031e833901397e18e408e50072868f07d941ecb03b20db282d9406c83acb828f03594047a056419658259005943cca0e640665e1a640a6501328719070f4187b0632021e8119410c800cb87e903e940f4a1ba40ba580e9020f43b4a0da405a5f001e0fee83f743d481d4a07dd86f701a94354a0bdc0aa5c0548194a04a5045201eec3bb81bba05dd00520f92f0792039286c94164833ba09dd80c90749403ba0d240525c3db81dba192504920092c3c480dba1add07120312ff0d12051282b743848184a04258209000943f8a0fc407c5c3788178a03c50ee206e2c0b88338a09c500e20f62f0762036286b141588058a02dd873107374198a04c408c5c01883e8a0f4503a20da2c1688068a0cdd026e0c6ef8237003743eba0f5c075d0daec16b83a8a035d06a20eaee0544194504a28051079160e4406450d2282910091783570157432ba1c440c4504aec0888108a00450fc207c2e0d84058500ae879706616098401850f4283a101a17e1a840a8501428721032141cbb032e004287c141e080e0b86c102c14060a1d040d058241004141c0a06040205e1c040405040286970001414bb0ffc07fc81fe437f007f3877e037e40bf219f809f983be01be405f21cf80cf9f027c0c7c823e401f03ef20f7986de02de406f2025c1d79c38b81af20579062e0cbcc02f03cf20e79033c022ef042e0d3c829e404f038f20479821e001e41f7207b81bb9c17701b7205b90cdc04dcc03703d720eb9035c002efe1ab80ab90fce872e03e741973025c045c81e7401703e7383ce01ce436720b380339874e06e741a720b9c1939e093801390f1c838e00e740c730d1c051c808e438701873820e000e43fb20fd807d9876706f641b3a0bd803d9f0eec06ec8176433b013b201d987b603b640db2059c199dc1338033a1e9d074e034ec3538153a029d0d6c056cf016c0e6c8727419b009b20c9d81270636411b200d81f59c1eb00eb21b59044e004ec3e381e3a071d0d8e052cfc04b038b20c59058e018e874760d1c051d05cc864701667048e008e8787433301c3b030e0d0e82a641438043bc3838183a041d014c0e4c8326604980899004c87c603c670d8c058c820740630003b0ff607f681fb437d83a33e0d1805190c8c8246004643c33070c030c868641430043382fb00fb43bda1c180c19837b01064103200181fe9e0fe807e902f6867b027b437d300f605f480fa43dd83bd3837a017a433d209e801e987ba03ba41dda06ec0ae9ff01740674813a411d001d21f6983da01da435da1b680b69c06d00ad2196904b400b4c3cd01cd20aed01760e76f06760276819a434d031da08ed803b07db404d21c680469c3f501f5207a907b603b6c36d816da1ba905d401b6f875b035b40ada196c096d06d4c02d8335201a90f360f54e0ea806a90d5480aa072a60ca804a90454802a07ca783ca01ca436520b2803290736c0cd834da0a6d01360e36e1d280d290294864a024a601281e290714818a068a7e0c6c0a290236821b008a4385306140214801b41050005387f203f240f921bc81fad83eb02f2407921dc807ade1bac0dc905d680eb0172403930ed60364836b4159039938332016b4335a09ac08c9803207d241e92074801adf05a40f5683ab40d583a921aad82ab01524055a19481cadc129002920e4906560256c1158015a1a4905240124f0e24062481124109000921f8983e201e2437120b881f2dc07101e5a1d8903960d96c1658065a1d2d06c402c4fe19880d2d0296864b024b4025b0f1604c4806243d101d1381a200a241c5a1c880c898122022240c5a00881f09e0f0807090d16828b008b406130e840684814243210385b830b02424085a082c002d87f3078241f9a07cc0e09f050401048702418100812080986f3000243fe20ff00bcdc07983b9a0dcd05f801f8c3be01be205f102e60ce6f0cf804f8807c43de01de206f186bc02bc405e21cf00cf1c09e031e208f100780fb8c1ee00ee21b7105b801b8fc3ae01ae205710cb804e6825c6017001cd0f38839c019c70d380538809c438e018e302380fd883ec43d980f63c3760176203b10ed806d8816c619b009b100d887ac01ac70d58055880ac43960196302580458802c43e601e63e07301b31059880cc074c41a630298076681b3432601263804c078c41c6206301a3186b3028c4159a023002cde1ccc0ccd0fe8813303f440fa30de804668033417a03e9b83d301d34369a1dd00dd181740674413a201d01ed1fe0b4c06d10d6880d30753415a3016806a6815343298129b80530734409a21e4c0e4d83d401d4436a20b500351e1d500d51032681540654412a300a80d26879441ca0149b819406944049a1c4c0c4d82940094438a20c500451f042802268213400983f1a005187e403e441f1a07901b91c0f18172203910dc60ec8c1b200b22199104c800c8f0f48074882e3407183b1a069186a40363415220290058dc39201922049104480048c3e201e2207110d880cc6fc1318162203110e88068881446018c19110f4683a301a3704880088878441c200c230d0805088084435183823c18200822081100080ff083f8607e01be105f0877802a3706f002f08678413c003c30f70077081b8435c015c3e02e0028d0e4683230738419c302700c708238401c03ec383d801d8436c20b60048d822300d84011a1f0c1d61e0d6005610cb08258005843cc303300d30829841e1804c381c306c34161a030c1d0d834301434321a090c0c61fc08c010c20061008607d0878361ba00ba101d087680368702d00cd08268403401c1b03060d068283404183d43c0d40381a0c0d02060e508328604a008a1005087c803c8704060190834840a40324304900090878841c40001be1ff40ff503fa818806884144301100e108308408401043800807f0437ea0fc00bf580fd06f043bea0df40bc1e05f403c10ee0837001704338304e000e0867d413e83d83807d07bd41d8206c01ac182b000b041dea06f41af5f82bd03304098208c000c10fa0c1e8036820b4101a0017ae1d401cf506a08150065060cf40941027a80500790783900190431ea1a4008f5007ac148038820c410fba0420e00401f8107c081e006e0603800d8102c0866003dd7c13000eea1e810740034086a061b740a81014087200320702400f8083c0416e80e0301ba0eba835d40ae832ebc12e8160201750f3a073a80c0606741a750e8081400240700800f00838040c00340301000e008100410000003ff).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3bc99ae08942257930cc904044cf262e4a080891e4c20242e4a0ce496e4c314c13862d9092e4cd424112539c98f858afc253930af10b0d8246c19e609f3064585c2c19e2098905684cb261002276105404f32612b62cc9869d8d7026993085b0f2d8316c12b60d470b93895027e930941061e87f54120616749da4c2b442f561f73048548d26529235c11f888256c3b0e178713244a5263c760d3b062d8256c170e1d871324c29342b993a498bff8570c2f22168d06688283441021e0a9224c34c419e1384995588246a509317ff0f468210c7f1317ff0b5a8f9443d4527898b6587dac7d42163899c4c2dcc1835238985b985a2c5fe12d8997f8833c26b1308010b608330419e23dd10568486263daa09b1065a828b46e020caa9d44c5e5415012a8984008317413aa1f2104ee823c43ed6388985b987c2a51130d21061c4c22616e608cb04ac4fc2619261e3b0b9d8316c3eb60ca704538f00415a61eed06994d4262fa6174c9284cf0043c29390985b9857ac1485310985b9835ca42132ff104784f82615920ce49704c78c46c130a8106588202274130b73044d4a826199216389904c2a042d623c0985188202258130c5304f987a6a481308f10678878c410120cb11ff8c34c415012ff1857882e941252162904044afc63c620cf099f8c20042cc21f6105404b7c613860c529af8c33944be30c8b0679834aa53e30a5d17b082f0c7fa13ef1852e87af464e136f1840087e8412c20a809578c2e942ffe0b290ac682b8411e216b51c78c2a2c2de61eaa9878c5ffc2cbe0997063f8313c3c3e1fbf0b5b85b7c566208ae9eb8cbf442c352d71852e8324c48e215e505dc82d6444e20c3d14d882b4c3dda16430ffa8c9c62b7a0d329138c29743f861f0d04fe85ae248e30a5d0f0a8bec43f861f0d04fe82ae25f630c01052e8324c187a29b105698ccc4144a0b5505ac825041342173894d8c300410461f0d05d9856842e5a0a349358c2e943b7217fe9558c27cc2e1532b1852e8796419fa1f989658c200411e60b4b1c58c8184150128b18bb68212261633f310bff482c63c6208089f98c563415c237d116e885ad2766308990f424acc62b1a35309998c324c3dda1e330ffa4b4c63ed609dc9a98c848461423aa11498c782c2e160b7304f987dac1136091b1d304e8c616e61f6a9518c200411e60c8b0540826c43ee1343185d282ca415c237d11818cf74419e120318bdc822ba7fa316fd05d94bf4619e60c8a9be8c2e942ffe0b2905708563419a123d186688f7466ba20c8a96e8c5aac6ba30cf306854974616e6082a9ce8c29742dfa0afd0486487461a860d329f68c2d2c3d312ed1842e87bb454a126d186498216c3cb60c5b04ad8351c2e4e28911f884934619261e3b0b9d8316c3eb617fb06a38229c3c2a085d0fce87bb44d2123518b78820a475221e150f768301c10ba1f5b0fa348546156a3e518b0d833cc2d5536518b8e830a24ca309dd042187a8a54a30b1d05694c9462de20c93069d8201c2e8e17271f8885a243f3a08290f8e8785412660ad293c8c256c100e1e1495c8c2ad43d32239184d5827cc3e952d9184ac858e26b230c01052e82254152a1f1f04f68217445c21df49b48c7704128126918ed982b4a752316f1064987c7410520ad30f0a8349c18b617fa9c48c256c2e8d28918fce87bb441231f1d05694fc462e8e17271e00821724e230a5d05638789c187a0b130fbe87c4a5a230a5d06498560c17061ecf0b97821bc3c321e690be2832943db21f390b3d8316c1af53c1185fc82bec3df60c5b04ad821ec6023097b1008c5d6411b13fe184ad82eea5fc30801057882e94150208090590878a419a13de1857882e242f121fd292f0c2e94124a0b850b024c78610020af105f085f843ea136e185d28224c2ffe348110d087a8a45c33fa106434f3861a2208089670c30f42eb216d904de8236251c33fa10f9d4c3861a4e0c5b06a34fd8614d20d7897b0c2c7417861f0c93b0c3174112617ff06b98a58461413d61862e8224c2ffe168b10908a58616e60a830b41894027cc30a5d065e85af43e2526618f92830e274c334811bd04a98618ba09dd0eea8c20411d52c6184008b00415e124618679823ca70c3080106308bc0260c321410b894818613d21e989fd0c596c168d2fa18b2d85bea6f430c5d04498f6842d063ea119408314a7b430ba5062e8224c2ffe0ca30b5182a0c4343087306294fa8618ba08930bff85a0c5f813aa1840082bc4174a252105408264418c20cd115a0834a4101130a185d283174112617ff06b9823cc3de60b730679827cc18360a9b0b758e0824a430af105b08f50462432b41040448486174a0c5d044985ffc2d16098b0ac582dcc19e609f3060d833ac3d3638219a408314c10e632810b518bf062d8609dc9be0c5c742d1127c184d687eda77832141042c4af063c3a1f9c99e0c7e7410ba3dc18b8e827b42d1135c18b7885ca43e52168894e0c78ec1a760c5b04ad8289c158e26c190a087c4a75830af1040482e9418ba08930bff877bc132609dd0b618328c2d4608e50568824441485274185788ae0411252b4185d2878a43b220cd09ea0c2e941a521e1105684950678021f9c9ca0c2e9419a20c6510804850614ba0b030f01830f26c830801057882e9418ba08930bff8ce04150209910630833443c520d29047287a8c2d460c830b618277457031f9304044ce0610020af105d2831742ffe0be10bf082c5c192e08d104ee823942d8616a29340c2bc4112617f106294ca06174a17ff043987e0c3d45348185d285ffc3f6609c30b514c2063ee608aa9040c2dcc3f553f01968085ffa5e030b6105404dc0616e6166a9380c256418713b01862d878ea560309dd1980c2a04460316eb1e80c27cc3de52d018421833d26a0309030b2c4940618360ca29c80c2e942b8a1585067248406174a17ff04dc820e26c030ba50f9285ffc13861e389900c2c641281220184ac820e27803340106494b00650020a809a00c29cc3ce60ad29c00c2bc4500308f306798262c1011) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x38e904be85a8a4e2b0c5d0bff835cc11e61ef305b9833cc13e6094b060d82a6c2dd609991c74827743e7a1ea2930ac20043ed616eb05b9827cc3c161ef30568824441501381586b9823cc3de60b730679827cc18360a9b0b758e3a44ca133e5862e85ffc3c162b9905b98210c5a6139e585408266411820ad090f2c29742eb620e50fad8340c2c0616c7061e4cb962b6233a49172c798415013ce58fa0833c259cb0b730b458202249cb0c931a648d3a47e2130e598b487e7241cb085b0f2d8d32418b6095b051385c9c62d23f1091b2c78ec18b61e0696b2c2004174a1eb1055882a0458c20d7304948fa925ccb1e8b04c587dcc19e60c2b0ee58819244cb0d73047982dcc19e61f0b04c58842250cb09cb04158819610f20c049fd2c5a24123a3fa89bd2c252c3d3127a58ff482a02774b0ab116304ae963de60a8099d2c278c140923a59a92820027b4b0b851cd28c4e26b4b1f0b1d188d892734b2dc514d2c24a4634b1f6b16e28fa9616e639c89752c300414ba08130489830f415d20bf9041085ef2594b08a105404d29610263b309252c2b4c2e3217e319924c29611c60d129052c297418da085d0fce8c5a4764b16030681830f2664b0d131192c238c18793d2585e1830f25a4b176317744d4961ae623a905404e4962d16098b05b9833cc129608f31e124d8963e160a8b05b985bcc1ae6174b1e12c90943d312c258f4882c442ea124258400831742bd2206104ee8aaa415012fc58409830f26f8b28e10bce49f1611e20cf10b588cda2678b0c5d0bff85ff44c312dc5857887dac19d60b73067987c2c13163b449f62c5bac13b92ec599f888c04627126c584f985baa758b0c5d044985ffc1506168305514b3162f2a16b49a62c34c42f2a3b689c62c31742ffe31391c7485ad4156a1ea30b9e8a4e2768b080917f885ac411e123458fdc85bda7a8b0801057882e9418ba0d15058a87c543dce0ad70f37831dc1a3e089f059482b843e6a0cab0b5582dcc19e6168b0b358342c10120cd10b588de163d920a2c93c2c5ee4145d3b858fdc87d3a570b080105788df4415a2288505b9831ac12d63505194282a0458c21773066487b243ee61e6b0b164ca1613621ed50f48878b44e821e6b0fb987a2a510b0af10b45859ac10120cc90f64858b24e0b1f0b1d82ce8c462712b059a8282a0413621ed50ac88f2a26a0b08010fff8244419821f41047685b327c0b0ba5062e85ffc3ffe09b10f6a8564411e2161d05b2824b42d46167d0af14a0167bf20aee9802c2c5c182e31e10f058342c16e60cf30fb585aac62722d389efcc20042d6a0ab5169c85e543daa330098fcc200415e20ba5062e85ffc1652297905b98782c3e160cab060d8df4415a216b5055a82c8419820a81163087bcc19920b9104f9823c42dd60b65169c82e542d461e7d15304a5e615e20c5d0bff835cc2d161f6b044d8202471d227b9068585c2c57320cf304f985aac123616b5055a85a8c5f73173d0f3e827724f73080105788df4415a21e91066482a0419821f410b5a8e3c416e131b985d2892e42ffd3eb98bff8f5844ec20ca31c248ea82557317a70ecb88ae66a623cb9934c8c4e2597309cf0b678cce249731e0b068585c2c16e60cf304f9898a41916091b047882d94154533399e9c87d3a46730b8d04af4f4e6129e3638969cc31742d6a0ab505ca8a4e62daa09dc989cc31742ffe1ffd05fe827726c7317ff1b2c87ff417fa0ba5059482b842dee3439840082bc418ba2ed90417878bc1ace1e5704ee87dac19d616eb112c82dcc19e609f306988782c13161ef30540833447db31e9104044bb6610020af1062e8fd641a2a0b150f7382b5c3e6a0cab0b5582dcc19e6168b06858c4827eb3080105788317413ba1f6b067585bac16e60cf304f98782c3e16098b0f798c78475421ed104e882dc26cb316f70f338295c169e35310b274896615e21f6b067585bac16e60cf304f987c2c13161ef304048bfc467e216b105b84ae662ffe1e0b0b8582dcc13e6089b048d8bfa273330c01052e826a42b521f989f4cc2dcc2d152e9985c687c7a6d330b91066849a663ed60ceb0b7582dcc19e609f30f058262c3de63aa09c4cc5e34163d289999c485a2a61330b730f054826614ba0c930bf18204c15a60c3d0b938cc6612b60ac6918cc27ec4dd20c1306424d466189a1f2c928cc7874173939198f0e87cb252330b8d05874c4662c761dfb04428321418260c70930cc200c13b93a1984ad887a254331e030b8c85c4c144e0c5b061d827ec7dd138199da487bd250330b730fb98226c14362fe99c7487a8a6fd3095b0b9349fa619263f11042e8256c1a8e2711062d85d8c1a4e0ad29cf4c31b42ced29e98b9382b4c43d3174719944fba618e21e849774c5f8c15a536e98b9382b4a4dd30c3b04fd831c4110932e986008297413520ba90f7c4d3a62bda2a509274c7654150138e985d28224c2ffe1fb310d04fda618b615ba97b4c316c2d0e0d0c93b4c78642e713b698b5a8e3c419e1336984d8834c458c13d69856a82a025ad31e3104244d5a63cd208d892b4c256c120d3969848e82b4a52d32ed10fce4c5a619261f130b89830cc6cd31eb30569499a62ed20c3c9d34c7d6c2d8d2a698b78834ec157636510b444b1a63c2a16a50569491a619260b490bce8589454a1206985e182b4a7f5315ed05694bea615e20ba50694878a410112ba9862d827ea675321a9040048ea610020c5d044985b2c3ed609dd1f508260c435328890b1c4faa618ba08930bff82a0c2d0608a29554c21a4133132a984cc833cc16953ca98b0e824b25953178d0bb74d2a62dda16889254c2b1c187938a98bff885443d4530a98f2c8cac42e060c3c9794c33b448513729987082b4a4e530903061e4eca63f3a2b29868e85a2266530b1d0fce48ca62de20c93055285a942d120ad30b9d87d6c114d2129862d8349a7c530cf3068585d426c5309210540498a615e20ba50b4585b2c3ed608091f5085c94541124298bd68595446912829857d85bec18b6165b0f1d8349c3ff6) (ReplayFast.packedGroup 6 0x82316704b7f612b61e269afec310c3d4525fd84a1830f273fb0d15058a85cd263fb0823065c487f615e22ff10678823c43c6208090b588cef43c7e163f1c744b3f619260ca50bf18d8f271fb15b104824a3f6437a1d96987ec5ac44c7920fd862d856ec73312f7d858e8208c2e19277d8b128d4f276fb16250b444adf61196095915ee48df61ada1fd29ebec2e94112617ff0b658226c18a609c30f92858e27cfb0af105d28bfc419ca09250b92831e41012163105bc4b1f618021e590b2c87f046401287d85788224c3e8a0c789fdec2bc4174a1fff0b0e8232413920ce499dec2bc4174a1f491f044b6f6125a084d0466496f63ffe15c90f1683072637b1f410b66486f610020af10f68827442ee126bd85a582662757b1f9d042e834747f4922bd84008317416fa080504ee87dac11d60b730fb987c2c3c960c190f10823c2767b0cd5050e4acf619260d270f538a1727a7b3dcd068e8d3226a7b15ed0699494f615e2168b041589e341011213d86498201c2e4e363d99ce878524c7b09c504044e8f62de217fb06038316c3eb61e3b0fa38eca2487b16f1126885a243d4a235118d64ff7618020a5d112e8d4b41ad23f4895eecbb74112533dd8f1d834ec16760c5b04ad82d6c2b76167b0563829ec2eb226dc976ec5b2c1136251c936ec917414b93add8b78829743c761f7b046385a24154a2aad053c8256c17761efb19588796413f20abd061e4ed7614ba1e15141485fec100e0c5b04ad87dec118e0bbb0fcc8cac43cb21e19061e829e4157a09f8952ec2dcc3c160cd0912ecb17414b93c5d86a182b4a58bb0bbb05638c2a248bb1e691b564e17610460ad2942ec2ecc15a5305d8f1d85cec18b61f5b06a38229c57393b9d8fb98222a573b296906494ce76144a0ad291cec79a419b13d9d860d87a8a5b3b17271fd48fc424b3b0af10f1282b947c3a27ed04044fa762de2085b0f2d8316c12b617fb1f8888a761a921e149e4ec5bc419260d490b128e5a41739289d852882e82613b0825056948276163a0bb29f8ec300413421ea1055c49c7616e617ca9d8ec224c3d16158b0fb9827cc3d961e9b128ec314c723b0ba50bff8270c4cc1211d8be2878527c3b0ba5044985ffc3b221e29041c85b2c3d960b730fb985fcc3c160c1b064d823443d46348106298310c162127ed844985ffc2d16158b05b9827cc18361e9b0f518d2042f060c53062185bdc1a1e08910b6c49bb6174a08930bff83394759a0c389e76c5f142ded2ced856982bb4173924ed84498214c162e09371f548586c66da0cf305b08edb62f2a2b6d8b5585ad266db0801060d8586c12360b730679827cc1ae6168b0b5585c2c5b592e6d844d82a6c16e60cf30655823cc4759226d86908334278db0c1b0b0d82dcc19e60d730b5588eb260db0a690bbc481b65f520cd09fd6c288412812fad8fb585bac16e609f3065587bcc475b38611efc4f6b61a320c3c96d6c2a0470c22fa91cd6c2ad416420cd098d6c7e743c2a1f470fad8301a6d5b32b10f2c8b4b419b12aad8b788324c18f6097b040385d1c2e4e1759066c87854105215a50bce858cc15a5272d865585aac16e60cf3044d8586c6dc12d2d865e830f26a5b0c01052e833a418423e2d061e484b6472209989f16c297410ea08fd0f3a498b63b2208089d16c26f416852a2d959885ffa645b342d0f2c488b62ffe158d155c4b0b63cf6342d8b2d876ea485b16f104b487e642b761dbb062d8596c3c76087b0f3d85a242eb21711046c4f7362de20c930f2d8d32412b6091d069d85c9c7e223fa90b444db36100208e111724eb3613861dc506294cb362de21e5b04ad834ec2e4e24e50b444e3361002086106b082a02419b26c519e24fd3610020af106b985a2c769b3ed905404ad3618ba17ff19e282664573216a30f4c8e5363e7a294d84be82772629b0ce505928314a7c9b1e0704838341c18b6095b05ad8231c1a4e1747049388292689b17ff0b65820ac2e360c39050283014138615b104f149e36174a0ab1069283012671b158d068f48e36180216f1052e85a243c760d3b062d8256c2fb60afb0f2d8250413520ba91974827e419c61f309e46c5a2c13160b7306798252c19d633c504cc4823618ba3635053e89a526e1b080105788f50413120a810f58835c27a1b080106b982a043fd21eb114324a436153638e89886c243c3e06360c9f06c7d6c2d8e21409b06c300414ba09a90ad48243c14b20c6d1606c56ec177617bb1c06c316c12b60b5b069385d1c7e220927187249fd618ba08930bff858f4127a0aa304e18570c18a60d750be98fc0263eb0c5d053e830627deb1e0b058582dcc2de6089b05958e3a419c922f5840082bc4174a0c5d0449888d414fa36350f588348478ea0cd10f058242c1a160b0b05b987dcc19e616f304e5820ac2e36089b0f158322c165608791c74823c41ae20ce5115a8581278eb0af105d28224c2ffe098d0b4687c8c6a6a0b730b4585e2c1396082b05b585c6c10f21605125a85d4412160d0b058587dcc19e616f30f158322c165608f106b883394456b158905e282a4c2d5a09e2925ac2bc411261fff1e9a82c4410121ff30ae487dcc3e660c1d044582f3411e13d3585788b55417493535857882e942fe61e0b049585d4419ca0b8905884d8d610020a81060c8a8d62ee61f730f25488d6100217ff10aa826342d1a1f2313ea82a041ae60b730f05824ac6da927d5857882e943d62286505b985fcc3c161f0b0495835c419ca1589058885d443d2224549b6ac200415e20ba5054085dcc11e60af30fb9833cc2de60a0b06158262c15360bcb1c74821e419ca0c0505588214410120b890ba84b556171209890672897c41ae129558ee187e0c1145215585788e1543d62286505b98782c3e160ad10668835c43d220989122acb99410113855840082bc4174a0a8106b985dcc11e60af305b987dcc19e616f30f05824ac18560a9b05e582b4471d2087906728301417123ba4934ac200418ba17ff0540835cc2ee608f305b987dcc19e60c1b0f2582a6c1832))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8130b89833f42d09256b8bb182fe272d7178d066f4a5ae2f1a15d698b5c216c2eb60c5b0fad856ec144e3caa9d35c2b4c2ec615f89935c2bc4174a08930bff85a2c3e56166b044d8766c10120c530692820741566092d0f618575267572fa9056848eae186a289c9ed5c30041ab617bb04a087c642cb129ab862e82b7449da1f5e9f55c2eec158e38aa9b55c78544d5717fb04038316c12b608c712554f2ae2d8e2f2a9655c224c515617fe9255c2eec71571e2717954a2ae11e63223067987b0c7bc52f2b852e8850470a617130b2c87bf41879232b86b18340c3e252d2b852e87f8c15fa0a9d04464a4ae14ba0c930bff8288c2db208d90b198e8b274570d390bac4a8ae171a17de9915ca58c3d45222b8b78829742ffe0a230af68252440563a2d046c480ae2de20c930af68252415a616d904d285d626797095504a048f2e2e0627289ee5c201c2d4e1e15069982a943dda15ae98e5c5ffc2d462b8319118cdb470c22cc49d65c798c46f92acb8bb687f4a65971e690be2827e279970ad3107e8349a699717c505674932e12b608070b938b1a2619715ed0bc68fc427e9717c50f3487be26e971f6904a049d2e10020ba513c58e3342f0a0ad10b4c823042cd1254b90a08596272970801047085ad43d8209989f25c297410b6175b062d87d6c144e16c715794892e12660bec9e25c297410b6175b062d87d6c144e16c71d9285c4a7f171e271b798580c2e25278b9c6687a6277170af105d28571472021e630ffc8349416f2173104044a62e2b220c0c98c5c564413221dc29f45c200415e21fff0f68827442ba21dd105f887e5c186e1637069b822dc120215f118698575c4e1616451d8549c2e18da16b69d85ccc2c12e616b69985c2e9418ba17ff167985a8c1836161b05b9833cc2cd61f6b0645827743f7a2bf30ecb8902c3fae162d0bf685e344565240b85d28c02c165228fc9805c2e9414ba0b850b5b8355c18263df29df9cb14c17492bf38571829742d6e3df38f8185c4c144e0927062d82d6c118e17bb061e85da47ff936f3852e82b1c3c4e2af3861e85c4c157a0b129e79c316c118d2cf3862e8224c2ffe08c30ecb895cc2cfa173304ee87dac19d60b730679831ac18360a9b1ff187a8a6ae71fd504a0495ce2ffe24330f518a2cc2f1a0c5d044985ffc476609dd0fde8330c3cfa0c53064d87dcc3cd61e2d0feb8787417aa21330fce8351c18b617070b4382dd4121923b385d28224c3ed608eb067582dcc3ee60cf30f85879ac15360c530459858b43fae1e1d1159c7e742e8e0b2904ad8a3f446a616b69459c31742ffe0c4305eb87e34566609dd1c9987daa56670c5d0fde879f442661fd70f16859ac72670b7306358cd4a62670b290468484ce14ba1e1d05ea87e741a8e1747062d8256c118e0907061e8795410e92433862e8224c192617ff060d8586c16e60cf30415859ac3ed6089b0645827747d4238930661879f412fa1e5706828314c3c5a0d570bc685b4c3fae0ca50f0e87e741a8e0c5b06938acf414260ad29869c31742d6e09731b29827743ed60b730f858914a66a72fe3044948d4e174a0b8506ab8297417760ac70f138e14c42820c3d040985c4a6ca709450bff8ae4c3d46161b06798322c48a52c53868287e943c0924539fc98765a70a70a5d1ffe885043b7a1f129fc9c2e9415c20b2905b849e4e174a0b8506024ae4e18ba08930bff8ac4c41262b830b518306c2c360b73067982dac11361d9b06458314c3b2e38931649835f449252c93855989f8c49270ae1055a4e24e174a1fa506328a3f2412708930bff8330c18a62b6305708765a56270ba5044985ffc3ba61ed3052b8984c6c2616c30f2b8765c170a3a8306ab4d84e542617fe9309c5ffc44262a138b518af8c143522138bff82b0c2d861d970466831ac16e60c0b04288d0c27fc70c5317f1c774c3da608cc93f1c7ffc2daa3b3c95f1c7dcc14d608cc91f1c310c18a53de3854d8314a5bc70c5d044985ffc62c60a830b418328c1836161b048d82dcc19e609f306b985a2c2d56170b12714d38e61c608009271c20045ec616b51871cbea466da0cc105684bd8e67e217769bb1c224c3da61dd30b664ad8e2ffe089b054d82dcc19e60cab060d833ac52c72a830b514c58e65460b9516318dd0c2d6936638bff835cc11e60b7306798306c521a1ea29631c31742ffe0cab055585aac16e61f730679835cc2d16089b0ff9829ac1ad60d0b0b0d8e3a43d463281042182cf470c221a397d482b444d4636a39a8282c424d470af10bc4826242d9932a3862e89d0c724609dd0fb5833ac2dd60b730679827cc3c160cab04c587bcc66463843055a4cc8e100238610b5a85e5415020b2110364e48e10020c5d1611879f413aa2b83191182a042f2a38430b5a4c88e2ffe0d7317c1823ca58470801062e8224c2ffe3743055a832ac155616ab15c182dcc3ee60cf30661859f415860d730b45821ac2cd60b6b044d829ac1a160c530f698774c5f520cd105688b30c2f2a31bc9661c200415e21fff1fa682a043de209890490858745b793743857082bda4e870c5d0bff8990c71d2089b054d82dcc19e60cab060d823cc19d60ca304ee879f470c20ab49321c31742ffe1ea3060d82dcc1ae61f6b04ee8a10c708733f1057b4a10e100238a91fc48275475112f8385b9833cc18360a9b1cc14ae0e2ffe0cab0b5582dcc19e6089b0b0d8e60e71d216a294c1c2d04150131838fef82c3c17be08cf0b17856bc75070ca51a414aa0e18ba16b517dc82ad2790709dd06618314a690717c50f348ed727107080118588248455e12083857885fcc3c161f0b065582b4419e216b504c487dd416212d0386858f5026a0721030b514940e183209049c81c59442e71290384ee8330c2d452103862e8224c2ffe1ec305618314c650209dc9901c2fa413b9220397b48351a78070939046c4b00e2f820a909a01c297450060c929c01c344415a128038fd18218c162520039afe8314a7ffb21410f2c4bff6128a0af69bfec297419260ad3058e8acf41786) (ReplayFast.packedGroup 6 0x3d3705f38ccde18da0996919bce4dc7a6f17a71be882b84135a2b569c9bc2f9c132e097304a28bf5c2f4e3637989982e924c6f0815050a8f0041a4e1727062d8256c3c0e225d0bc68a0de14ba35bb0b8182ef43ce92fd78f0585c2c16e609f30fb58226c12363a6106b385ee47d56178d14ebc256c64a228a718e34fb5e180217a11d2b8f95c7eae0be70f708278412821e5b04ad85c9c7802178d04cb8251443c93f579dab826b42f4d375786218a11c18a53b5798f08ad5e2ffe1e0b068585c2c57320b730679827cc3ed616ab048d8a58a7caf38e9044d82dcc3c1631e09d2bc32b4132e0c6d0ed68c01417cd2c578bff828a42c2a1ee50ff2830546b8217a70f1d824ec1a76173b04688316c2cb6095b0fad8782c1a16170b15cc856ec144e09a705638229c16e60cf304f987dac11360c8b0b558246c71d23a610b518359c1186099710a08d85c2f423d170656831b455060be69e8bc2e945382171317538ee6c182e17670b5682e142b6208f09b0bcfaac18ba0a5d065685a74602e09dd051e85cf4187a30b1177582f9a602f0a5d04498324c2ffe1fbd0661830f418a616d305698799c17660d6904cb8244c3cb129e785b98226c71d121e78f058342c2e160b730679827cc3ed60b4b048d8ad3279cf0c5d0bff8839c3d463f890b0d822f4655120e7862e85cf43e7a212d0b5a49d9e18ba23670f3e825f457212367862e85ffc2d462b830b0d82ad419e6177d1f684859e10ba3e6798ed87e725ccf0a2715d4822124ccf095b0efd4e99e10021f6b0b7582dcc13e6094b065587bcc3d322867855a8e52c5949206785c68a36c574d2fa78fce82c742e3a3ba798e385a22574f1e1d0fce8351c2e8e0c5b04ad8349c3c4e29a78b898c69e5d4e1f1290d3c5c4c554e1f129753c297419260be30ff18f66a554f0a5d064987d8c16c62ca7861e8778c15a524a784d88ffc2714f0995067a4a29e7c9a3a19126d4829e184a1e149f93c8f8c15452f27857885a2c2f160809055885722664f08b1159d48c9e61c2085c9e93c204c2d092d27974d859626a4f16eb16e2827cc524f1ef319f84c49e15662e271c448766a5c4f0801057882acc1736179b0fcd87dcc19e609f30bb987a2c2b960a2b042582024156215c90482835c44e0e0d21043c824c415013dc7848c83464553535c78666833c4773a0a6a94e3cce342ffd31c796ce8324a438f1e79043c4fb1e107608fb0f7d8931c14f20ce30f9887be2458f175b1d34830f2598f25070f52884f2498f08fb0f7d829e413f130c7862e8916c7e8f1e9913a38c80a6e8f1fe3061e49d1e10021e9915548c56a668f17ff0b458a61c16e608431ece4951e10020af10ed883324603521478b71834fa7c8f08cf05dc858ba6c8f1e3b069d8316c12b615bb05138e11a788f0d730b458e1845f523bea9c23c2b1c5e5528478bff85c2c67ca09f306618246c2d452787840089e2c719a226d0b0c48e1e103a1d910ae44b61e10020c5d055485aa457b92987862e85ffc2d16098b05b9833cc18360ceb14814aa1e10020ad104688588410a12c8786098dbca690f0801057882e9418ca08a5040482f842fc208d09b83c2ca41ae1270785d282c942c092b07865282212660f0c930ba385c9c15a60aed128c4941e2de20c93069d85d1c2e4e16891fd482e726c0f0c5b05134981e174a17ff127d87ae4137215b90bb28219412ca1e5717fd8295a600f164b04158306418092ffb8ecb8a3f43e160b730b25820ac4df61e69177d8355c194a1e191a4187e64780221290add4bbee2c0a22bd13c949bee18ba165d060c830141aae0ca50b5b825cc690524fb852e8d9ec4af60a151e008fa2c1a4e1727051e8316c12b615bb0563830f465621e69052b495ee52f6347b1f454a5ee6c76267b14b58765c5cf70ae11f9d4d9ee76760ba4933dcf2ec70f6095b05dd82b1c3c4e247b1a3dc7ee414ad247b979585ada70f717ff069d85d1c2e4e3f110fce825b463b60bd70421821543e9a0c6b140c829aa6b770c01052e8796c177609070563830f47c5a09030b3a820d413fa094106108296279770c010bd08fcec2bae09e10f708250443ca16b69f9dc2e943b2e2b3b1e9d8ecee16ca3ada959dc2e9416e20d650fb84f4ee2ffe1f0b064582a2c16e60cf30b7987dac2c361eab19154d8ee2ffe0c8d101d888ec2b1a15d6911dc30042ffe09e10f7082504131a32cd136882f5a40772bdb0aeb8cf6c12b60907126d85ada57b7158d0bff4cf6e2ffe0d3b0ba385c9c7e221f9d18ed8263417ad31db8b788f56c19253edb841a825025db7345b0f894db6e187a0d5504a04eb6e174a08e51c748226c711228fc966dc7e7413da2b28926dc2b1c3c4e2e5a946dc5bc4192608c705638316c12b60d47069d85c9c7e221f9d1eadc27b43dda20910b444956e68b616749cadc30f41aaa357298adc77a41501215b8f71827727cb72bf113e24b96e14ba345b1fc587c4c2cea1e750b7e856f418792c5b843c8efca68b73b25052e4916e10020a610bb082a0260b708010b758c69413e60a610bb08ae9277370a5d06498204c2fc63d9b861e8358c15a5359b857885dbc2bae0be704044c66e174a0b291b78823c25d370c01052e85c6416322a9b9ba5830f265370a5d05b485da459373dab061e4d26e174a289b042282bda51370ba5062e85ffc2ffa0803057b85adc3c3e1fbf06278265c1a7e0b290670827742d5a31a4948dcc62c19a1311b840089e2c719a1de91cf24d86e11aa1e2c930dc5ffc131a083e950dc7a942e3a1e1505ce8b06e44960c929a0dc300452560cd90fe082a4260370cd114c1823427fd70a5d065e826f43cb127eb9c308da6277d70ad10668824447e9923eb8bb182b4a7bd70c5d107589e2c719a17e904cc87ea413b921eb9f5c82cba7dd709b305694bbae1a3235009b75c7b0c18a526eb84e0857cc3be60b730fb985a2c121633aa9a75c2ab4182d24eb862e8e0542ffd28eb86928581261d71f730505483ae100238cd054085ea41331276b852e8769411721efd183048dae14ba)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1feb0f4d8a7fc18a54341844982ccc15265c41066882b441a220b4f34a082dccb2830cab3a205a50615e2168b0b25820acc80234870404830641992624104ad82b1c3c4e21410b899910415c63d4504828304c2d5d6241bdc0884f28483165f3c20971061a160cf30b559d106c8821f34aa20c7ee4169d644184d6831da88831d9118e75e106174a0ad10b0882d3c3f720c7705c285abc3cd217c51caf93e0651be095b063d8c042cf0316d90bc182a8af7030af10b45859ac46fe08090417833243d922cc70652878742d5e089f0b71834b2cb031e690be28e57af30329e906495660615e2089b064d82dcc3ee61e0b0505879ac19a2237f0428833243d920b4f041782ee4a502095b2540c5d1c665230fea940c2b1c7f16345b15d382b8c1a5a089ea640c2bc4174a08933200820bce6020c53044d8326c16e61f730f0587c2c2c56092b05058334415a208510b64833241a220ce506b882cc41789730185999340468b60ac705a78256c177230fea680c2bc42de24601040485d249202095b069d8ee9a92030ac71fc58ae9c15c6089f0b58820741a5a166b05b987c2c45fe08f0a300c2bc41a220ad104858342c3ee60cf30bd58322c15ea096d0ec48fc4419e2095b117f5900615e20ba5044988dfc3c16090b058582dcc3ee616f304658226c2f560b2b062987c9419ca09591ebe8764410120d110fc482bd253ff0ba5044985ffc15260c43067a82a8c2fa61dc30fec8339245ff0ac715d385ab4113d34ff8f2d8d32412b60b1d187fcc71c64a120ff867a85f4c19c92f7f840082bc419a20ad10488834447699237f85788ad0479c20ad09abfcc5fc1331257f922d87a6464fe099898bfc200418ba0ad1188d8f7ac4f0e08c10b2e859a264ff08010478833c42e420ac10540491fe3ffe17f70f3789bbc13dd207f840082e9418ba17ff1e9f83454162a1f15056b879bc16020d5d0b5a832ac155616ab05b987dcc19e6168b044d829ac16360d0b0b0d8e3a43b7208930bff8e2a418860c531a408bea415a208f5119f82e9418ee1f851b7748cfe7c3e0c769e9fc200418ba1fff1ff7832a414ce1797042b85fdc3fee0a0f044782a3c131e178f068082374468a0ba50bff876e4403e0c4f04b98c97c7d3e0d650b7b826dc170a1df70f3485f144dbe1e191caf8d7043c760d3b062d8256c2b760ac71de049b7e51be095b063d825ec2eb208d9066c858442f062b9905684a37e18020a5d0f2d82eec158e3ffd10a0821641632171904a0830f42b821dc104718f04272bf1e190652878542ff60807062d8256c118e0bbb1de04a97e19920850992fc2bc4174a17ff0fd98239471d2089b064d87a6c16e61f7304f98782c19560c1b0ff58562c15a20cd10b5a834443eea0809065182e4456821dc29f4fc26dc174a17ff05948fc7c13ee2c9f06218e73c5b0d2c9f857885ffc3d462b99060d8a72456822ce49f8fc2764132a3e1e9b8fc77dc2b6208f11df98cc7e4ba21f0a918fc78ec1a76173b062d8256c3eb60a2705638229c61ed3e1f85788224c2ffe16b518588fe2455e20cab15c18310c19920b7306058226c6dd60850900fc2514189d3fef8fff89bbc2c6e09ef18274efbe62120c1a95f7c32ac155616ab05b987dcc19e60d730b4587dac3bd60d0b0b0d8eb046c8136ef84b185d324ddf0af105d28224c2ffe27cf05a285d142eae080f04b782fbc183e1df105c9876e476de276f8fdc8253a76df346f0aca87edc10020ba5057082ca47f9e16b505b2832ac2d561eab1c4182dcc19e616f306b98342c15160a811e7282b4268df0ba50fdb82b8416522faf04c282d947d5d2faf84008903c195616ab0f5582dcc19e616f306b98342c151637d10568823c4122236289f57c2e947a76094f1e1782e143c3e0caf04b985f143cd2240f0400831742ffe0cab0b5582dcc19e60d730b3582dac3ed6171b06858586c13ba37d1056887a8c3f7a1611048885e0c15021ed91f02825ec15de095b0ed68b21a785f0ba50672824ac1a560b730679835cc2d5631769fe7c565450912fcf9a1685bea6f9f37e91e0049f3e10020af1182787b4413a21d9716e7c2e942ffe1db9173d4e73e16e60cab12074c73e12b23d7c90e7c30047b8e0a5c9767cca6c7ff936cf852e85ffc14461e69066c82d0c519e16bd0edd8be84659538cf848c82502519f17ff05118ffac16853f4f8f0e822b25e9f0995164785ad24e9f16f1064982314198a1e1491a7c256c12f53d4f84788953c19e1354f8f0c8ac1a4a9f08010578858c41262360890a7ce13c11e13e4f86498b31c173a0a5304d28829c17d9324f85f1824743e593c4f840082bc4136232089227cf0241501384f840089c3c15e1304f840082e942ffe1db9177b8e1844b1e3f77198785ad4156a1d951ac7c2c841501258f85d28239471d2089b0f4d82dcc13e61e0b06558562c15a20ab50688824445fc12c8f840082bc419561eab05b985bcc1ae6168b0545823c44e1f0cf11a628b822561f0b8d0beb4cc3e2ffe380f17d485a2c13160b730679832ac18360ceb19154f83e171a1e769707c2e9411ca38e9044d82a6c16e60cf30f05823cc70c20cd09207c26542d69380f95ab83342501f1e8b04044c03e5fee17fe9007c5ffc4fee2ff7965587e0c6cc527f799f88e7da77ef0cab0b558ae0c16e60cf30fb58226c2c3621029cfbc20042d6a0ab50fca8f5a27def3ce71d7b4bbde2ffe3663062188bda75ef0c5d13b38e99c13b922f7844985ffc11e624eb1911833cc19863de2987bc7eb4428221a69fbbc3174112617ff065585aac57060b73067987dac1136161b0f518210c18863c8298bbc200467e216b5055a856543b2a2a8905404a9de19aa2b00993bc335413b92277852e878ec1a760c5b04ad856ec158e21411ffe859641ad23dac9bdbc200415e20ba50bff87ffc3e0208810ef082f842fc21ff10ed38319c19ce09e70b0b8245c2e2e0a970edc8d2da656f214114d348ade123a09a505f182eca696f0ba5162b8fb5c4e6e08e51c748226c16e61e0b046849cde466e) (ReplayFast.packedGroup 6 0x52718ed68af02c4e30801057882e9411ca38e9044d82a6c3d360b730679827cc3e1608f30ac589022e0e316f10649876b4757940719e27823c2ff63234f046c57ec616b21738b7d8c2c1c3eb61fbabbd8c5ffc2b1a098d04af51ec63f7208cebdd8c5cec60ba1f5b04538f002e76333c90b1c54ec61abe167721d8cbfc47cb57db1867282f4c6a096db18b788324c1a7617471ae0829b42cda159cacd8c30043cea167504aa8d5caa36329311eb090f44ff22206caf58c324c81621f53255887f946b820d3b3d58c256ca9621f03043f52ac6a5620945043f54ac62de2087f04b987c0ca962095b069d85d1c678154b186008796c177609070b2c859d43cea1da119e5542c616e60d731b78502c62de20c932598829b42cda7b3132e887674102a4430bd98c58543fca44310ace52cc6c6621fe529e88d702c6630a5d2418940c412b609030b81892a2ea630af1062e82024550e1e11135185cf414a949318fb58226c42055131846083484150141318b458262c2b160b730679827cc12960c1b0479833ac3d3617ff1c7485a8c84621ea2b118c256c90614231862e8f234729a278ab618c256c986317470b938f00457396431853c8cb2a88637ca10ba35e0c69062095b3418c241cf6a148318b939cf42e06322c704a0540c6da226be11e008349c2e4e0c5b04ad8781c158e5ee0b3e8c21d43c0e0907062d8256c1a4e73d19e0090982a7a31e3b3f88834ea87a338cd0f79883344ec16dd186498303c191e084f1e65597462de20c930536859b4191e1f3f065f8277c173a1f8d06a385d1c18b6095b042d8231cb5a166d1a1308a36c12b65ad1848394782d5a3085b0f2d8316c12b60d47069d8cf02f9a33dc10fce573462d0e1e87062d8596c1a8e0b2715ce5134652620cd105788ad0413227b9119e28f584cf2140d185c88564458c15f51852e82b1c3c4e3f8b1a2d8204c8ea323250f895ed46158e51e0ada8c256c120e4b518f8187ed2e6a30801062e85ffce0a24051056883344f8a20b910ac89ee44678a5e5105618840c13ba27150b0d82a0419e60b4b155457946100217ff0b518c88c2c360a810679823044d795a5186bd82dec18b6165b06a3824ec164e2166be28c226c19360a9b05b987dcc19e60c4b04a58792c11e60ceb19e28d5fae0a31e0b14f38879ac0a31fb906a75014619a27f9185788ad0413227b9119e28e494cf2332c91ea082022f72308010578833ac2dd60cf304f98262c3de67d9184048f50415016d91862e85ffced22499104ee821f416620aa31eb8833c293231f6b067585bac16e60cf304f987c2c13161ef31ea75da46174a08930bff8e7a462721f6b067582dcc19e617f30f05824ac18d6096b060d82a6c15a20aa30629832cc19ca09c51b515a2463ffe0b76a448c2054e1230a151e008349c2e4e7f11862d8256c3c0e6ca0a788c768414e977118b78834ec2e8e2cdb042e5ec46120e24daad88c5bc47c9a24db04ad834ec2e8e1f9d048e83474774d6d118fc68a36c84c26be104ad8241cbdc17911864987c4c2e260b631b345c44610b61e5b0bad8f92c18b6095b0fad8289c2e4e16c718d359846627239090fb55e84615a662111195830f294230ced11938c3daa42309ad04af5884619261673063982b4ab823095b1fc55b04610020cf104788953c12422a5d0b455e0465bfa1712ac08c26b42d5a0d5ea408c7ab42e1d7011869f8f4f49941601184008cf1443ce1f6b0b758334416e609f30f8587bccf7c3362906b856f8699426be18f2d8d32412b60d3b0b938c76c7e217de1b6f082972bbc31dc10f985b78617aa1e1d0fda87cb43caa3746a2f0c30042caa1fb505ea87f546d222f28a8f0c2974994223cb2f705fb863cc60c52af70c300414ba1e750b3a8795412aa46e19f6d830f2f5c316f10f2d8d32412b6171d069d9e60461961688be70d5104e9c15ce1a2d085c7ad9c3095b0f2d93282e9c30ba5063b82ca4a6c217752bb087e3451b6426104ad8789ceec2165ebfb0c21443bb21fd90bec89bb2eec3345b2b3055d861a3e165f05c69ed8651b621412eb05ad8615e2178904c487d32a6c349a10b8f58d86174a0b2905c69758651b6426104ad8789c2e261f133d30826b415e21f350b5587aac19e616f3068582a2c15a20cf104c4949847a8956619fc587c4c98c27a6185d282974170a16af3930c204c46495261852e989863fc62324a130c34ec2e8e17271f338fc4298c3206725408227c12b616ad0f138fe2c3e260ae3053191e8416e6166b0f16830b42b6217ed0b5787e7461c23b9aa3d0c7ffc3c161f0b0635825ac15a208f10ba689a8c2b6208ed0b5785b4c11c62098aad0d168416520c76a2d0d5104934179a1864985d1c2e4e2ceca4d0d2a84195a7ea1068f92284e1417ea186368597abd430af10b4587a2c16e61f730f0587c2c14160cd1152f823c2954374a13950c5e3469fe4ca125409f28612b65ca184839b286506e225ca650dc484180174a1868f82a642cbe0b4f24509dc82b1431de3061e5a2863eda1fd2a450c2b8418ed70a1868f87cd42d56165f0679876b41a1638031ea25dc86101a7d211c748226c3d360b7304f9832ac2b1643213a208347a8643178d2cc05f48618027dc1068f87c0c2f1a20e5063b98484166630ff04ad8faace2431ee104f082502c2430af127e08334415a20d1122109088416e6168b0b358202499021ec9066485b4ca502622184ad9e602844317ff049582eac3dd60c1b23a08280c6bfa4c80a210c2e94170a16af0f3485f1472be082f136f88dfc1406168b37e0c2dcc3dd54fc1844985ffc3c160d0b0b8582dcc19e609f3044d827ac12360c5305018d7f2fb831635212082bc4174a08930bff90d04c5821e0b048582c2c2e160b730fb985bcc13e6168b0bf58226c2f560b2b048d8314c18860aa30b7a833d43b860d110be988f22c5830af105d28224c2ffe0cd1056883444b2820b730b4585fac1136237f04048770c18a616c9062182a8c14361e1b0fb985bcc2f560b2b107f51d0611261e8b0ac587dcc13e6)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4b1904af55c6614ba0c932a549d7a4b03277b1258cca36c90626d7110a08256c1a8e1e27062d85c4c3e260d272bb45946616624519a50c8200418ba08930bff8228cec32390104828314c12fa0c1904599b5a2ec330af105d28224c2f4a0d250592935a410114a19840082e9418ba08930bff8788cb6d217a5059285de418a61f3d1bb187b0414d15819b2f482dcc1ae6168b044d8e3a4fbd26fe92ff4cf4ec429d6fe9852e8257c51b6483110a08256c3c4e17130f898238c187a1efd3894879a43e9d7de9844985ffc5efe375715cc5d7a6994229d72e50597a610020af10f0587c2c15a20cd10678823c413121f4104908332458c16ee98f858322c16e60cf30b458342c5efd7ae9857882e94112617ff0598833c43e16088b064582dcc3ee60cf3060585a2c3fe6172b0535835ac1a16161b0568833443d4616a310819d4c43de216c93ed882c42aed308e333b4c5d8c594d476986129eda62ca21688adb4c2bc4174a089306728e404138a0c53040482074624d6d698450824b29ad32acb06295d5a6ecd25ba91516965a43f72174eacb4df9a4d7c24168a4b4c5ffc2d1a179114988334282d34ca11dc25f9a63f7254a926509dec4a55176698bff96ea4545a4c690fdc94aa4131a77b10f8f887947c9a1f03126d971a6d752095b2ad4531a614ba0c93146d920c412b609070f1393ea4428217130f898238c2ec60c3d36b88778c6e514fa9860082974112a0c95043a82c7af75317b9061756ea62f7274a8b5d4c3004a55277b11f26879d42cea0c211ab9576a63e061e0704838e0341a0d55a98ba385c9c7e2248310fce87ee4dd5252a93bd887c0c581a0a58bf54cf5845262237eb754c7ee4a9520b9918b48289c124e0c5b05ad8231c1a0e5ca92954c9d847ac2293117bf8233ab95377b13654c79d4f8521674ba54c7ee42c9d54a98bad8f83441c944a9860082e9414ba17ff04d4856a43f2e080f0ac787e3c130217810adb876e4aa524b2905278c4342f722a2d0afb52ca6a6524329052754ca615c2310d052750ca67332310d05dd988c49e114d29aab882a02ea5308230f9c554a62f42792928948293af253090f0af093c24c46216dab894cb03410b151298f818b03410b27e298fdc87bdabc5317b928a45b8a6174a17ff062185714759566299fa3831728c531e750b3a9c8a418420bbd23705c8a618026c29062c8768412817c2986009a0a414b96c29852e960a43cea1675062c83554f05309fd061e560a647960a5cb414c5f5472b54829860082974dee2345b0bea87f546db61e74b7e4c7f8ce2214fc98f2d8256c61fe325104d28fa72f7931759066c56f2610b61e5b0bad8316c12b61f5b051385c9c2d8e214126e4c7c4c77361712aae4c5ffc3d1a240ea2e4d78245ac979c99e27833c2b39308f1198f8581293931dad047b94726f2121e3eb0e4c306c2c360b730679835cc89e14ec985d287e94108a0b85061c8cea414315ac98600829742ed20b69381854b2612b6177ab164c24ac1a560b730679835cc2d160c8b1ea7553263ffe34cab264c796c89930bbb056399522b1930a5d064985c4c3e260a331dcd82b4cee9258a0afa4c2f0417f16f49adb891dc29e931fff0edf5dd2614ba15dd0ede8326410b17b49852e8324c15a61da50bb1877b41a267bf117e25f52617660d1305e188c929a9366f105d25d5262b321f590b9c595262cb221cf0f2c5e5263cb60bbb05638952c5d363ffca8a4c32944ed1614997e78796282930a5d061e8231c198e0c5b0b2d82bec2bf64a49054287854104a2098a524c324c15ca16a51d355892614ba1efb0efd82b1cefe25ff0a624c29749862095b0efd82b1c3c4e236b10a091d429093080106009de2412820a21058c82a042d0a0d3119935de2610020d41320482a0413622b3aadc4d8e241a4d6b89860082a84f3122667153458e2618b60d4736b85f62614ba0c930f0985f8c10263f0905698590c18797989860082a842d421e84a4c4c5a14110a1e13048982b9410b22fcf04fc5ba267e961656a744c259c14ba0c93394482b4cc5120c3d058e82f0c2e1972898f768350c2fe9628984a1835a415b17c8984f982b0c7d896c89b56885bc299133403053f5d226156a39f7193b59226184a08d8a244c200418ba17ff05468efdcd7e2200f153b82ad281130c01052e832542d2a3918a784c319cfae20b0eab84c20043ed616eb05b9827cc12961ef31c585cc262e861ff4a984d50242ffd6309861885b32861317ff2a04879daba130a5d04638571cdbe175099df78328aaa13082512b5594262cd2165d0b0c5e426100246712f0482a0413621ed50f16859aca7e21e6aaf04c34c42f2a0ccd1ae388e2418d566098400832ac15560b730fb9835cc14d60a81069885e543e997c0985d28224c2ffe0ce50ee28b722a8131e8d13775902618620b690efc5e026194a0c84ac04c871c19c968098569920262ec60d12b804c59c418515009843d835ecbf61400985d28a6946a4d5ff1861e85c647a4d4ff18b8c830f2efe317690471877e2cfe30b1d041187c32f7e33ef10b2187fd2d7e317ff05468efdc9ce153f185b987dcc3e161e8b21d8577c666320d3ab6f8c57f418794df19132919c45aca1daeb2f8c5bc413da1e491234567c6174a08e51c748226c15361e9b05b9833cc13e61f0b04798a8c42b164070b378c239471d2089b054d82dcc19e61f0b04a5823cc4afd42f18f81825142e255cf18ed0859d2d9e31e1d1101949c2e9e308c7061e553c63c3a0bd50456513c62d160c8b05a58bfc44afd48f1860d8586c16e60cf30b458322c87615f7185ea83432dee30c6d12ad53dc668b65ee0bbb8c25146d5557718b2d85bec2bf147719ad28e4945b115b718fb5833ac16e60cf30f858262c5b1143718f1392842fae317ff0f46881fadae316f1042e8c174f9a15571840082bc42e420cb10f4c820247d32094ab8b8c5f4c2d9951718f2d82eec158e3ffd10a08873c2cb14e718bff82a3415aa0ab4b338cf49415a5467186b9823cc16e60cf30f858262c8761) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1777053b94e9480ca16770ac68b78a80cb5fa50fdc876dabf4b77a537d2c256c3cb64884bbd2c201c2e8e3f110fce85bc4192630ff1928876cc453953a5b30285ffc2cee158d2184888b451b65a51241882edc12b61e272fbc885042f7217a10f8985c4c701e31cb0b488230c9d4b0a5d0471830f43dfa1de3055c89fa415ca09ed121e5ca96174a0c5d044982e149d8a732505d18317c18fe0c6f2a549ac9419be70a504ad82b1c904970a5869d85d1c2e4e3f11241887e74e0e2096d0bef85fb43c7e55c904ca88624cc116b25baf492c963f7209ceb992c300414ba6525044a83254173e1e5f35e282c7cbb524b50b292c5bc4d84a1fbf0b379af142dbe662504ad8201c7e224831339c96ea4115e3251065288a72cc4b1e5b048382b1c994251e12e5099ce4b7515225abec8986c12b628db35f096b42d84b17ff22129c2143ebe158d14d551096d78a54a937e29c094135d48258f139ed12e04b402510a09fb14bf89402585638256cbf8b3b8525405bf16994275e93d8898cc43e061fb904ad99c14b7516bc5840082bc42ffe158d19878a8b456ae3d3b18fc82b443de23d4104c4912247f26092105408214461d61772a8e2ca36c906221413f62c256c3c4e5b44b762d3284ad894ec58bd0825c4998956c5bd888f9343e061e750b3a8256c2e8e17271f8887e7462d20a27062d8231cf8514cc59b7882b841ae6177305b987dcc18361e6b1f5494d14be8a1e5f058f976a49f515f45a2bc95f6412b6767905638789c135e7b4590a096d163e26171304719cd162ec62098a9a2c317411261da305d18317c18fe0cdf0f818f934b62216751b0d878fab28b0ba5062e8224c2ffe56850ad18768c17460c5f047b876e4165258450bd08dbc415c21773066f87dcc3cd60c7f3d8887c0c7c9a5b1104ad859d43c7e1747046a830b42fda1f9cac22c5ffcdf0a57d904c68563412b617df066f8796cd0616f85b2f482dcc1ae6168b0b35831fca9526585066f932843e063e4d3198859d4b62217df046a878fcddd279c90f1659616f30a2f4f0bef5e61651b621413c848ae9c3c7d718585788d62461622af10b5a833242d56080906798b40aad0b0ba5062e8224c2ffe6d05054185a0c173e17770edc82ca48e0a4c85344287d7a990b17ff0ac68328c2c36336d06798d62456d96885b84287efa910b4ca12e505c216a95275e90f818f93499421fb90bdc940c449b65c69059759c16d75255a8a382c5ffc2f4236f10570835cc3ebe0b7331988306c3bbe098d06515b416174a17ff3dbc829dc3b727c0504728e3a415ee089b054d82dcc19e61e0b0655823ccec0a17a12fbc5d816f40a16773302c879499425f78bd02c20042ffe158d170782b442d6a0ab52102c33046b1d7c058bff903e415320af72fbc952a4994216770ac68a8b48612330f15ab82edc51b65a51241885a442f72214104ad8b0342c0e0c270f1387c4c2e260ae318e58230cd9f245f906b987bcc6cc60b7304f9832ac2dd62a82a2fcc200418020a5d0540835042f2a09410b5a85a8419563bf7389482ae416e61dbd0f12832941816168b0b25820ac187a17b704288bea43f7a254712815b3e618020a5d05108250417825cd115d3821643dfa1e19051a99fc42c2560f997d48bdfa81f317a1057b97de6afb2095b3d888faac2cee17b9151682edaf6f30ba50bff999e42f421db905708dbc4daf24fa92b3c8241adaf345792bec8256cf6223b851f55515e62dbe6331041f8986c5ded497986008796c1776090705638a0dc128258292e7882962ecf37b112b3cc256cafb16679935882004d7b26eb9050082e9416521e5f2c3c8e3a411361e9b05b9827cc3c161f0b0ac5833c4a37208f0ac3cdbce4115e24490f858322c16e60cf306b98302c2d16089b0685996e42e927db92ff49f7a42dbe083f0ee79af8417724ca12f585f6e6afb2261b19668256c51b60907249c596e615e217ff0404878447a8217510b4682142a3730801057887d0414622bc90ba85bae63cbe0ba5059491ae4de727b38a35cc200471d259f1044d82a6c1a7e0b7306798f4f43e1608f3221c8d8a411e174b9840087dac19d616eb2db882dcc19e609f30f0587c2c13161ef30478904e415016f3984ec8c3c4f5c266d1339cc986cfd52083ebd9cc200490720a81371c87c2c16e608af0b4585ee49f924a8104ad8241c158e49392ff48773c2dbe4ca11fee524e62ffe158d130d947842dbd41398578832c4a7320808b71cc200411e209b10490832c43d620af10457834fc2cde17b91e9e8329488720b730b45820243d123a3d0f0a990e62f8a1dcea21cc782ccbd237d13bec8986a907317ff06b982dcc115e65e90bdc856344c364fc93becde0c42dbd57d98b78834ec2e8e2fa6bdecc2b1c3c4e26c0b5ecc2e9416524698b9ecd87249a9259d928d8997a4826221e739a882dccf8a20d733ef49b66489b159d9857885ffc2d1a098d36cc913646b4a6f49047894b645962570906798e49410160d0b0f188202416220cc90ba854b6610020af1056087d04146209991e468202416960cc91f145136610020af105d283174112617ff212c87c2c11160c8b054582dcc3ee60cf30b79835cc1816164b0fb585fac3fe60a4b0ef58342c1a56174b1863826643d3247992f2c8280411822aa90b0c85d4412fa0851045185b2414860bd306725796610020c5d044985ffc150216690bf4834843e7a1751045182c443b860cb31e9a5096610020c5d0678823c4ff320d730bb982dcc3ee60c4b04a58792c13321e99056085c845aca6508bfccc20044afe0b4b06798342ca7320d31269451e6610020af10b9082a0411822a5f0ba854e6610020af104c4828c46c521750b6ccc200415e249912f4c833c411e216310498955c415022c6106b98332415920b731a9a57a663e160a8b05b985bcc1ae6174b1ef551a6618020a5d0bff9d5a4ae320895064a932642b1a0b1f25a8895a495014c99b2f482dcc1ae6168b044d8e3a4fbd21f1f24188256c120e4b512ff482c7afe330a5d0649952a4ebd2) (ReplayFast.packedGroup 6 0x6df4ae26c20fc128a47b139505d136128a0c450b3759136a1ea750d1b7892432b09b36f136fa5a13615e20ba5044985e942e4a1f2504049a28418a56f8d9693879629f1b0bbb056388974b0522d26a3c6ce334c1f17b8d9b8382e92b71b278b3d1a82662971b17ff2c1a85ecc102a0a151e00825cc14e61e73059385c9c2cb6095b0f438796cc31a0c8d0ac682634a069618d863f85adcdd197e8d84b4835a459356e8d8fdf82e942ffe1db90f0f9bc34dbea7c8d0f2f82bdc174a0b2905279328481197c8d860082974d11a0895064a82a543e3e650d058f82e34d619688d857b82e9416526dd13f8690236d78a16debf86c58d48a1a7090b786c5e843cbe0af71b7882b84d5aa6dd122bc56c36152208d8b586d53d456ae330f284a85a44bcea0b0d17d48230c57064474ba86c31749c2a17feb286c7e34cfa1450db6fa93452f21b500d287a9e854921b0801062e85ffc92d20cd10ac882e44f7225c0d05b98306c2d46210305618326c3d3609dd0fb9827cc601e0a0b0ac5977d2b81b080106b98302c2d165df4aa06c200415e20ad11ea08230410121779138e85a2aa01b080105d285ffc10e608e51c748b2ac92d2089b064d87a6c16e61f7304f98782c1416158b06688564417225df5b2dc82a02dbeb0ba5177b947d411ca38e9044d87a6c16e609f30f058562c5efd51f5844985ffcea2a2fa90b458562c668e0b7304f98306c3d362002bd7ac5e3477095af5852587f2c60d94af58bff8570c147152f586b287614eee942f585d282d9411ca58752a7a533d6171a08eeba7ac2e34107d54f585d28239471d2089b054d82dcc19e608f337ba543d63c16170b05b9827cc12367fe4b7bac782c19564474bbbac200418ba17ff22688cc3c56ae4475065582aac2d5609ab15c182dcc3ee60cf304f98592c3ed60a4b0b0d87d2c3d4641750b2e87cf42d320d210b0c505d618ba294d13a5579d610020c5d0bff85a2c3d16098b0ac582dcc3ee60cf304f9832ac183608ab067587a6c156a7cd51c6285a8c3cfa0b210eea511d62d6a5335055a561d610020af104f8937942ede177539da82dcc1ae65e3536da82d2c3e960cf304f98342c13560ad1066085ad2e76b17f30f058252c19560ad11ca582c42db6b08012f1a82a0416961f4b0679827cc1a1609ab1cd6526d63f7216ceb8dac7ee43b9d51b5862e8224c2ffe0a830b41824dc19460c1b0b0d8246c66da0b730679827cc16c2168b0b5585c2c69c616b4be5acd4c42dc2413117d48fbdce0a27c511c74512d62f72162ebc5ac2e943b8a28b0b45ac2e94114a081d0ae4542d6112a0c95205ad2d44163d7f358448827b4184a0b48a79ac7bb4f7e17735b59a82dcc1ae67d35391a833cc76d96b358bff857ac18364a34a99ac200415a2420506685f4d6100217ff0b058342c13160beb040d8586c19a23aa117bf8290c1946318b0ee182a044fd665b8af1ac200413321e993d1a8342c19e616ab14335e8d610020ad1289883342946b0a430f515c8d6100217ff05408cdb42d461ea30521857ac3bd60b730fb985fac1216291aac1ac5914afa9683584498ee2ce06b16e30629540d64c361e5f052785b7c994240b0b7eac24aca1627be4bbeac7e34c66157d5840082bc4a3ca0c8d296a85e84cbaa1ed104e8857443ba217f10fcb85b5c126e1f3704808981acbab51d534ea87edc15c22ca8b4ead9b5411ee0ae11cb554756174a0c5d044985ffc150616830bbb876e4ea1236f0b36ac2e942ffe1db9360a9ab566de20ae1177b93452a5ab0ba50bff876e4b9a97cd5ba4483172b9ab080105789a3543da209d10bf8824dc3e6e3f3b14b55a356174a0c5d044995654a92a1f930fc78317c2eba1593047b82ca4faaa0b6532f482dcc1ae60b8d0bc685f7c19be6ee93bca5f556174a17ff252a835cc2ee608f305b987dcc19e61e0b060d997a43fd6098b066885a8c170a0c7f0637919543b860b8d11bf85f7a8cab17910f9785ee4cb0209cea52ace5ac174a17ff05c685f7cddd209cf0fdc9de54170a0c7f0637996043cd217c5146f8256c18f6097b0bac833642f061ea31fc48765466d977958400997a419e208f105b99b3942d160d0b38c2833cc150216ab0f9082ad2bb2b0ba50fc29b044bd423d4eaacac2e9418ba08930bff82a0c2d06098304298563c173e0b5d0bbb8328c16520c1b048d82dcc13e60d730b458592c2d96170b340a8bdfc16ca0b85276491c5469c63f88a64ace3a4741265e8aa4ac2e948c2a0d6505b29b054ae2a178d05c693792a12b17ff06b987bcc16e609f306558306c2dd6322aab8adaf14ea2a4d14a38ad8c543f1a083f0ad78f91c2c5e6581046758c56135e16df051787d3c770a6580a68ac5e3446717515844985ffc5dee7e1505b98782c18362f7f0f518562c668e0c4316045f8562d16089b3ef45b8562f1a090ea70ac7bcc6446300f3e4459856df923c4aa30ad5054d8297a1597d485a2c1316158b05b9833cc13e60c1b067587a6c6a056c159f0785e34a6121676aa0ac2e9416520b8d0bc693794abc968158b0d8246c19e609f3064585c2cbbc97fe58bff924c42d456fe585138249c18b60b5b046385eecca917be58495834ac16560b73067985bcc1ae60c8b05859779611e26ce50678537962ede247f047755796cbd20b7306b985a2c113638e93ef497fa412bd51e5a2549bb94dcc941e584ad9fb96158e1e27176d5bb9615e20ba5044985ffc2e8a1f450bab825bc3bde081f04f8877c43f6e1db90594993943c3d6ce5840082b4419a21f411b14593962ffe62650bb78563415c27d7104778a36c9062095b0f1382e9414ba21410f8985c4c15c66b6505c29c984195d6b65852e9d5942f9e17b932b2832bc10261e19061e876f4e2517565acb2832bccacb59c90ad88ae9c15dd5965852e8304c10262805061e828f457dd4165860087704be915e6586199e602dccb08010578971943da209d10b6b824dc3e6e1d970b5b909942bae626590f29bb1284cb17ff0ac68b73ab8cb0ba50bff9651412ca0d6505b29ca9411ee))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3f4ab33ec324cb4a26d7106a38316c1a4e17631c2e93a92c4fb0b0f0f8f833bc13be0bdf0b17820fc12e65bbd04a2826b4d78a08cf0efe8c4e43ed60b73290882e94cbd20b850ad7879a43c32658123dec21647fc26db0addec2e94195a1dad35e287b7c3bfa3139200482614170a15af0f0c8233c3cd26581042c8d704d37b3b010add526f6897a0b0f0f8f833bc13be0bdf0b1785ee4107e0ba504b9932f4195a1dad35e287b7c6272400904c282e14d25a095b069d8d70463054cbd84a28faac6c8e095b2876512f618020a5d211e9c374135215a906078323c3b1e15f70527825cc2f726b3d320e8256c177647ed0efe83162d67b0ba50656876b4d78a1f0f0efe8c4e480121f6b067582614170a0b730679879643c161f0b06558262c2b761dbb05dd8334415a20c5b0b2d8256c2d2216110f1d85a1c1a4e1f3b064382a9c100e174730ce508f618020a5d064a82a542d2a0b6f0b4f85e7c3f020c2f3dd48797c12e60ba530ee832b43b5a6bc5256e8327c627215bb0edd82eec80121f6b06758316c2cb6095b04c282e1416e60cf30f1d8349c3e760aa7040385d1c8bbb1e0b0f858262c19a20ad10b4885844b53961ddb20e8256c2c760bbb062392b743d5a0c9f20448fd3cc9ba0c130b28821c295bb0ba535e2877f462721f6b05b982514cbd2165905c2878643d5d64dd8b78902247e9e6cf106098772410e170dd85d282974192617ff2d8e832b4d78a1dfd189c87ff417fa1f6b067585bac16e60cf304f98782c3e160cab32f48262c3de60cd1056882614170a16910b08945743b06172f0bdc8b442a2bb7f1d2a2e5857610460bb2a0aec5fec3ff60807062d8596c12b6087b04638349c3cf60c8705538789c84ba0d130bb18dff284bb0a5d06498204c2fc60c3d279a82b4aa8bb539d0497940b4179e08af0fdc879a42f8a794904b9876b43cb233dd04ad8d0e42b7635c1045d8201c2e8e17270f448316c75ba649ca9cec5ee4c992095b069d822ec100e0a8704c385d1c2e4e16a730ce82afc2cde35c11e0083294c939619d84b9906762de20c932d4e829b42cda1e6d0686877d411aa1e950f9a56a762de20c931ae09927415ca09a5065287a9415a61e4f0b44857b42ec621d0b24ec2bc42de21e1532f885a2454d2174904588202413123f92bf8ec5bc4192616c50fe78247c155e17b9349694b24a2915b1d8b2298c72d63b08090588833243e827b8cb18ed7874115e091f055f821fc2f72691d0b0a920c412b664c90efe91fb2d23b47ed0efe822bc157e17b932649f87612b6641caf0ec25cc174a0c933c0e87d4c11a6172f0bdc9907412b60bbb04d69af143bfa31390b2c87dac3c320b73043782e14cbd1641d8b78834ecab59781d8b788324c93da3eab04ad825ec2ef617473cf69d7b4118a0cc50b629efb4627247ed84d69af12f7db17ff0fb582dcc3c160c1b066882b442d221611065c8353c11866780baf6c5bc419266db138769de92f3db1fcf04979a7b6db624830a4f6c2e94182a17b90fe7824bc90626d71146d8256c1a8e21410f138316c40ce1f130b898349c3c5e09ad1dcd960d47b4a0bceae76dbf34e35a1dfd0b898289c124e0c5b05ad8231c2f765b6ca476dddb42c5d70ed853682172a1db0cef04ef8d70495017f6d85c682f7abedb214137f25bdb6171a162ea7b6d7cb4c899776d915c93452aedb08df0fc682f7a8edb08cf0fc687d3ab6db7af50f2c935b4c6da178d0fa758db6fd1a0a5ca1b6c2b4419a20d110488903429adb178d046f5d5b614ba0c930fd18218c18c60b530ba9902b4c2da15cea8b6d2eb43fbd616d85d2916b43fbe526d05b28e3a414fe089b054d82dcc19e608f31b78997a4195a4baca936dceb4195a0a7f04b9831b43b5a0adf049f82b84d78a446d85d2877f462720d130fb585bac634a0a270b1382dcc13e60b85062d8596c3e161ef305378216c13f616fb242452eb6c75a16f0b9d6c5bc414fe63ad84b982c4c144e1e27062d8256c3c7655ad8ba39b6c4678145adb7e682b7c14fe0c6d0fdc91ab2e35b2ef71b789d452c35b1f6b067585bac16e60cf304f98782c13161ef3305651ab618020973058987c0c144e0927062d82d6c10b617bb068394732d95b0ba505328799416ca38e9269682a6c3d360cf304f9823cc2b1660ad9b788bdfa815b0b8d3b9687f7abe5b31390b758f4049859772db7e69ecb2ae5b0af13a96820228e5b70912fd25ecb62f1a0adead96c59643cb22eeb3996c2464b591532d862e834f43c7a1778be96c2974192677f133b4534b67dea0ba4ba96c3444550d552d8fdc82b3aca5b1d8d2cd8514b6174a7cb5284a94bd2d25b17b928b8524b6171a5ce0b896c7ffc2d7e09bf0b1b88ae41a5d5e2d8fff85afc137e6fccbb16c7ffc137e27610697518b62e7e08bf1e5c824bad45b162f0bef8c4e43ed60ceb05b9833cc3c16098b1d50530b63ed60ceb05b9833cc3c16098b17d498f32d05b0c5d044987a0c12e9502d9d508593ac05b16f1069d85d1c8b995fcd8b5b9bf36b99a31390fb5833ac2dd60b730679827cc3c16098b0f7994f3670c260f8b1e6c33444fd615913dc857736ea1a386126e6de4342ffd75cd858b8325c6f6d65cd8bb7914328b9b34a905ce5e7361a7617470b939c1c2939b0c5b042d8d5caa39b1e750b3a859643cb21da10610825029d9b16490b445db3614ba085b0bad8f12c18b61f5b0f0385b1c68b61e750b3a879542dfa0c3cae66db7d45dee3860a666c2dcc7a1974cd8556825daa99b5b4d062e593362de20d3b04038591c2e8e2a1b0b445c336ea52309ca866c208c456d60cd8f1385c4a819b1eb12e065fd3610020c5d04be85df42fd2322315c1822d43d820a80ada6c35cc6446271505b9825f46f49634d8b1a97534aa9a0c7eaea6d3534aa9a1fbea6a6d85343c3e554d84b9995362f1a594ca2a6cbbdc719a6df4aca6d5f64f5c2095b048382b1c9051614d931b9df54b89a0ba50bff876e4131a2ef729269ca843f720a5736fa8dbc4f5ea4064a926c25145ffa16b72c265f136d5aa) (ReplayFast.packedGroup 6 0x1e3505408a62c59857c3384b182d341af16c3384008230414d17433bc848a21412c61e311ea08fd82b0670ba50fd782e14cbd20b7306b985a2c2c9609cb041585c6cd02a3ac5053287994e6a6087905988f53c6862088b064582a2c2d221f73067985bcc1a161eab0b679474c93a6090505589033293a7080106908c7d2a3a709e30ee69db4c3f9a1f3504a68d624b5e976d38b788324cd2a6625305138589c3c4e092705318316c2cb6095b05ad8216c18761e3b065d835ec118e0d2705538201c2f765f6d1ae093d4c3d4a09a50b4482b4c1a86277ca7a9c30042de21e1506129d5242d1208590b8e85a84e011735384009154c13c643b10ad88322c4f2630070679834841a1637d0a2a9d6724140a1eb118fa5a54e10020b311ea78d0c411160c8b0fb9833cc1a166253053187c4c1a261dad0571858fc510a38fd1ea0834846c696253af0496bd284a70c5d04499558c2b461da305d185e8c3f1e0a1f062f822fc2f7e095d0bae85a4c2b2617df063f825cc174a16453f89826b4d7260c6f21c983054ad256b9385d282e148b9259c9053299c4a87270a5d3b4987b943bca1f291ae08a0a43c760d3b062d8256c2fb61e5b05639e524e1fa2141297197a4e5d3617192749c8c9417f1769385d295a4ea5261e3f3c8482d94ce255a938be187a14b592702304fd54a4e3b5a771106098a36c12b6214130665324e174a1f850598997a4bc120cf11a1882dcc11163f4d0fb9827143f960b78bf89c7eb4463e69ed1ae08256c51b64370b389c2e94f1c60cad0ed6927243c7e1fa505c2831bc964a6d130efe9dcd2da270a5d28f19d84c3dca1de51ae0878ec1a76173b062d8256c3eb60a2705639db8c114e7d890b8c8cc92ec27621304ad99d0c139d4613852e8324c15ca082512529db8ae4270c3d047190592c4270d3b063d825ec100e17470b9385d64d0260ad104e79e04e2c2258138be28d5a2d0270af10b788324c3c16090b05b987dcc2d16178b05359778c3c2a16a5055282b4c2d121eed0f4485e74101228850bf685ac42b915de38b788324c104a1fc5056985a24163a17490bce89d0412da1e3104665478e194a1e193b718256c1a7635c132c099b8aedc70ac729719e522cdc70c93063d85dec100e172705ac9c3343c2952e38600829742db60bbb0efd82164178217690af0830f410267988bc71c2e94d3da095b05638789c428209ad0f8985c4ce6c635c136b88819c1a8e1e3f062d9e4241a4e0b851dcd831bae6c70ba50b9d87d6c114e2ea71dcd878fc18de0b853c845558e10020af105d288ae488c60a650f3282d9471d22e0f26968226c19360a9b0f4d82b4416e61f730679827cc2fe61f0b0505833ac2b16313926e69518c3de2098904289d18e12427b8caa31c2004d63a0af0a231d3db4937a77a3050a85f94c0c617b90b975818e2f720c2f0afb858bc115e7b4324f65de8ec4fa6aa3045782afc123e087f04d69368a97470c93066882b442d221611055c87b6410463c5ca6d1c2e94d78a1dfd189c87dac16e665e904c282e142cde1dcf0f0c832942f8a1e69042c856ec17760c5b04ad878ec1a4e08071de45aa8e18020ba504b990c8c16de169f0bcf856043f020c2f0af08336c15b616db062d8596c12b61e3b069387cec154e08070ba3990746b82527106568327cd78a3139200487dac19d6098505c282dcc19e645dca191c2e9414ba0c9330918760c135a6bc5189c87dac16e61e0b32f482b44170a161116885848e2de20c93316183314158a16c50fe782e94153209453011832b43b5a6bc50b77877f4627240090fb582e1416e60aaf0f058786419a216910b9c8353c1af61e693811c316ca04715bb042c5808e135a0d4f05d285ffcd78a177f189c87ff417fa0bff0fb5823ac19d60aeb0b75877fc16e61f73067985bcc13e615ff0f858312ccbd21e4b066582f2c3de609ff2eca82e1410320d59143e87bfc18d20aaf04bf835fc2dfe1e690b3f8786415fe1f7f0f3f833fc11fd62c385d29a50ca886092f3da19a7b412b6094504d69af1462721f6b067585bac16e60cf304f98782ccbd2098b0f7982e14a05a0bcf33a1c5f143cd228debda1c2bc42ffe0cad0ed69af143c5e31390ffe82ff43ed6343905b987bc43c621e0b0f859ee4413620b70b4a1c300414ba09a90ad48323c130217810af08336c2db61edb062d8256c3eb61e3b0ba3990743f7635c12938832b43e1e6bc50efe8c4e480120985042c5510e2de20ba506499120c14da166d0f3682514ed060cad0ed69af14187e1dfd189c900243ed60ceb05c282dcc19e60baf0f0587c2c1956098b0f0c8334415a216910b088333c3cd208590add876ec17760c5b0b2d8256c3c761687069387cec190e0aa704039d40aed070a5d0ace8351c168e1747062d8596c12b6168704638321c3c4e21410f8985c4c73a20c3d1f30856f42be9448385d285ffca1fa0cad0fd69af143bfa31390ffe87dac2dd60b7304f985fcc3c161f0b0635825ac18360d1b32f487bcc19a20ad12eca82614170a16910b089540aea07174720ce5540eddfa75fd3401879a42f8a6e03062d856ec2cf617fb042c8236412721e14b701c5bc419261e3b043d87dec118e0d27053c9b00c134a1ea5056985a242da61e8904b18da8ad80728290f0a8cb2c3ff61e130bb18596c3cf637fcb401c324c2ffe0ca50f0c9eff418b60d7b069382ae411860823055182b4c2da66610bdfec300419b615bb0bfd821643c2a0bc106b483094144a15e1104c9ae22ebfb1e4f065287864a0120c5b0add85fec144e08590f0a85da4104a0af9104c8344addfb1ee50ef287ca46b8228290f1d824ec1a760b3b062d8596c12b60b5b0bed856ec16f608fb053d9c3f4f1fa0b5928a48793af1fb48fd0f0c879a410b148fd853c8fd2ae1fb5de10600543f618020ba534f68256c107608fb0f7d82b1c3c4e214104a287c4c2e2609ad35e28c4e43ed60b730f05997a419a20ad105c285a442c22667d0ef287ca46b821e3b0b9d88c7c18b61f5b04438329c114e425d053c8793cbbc2)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x15d4bd0ddc06c3c0e0d0705838316c16b61f5b04638249c3f762f2ab60dd8144eee14c1b8ede833641a9d541bbc0d830548161441b8f818247af037681b32e898cc2d0370a1520585206ee4c21712b80dc3004c3d61e750b3a8316c12aa15bb04a0876842cb157eb864987ffc3ea608d30f5f90fac2c2a1fe5060a9eac4db6143ebb6f5821fc3e0675eab6f5c25cc10fd4deb8b568c16aebd76c8932969f874120d45eb8ece858542b3959ebb8f58351ad3d75273377598cc2e3d70c5b042d93282c3d7085b046394782fdd717ff0b4699132ddd70c15259853bae18b60886bb75c33b42caa1df4b375c7874bee146eb8bff83234131a5a72b575cf00495d7172704ad923aaa5d70c931265923aa85d73c013e75c5c9c3e4e6ceb84ad82d6c158e50eaaa75c31742ffe165d14aa5e3ae13223d7cac75c2bc43de22c24a475c796c99424f8ca875c8974b052329aa075c200473fa0c5cafb5c5bc419260d3b0b9385a9c15a6277d04128f72c2d116b6b840082bc4bcd60c810b6887b4413a20bf10fab824dc3e6e15d732b5c765c135a4b8d13828fe4ad2d70d470ba38316c12b608c706938789c656d5e6b85d285ffcb5e6095b0eed831ec12f608070b2385d1c2f8e17270ad39ea2c144e162704938316c2cb60b5b042d87aec3f0e08c704e385eec86961dfd2ed58769c11ae1ed7059b832dc3bae31390fb5833ac2dd60b730679827cc3c16098b0f7982e342fae1db929e6576aeeb560d4506739b52aeb577cab0473879bc3bde081f0bb787edc62721f6b0b7582dcc13e61e0b065587bcc67e20ba50bff876e416520cd13c798200411de261504d68265416421f34be55dcb2cc3965b2b06499dcace0961e1d05ce97cac2eb21f4f205582fb4583616331a0d502ae793a222b0f0a57cae192664cd28668fea2ee571775268a55cae18ba09dd05019bf043ed55b2b85d283174112617ff0ffe82ff4f45616dd0ad182e8c11ee1db905c69c12c2fbe1e1d04ca826b4173a096d0ba6831ac14d609cf05b987dcc7c9e0d730b458242c75421f2ebd15c2e9418ba08930bff876e4f7960add054185a0c3d0609830bbb82b8416520b8d38258777cd0961e1d04ca82e7412da16cf1c538e0647c9e0bab068882cbc16e631b91e2351f2ed0965832bde5daf2c18ee4df2b5e5c2004174a0c5d057082ca4cb960d15058a85c543e2a0b0131b094d82cb973139115c986b4deda0b8d04679c12c3c3a3e4eb0e5c200415e208810bf082c5c192e0be72b65c5e9c62721f6b05b98782cd5970ba5370585ffae5970801057885ffc3d7217b90fdc8ee143ffa0bfd3065822042fc20b17064b85e9c6fa270cb989c8e8c43c1560cb84e782004174a0c5d2da583454162a17150f8a8567c160264f2ada5c5b3cdf9a3cb937b65cd2e13e61ef31c30930b2869775cd2aa583514da970d6f050f9d7cc3edd554b85d285ffca3e61db9062e9c52c2dba6cf2b8a5c2004174a0c5d212583454162a17150f8a879bc2b3e0b0106ae87d741a3e2141063b82b84165263612e705092e971a444b28ea9512cc016488b0b3b5512e2ede0ae10fdb5112ed096484b13e085dbad09754f30faf5212ec01665ccb825c300414ba0c930bff8288c660e1e1d36d98294c17c60b9d301685bb42b4a0bb30f068583417862a690f96830f43f6217b104e687b3412820c990fb4821642f7a1fb90fa15262e11360c9b054d82dcc3ee60cf304a58792c19d609990f4c89094e7661618bd45c324ce3e65f0b0fb782f9c1a3e0cdf0faf85dbc2cee708b056982e94192617ff0edc9222c3bfa46f30f895222ed5aa68f2b845c2f8c2e261dfd268a89ac4f8995f0b840083174ea160d15058a85c543e2a1ee70f37835bc2b3e1f9f0580835743eba0c7705d285ffc3b7244f2ba85c200415e20ba50bff9382c2fc20b17064b9d734627217a70fb582dcc3c166e0b8edc8df429c170ba52c05835143bde081f0fdb826b4971a1dfd189c85c4c3ed616eb060982dcc13e60caf0f0587c2c3de60b8519f8951cab01773f30efe92fccebe64b8d3005c2e942ffe54f30edc826b49be54ff3862e8224c4d625bf3054185a0c43d55bf384d68d4c4176d4bf3850f933cae7e70c930b8987c4c17c66df3050f88faadbe775f324f9537cedf9a3e0ebaf9c2e942ffe17ef13a7876e42f7222b90fe7527cecde60c92b8f9c769ca3e708d70f6b82cdc196e1dd705d285ffc3b726fcd158759bce15a646f3861989462f5e742f30b7556bce158e1e27052e885042e2662610f8950bce13e629272db8573ce2d420940b679c337c99e74b8d3a79c26b411ed54f384d685ddac9e70c772279c2ca4925978f38bba933d2b1e70b8d06775a3ce2bae65cca479c5bc41a4e08a7062d87d6c1a8e173b1d945bdce2de26d713dd8973441a8e0b470fa385a2418b6165b0fad85c743d4a0cbb043d8349c3d4e0c8705538301c5ae20c28a2b9c5ee43c32514906bd82dec18b6165b0add8331cb0521658af39c7ee43cd217c53fd888972ace7176927f8859628ce7165b0b7d9ba22b4e74c310beb5a9ce12b66db12bec5c9ce4ad269eca939d6f842c2a4273b6709b6c2f8e7080105d282ca4633624a70678551ce174a17ff0edc82ca4bbc95873a65099532d0e70b730fb987c2c2ee6319ab039d7ecc6b8140738f819985499415fb38f1d834ec2e760c5b04ad87d6c144e0ac704538a69ad767095b25d9c796c9f1973b3840083174114217e9045a822f413b96db38ad394334f34175b3862e8224c84a60cdd04418563c2fde0b9f0b9f8797416ba1d930eef82a643f7e0ba504b982514135a51b50efe942cc165e64b31d628299416ca65e905b9835cc2d1623a51d50834c4606164b3860d8246c16e609f306b985a2c2e163aa0a859c27642f725833065287864edc616cf04ad8b324cb016733840082e94cbd26fd52478919c416e63ac50b458272c3f56086b0b3582dac2e36089b0f32887f450fa15e304458322c3ee60cf30ff98292c3f960a6b06b582c6c1a160cd105689d0ccd8667c3310d1859346b12) (ReplayFast.packedGroup 6 0xaf70b5b8597c7ac2293113b0820246de22b40aa53c773cc94f16f10649879a411b20cd90b24820cc17f20afb0b7d8316c2cb6085b0edd9328458f957278f348224411b147279b78825843f420d73163082dcc3b2217f30f0582c446c6d5d27864987ffcc24e09730b39831cc3c6e168f0af782cfc2f5e175f257582b4ac24f1fff26e3878dc2d1e15ef059f85ebc2ebe48eb265087c0c13c2095b042d85d6c3bb60d3b063d825ec100e0c5b0fad85d642b760afb0b638d32c3ffe4bc733e382b3ae04f0a5d064994bac15a61ee53e8d85f8c1a261e85047193fc2cf8f0a5d0f348336412864ff1042c52f1e2de21fff0567879a411b27afb052482a42db8f5bc926505371e19264cc705fb82d5c175e0aaf04d7831b499421f030f708216c14b61e5b0bad8f12c18b6165b04ad87d6c2b7617fb0513826ec1a7617270b6387c4c6b8258c90bb18fbac3c294cc78b788324caa8e0b5f0eeb8243c3ede1f4f0be299d0c3cd2095b069d831ec12f608070b938d7042eb208d90f0a85844154a16a5056885a2415a61e0b0f4485b4c16e6168b0465911046b35554786008297419260c6d2323826a42b520c0f064787c0c10b215bb0bdd8316c16b60d2704939ec6c2e254647afa88256c3bb60c7b04bd85d1ca48f1f0304f087b84ab0d7c47a423929243df215f93bf8856642ec60885104c827ec6c0e42f0a423c2bec2df60c5b0b2d8231c2c4e425d0b895be1e180216f1052e8324c118a0ac5066b833bc128261eb0bad8f12c18b61f5b040982bec2d8e5ac93ac3c8c9413f15587860085bc414ba0c932d43823142d8a0cd70b048353c12821e690bad8f12c19b208d90fad8204c152216c712fe56a1e2de20c930bac9521c14da166d0f048333c2b3a17c50f3487e34b6195487860085bc4b792094105e887f44181216570be2879a47e960cd9046c85bec1522165b06a18250c2c4e20990b8956c1e180216f10fff831043fc20c11068b85f9c2b2e1f6704b9831b4bea2095b04bd9604c12cd5907852e8289c124e0c5b05ad8231c2f7656730f2c5781e3ffe52fb0f5f878dc2d1e15ef04cf82cfc3b7e17af0baf9e5243e06095b0eed834ec2d760c7b04bd8201c2e4e15a70bac98844e7f60aceb403c59647ed25d08b803c29743cb215bb0edd8316c2cb608c704e3830f43caa17bcb3fdc289c124e0c5b05ad8231c2f762eceb9fdc5bc414ba0c930be2879a411b20cd90f2c856ec3b7617bb062d8596c16b608c70b7d8249cf5f61ee50524822a42f9256fb056985f8cfa9156fb86008350c58065508bd7dc5bc4a5d61e152a8482a949d9952fb8b788324cdaf60b5f046f8775c121e0b1f0fb785b7c135e794904b98256c1a760c7b04bd8201c2e4e35c10bac87d3c2f8a1e69046c87854154a16a50b4482b4c1122164904af95424e93616fb0efe8c8b2daf765bb06b9823cc4ec20b730679877f418360a9b32ed95aec97765fbb055f8293c123e166f25d98256c1a760c7b04bd85c9c6b8217591e009e1ec3b9d527b857885bc411261e15297582a942da61689062987a2488f7238704045e1ee112617ff0be2879a419b252eb0bc185b4c5be20aa2afddc25cc18da6bbb06078e6641776095b0ba39b854ebd96bbbbc1d914ea97770c01052e82254192a0b6f0f2f825cc18da0a750483956ee12b6493ab2ddc300414ba36f132ed95aecf9760895064a8797c2e9e0c6d0f81879a43cb26fb1053a55aee14ba0c930ac182e0c10fe1ecf0f81879a42f8a1e59161683362f9770c010b7882974967609a90ed48303c13020a4f0f7b8e66412e60c6d0be2876ec1776165b04ad8576c3cf616fb0ba39d7b411b232e90fc68592415214b3b86499e0ecaa7609730539879cc157e091f0b379cd6c15a5553ba89d831b48a773eab13558256c4e9e493b8ba385e34ebd9513b8b788324c157e091f0b378773c976617c50f348cf7412b652eb063d825ec100e17590f0a979cc19b20aa506a1820cc2d1267390b24877f4c2920bf8bc1dc58543bca1f290b949ff6c157e091f3aed8773affb716f10649831b487b617751f558256c12f617c731ed82b142d8a1e531b678353ac7b7178d36d850f6eaeb655db0fc691db413be75db99ee8d702abb71f0320ed5976e180216f105e887f443d6e16570f81879a4c2923f4aa0edc29749db60bdd0bee9bd6a9db70c012bad92b6cd9b60c8f04c085e04471a0a4ea56dc300414ba0895064a85a7c18ea23651ae05b36ef1b635c1055f8277c18da76cd3d0d5e36e3c760d3b062d8256c3c0e0a27056397d6c91d6166eafadc31b45cb56f5b85ef95faceeb70c6d043f55d6e19ae0c0f05b7833bc123e1f8d06369b46ae6b76bb30b9354d6e2de245730f0c87f242cb21e8515d4856eaeab7092b069582dcc19e60d7306459056ad2b74671232d82584a2b71fa10f188b18282b736f13e395f96e2de20c930f0c915ccea5216511dbe82b4a8cb7089306b9823cc8ce20b730679825843f420b510ec582a6c58c278b506295d16e125650b131645916e174a15b104928d7c42ee1685b8fff82b3ce0b716f10612884f4c53616890411832742ca20bb30bf1832e415720c290fac824643cb216710add8316c1875439b8b9e98c22fb370a43059e8d412db375e7519875366ea8c61ef104c49d18cb819459b8bff85a8c11860c0130cd82ae43e2238ceb0cdc30042ffe1ea30b5185e0c11861ed9055c82f04b9e5469bb94d82e92f5370ae135e256a6e174a1fff05bb9ca6e16527c9aa94dc7ffc8535629bae4d884f2853709ad05bb5f26e15c247ecae4dc2f8cfe356c9bbc4d85ffa993768913a4dc2e942ffe098d05949c6b2f137098d22a65626e14ba58290f3a859d42cb21e553c145026e3ffe552cbf8dc2274c2b95f1bad8d98844128a76cd0fff87c0caa5a7a1abd8dcb4943e255b1b869385c9c18b6095b0f038796c158e4f70be8dc5bc43b920c70b68dc5bc41926541b046283314b2360973048f5646e123e1f0304a29db34f4360c15360d5046e174a0aaf0b09824942b6209050fde824b43fd2))))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x16d313be87a24fe6a0a4304768298c87355e4f8f0a9c16c427a0913104e5593e174a624f04728bea413160cf30479833ac62726d9ab127c79dcbb1e4b8d0efe8c4e43ed60b730f058334415a216910b088f83c3b6e4fc93bd28a36cdae25a5104ad82d1c3e8e16070f138596c3eb66f730b8987c4c3cf60c070612878546ad20b3927525763e2ffe1dad04bb9f43c3bfa1ffd189c87dac11d60ceb05b987dcc19e617f30f0585f2c12560c6b04b5857ac1a361e4b06158262c15360cd105688e3a493a616110edb9dc3c3c4a0ae5065285edce11e1e6937018316c2b76167b1e0182162e11f0ba50ac28e40419ca683505219b64412f20a04bb87d9c3ca3c617b6b387c5fe42f8a1e150bfd8316c10f61f7b04638349c14f26c02be87c5ffca9ea330f15ab8f1b43d4616910568876dc2f0616112d079843c12b6410eb087c201c4239410f8f2d9a4b42f8a1e150bfd87fec18b6165b06bd879ec8b355a0f864982b94194a09a50f3487b642cf6097b062d8256c1a4e23eb12635503e174a0ae10594826b4901e54f535e25203e174a1dfd189c87dac2dd60b7304f98782ccbd21ef3356582d94170a4c2d0b489d7f4a7ee65810ad754fde171a44bd3bd182dfafbef1f6b067585bac16e60cf304f985fcc3c161f0b04c587bccd59677770568547de174a17ff0fff85afc137e09170b1b876e42b1a5e2d2bbb85ecc13ca62112d4d85c9c3bfa313904ad87dac19d616eb349682dcc19e609f30bd085fcc3c161f0b04c587bcc16ee6acb17d482b449ece17af05c29ddde6e1a5462abbbc7ffcfaee095b05638850416ee09ad39bbc7ffcb2ee17af21bbc32949ecd7d778403953243ffe1e15065285ebca5361fff05bb965de174a0ae1059482e14c2ed5177aa7a96a6ac2ef4c9532f48ec14b5355e7785d287e147a9d4e77862e85b3c139e09dcb33bc200418ba1fff065482aa42d521ea904338299c2f2e08570ffb8283c111e0a8f0f478263c171e178f0b008340411ba0c4f04b999a5c3bfa0945135888d14af6d4fb78bb182b8c1a2557b785d285ffc2b1a6bb70594826dad76f703704fb928dc876e44972adb50ede174a3ced04db82e143bee0ca53cdb556de936e0ca51e769e6de3c2a080704ad93d9a936f1df704db85bdcda6e17c50b788324cd16e095b069d822ec100e17270f0a826943d4a0ad3166385a242bda1e89129e82dcc3c161f0b05688584416920c310f0e9204419e168b7857885bc4158e1e270b8982b8c135a64e706938229c18b61f5b0bfd85cec3c2a1e250f5296724140a16890558830ac3d121f7314075b4de195a1fad0ed685c3c2b6208f10f8582dcc1056253d060287a243c4a34830be287854505217fb0ffd8316c2cb61f7b0fed829e4d46f70fd1fa5528de3dca1de51ae087ca450521e3b069d88c7c18b6095b0bed823ecd25a70fd27b3829e47e9616f6b81bc2e9413b27cd70f62859942f4a4bd71ae09125c136e0d3b3f6b8256c3bee67430b7b52f5e892e09b73f6b877dc2dee0c930f3499d0ca6ae095b0b52831ec12f617270bac8236415a616110b6982b4461322bdcbf6bc2bc41126344d05b98782c15a22b4105c4820243d163b1d0fb982a4c18561f1b197283012f9af16f7224b83004d0ae67570ef28d7043e521e3b069d82cec18b6095b05ad859ec14f617590f3499d0c67ba08d90ae08fb1aceaf0ba5272b826dc86ae1e250492877dca6af17c513c899d0a86af0af126968334415a22b410bc882024131209ad067887c2c19160b7306798302c2d96089b0695830e471d27f60a72bc2e942ffe168b1d8e82dcc10e61e0b04958306c19ca0cd1056887894124a1fd90b08877dc15460c43068782e342f8a415d0f0a5a15e8f2e63970b4582dcc3c160ad10b08826dc174a0b850efb85f143cd24f80a3cbc2e946b8209b7069d82e1412b667430efb58e5e19264197052985b4c57ba0b730f0588dfc1a1e0d4304db82e94170a1df733a185d8c12b65f6aa0cbc2e94192609b705c2877dc2f8a24cb33a159a5e174a26b13f8b829943cca0b6504728e3a49a5a089b0f4d82dcc13e61f0b0ac58af6cf12e44978570826daf12f0cd104db82bc4135a08f10678833244161409784d69f5c2fe2f73e704a28af6ca82e0cad0ed6826dc2e1e234505d282b841652080d348b827dcba2e0b85368b5745eca2e6d178efb85bdc2f8a1e69136f5945e174a09251a2682dcc9fcd691784ec9285cc42e1df70ad8823c43e160c8b05b9833cc1816082b068589e3410a20cd0ad0bd9604d82e51e2a50bc2e94170a1df7310bd478c3c320ca532c09b05e4282331933715d05e170a1df6aa0bc26dc174a0b290570826b4fae27fe7068782e143bee0b8d28e25ff9efae20d0f05c699f9a9fcf17ff060d8820c3d4567e7b4f68a36c12b621410f1396e24c9cd73e78bff828a43dca1de50ff2830546b821f291414826dc3c760d3b059d85cec2b1a0ae1062d8256c16b61f5b0bed856ec2cf60a270f2d823ec158e0a7b0453826b4174a0a5d187b88504e9ce0b850efb9be34edc670fd2f495d39e5d9e70fd38735939e2e261f13195b82b8c7736371f0b875c39edece09f70bac8b27c2f06239d0b7b5bd9ef1fa16f6a7b3c7864edc57767867895d9e11e20d3116b251d9e11260a932a7556d9edf9a0b8d0fef52d9edf9a7f6cb9b3dbf345d3153678490835c2c6cf0801057887b4413a24264b6b3dbf3415ee0ba505949659acacf0a292fe682bdcb2cf0ae13a7a9259e84a60b7eb8b3d23ac12b60d3b063d825ec100e35c106279619c88cd56678b788324c2f8a1e690f0a94bac194a0aa50bac85a2419b208d90b249929c10660bf92c148f3cc15f54467863f87efcf34d586785d28224c2ffe1fb30439829943cca0b65047285adc2cbe0997063f87efc9a5a0c53054d833cc11e66da70457832943c2a17c505ac9d69adb4f09d90bac9d69e15ee36f10ee79e04c15a179a7b21c85bc43c2a52eb065282a942eb216890f44822bc10020c5d2a53877f4eb9a72a7055485aa42f2e160112ce5ca9e15e2) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1dab054d9b4fc12b23ea12e9f95caa99ff0c5d0bff8782c12160b0b0b8582dcc3ee616f304f985a2c119615ab044d85eac2b360b2b048d82564da7e3ea12b9582a8c14fa0c4315ee5cdfe180215bb05038781c3cb2165904b4835a412821f552788595fe2d5a47dea2bfc5ab4f8e5797f85789847c19c27051056883344f8a238e9393f8cf143ed60ceb05b9833cc2fe61f0b04c59518c7a82098930085c9fe10020af1209895334b71a094b06a585d2c16e61f730b7987fcc15164d9aac3fc2e9417ce15d70faf859dc16520a9905d29aefc16ca0b8504d791efcc42e0a2ea3dfc2764bc0e17a12e935aefe827e3eab1b2389aac12b617470b939de9487be488b06af93454c35a6cad2e7682b8c101a78bf05179dafc9d7e0b7306b985a2cddd24bdea75fd6044cbd176bf85d28dbc412c21fa106b985dcc11e6208d05b987dcc19e61e0b0505830ac1316572d0fa78b3f4135e0d251c7e5e2fe18ba08930bff9e4fcfc7e36f106b985dcc11e60b730fb9833cc12560bab060d8266c3d96098b0665876ac15360959369f827747d425d3f853e9597ada7f0ba5062e858f43c7a27f5342683392f27f1e0b068582dcc19e60d7306459604482b5413f8bd09a0fafc7f0ad106688ad0412220d1104c88b182cc7f0c5d0bff925a42b86179106688782c2e160b7304f98232c2d96089b048d8256495ea38e9053e82a8c2c7a572ab41fd3f7c2eea6fdeb81fc322c19e60d0b066882e442b225c0cb7efd3454fe314fdf84af96f7c1abe581123efd19c4ddd2415aadefdadacd2d65270a5efd6044a76173df8f8994f7e14ba5769064950f7ed6d67070beefc2e9416ca6270b6efc200415e217ff0b1a8af6cfabe4edf0bf09d7341806313921af87dac1ace0b730f059ab2c44594edf840082bc49f9e54df256f92e349fe609d92c8f52b7e2ffe0c03189c85bac13e61ef319f89697ad9bf6b6b06099e044ef4954df854c90d7cb1be5bf325c65637e62720ceb0b75833cc13e6098b054d87bcc71d25a5f17f89ad7cd03e22b926169a8b4deda62c2b5afcfaac12b677a5340f88ae4ded9435f84ec92fbafabf0b17049b9d97c2eee684b232f82e94c9667daf1d6290abc16ca46713e39997a419160b73067985a2c1a163aa0bb2fc2b842eed565f9c8e8fc9accbf645f04cc5197eb23e0b2ebd2fd01c4b6e15a5f8bbb8765c797276cf05db5497e174a1ead0b1f87f5c1652681f0f6f82e34eb660b7eb22fdfd349315445f85788224c2e8a1f45047385d5c101e096f0ef7827c41326629f0bb785ffc2b1a544b040082e942ffe1fb70594826b4971a569f0ffe8c4e4170a1f850fb585bac195e0b7304f98782c18d6096b068d87bccd5960ad104b18d41415020991310b85f3aed3f6b6b057755a7e971a31390fb585bac16e609f30f0587c2c3de65de4b14fd9534853f17a1364f901cc15dd6c9f85d293284b7923c4b0fdb832bc15c60b290ad882e142d5a59c8a84fc2974534e1fe30693830f418b615bd06a387ed4165a1f9ca38fc293c3c3e0ba50bff8597c189e09970b5b8797c3f7e0c7f0edc85ffce54216df0ac688ae4115e591f854c9407ad23f72a1066f5247e3f1a5fa4b88fc25a42e226488b08fdb26c678a1f6b067585bac16e60cf304f98782c13161ef323c65687eccee1e0eb50fc2f8c649e17131b0387e1ac43f080105789ebcc11e20ab10f588913ae83f0ba50bff876e4bb9a313939a585baad03f0ba50bff876e4df99501f8b229807e3ffe4bef0b5b8265c18fe1fbf33f7876faafdf3f690f2c59fbe174a17ff0edc85634dacd6befa9b38214297df0ba50bff87ffcd8de0a290b0a87b943bca7cef0b5f826fc122e16370edc85634df9a15df05bb82b84135a1fff28bb965dc3bfa31390bd79cddc3ed61e1904ad82dcc12f6177b0b938782c159e1e6925d15f3be6b821f291414878ec1a76173b118f8316c12b61f5b0bed8289c11f60ac734968229c428217a1387e93d9c14f24b6f23b759dbe3b5a5fb2a3b7c2e942ffe1db90ac6975ba96df0801057887b4413a209370f9b95f3abadf4a6f0656876b4133a0b7f3cb78fd2c3b6d796f85d29f1bceb664e6f37e687ebc2c7e15b105c2823c444ca6ee8a737c2e9418ba08930ad18768c17460c6f05c29272294df29c13937df4b42e25526fa64a997a4760a6bc4be37c325c69d63004b637c200415e217ff28fb825cca0de17e1058b8325c2b1a56cb3ae6541be174a0c5d044985ffcd95e0cdd0b4187a0c126e1e5d05ae87a4c3b261db90ac69a12ca36a1dfd3ad785ddafb5f0ba504728bea451323ac4bad7c2e9415c20b293f57997a416e60d7330d7876b48d5e163eb0d7d0abc3b9a76aebf57c2e94170a1faf32c085b3aed5f65e905b9835cc8d5f6aaf3e399bba4ce656aaf8bfc856c463366ee923e58777a855f163f34b5979aca4e16caf85d283174112617ff3fe78568c3b460ba30bd187cdc2eba1db90ac69d3cc174a08f7057082ca4e45e49c932f492e3416e61dfd0b458592c1056166b3097831bc8aa60d2513a087a24d25e1e3f34b597eccbcd648f338385a4be2b621e2d1df987b541831612f8f0c83294f36e4e2f0609947229c5f171305138249c18b60b5b04fd85eecf0121f79042c5c8be174a0b85310b831ba845f79b727b387f14104a095b069d831ec2ef617270b4482d6415a651490f9c85f8c18a21fc92d495ff3e10020af135e793f3e3da209d12be7d6f3ccf9f1d9723e7cfe4c4e0a6366ade7c26b43b2d6bcf85d285ffc3b7276cea9e7debcc3c623526a1e7da4b444ee095b055d85dec100e15a7109e8208cbc9d79cf8bb883394438e49cf8449858145df616e32a758314afd9f0ba505c295d9cb6e14ecf84ad9e732ed9f17ff0ac69bf34a81e62cf0656879dc9be66d7134b59d332c59f16f1062e8324c2ffe1fff2b2785e8470c2692d06b9823cc3de6095b05b9833cc13e60d3b045d82aec2ef608070b9385a9c2b4e0c6b04b5857ac18360a9b0b758e3a462724b8d0f5185a8c2f0608c30f3b876dcbc9e09a50f5282b4c2d12) (ReplayFast.packedGroup 6 0x6c313dec73e86180216f145d087f443bae97a184a287c0c3e2616270b2d85bed9741bba1840082bc4568209913ec86ae870b8208f0e5d0ccb2c2cad8ba1e9d082e9dad4215d6e9d0c30042de2cea1060887c5d7b4217e6fed0c5b6412cdbda184a287c0cfdca1f1304ad8289c124e097b0be38316c16b608c70bdd8341c3f4e0a5d50d083055a3421e750b3a859643cb209fd05de830f3a3430ba57e5082e14b60da1a19f88bfa8498620816ff50c324c2eea798104998259c3f72292ae750f5a84128a29c11dc2a0a83ad43a6a10ff290794db61a6a1b2a682515308186a18bdc87ee4b695baa1840082bc42da21ed104e882e9d1543093732b57ca863b2e177726f974a863e2e681f05c68205b45434b257ac070a86a79e3138c150cd7059101fca18bd0af286180216f10fffaa3043fc2081106088284411120a670af38345c2d02090904b985e343f4e1f030649b67056782fb215b908231c158e0c5b04ad8281c3c0e088706a38289c2e4e171305f182b4c18660d636c9095ffc8bd5b721b37582f543c3a1e875d208596c164e2ea6fd90c2e94142e0b2943208205dc6420c150bdc973449862ce21489097043c6430a5d0649af08413b2ce215490a44847f16095b054385c9c2b4e4c310f72b648415a60b1d14f883434187a1eb50b5e82fd3b2430c930619820cc2fe9a9218f438261c2cb6095b0593bf603a243728904b36448614ba0c936110b8884187a0d630f2a85af415a60bf527758349b9c430c930bff8288c118e0cc705638316c2cb6095b04438289c3d0e1fc70b9385c4d8442e221061182b4c161a0c330f5a877d3c4430c930f59b7b0384430a5d0bea82bf41619bc2185b3ae084118e0cc705638316c2cb6095b051382dec3d0e0827261885c4ca2921ee54ae06e0873f820d27059385c9c18b6165b04ad8289c16f60bfb0f438209c7f16514917bea57042c261fc313b567f0614ba0c9343e087b94a7be3f8b04ad85dec130e173917be834647b3587c1864997344573a2f7d05a382b4c2cb60c3304198321c2fe9b3c1bf7287c4c12b60a2704bd82a1c130e1727062d8231ccdd60a1705d282ca50c8208172618830549d1195c1852e8bdf42e721efd0b09617062ffe168d331fa7603b3830c934f608231c198e0ac7062d8596c12b60a270f4385c9c2e261f133c8882d8c15a6dec18b5985c333d83f8c13b758205c14ba0c930bffb3604131a55ff05b385ee412cee2c105b187d8d19820c3d1fc58346412b6177b0b93822e42e7215b3056978b06fdca1f1304ad8289c2c4e177b062d8596ca2921f7b0b7d990c319830a5d155387d8c164e0c3d0b2d8346415fa0b7b045c7e306110e0a87062d8256c1a4eca40d460c324c3ffec0c104b9859cc18e615ef0569a8306d9c21726e060c5bc41926e8416220ac905088208c5066282b142d8a0d6f06848254c2f1a0ba5052e9106c994209e10f708216c14b6175b1e2582ca418b6165b0fad82b8c2cf61e0706a38289c14760b7b0afd8209c2d8e1f136aa087f8c187a15bd05ea92d43aa8316ef063885ab48ce2415b0f8582dcc1396082b0f95856ac2cd686413416af904182a17b90ecc87e743f9e08850bf68e9248235be41852ebb9047cc24c1af720c2974187a167937c382bf43dfa0879055787ce42b6225e10fe7619062ffe098d32bf6e9062e260a27062d8561c3f0e3518e520cfe2c554e7ee4f920d09cd3081b241840082e9418ba0aa90f5487fdc16521f032650901cc10b61e5b0bad85c3c18b6095b0fad85ab4144e17270b639939b888308774220f6105f08335c13670834ebb083178d4c20c87949941e8418fff857bc3e064ca1042d8796c2eb63c4b062d8256c3eb60a270b9385b1ce7bddf818f2d8dfa51301ef8185588a3ab5f030c010ee082f043df1f7818b788324c3c2a1fc50be2820942d120b5905698594463f9db818b9d8d91c3eb608a7310872e063ffe5a9b0baf7ce0612b61727310874e0614ba0c9304638349cf421c381b82890144f2fdfd818f229fb94a7be3f8acec0c7c2c16e6703ed6c0c7f94c0e5cd81bbff85ffb1b030b7304e57d60618ba0893238fb22042dba1edd0ad18768c174617a30bc98325c3e6e095d77409a47b13030a5d06498216c2eb63c4b062d87d6c102617e3051385b1c187a232b05697ba062ffe16350ac6823dc174a0b290570b6204174a0a9921af826b43e5e4b8d3f1f877f43c16090b068582dcc3ee60cf306b985a2c1056166b05258322c2d565e777a40878fcd9be0c6f05c2917244bc1f4818400be2043c6a1ed50540831a412220d3113757e2061002e8810f16762062fbe0b8d24b37a206136224e90f9a7220610020ba5062e85ffd9602d301048a83454162a17150f8a87b9c15ae160f0f378567c16020d5d0fae876e5b602491f05d28347c538e0c77059482b84aec1db0185d285ffc2e3e098d2ad072c06195217f705079ca84b43dd30185d285ffc3b72c300d180c563c8cbdc3018600829742ffe445f5c0082254192a0a9504f385b5c173e850106469de9412b609070ac6902d30a03c90125c6829dc135a0b1f0bc696d44ef49c9018efeb1004ef4a095b04838789c3f6a17130f8982c7c14c631390fb5833ac2dd60b730679827cc3c161f0b0655831ac13161ef3490087c7c2de2386117d48334415a216913dd8973442c220d0d1ac88df032403099576008327c18261eaf053b826b467e22ff13f677b00610020aad053b8cfc43e6a1ed50540834c444b20b6d0b6671006171a1f1f340f8e26370030c01052e9affc135215a9063387e5c2b1ea0016800c3234dc2ae001b40f8a463400315b727ff8243ce2521dfd04d692e329fff1f0338945dffe131a611eabffc2cb43eaa1fb4a3ffc7a9472057bff85128350c19b16bffb6ef977fc191a17ff04c69fc6287ff4deb19e25f7fe5fa208f0aeffdca84b0fd6dff91e89ee329bff0ba505c291efaabff0ba5062e8224c2ffe0b293656986b4e9364cff3f1f8dbc41ae61773047982dcc3ee60cf3049582eac1836099b0f658262c1996))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x15c50f858222c19160b730fb9833cc2d16082b044d8adf43f960d2b5d689a0d43fd2326ad218f5744174a0c5d76e8877342b62bed145e88cf14eab636f104b0833941ae6177305b987dcc3e16162b0635830ac2ee2bad10f18abf46ae56cfd1849e878f482b61fa10bb982bcc58c21f730b7982f143b221f8b05e5897242b9208790be68978317a31f6b047582bac2dd60b730fb985bcc13e61f0b061582f2c3de6087950e87b74614fe1e5f043f85b7c1a7e15ad53a87574611360c9b054d82dcc3ee60cf30f85830ac11e61dcb043c829fc3cbe087f0b6fa9d442b5aa1d10ad8834fb43a308010bb889e4c1a6227a4df68c2e94634a08f10f858222c19160b730fb9833cc1396082b0535834ad25a20ce4c368c2ca41749fad1859894cb375a30c5d053e87b8c1209ead186728e40471fa09c506299274cd16a0808c968c317411262865043c8f43414fa25e1069882774428e0c550f1ea3346e2e20c52fa68c2e94130a0b850b379abace2cda4d19c749f77c15360cf304798dbc3b1a388d10b6f663465fe233f105d282e14c43d88d18bff85634457208af0ee7b83461772591ed068c2e942ffea751060a8d7041a761db904ad8796c158ed7510b6f85634cacdd751a650960a42f1aaa50d3a8c2e942ffee1510edca9544130ae3510bc69c24596a37ae12bec8256c120e0ac749a8d60a4d951e35185d29328415ee085b0f2d82e1418b6095b0b37859ec2ff60d3b063d85c9c3b9e3c010fdc9599b4aa3f151265085d6c3eb616c72c14b2544107e1f8d35f0725462ffe098d57287c546efaa634d130d877f55ca1e1518b6fbb94582a30ba50bff87ae4137215b9280f822bbdca32bdb36b36b9470ca217a10bc682e94e0224ca135f082bdc107e0b2932bf619464c6e71b50bc695f6412b61e5b5528c300570a20a5cc528c2e942f660a650f3282d9411ca38e926968226c15361e9b05b9833cc13e617f30f858252c195608f306758562d5f22087f053f8797d50a2e850dc28c2eec120e0ac723147a14769220af6d428c5ffc191ac051060a9b6c412b6158d04c68796ca069c0518bff8986cafb2158d36448256cd06216ded7c8c297537220bdd5bc87de46719a5b8cdbc8e5e4569221f76cbc8c5ffc191a158d04c68237df7230bdf5dc8d9074d9c257eacdc8c29751b221fdd067b8251499120a2704938316c16b6085b0683ad245fb2317ff0ac68263415be1fdf0f8193284ca598d91c148b9a45ad22f19164c895f6412b60907060082974128ac881285aae583d3231ef104c49afbb93230c8d0bc69222be3230c01052e87f94182a35c10f1d8316c3c0e8e91044a83254163e4b511b78832348a198e91db0883235e922488aeb48ccfc4135a6270f348f4a442c6ada9117feb220575232a2d2dd476a462ffe1fe5060a829dc2b1a2a2d4c889807c176dd29184a2b0a44182ad8911ae070a475122c880c148c5ffc3e4631394e48772462f1ab610ce48c25155122c8814150ad245b121f491fe508d91b6923080105789b2b46de20ad106689518c13123d413df0762462cee0a777c208d91b51231fb93d7a85d3d6c21f0918600829743ffe09a90ad48599c18ae0c0f064785a3c3b1e084f7188aec44149e09454b88a4c436e23085934dea0a832e230cad0636876b4121e15b7615087c3b76230ba504c283594149e931106368243c2b6ed1610646b80032623d001648878c477a220a4f04b982515a002f110de88c2e942ffe0cad72888293c18da090f0adb82ca415c2158d293779446174a0d6505b28293c18da090f3d4d856db322336cd0f4c998a4ccbdc911f888825cc149df111852782e942ffe1db95f088243c3e067e2923deb0c037c2317ff0ac688ae42bee17b96180828a5a2c215b6db08c30042de20c935870877843fc20811060882844174e0a6705738579c3e2e16810ec082824121296e10f7287794182a1fa77df082dfd602217e7693088ae4d03e0b67040bbe0442bc23eab04ad82a1c130e172778087e04619260cdb056d8316c2cb6168706938321de0232f7d5ef06c0462c6abda168d09ec4412b6097b05438261c2f8e17274bf0bf6855fc30a5d064985ffc144608330b5e82d0b2fc30c936ef0b648485e2e22105697ef86192617ff0ac6826342fce08170f81ad784f622095b05438261c2e4edde1217887c4dc442bde1ec9082b4bbbc30a2704938316c16b608c70bdd8341cb135b5e185d282975f9420b850fb397d4412b6177b05438261c2e4e16a72f149dbaccdd648477b708289c2c4e0c5b0b2d830ec13f608c70fed9f46c84ba1f310f428a8642b324e92fb70d0bc43e26ce211dcd65b8725c217e71f2682e959f421fa74570bf284170a1f670bb198884bea18ae186498936c12b65e651f8864b8614ba17ff0b1a856344572681f05bf82d9c102ec6610bdc97344986287c117be8256c164e0ac706138789c2cb6214105bd82fec2e262ba72f148584d2b820afd13b56c387b2c2c881507089dbd2ec1a0e1840082bc43e0208810bf082c5ca95217a747b0961cc17cd8f618bff85634d59670cb3ae665d87f2c28b610ecbaed84c4ca1676fdb0cc3947e21bb618bff856342eee0c77115c85ee4176d8b61840082bc4174a17ff0594ae5842c6a158d0570bb58419021ed104e8a2a83dac349b5040083175a2c20d15058a85c543e2a0b0106ae87d74f6c25ce0fcb0d8994b43db961b1328ee13b2c335c136d885cec12b61f5b05638789c114e8160e8b0c5ffc2c6a158d340f82b8492cd8161f3308a703fcc3435f05db6f98615e20ba536ffaee84f5d249d31c7e85e942d92532d2a0696bd3ccc3214129ef85c4b8cc3d26117fe85ddc3b2e681f115c8a704f7b2095b0fd39a7b4896a82a0e930c2e9415c20b2904a2aa184182a98614e3087c5dd0c19c61860085bc41926681f115c9094c1422081705b39ef6412b60a8704c385c9c5efad121056966186174ee86194e0a0a8350c308010578a01843da209d105d3824dc8f9e7bd927679497b00c3dfa10f8b926d4dbbddfa1b40f9094c102e) (ReplayFast.packedGroup 6 0xc5b04638ee6be2930c010fff957fc1a5e6fe50f8985c4d9c92094129ef82da53c9357ef04637b9262b6216ad5a987392614ba0a51048c85964157215bb041182bf418b6d380c324c2e94d1220b29204dbce259712177566c09d26c3bfadb817624988441a4e17270f938316c12b60b5b0add82b1c5d9dec49860085bc414ba0c930fff89aac62d63eab04ad831ec12f6177b0f838261c128e172705bab6e24abfe54c9069787854dfca09a50f52832943e261713056985a2416c60acf39bf8316c11b60c3b0463b4e045d4e1efd0b7e8b4ac14e223ab1d159c47c1281db898fff937fc1a5e8b897bc072e263ffef588c5c4ed6241925f38985d2829943cca0b651c74934b411360a9b0f4d82dcc19e609f30bf987c2c11e6158b5a487d6263b1a15dedac4d9fec3e2617130bb18fbab4b131fff2f8d8577b0b130bd50b3a8781c1a0e0c5b05ad8231c124e29a6c4c4f1a2416beb6890bc6b3ec41a8e1747062d8256c10b608c70483a7a26b052aa510f3a85f9492f20d551add6da27d8121f8d04efb360526120d76e344e8a25d5121f6efd44c7915f941ba8985238351c17da085cf544c2a6555130ba5714483595a51209d9494474a27d3e20876c944eb02410ede289de44821db45138a517984832342f1adc88de44f8c256ee1dc89c584a7c253112cb09724482515a60227850b3bad8249a29e4898b3bb6224188a09af2445ae2263bfab9b0ec44cee15eb0198898514858543fca0c151ae0859dc1a76488b04ad877f59362ad811f558357c2f428641268a67c26174a098506b2bac243dca0c151ae0859dc1a76488b05c28256c3bfac9b123df826bc9ece0a2ef584f2c24f5eaf580e584c25cd93618b09e6c093453e613c9b104a2a5823a6130a994984fa7c5c61309d9530468c262cee16455404a1023fa130c01052e87ffc112a0c95054a82dbc2d3e099f0ac082c7c14eee9f104ecba4243e3e1f8d0f2f825cce4e64b50f484c5dd42ffec9b104b982514131a174f0fdc879a42f8a8501415087ca43c760b3b062d82d6c13b6167b053d82a444021b6098bff82634abfd9609d068b982612e6b610d304fd7c55411c609852e856ec144e0a590f8990bc43b7a7344d504c2e942ffe0b29560485cfd7812098d3656957fc157e098573f88333b781309df0fc69b46dd81359eb67d86b027a7e2dff15804b90243bbed4098fc69a7ab28131fe54404790262ffe098d4b388eb13081357d904ad9eb84120e0ac72650a4d4350133c0150609c24310130c1537d2b5ec36013c9b104b98251561c20c8d0fc6923b4abfe7af526ff77fc62fde091f04a285ffc123e097353f882634abfe0d4f73f8c7ee49bfda7f185d295d6c19de1ee104f093285f9421f8d042d82e1418b60aaf0f039be1ba7e30ba50bff85ecc16caadf10bf78247c128afca12bad82634d959adf1c52887efc128adc90faf8c287c117e16452592be7c46b82f58104b9831fbf3e30d3b04ad8796c158ed750f4f8c2e956ee2098504b282e1571e2def1050f822fc3e5e0c7f0bdc825cd49e2f580ef78c324dade20cd3683882afc175e09732add97d43ade3baf10bf782cbc3f7e17b904b9a93c4d7fdbaf18b788324d29e208c5066282b142d8a1609068487f3c123e0aaf220d85ee412e65f510f0c8256c2ef61f39467887b8527618cf1918c87f0c18b65ac92811653c7936209736e48693c6182a35c1069d9b3846c8db8f1860082dbc2d3e0c5f0fc09eea4185e1eaf0f2f832943c3209730f81a0a858602b7110f1d834ec2e520c5b04ad8c464144e0cf90f896ddc618020ba5052e85ffdfae20895064a82dbc2d3e0c5f3dd4876e5a6e2f37104a28797be6e31e5f04b9b0c03a6e335c10f1d8316c3c0e1e5f0bc692d43fae38971050f822fc3e5e17b962b8932843cb6095b069d85c9c6b823c0152b8c5e34f5c1c57185d285ffdb4e2634d0efe876e42c8af5811be79932312e30ba5062e8224c2ffe97b14838a89c4150616830b9f82cbc2f721db90594ac9c5b4e277d50eef8263415469671860d8246c16e609f306b985a2c2e1660aced38c7f946b820d3b04adb29c63cb60ac72c149132364e317b30fdf825146c8e82a0d138c5bc41926e4710536859b4125ed0714a3882afc12e61f0304a282e74712264c8ca38c5e34f661e471f438858543fca0c151ae0834ec12b63eab50687a1c790e2654d64d8721c612e6a750c438d6dc43c622dc4d838c5ee4165dd0718bdc824bb20e34ca1042d8796c18b6095b06a385c9c2f1ad7b167d88f004afb1cfb18b788324c14da166d22f575ec62c2a6db0cbd8c5bc4174a0c930bff82a24118a16c50b0487f3c2f7293b10bd0876e4123e094554608247b2763c3b1067787e35f361c3b18bba8247c8836097304a28c5ac7d566fe504ad87c4c3bb6097b0be3abf841a9e16d9066c825a41521f9b1b68d833bb7363b1b10656b26c3336308010f5882ac4bbe9c9b1853f8797c10fea0d0d8d8f8ac43fca0c151ae0834ec1676095b05ad8796c158e0a7f0f2f821fc2dbe4ca1112e98db43b9dd6b18fb5823ac19d616eb05b987dcc19e609f30f0587c2c1416098b0f798c66c6de21eb10558996e4e971e2b1cd1882e95dba215b1059482e956a62ff3121ff9d56c19cad4b104159a1cc1855d4b1dd68b22c411e2177104b08dbc43f420af31b1a85bcc4f260bcb10e3722c610021f0b05b98592c3ed6286519e28306414021e21117a7fcc6174a0b250692bdcc43e160b7304158226dce61f7318400823c42ee2174128ad79cc618ba1fff0f858222c19160b730fb9833cc1ae6168b04e5859ac16d61f6b0acd8342c10f233c51b78970355742161d4698831f4ae56163d0f1e9d8631a63080136b48efcb6a630801057882e9411260b310bb887c2c11160c8b05b987dcc19e6168b0bc58592c10561f6b044d82e2c3f96172b05358566c1a5633c5341abe8c42f4a0b250692beb4418a60809371485db43cc678b50b668330414a9fa31857882e95d5a20892cd18c2e94124a86d15218bb7442b620b31322d85dc4138a)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x17cd0ae9831546b8d811985d28224c3c621dc50bb887c2c16e609cb04158226c10f2703512f06586615e208091c0085a2c7112415afd0cc2e9411261f8505989d16c19ca17710ae2827143e160b73044daf06418a5a2198ad8b0866135e8219b3a18f325dad1bc19857885a2c2f16447af60cc34ec2e8e35c10bce6306618021e5b05639e52412822141058c94b8b88330a2f13c2b1fa42f4236f13496835cc2ee608f305798256c16e61f73067985bcc1a761f0b04958306c18561feb054d82f2c6b82f7e921e787d3befd30ba50f1283294135e0b850ad89e73b8fd3080105d28317411261fff4774828041362fee90bfc82e15ad624df12478915fceab61f0b04458322c16e61f73067985a2c1396082b0b3582dac2fd6089b0ff98342cb1d6359b0f18bc7a410f249cf05928314c2c3ac9e9a3b38856d1a61f1e985d28224c138a0ce505928314c8ece1e632d7a7fba6135e0ca50f0c9478cb42eaee990a0977c46b818ee9840082bc4174a1f4f6c7482e142b6248f12338915fceab60a810f858222c19160d3105b987dcc19e60c0b0b458592c1396082b0b3585fac11360a4b0fe5829ac1ad61deb0acd8342ccb721ef10692b7da419ca49cf043c9a0d412f24518ec74c26bc194ac8e90b9498c5391d316f160748d7042d1243cf06129e6dc2f32395ee074c34ec12b60ac710a093d9bbed30801062e85ffc3d460ad106608dd8cfb35b7699cf4b6343aed30ba5059483384108a73d8e3b4c5ffdb6d20b170ac6946d3b6d308010578bcda5c6d217e145b4e3d842f4df369840082bc5a6d31ed104e899f3bc6d3f09154b4bc5a5f2d18369862e8224c143209dd1b00b55a3dad3674304ad831ec12f617594ab46d5a614322200eab4c598c18a595698be294d5c3cd257273dff88ca3f2d32a2d6cb46e5a6123ed8d0ecb4c21dc176ee0d10edb6a5a7e2d20a76e4b4c2edc2f72601ef8b4c2e941652d160e8b4c30042de20ba50bff87ffc18820a410ef082224174e0ae7068b87c5c2d2e1e977934832b594d215970ed6876e42b1a0a170fd38b9b415c20b291c749af1394d317e74534c31b42b2df26985d285ffc3b72a2690646a28a344d3ec69040bb71a42fce1f8d4514771a62b2e9c69e950a0aa3d8d3b4691377826b43f4d8c698b5bbd1a62f1a82a8da34efea5c8d2749b05cb791a61926ffa9743487d4c112e08df06369d26d40d1e869e4349d26c3f4dc869e834832fc16beb0698636a2623a0d3e0695dd4b96a3c0d3749b1cf4681a753521f77067ba8a23ff53749b057b6fea6174a0b650472b5ea43d6e159751d4832b549a20af6ebd4c5bc5b7521f090b9b8775c18da91a95dd4c5e84dbe9dba9e5d485f9d47526cad1cf472ea62de20c6d51d483224112e1e9771d4fea252351a3a9d4d4a66a514a183a985d287ffc2c6e4c9b04729b2b4d121ada9aa64878539b53fca148d4636a62dbe0a7f7a686d6a612e60a7f1e00656a7df020ba4f2d4e262523520adee2d4c7ffc3d7e15bf059fbcaa42ebd99a98f9f832fd1311a9a98fff857bc3fde161f65e46c6a63d9e1fb92b5d646a6174a17ff0fffbcaa413460a970f4b822dc156e178f060f8217c177e15bf0edc82e9414fe097304a28d00c144e0927067b8316c16b60b29042d8341dfb22756cf954c7ffded92fca906a282b9c11aee4a904f760aa6128ae608fe54c7ffd99521697065b8287dc95209bee654c7ffd89521f17059b85fbc2d7ee4a9a4489a9cd5791c4a985d287ffd8c5217b305328799416ca1f6504728e3a49a5a089b054d87a6c16e60cf304f985fcc3e1608f30ac5bdca419ce16e7066bb2f242bddf729df14b94a5a652a72975948313b4e538b296d94a6ca42cbe0945489476ca63bc283c8cd94eaca5d65309455b086aca62b2e16b764d862ca63fcae6090acba2023a6530c010b7885b442fa208310ed38215c3dae1eb7501487f94f6220b9704ad8dbc42e4e88294a94d15fc106de529860a85f952252d929042bad844189dd929d89485b443b4e0b970f5bad245e3927b10d894ed8442b2ea128c894c7b5d6c22165ed094ed844a44a09970b5bba1437c531fff048b8345c2c6e1e37054787a7c3b7ea5890bff87ffc16ee098d5a48718a77b9226b1060085bc43ffed2290420822241a2e8a29d914825142b2db229f3048565ba4530ba50bff87ffd6792a8290b1b878dc151e15ef0f4f82a655792095b0b93859149e92621152c487c0c62d60b7704c682ca52a9217ff04c6957fdc691a829dde485914cbb58829c2c482f5468b63f4f06638596c108da02984a282974f6223e4d04ad85d1c2e4e3f110fce87c0c62d216750f3a8b034144e16590f2c8316c13fa0bbd3a786ef279792940923968205596a1abc98f2dba72397931f570ffb835bd1311b3c98fff8769c19ce09174a04922450793f58104a28265b7b931eb9060a828542fca1fff054c87ee43ccec5c90b6882e9c3eaecb510b1b717263ffec9c905338215c3feecb5105477a726120e0ac74f4472726169e165758e47c72612b646ead8e4ffb254392409b4764b4c2343931fff0b73baa242bddfec98fff82e5d5d9216e75544857bb5d9368915184a3b276c221596fb64c7ffc191ae6c90bc6878dbcd930ba50bffb93243b721fff796485e3413dd9ac9852e879645dd62668e564c34ecd9d60b3af964c7ffd2592178d04df64b263ffec2c90bc682a3b859394c904cb87ffd3992178d0f4f673263ffeccc90bc685afb99931fff5a6485e342c6db4c98fffa26243b7d94c98fffb1323c9931fff4264b13262f1a0d16c264c2e942ffe1fff48648351419ce1f570ffb835bc2bde0a1f0edcbaa232193178d05d285ffc3ffe16bf04df8245c2c6e0a8f04f787a7c128a1db94324828a42c2a1ee5060aa1d25e7120b76c3a4c7ffdb692cd817ac476d263ffe1f0318b58faac12b60b770bbd85c9d2a92f1497ac478d263ffe0d2f37f287c4c2e26bd49864994f7c2ec608c705698316c3bc615bb0f2c9ccb42cb1954985d287ffc170a4dff0bd7834bc3c325907630487c4c2e26) (ReplayFast.packedGroup 6 0xe2f90b6885634172e0b290570949bbc5f308010578b4da505f3cb814fcc91a6c19eddcf9840087ffc2e021da7048b82a5d7731f4f9840082bc43ffef37905f085f843b4e0c6706738279c2c2e09170b8b82a5c17ce09973ae6825cc18da0c8d48d485e842f4e0ba50bff8263416521fe70ba8990741a16095b06798796c120e1d87062382b1c1916345b047891784189a7de1060b87914bea215b10bb37cde61532d378d9bcc297dd4f1d3798fffa35e42da21f970fab85b5c186e1637069b822dddaf315d70b5b831b518d18d79852e8324c3ffef091562caf9e43fba1fa304318354c16a60ab70adf829fc3e06c97984a2825cc18da0d1368bce46a4e3d60a26f0bcc2e9419ca645b0495834c49999be79852e8324c3ffefa7905ee87d4c11a617370f5fb59e610fe09730636a81a4e9364d157dc87e9e63ffea6d9653ca69e6133eea798f2faa9e618dafd08e53cff1e45ffae279593cc7ffc167eb069055f789e615ee1fff66d4831b416edfc7985d29d26c16527eeb0fffa4ae4157e1dbf048f9d3d4107ebc890ad6834fceab671b5755c8591415e20ba5775c859bc2b62ebb95b6c8249419ca8119040485d243b229fb920ad87c2c16e6e518cfdcc5bc42ee646710fb985e843b9e1f8b65649f3ac3cd215c90b44ad6a444ba17ed04f68256dd831ebb9857882e95ad62e5b906b985dcc11e60af305b987dcc19e616f30f858306c18561feb054d82f2c2ee20b310f18821e410120d2524e7796e66de2415b247887c2c11160c8b05b987dcc19e60c0b0b258272c1056166b05b585fac11360a4b0fe5829ac2b360d0b7b2cad0e410f1eeb9a4758256c1a760c7b04bd8201c2e4e35c15ad4b4ae34d7316f10649884f415a60b590b1291ffc2d11eab98b458262c16e60cf30f85823cc82b5d2b9ab338773b25731fff0f8182515cdb215ef059f8577c3b1acda905d6828fceab69a390bd08dbc41ae61773047982bcc3de60b730fb9833cc2de609f30f858306c3f161ecb061587fac13160ccb054d82f2c2dd6b9390bd7954b415e216f10fff92ecc12b60d3b055d831ec12f6177b040385c9c2b4e62116e9c87b943bcabd3906979d8b42eb20d51619c9f024101217490b4495c9c159dc33985d285c943e4a695ade9cc78651fb1dd39d69c83294d0b61e14d69cc2bc4174a1fff06979d8b5edb20d5106729f0243d8a08090b58949eb72730c01057882e9418ba1fff0ad885dc416621e31043c820242e920d254ad489e3419ca49cf057187b8c2dd21ec504ec8764413ba09590567828f42c721fb912168230c2cb2680724e6856eb34731fff2338915fd10e248f10f858322c16e60cf3060585a2c1396082b0b3582dac2fd6089b0685a4f641a5e17b90b3ca50e36873683552aca0d6328731fff043cbd965887317af0652923ac3c32095b069d831ec2ef608070b9398845ef028fd90f709328410b60a5b062d8596c2b760a27051d857ec10b2d8592d6463f6614ba0c9333fd859642b761dbb062d8596c187609fb04638271db0b20c3d0bb48238c3caa17bd06898590c5dd193d9857882e943ffe09d9056787ee57db21e690be2a57642f5ecdd98ad88249419ca81191316b94632bb316f10bff923ac12b60d3b063d825ec130e17270bac98844ae4e9569046c833642d12178304fa82f242f9208a3046185c337db30ba5576c85e943e4adf18d76cc2bc4174af35906727db663c4aada8db6cc2e942b6209257d0c79b6618dabc88d36cc30042de20ba5064987ffc3c820bd10be887f44106217090f84878dc3d020b810f5b825cc18da1f0304a2a46a42f420b973a4d82ca4fdd617d7268aaa364106e94d9b4b582f543c3a6a1f1fa7917ac108e1eed0b2d82c9c15a5a8d9a338915fd10e2755b247887c2c11160c8b05b987dcc19e60c0b0b458592c1396082b0b3582dac2fd6089b052587f2c14d6159b0685bf5649862095b3dec8fe2c14c60ae359ac8595c3f729a58f9accc3f5f431b35984abae56416ae99b17b2c821e506b365193d747f5663bca0c154d2c8255d62b20b315cac82d5d3362f659341aa9564ca32be60d2acc2e9411261e6304bc8c53372b3354f04fd857ec18b6165b05138331c164e4dc8d8acc21e5ecb20b571aa797d4413f615fb04ad8316c2cb61727057d8289c198e726f0afc7d966174a0c5d0449a66c4939e17a50592834947f7a0c5364f49703334b30ba504ecb096416ae15b1049283395f4328119728ca89663b229618e12cd7d4412b61ddb063d825ec2e8e5586f62cff4251311ac598fff85d7c163e08df0fb782d7c3bae0adf53cc69166180216f104208322570b3089768b476166192634a504099f46c1a263f1d0bb185f0c15a5d05986498238c11d20d1305fc85f8c3e620ad30f218ba933f330ba50bffaee64163e08df0fb782d7c121e0be70edca9e678d12b9995bb4832349115bb9985d285ffc3b72158d3ae69a07c545af09152ccb8e652733736754b478e670732a399a5b3bc5a43eed8399eaccbb6657b3309df05c6bc5a41aeded99daccab666e9ea6f6d04a285ee486bdb599dccca1663ab330cef05c6bc5a410eda5998b7090bd48a598599a5c687f952c11b999840082bc4174a08930bff832b5d93208e70bab877bc13e21df105c985dbc3c3e1db90ac6876b49bca0aef0fdb85dd45f5a3c6d059482b845a720cab055585aac3d560b730fb9833cc2de60d730b3582dac2e360a6b06b5877ac1a160a8b3565915fc16ca0b851f0282a041a62df68f64cc2e942ffe1db963b48575c163e1f6f048787d7c17ceb76905d282ca5aed2a4d105d29d26cfdd6095f0b6f825cc3b5a094506afb106413b21f4f1dc2b9c64124ac218ef8cc224c3e16088b05b987dcc2d1609cb044d87f2cfdc23e7cf38cc5bc4174aa2197d0c85f15043209af05c29d56c19ca81194b0c85d243b22e51905b987c2c633627c50bb885dcc2f420c310fb98cf743f1635c10b4485724fe6a09ed0bf68df13ca33089306b98232c1396082b044d8f43578322f271b788256410f225e106988314c4f12)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xba5044985ffc3f4236f106b985dcc11e61ef305b987dcc19e609f30ec58266c3c961ecb054d85bac723a0c5344d285e942e4a08090f1885db4f16a0951051c85b0c2c4683690fe962696420226ed512c6c697834a36f10479833cc19960958e0d2cf96d034b30890f857fa961adeb069048f77a975d4a9ea58b2fbba96128a80a4d752ec1a41532b8890b37ad824188a4ca1041f8216c3cb6175b0ee78316c12b61f5b0add859ec18f616c70bacb77e3654b0ba5689287e9418ca0a650492b381410020c5d0fffafc94122a0d15058a87b5c2c1e0a9f0f4f8767c10be16af0b2f82915014a0d1f14e392284116a0cab0b558ae0c16e60cf305ec857643fb216cb06858e503014b16350636b36a37e4b0a5d064987ffd48b2f0911516bec9417ba1f53046985cdc3d7ed679046f71c962ffe098d5a347ec963ffea5256862aac9413ae9a78d592c30042de21fff569285f44106217090f84878dc16ae178d0f5b825cc18da0a4564a282e5b5a4b1fff593cbd3e4195a898954d49a245088a1dbed292c297419261fff0fd18218c16a61753055b856fdc18a178d067b9d26d4e89d125d512833dc3eeeda250b1a826dd730a9e250b07bc2433c4b0c77053ba18935c4b0a5d04da85f54b5929e49061e758962ffe1fff0aef826350751c625850a90bab0c4b68917d12c2e5d60d20af6ed12d687d730a0c7768626a896174a0b2944e285e8419c20ae104b087e85784a1e0f0bf38347da189bc258fffb509419520a0f044782a3c131e91a95a12c31b4189dd425852e8324c3ffea8250fee820f41aa60b530adfa46a5d04b0c6d053f6a0963ffeb9c55cc2b0094122a160f054f87a7cfd42f2a8e012c2004174a1fff78488cb2415020d5106b985dcc11e60b730fb9833cc18361e4b0f658332c153638e96ee2a4f15abf2099f62d4832b5e9f20b8516c8b17142ffd93c5860085bc43ffe1e410f84878dc18daf2a8eee2c7adc3cbe1fff0edf82e942ffea6090656bd3e4170a85c50451b17162d86b568c2e2c5ffc3c462d90dce2c29742fba08970b9b8767df80a32c8c4e2c297419261fff782285e0d0d8a0bdd0bee87d4c11a608970b9b8263c3b3e1ebf74a29d26c545a4d1505ef8237dcd8b087f04b9831b5772186c58fffa2b14195208570ffb8283c111ec605054762b1610020af1062e8224c2ffeb9856062b43141a2a0b150f8a878041a3e29c7045a832ac155616ab15c182dcc3ee60cf304e185a2c11361ff305358342c46fe0c53056882c443da61dd304c482b33a18bf0911516ab163c18b085f151682b7b818b0a5d064987ffc2c6afb450fd18218c16a61753055b8217c2b7ee9453a4d934554e8b1fdf63a2c29fc18da8584fda2c7ffd068a09150f6b8583c1ade0a9f0f4f8597c18da178d48d4b0d14130ae608e1a2c251579418345860085bc43ffef09158a28790417a217d10fe8820c42e121f090f1b87a0417021eb70bc6825cc18dae9453a4db5413d28b17ff0b91bce23928b749b4a02a94142fadb145ec82b0513a28b0a153e75ad6a3c28b0c1565648d703828b0ba50fff857bc133e0b3f0edfbbc15088a0cad7a7c82614170a17af056787ee4ce8617c50f348256c18f6097b3de466916192615b50eda87b849942085b052d8796c2eb60c5b0b2d8256c3eb61ec705138771c2e4e16c74a2285c6410260d130afe85d8c40d19445852e830f4b59208e30bde61116174a1fff62d4b8ea4130a0b850bd7932853e0a1e5af822f381414ba0c930fffa9e1417ba17dd0fa98234c112e17370ecf87afc10fe2a2d04b98237c2f1a0c6d51d4b6815f721a785840083175730ab385068a82c5410bef385068f8a71c4e5a08b4f9c2c58d59309b385f8488a8b5870a0ab74f428775b870b0a5d064987ffdf30a1fdd0fd18218c16a617530adf829fc15be178d0636a8ea5b40ac5858fefa1616128a4bacfcc2e7a1558b1b985860085bc410820c890af3b45a3930b1fff4f42824543dae160f06b782a7c3d3e165f0636a4815b40ade85ea0485c7b3d0b0af10b7882e9411260c930fffbc2456e0a1e370af78267c167e1dbf0567bbc15b40a15df0ec6ac214195af4f904c285994170a1fb90bd7923ac2f8a1e6904ada57641a760c7b04bd85c9c18360a1b0bac95c9cf7fe0b730fb9823642d120ad30b458226c171616110ba482ccc18a608090bb68b5a3610b0ba50fffa46a5c752098505c285ebc3f724ca12475a7c17e7025bc8f782c2e9416ca7ddf04a2832b59b51b705860085bc4174a17ff6c828790417a217d10fe8820c42e121f090f4082e043d6e178d04b9831b56a0a0b651c74bce2411360a9b04c682dcc19e617d75682c25143e061f0b0479a88136a0bda056a82c5f5d2a0bb9055d7ca9416128a1f034282c5ab5840a0836dc82c261583f1d90585d2b57e4157e091f0f2fa8344ce721dcf0656b5da4fbbeca790fdc82614170ac4053e75b2b256b5235c16402738163ffe0ca9042b87fdc141e088f05478263d8c0b178f69028783c2f1a8a04ed02c5ffc131a2b990f518a26446fd8a058627825cc18daeb28e902c58d4cced920585d282d95c751a205ca94b081729b20c92c102c5cddf80b0a5d064987ffc17ba1f53046987afc10fe08df0636825cd2f2194058fff878dd2bf2baf8e202e9825abf2091f47fc859bbb00b17ff05118221c178e7308e402c773c3f72513af802c3004118e16c7062d87d6c3c0e175b19e5831d3fff308af1018832943c32ca711a418256ccdc58ff98bda9328410b60a5b0f2d85d6c18b6165b04ad87d6c2b76167b0bfd82dec1a760c7b0b9385b1c6b82b5a949fce0fe4115e203161fcc3295ef0183f984ec85d643b9eddf98fdc85f14cf8dedf9852e825cc18dad5f90feeb45e49911d5f9d53cac1a32bf30c010b78859043c8216d105e885f443fa217090f8485cdc156e1e8105c087adc12e686f9063682e5d83f30ba505c282d5c3e0662495cac8256ce9361ddb063d825ec2e8e17270bc685f5c573a0c152d4361be63bae7a9b05cb6ebe6174a17ff7a7c858d5b9f2) (ReplayFast.packedGroup 6 0x15ad47f2b2f54174a0b291a4dbd3958c6a09855c449d1338c6b8a350f7287794182a099d744a87a742d3a6ce1760c628d6174af03505c2859bd386a71b52475b2b2412b60c7b04bd8201da5719c35a6508216c14b61e5b0bad8316c2cb6095b0fad856ec2cf617fb05bd834ec18f617270b63b20d4e36a8da8e41ae4fe44c3588358bdcb0fe3e06b16f15c44859bd57aa08af101887864194a48eb04ad834ec18f6177b04038261c2e4e1e1543ea856d4176aa6b933f887f14f6d187d58b78a9ae4fcb6082305ac91da41571abd584ecbb99397ab08151e0085c9c12b61e5b2650b1893c7abc3d504b98597b87ab7ea148d4932843cb6095b069d8d7054ae1add584008317535aa0d15058a85c543e2a0b0106ae87d741a3e165f04b9831b5235217a178ea85ffc131ade84f8eac251549e27ce0e8eac347c2cbe0ba50bffb1b54195a1dad063b8563416520ae120758f514155616ab0fb9833cc14d60d0b35b082b438dab0c770570b6b54812e171eed6ac2e3505519ad5860085bc4174a17ff0fffa8a55beaa1e410b6882f442fa21fd1041885c243e121da7042b878dc2e6e0ab70f4082e0509aa1dd70ac682e5c1652f389234d613562c6ac7250beb87e357eaa91a90bd087adc12e68fe505d2a541416ca38e9044d82a6c16e60cf356826fd5618da1eb6efaac7ffde6aa08670bcb87fdc141e088f05478263c2f1ed2050f07ad09523520c4f05d2825cc136e09452650a0295bf027416f9aac2974192617ff0fffa55543bba0bdd0fa98234c2e2e0d370f5fa355411be158d51cc635562c6ac7252bb6b9b1417bd95558fffa71542b7e09170b1b857bc133e0b3f57f2b589413b2c65568aa858d5592a4f48e8aac2e942ffe1fff0bafb2e042b1a0a650f3282d9411ca38e926968226c15360b7306798252c11e6f7915d489407b8cab17ff0656bc95558b2cb810ac68e3a4a2ee0a9b12308e183e4ab1fff27a482eb416ee17b904a287c0dc52a0ba50fff82e1588719c55fc2a8585c186e169f065fb9154195a9f990b1abb253c8ab17ff44c485634b99abd98fc2ac200415e2bf950f68827443eae16d7045b85add40aa0cad0636bcda42bada055c02aa31a42bad80558ecb826b484c9bf95852e8324c2ffee1954ccabd6542c6a8d957dca87e8c10c617530ac697334b6cec584fdcac5ffdd72a158d2e66b5663d72b0ba50bff8563445725ccd7ecaa4e65072a0b293cbfab665e2d1839597feb3653fb2b098549ccb3655e2d25ba956cad647cded9cd95f950b98231b2b091f64d87d65614ba0c93762cab1643fba1fa3043185d4d8e4a1fdf0fc6b1d13332b17ff06738279c152e75cd04c6856343fced40905f378656195afe95054b8ccdd3f31fe9585d285ffd6d2a1635417ca7e6411ca158d79c4833db6d2b0ba5562c831b5252a098547f28797c14fe091f05c2b1c942cde083f47fcb4515c28afff904ecaca93252b0af7714ae934575f1a295860085bc410820c890533ae163b92b2ba70b56820dbd92bb27905af6b257088a6890e64ac7ffd23520cad624a8351419ce1f577f52857bb892b1fff5c4ab85142c6db8958fffba255c28a09eef44ac2e943ffee145048b87a7c16eea4d1748a85ebc170a1fff65649f3ad7cf21dbf0efea7f94cff6ca7104ad831ec2ef615a7438a8231c18b615bb2d9661c5614ba0c934d64856ec3b760c5b0b2d8216c3ef616fb053cae4553a2a1e690bb482d64187a1f390be182bf4d0119d158b788297419261ef904fc831257a921763047185a2415a60c3d0be485f0c1765b915852e83464439e7586f48ac5ffc3ffe17f924758256c2ef617270edf82eb43e06086d33fda90541a5e47bf04c68577d742a0b190b8c96b243cb215bb062d830ec13f608c73813ab0549011ba15852e859642b760c5b061d827ec118e92150409899a55829921586008297419261e8506899f46c2b4217630471999c4d00dac15852e8324c102617e31dcd830f415a616433803690562de20a5d0fff878642cb215bb0edd8316c2cb60c3b04fd8231c3fb616fb04e3b6164159e0c3d0f34b416411c60c4905fc67f963ffe97e506976bf963ffeb2a5069763f9619ee0a77063b87e9df44997e58fffaef94122a1de704ebacde4133dbbe585d2831743ffeb4e50adf8345c3c6e15ef0f4f82cfc3b7ef4e504a2b36a4195a0bad051f90ffceab6eab95b048577d7dca09611b78835cc2ee61ef305b987dcc13e61f0b0b15831ac185616eb50f2824942b62b6d90672aeb450232cfd104ee6879703cab1a555d26079618ba0a7d78326fb9615e216f104498324c3ffe43b10f858222d7db20b730fb98226c1716cce50bd782b3c3f7217c50f3499d0c12b60d3b063d825ec2e4e17592b939effc11b216890569858442e920b3304048314c3c6278b4e672c2bc59bb20ba4fa72e43942ffdb4e5860085bc42ffeb16505e885f443fa208310b8487c243dae0ab70f5ba4f1412e60c6d0bd0b839521cb1f2379c47839618ba0a995b04825142fae1f8d6102820dc2d5a31a5755c9d56c7cb6bed90f858222c16e61f73046585b2c1396089b05c5829ac10f2cd65053e827742c7a1e3d049ea8d9412b29064d1b2c2e94112609250ad88f434b3920ce5069885b8d19a1cd65857882e95634a2bdd44d2824942e4a0b57040497d4498921e3104ad87794f16a0a870b9385a9c2c227c46d8b2c29741926be650fd18218c16a61e9764bc829fb7ccbee650f0b82a7d64f1ee65cb32ad995eccafea556327d997dd4a1596db32c579c1adeec64cb32c2e9418ba17ff053287c8c71d2092379c48226c1936169b06ae87d742cbe0b730fb985bcd014a1eeb0f6582b2c148a0a030b5787ba44e01ec65cf52ab19618bab06944c482a6571120cad0ad6834fce89aeab93aadbee9414fa572b0b1e878f5e0ca3e5b40d2a4193e0cb1fa11b788a8d414319065857882e942ffe3e5b0f858222c19160b730fb9833cc2c9616cb0acd8342c143209913c75833442ea20d231ef09cec3f74bdea558d2aae95a28ae14564026ae9615e2)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2c5af166c5ffc131a0b23237585f5c12b6c20505639ef647f1608376e4a8298c15c680cd1f2db83948ce2eab90f858222c1916095705b987dcc19e6b95906058226c2b360d0b05aba66c5dc9276197eda60336174a0b852fa882d5bbe9b0ba50bff87ff417fa0c03189c87adc3ed608eb067585bac12e6094505b987dcc19e609f30af987c2c18960cab06358266c17e61f8b0f25879ac2ed61f1b04c582a6c3de638e905cb8cfc45fe2f94d0656876b531a25e77041b9e97c3f4a166542a6c563553e9f94d8bff85634174a6fcd134c8255d72b20b5705c29f7db629b17ff67c68585c186e088f054f85a7c2e7e08bf4d6a877f5d92a16350ffe82ff418063139055f87dac11d60ceb0b758251416e61f730679827cc2be61f0b0625832ac18d6099b05f987e2c3c961e6b0bb587c6c13160a9b0f798e3a457b60d7719f88bfc5409ad84d0ba38256c135a98d178b4918b50d42437705d7761379f62681f05c68277b509b0a5d06a385d1c18b6095b04638789c90367bd8d026c2e94195a1dad4c68979dc187e7a5f0fd28599553e9cf8d85d2b4e3410ce17970ffb8283c3d1e0b8f69028783c136e201f0627825cc18da80a548d482e1499425bc90efb74e3618ba08937f8685b742b461da305d185e8c2f260c970f9b8287c18be095d0b49a423419be0c7f04b9823dc15320945634683235ad1a1ead70c682b84174a0b295150927243f0ad48d151578636182a35c104ceb6e043c760d3b14e085e8418b6095b051382b1c428273630b8975a363c7e1dad35b5abba55b01c68d85d285ffc2b1a0ae105949259d851a35c1069d8256c158e09ad264988505a91a676f0f1f70a37791a1e3f0ed6a8a83791b0ba50f56b52343f0a65e905b9835cc2d166ee91ea775237091a0d0b5c46833cc2d5655c8c246c2b441a222b84dc46c782c12160d0b05b987dcc19e60d730b358292c2d56f480c846c58d418fe0c6d054ca4c2411edff0d840082bc51a1a08810bf08339c13ce0b174d6aa2da417ce830d04cb825cc18da91a90bd082e94128a4ca1203985e9cb7920c1718f082ca42ece16ad068582e142b627dfec186c5ffc191a1f2304cb825cc18dac62904a2bc9031a1b0c5d0449a083415ba0a830b41824dc2fde0b9f0f2e82d742eee990dc48687d7c3f7e0c6d6984624362c6a1fbf04b982e942ffe158d059482b84128aca0d134c8fae4c9661dfd1d6282d949cee1fb943068d704cede525f0b1f919c51419860db425b0c04cbd21dad05b9858fc1ae68a0ce506ec1c546018a0d85d2992cc758a0b6520adbaae4191635d11d50608362ffea80d0fab835bc16de9ad5043bba03462721f6b067585bac16e60cf304f98782c13161ef30ac694f34b1e6f168f406ffa943edda80d8bffb2dd42c6ad4f55ffa831dd35aa0c0317fe829dc57b622b964b46ffd610020c5d56fa824541a2a0b150f8ab47543bfa165f04b9825150fea0ae155fa61fd6195a0b350f56a44a4113ead8135b56afd6174a29c7059487cd4155616ab0fb9833cc14d60d0b05689ad847a8a1dad56c0979ad2251adf5cd6a8c4e43ed60ceb0b7582dcc19e609f30f058262c3de6ecf50bffbc5a42b1a53cd174c6a7d610020af14f7a8aced4dea0d310f1882064150208090f6a87cd419420d4d1bc267bd610021e7104d88896415020c690bca827043e6a082d35b069bd610020af1159d834c43c620a81040487e443daa08930bff9a2d42b920c530af187fb44b7a0d4d0f2682d343e6a0b230fe9673d62ec68b34f67ac5ffde2d2158d29e688ae50d42ad94ea7ac200415e20c810f68827443ba216d74d6a85adc3bfa313904b987dac11d60ceb05b987dcc19e609450f85831ac3cd60a9b0ecbaddd5cc120c8d05708fe4ca4bead815d506ddd611260cad0ed68acec3fae0935069a87d343c5a0a2d066687ccc13a62680e5bafcdd42daeed78f9bae4dd4122aea79058f64dd75baa1dfd7f1a8347d8d120cad0b3bbb5d4128a16def6bac2e941532ac750514858543dca1de5060a826746b821f290f4e8a0a43c760d3b0b9dbd39418b6095b0fad8276c2fb615bb05038289c11f60ac70453ae5a461ee1dad06afb99d5ecea0925763a826bbeceb0a2f32649c3f4f1fa1f4ef33ac2e95d8ea09af053c82e142b6287356e3a828bd6a6264c965da9c3f42bf2af813bf8a19047e961763064885d55b00a095eee3ac2765016acdb4f63afc4d4f291ac7585d2bd1d411caf4e4fa3ac2e9572d209730ed687eb41abedb354c5a826bc2b623b856cda8789416520801062e8224c2cf2edb565da8f96dfb6a86410f858222c19161ee30b7182dcc3ee60cf32b958592c113628650ff98566c1a161e3d0b1e8314c63ea49d30ba88f78414020b10e5dacdbc43f421773057987dcc2de61e4b061582f2c63ea2064fedacf96cb3921f0b46c0821e3db6b09d970bcb36d70232eab93aadad82412becce505b987c2c7cb61f4f239383235ce31d9b585d282ca42cf20af105d283175d572755b4d5a8dbc412c21fa106b985dcc15e60b730fb985bcc3e16162b06358792c18560bcb0bb8821e43c620809069289e3419cabad157e88c7d3356b0ba51f2d87c2c16e6164b6672828bd896a095b0f2d820ec11f61efb3496829e5196a0d251acd87d3d996b1e89351b632d618020ba506728a1943d8a31f557c08feb3896b0d3b063d85dec100e17277bc0662d62ff290b5585a82764770a53570fa76c2d6145e278528f1642d62dca0ca50b52a7cd4145d80b585d282ca5d572755b576c67cd619268f35459aa9cd4f2918f3585d285e84165261273bd8a08643e9da73584ad85d8c6dd1873585d282ca4eab60ce4ed9ac2e941aca0b85769a826bb966b5ac9042c62cd614ba67fb068985c1410260b050f82859642b760c5b04fd8231c4cd24988f69ac5bc41926e535051789e14cb021e190652908bbca6b09d9709a694d614ba0c932309bc4d42d4a0ad30bb18344c2e0a0813133482163e26b0a5d3b71a30642e327212f09acee143e9e47bf76b49dec3fc6be3d56344ac1a4195a) (ReplayFast.packedGroup 6 0xd3b063d85c9c2d8e621172ce834bdeb3aeab921d887c2c16e6089b46ce878543c4a0ca504d285ebc15a615b17724bf6d42da67034c6cec2b958969f59d85d287ffc170a88350bd779676174a0c930bff87ffc144609d94ff282e148f7e17af04c69599c2bbe9a4540ce8209415a617430bf18c293033b16f10f0a82a942d4a1689054e87944f69209f506867da76174a17ff0fffa2c75313a09d94ff282e14bc0e17af064682634cff67ceb65649e5242bbe095b04038569d053a1e154e7a94bab053b16f1052e8324c15ca1fc5041285a2415a60c9d0bf182ecc1a260bc3047185be411f24149061e82ec55c4af004cc4ec5bc4174a0c930fff834bca2e2095b069d831ec100e17276b8e82e142f5e6581065282d643c2a1fc5041285a2415a617e329ad75c775b520c930fff87894194a09a50bd782b4c2b62ee4965dabf6d4cff64fb6c58edf3acc421f31d85d285ffc3ffe163527a482515ba3a435f0697826e53a39dd1d8f5ca747797da9ad4f68ec2e942ffefded05d285ffdf3da0ba50bffb14742c3eb9ece28ec2e942ffef41d0b1aa507412e61dad508e833dc2eeeb14d4df687ae413722ffd7f3068476174a0c5d044985ffc153209454b0e82a0c2d060bbf0f2e82d75941a09b94c8665876174a17ff710eb28755bea9f990f5c826e46272435f29e7878bb943b0ba50bff824fca79e3139490ec76e535a9e21d85d2829741926096506b2ac53535aa1fa304318318c127e2ec522367d0764d62b14d741282b7b283b0a7f60a8ac533483b0a5d0fff87774110617170ecf85efc3d7e0ba50bff876e535aa1f770594a8074eeb608ded00ec5ffc6272158d78b4986b4fed9dfedfaf6a3fb43b3e17bf60f687ddb1fdb97ed0b0787e3d83da15b6cbf6e1fb43dae0cb760f682e5b0fdb1fff71f6826fc3d3eabeccdf6c2e9503da17fed5f6f07b4d121cbed8bff858d42b1a3cb9389685ee4a03de3ed85d285ffd9bdabded7ef6c217d73d9bdedf6f68268d83da0cf6f6f6c2e9573da17fee6f6c5a5db3da1fa6faf6c2e942ffe1fff0ef08769c18ce09170b8bbe7b6152eb9ed8edcac533b3db0ba50bff87ffd83da15e70f6b8583c153e1e9f0ecf8217c3b728d0ce0f6c59157dd981ed8adc8300d35a9beed93588317411261fff4bb6a1bb54dda0883054185a0c3e2e0b374a3669bb735aa1dfd7d7661bb63e7eaeacfd76c7ffdd5da1e37797687adbd5db1fff597687afc10fef2ed84b9b9db365db0c930bff87ffdeedae76d04f282f94142a09730b39831cc2b7e0d170af78267c15a60d270b9387c9c18b6095b05ad856ec15f61e5b0563abdb42c6a3139067585bac19e609f304c587bcc5fe233f17fb685635de59ff6d85d287ffc170a17af789a8bb3b5edb1fff62d4932842ebdf76d8fff876fc2b2e8d94cbb6c563de121e76d860085bc4174a17ff0fffa5eb4191adc6d0f2082f442fa21fd1041882c242e121f090f1b82cdc2e6e0ab70f4082e0535aa1dfd059187c8dbe9a1dd748d485e8415320b2904c6b57342fae1de5060ab0814106e16ad78b682e1416aeb959612c7c5b610020ba50449b83947cb646713aadbaae412ae1f0b04458322d72b20b730fb9833cc16ae0c0b0b258272c1056089b0ff98566c1a16ee494cd8821e578da0a633b0c83395fb6a0c050b718c7d493a60c53050085d443b8a0b10de36e06b43e25dc6d862e8224c3ffef7ad5756ae1b4150616830f8ba51b62fde0b9f05df8797416ba990d0b5f6e1b6180216f10fffac1b414820889068b87a5d0551b06d8bff87ffd00da15bf04cf85635fd59806d852e8324d629a1fa3043185d4dc55a17ff0f46945b3ef5b17ff044b85635040997ad852e8324c3ffee1ad0eee82f741106158305c187d4c11a608970b9b8594c3d7e9ad50efea0eb411be4b6778b460eb62f1a99ad58d49328410b60c5b0b3d8351c144e085d0f898338d235a16f10bbaaea243d9e0d4904a487ee42db199ad860083055af62095b0f2d82eec120e4ca128e6646b6d9120bdef0d6ebab4174a0b296b56606b6aee21626ff56c2e943ffe175f66d482e155a59aead8fff8785c146e0b3f065fac533ad5b1fff7d568779c13ae099f052fbfc33f55b0c930fffbf2b42ea61e97055b82efc2b7e4c890f138256d455ae2adf6fc82b7b455b6fcd0fef82e34c839fcad860085bc42ffe1fff5996858d5615a9ad5115c877f418065ba95c5685f443fa217096fa6878db715b1fff64568345c2bde4bef3896722b62de2ff0d0444a71a3615b0c5d044987ffc150616830f8b82cdc2fde1e5d05aea24342d7def2d840082bc535aa313937e69d07c45721f6b0475833ac16e61f73067985fcc3c161f0b05058262c19a20ad174c89518b665b1fff4296b74b5fa5a8d0d0b5fb36a42ebdfd2d8f8bb36a42fcddd2d85d282e152a5aad2d8fff8345c2bdec5a90bd79b71c2ebd952d8b78bfc341112f4690bf3614b6180216f105d287ffc17a217d10fe8820c4161217090f1b82cdc3bae9ad579c4a46a43bfa17a1431682114170a80cd05ab8256c2f1aa84d5cac8776c18f6097b6ae683054a48d862d85d2b8395870209575cac85e3416aef02d0bebaa0b50a0a65e905b9835cc1816164b044d9dd9c11160c8b4ec087dcc19e6172b05358566c1a16c2050668a66c4106e49d35a98a5e8450ca0a6306929d4c4ec31a82d8b4582dcd0a0a65e8f816e40b4ddd2abcd41e6640b615e20ba506b985dcc11e60af305b987dcc19e616f30f0587c2c12560a0b0f25830ac13160bcb066890db4ae5a49d30664834944f1a58093dc66af362d5a08372a7887e1c108e0c5b0b2d8289c198e0b27195b60f36dd1208f1057d85bec2b620c5b0b2d820dc118e0d270b138cadbab9b0ba51f26b8b35c39a0b85406682d5c12b6a84d5cac8776c18f6097b0b939491df6c216e50ecc8b99bc39be0e504abae56416aececd04ad85d1c2e4efb6123398589b9d9b0ac70f139ef647f160ae3284f820dc2b62facd6e4a823c3f59b1f0b064582dcc19e6164b04e5820ac1a16dc950668ad4c493a6))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x1f8f0edca5db31bbb0c010b7882e942ffe1fff416e821043bc20c890af38345c3e2e08970b4bb45a514d217e74df687ff417fa31390acb87dac11d60ceb0b75876b416e61f730679827cc3f4e0a170af987c2c18960cab06358266c17e61f8b0f25879ac2ed61f1b04c582a6c3de653cf17f8a634471d233f10fd2859943f0a854cc16ec30042de21fff506e879042fa21fd10b8487c243b4e1ed70f1b82cdc2e6e0cb7055bafd54174a17ff0eeb87adc3b5a0b97041ba4874174a1dfd6fa68c4e412ca53ced06ec2e942ffedf5d0f9f876e55d59df5d85d285ffc3ffeb75d04cf85e7c14beb9ecdbaec2e942ffe1fff520ebed741346b9ed04df7ed763ffeed1d0b5f856fc122e15ef0f4f87ffc1532f31d0baf85914aa5a1fff0edf82e9414ba17ff0fff82eb43e06086d051f82ddc3b720b294d6abd39530ba16150f7287795992a17a10f709328410b60a5b0f2d8356c2eb60c5b0b2d8256c16b61f5b0bed856ec15f60a27051d857ec2e4e0cfb0b639f46d54ba0d2f4ff282e148f7e17af04c69c09c2bbe17634d228344c2c862fc4d52ec2e943ffe09d95e2e85ebc170aeab921d887c2c16e609cb0415a717378bb1e191a52b2cd338bb0af105d287ffc2f5e0a790ad8bb92410f2845d069282025996a0acec22ec200575a23007050088bd330bb0893064987ffded3a17a10f70932842b6a0bb5042d8296c3cb6175b062d8596c12b61f5b0b3d85fec110e0bc705138329c17b60b7b05fd87a1c3c8e) (ReplayFast.packedGroup 3 0x9f30f0587c2c18d6096b068d879ac2ed61f1b0f79a68f43dca1de5060a8d70450521fb70f1d834ec2e76676f19f88316c12b61f5b0577856ec144e0ac70453a9f748afd9a3d840082e942ffe1fff0ac68e185d7ba1fb705949ab2ca8e60ad105c287e142bc60963661e876b4560a0aeee61ed117d6c221fb90bdc9adac5971943d8bff825142b1a544b05d2bef743dca1de5060a8d70450521fb70f1d834ec2e760c5b04ad87d6c2b760a2705638229c135a214133b782bbc500a0cab0f5582dcc2de60d7305459056d4fbb0b850657a94d4f291fbddf5ee92e34fae24cf55ccc7af76195ab6113b4f87ab43f6df3dd8b1a8787c18da097304a290a7d2351c3dd85d285ffdbfda0cad46ee8319c2c1e)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x8570bfb82a3c131e178f5cf6682f615e20ba50bff87ffd6e7a16d10bf882e9c3f2e1637069b822dd73d9b73d857882e94112617ff0fffb0f741a8a17450fa28239c15ce08d70407879bc12de1eef04f7877bc17de081f060f827c43be2099305c9bcf742ede1e1f04b9876e4174a17ff4a1e877f43ffa0bfd189c825143ed608eb0b7582dcc3ee6) (ReplayFast.packedGroup 0 0x2e942ffe1fff505e832a414ce))))))

private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check : (ReplayFast.runProg 8 (ReplayFast.evenMask 8) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = neg 8 ||| pos 22 ||| neg 42 ||| pos 45 ||| pos 60 ||| pos 72 ||| pos 76 ||| neg 84 ||| neg 90 ||| neg 96 ||| neg 103 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 8 ||| pos 22 ||| neg 42 ||| pos 45 ||| pos 60 ||| pos 72 ||| pos 76 ||| neg 84 ||| neg 90 ||| neg 96 ||| neg 103) :=
  ReplayFast.finish_target 8 8 (ReplayFast.good4_fromStore2 (Replay.init h0)) pr check

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  C5SharedInput.rootMap_claims (Replay.init (Packed33Bank.Shared0.bankLink m sz extraU0 extraU1)) _

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 8 ||| pos 22 ||| neg 42 ||| pos 45 ||| pos 60 ||| pos 72 ||| pos 76 ||| neg 84 ||| neg 90 ||| neg 96 ||| neg 103)) (b8 : f 8 = true) (b22 : f 22 = false) (b42 : f 42 = true) (b45 : f 45 = false) (b60 : f 60 = false) (b72 : f 72 = false) (b76 : f 76 = false) (b84 : f 84 = true) (b90 : f 90 = true) (b96 : f 96 = true) (b103 : f 103 = true) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [17, 44, 85, 90, 120, 144, 152, 169, 181, 193, 207] := by
    by_contra hno
    have : (neg 8 ||| pos 22 ||| neg 42 ||| pos 45 ||| pos 60 ||| pos 72 ||| pos 76 ||| neg 84 ||| neg 90 ||| neg 96 ||| neg 103).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 17 : Nat) ||| 2 ^ 44 ||| 2 ^ 85 ||| 2 ^ 90 ||| 2 ^ 120 ||| 2 ^ 144 ||| 2 ^ 152 ||| 2 ^ 169 ||| 2 ^ 181 ||| 2 ^ 193 ||| 2 ^ 207).testBit k = false
      have h17 : (2 ^ 17 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h44 : (2 ^ 44 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h85 : (2 ^ 85 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h90 : (2 ^ 90 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h120 : (2 ^ 120 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h144 : (2 ^ 144 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h152 : (2 ^ 152 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h169 : (2 ^ 169 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h181 : (2 ^ 181 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h193 : (2 ^ 193 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h207 : (2 ^ 207 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h17, h44, h85, h90, h120, h144, h152, h169, h181, h193, h207]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 17/2=8 by decide, show 17%2=1 by decide] at ek; simp [b8] at ek
  · rw [show 44/2=22 by decide, show 44%2=0 by decide] at ek; simp [b22] at ek
  · rw [show 85/2=42 by decide, show 85%2=1 by decide] at ek; simp [b42] at ek
  · rw [show 90/2=45 by decide, show 90%2=0 by decide] at ek; simp [b45] at ek
  · rw [show 120/2=60 by decide, show 120%2=0 by decide] at ek; simp [b60] at ek
  · rw [show 144/2=72 by decide, show 144%2=0 by decide] at ek; simp [b72] at ek
  · rw [show 152/2=76 by decide, show 152%2=0 by decide] at ek; simp [b76] at ek
  · rw [show 169/2=84 by decide, show 169%2=1 by decide] at ek; simp [b84] at ek
  · rw [show 181/2=90 by decide, show 181%2=1 by decide] at ek; simp [b90] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
  · rw [show 207/2=103 by decide, show 207%2=1 by decide] at ek; simp [b103] at ek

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
  have b8 : CertH5.Sinz.extAssign p w 8 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (8 : Nat) = CertH5.slot 7 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (7, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 7 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b22 : CertH5.Sinz.extAssign p w 22 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (22 : Nat) = CertH5.slot 21 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (21, true, false) (by decide)).mp ⟨i, (coord (q i) 21 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b42 : CertH5.Sinz.extAssign p w 42 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (42 : Nat) = CertH5.slot 41 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (41, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 41 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b45 : CertH5.Sinz.extAssign p w 45 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (45 : Nat) = CertH5.slot 44 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (44, true, false) (by decide)).mp ⟨i, (coord (q i) 44 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b60 : CertH5.Sinz.extAssign p w 60 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (60 : Nat) = CertH5.slot 59 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (59, true, false) (by decide)).mp ⟨i, (coord (q i) 59 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b72 : CertH5.Sinz.extAssign p w 72 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (72 : Nat) = CertH5.slot 7 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (7, false, false) (by decide)).mp ⟨i, (coord (q i) 7 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b76 : CertH5.Sinz.extAssign p w 76 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (76 : Nat) = CertH5.slot 11 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (11, false, false) (by decide)).mp ⟨i, (coord (q i) 11 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b84 : CertH5.Sinz.extAssign p w 84 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (84 : Nat) = CertH5.slot 19 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (19, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 19 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b90 : CertH5.Sinz.extAssign p w 90 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (90 : Nat) = CertH5.slot 25 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (25, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 25 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b96 : CertH5.Sinz.extAssign p w 96 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (96 : Nat) = CertH5.slot 31 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b103 : CertH5.Sinz.extAssign p w 103 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (103 : Nat) = CertH5.slot 38 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (38, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 38 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  exact Packed33Bank.L1Data.block (CertH5.Sinz.extAssign p w) result b8 b22 b42 b45 b60 b72 b76 b84 b90 b96 b103


theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.H1 :=
  (Packed33Bank.R0.main Packed33Bank.L0Proof Packed33Bank.L1Proof)
