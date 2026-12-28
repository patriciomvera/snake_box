import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1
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
  (∀ z ∈ ([(59,true,true),(35,true,false),(7,true,true),(55,true,true),(7,false,false),(37,true,false),(44,true,false),(38,true,true),(19,true,true),(19,false,false),(38,false,false)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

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
  (∀ z ∈ ([(59,true,false),(35,true,false),(7,true,true),(55,true,true),(7,false,false),(37,true,false),(44,true,false),(38,true,true),(19,true,true),(19,false,false),(38,false,false)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

theorem main : H1 → H2 → OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 738238467) (.fork (leaf 1275109379) (leaf 2348851203)))) (.fork (.fork (leaf 4496334851) (.fork (leaf 738254851) (leaf 1275125763))) (.fork (leaf 2348867587) (.fork (leaf 4496351235) (leaf 1275158531))))) (.fork (.fork (.fork (leaf 2348900355) (leaf 4496384003)) (.fork (leaf 2348965891) (.fork (leaf 4496449539) (leaf 4496580611)))) (.fork (.fork (leaf 638797008801739530532833755139) (.fork (leaf 9060786307) (leaf 9329221763))) (.fork (leaf 13087318147) (.fork (leaf 9329238147) (leaf 10939850883)))))) (.fork (.fork (.fork (.fork (leaf 13087334531) (leaf 10939949187)) (.fork (leaf 13087432835) (.fork (leaf 955748349207967563039883952259) (leaf 1089541)))) (.fork (.fork (leaf 11545744547843) (.fork (leaf 20341837570051) (leaf 37934023614467))) (.fork (leaf 20342374440963) (.fork (leaf 37934560485379) (leaf 77524764762243))))) (.fork (.fork (.fork (leaf 81922811273347) (.fork (leaf 90718904295555) (leaf 81923079708803))) (.fork (leaf 90719172731011) (.fork (leaf 108311358775427) (leaf 90719709601923)))) (.fork (.fork (leaf 108311895646339) (.fork (leaf 108312969388163) (leaf 117273036364967636236304517))) (.fork (leaf 1105927) (.fork (leaf 21441080778755) (leaf 39033266823171))))))) (.fork (.fork (.fork (.fork (.fork (leaf 12645390409731) (leaf 21441483431939)) (.fork (leaf 21442020302851) (.fork (leaf 39034206347267) (leaf 39035280089091)))) (.fork (.fork (leaf 78624276406403) (.fork (leaf 83022322917507) (leaf 109410601984131))) (.fork (leaf 83022725570691) (.fork (leaf 91818818592899) (leaf 109411004637315))))) (.fork (.fork (.fork (leaf 91819355463811) (.fork (leaf 109411541508227) (leaf 109412615250051))) (.fork (leaf 117877573070759544562450567) (.fork (leaf 1122313) (leaf 13745036271623)))) (.fork (.fork (leaf 22541129293831) (.fork (leaf 22541666164743) (leaf 13745036271621))) (.fork (leaf 22541129293829) (.fork (leaf 22541666164741) (leaf 22541666230281)))))) (.fork (.fork (.fork (.fork (leaf 110511187370119) (leaf 110511187370117)) (.fork (leaf 118480929112868742923075716) (.fork (leaf 118482109776547054372307076) (leaf 1138699)))) (.fork (.fork (leaf 14844279480323) (.fork (leaf 14844413698051) (leaf 23641312026627))) (.fork (leaf 41233498071043) (.fork (leaf 85221614641283) (leaf 85221748859011))))) (.fork (.fork (.fork (leaf 94018647187587) (.fork (leaf 111610833232003) (leaf 1155085))) (.fork (leaf 15944059559941) (.fork (leaf 24740152582149) (leaf 24740957921293)))) (.fork (.fork (leaf 81000834017453136196747268) (.fork (leaf 95118293049477) (leaf 112710479093893))) (.fork (leaf 112711552835717) (.fork (leaf 112711552966797) (leaf 119691183116071077963448452)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 119691183188135269272494218) (leaf 1171471)) (.fork (leaf 17043571204103) (.fork (leaf 25839664226311) (leaf 43431850270727)))) (.fork (.fork (leaf 25840603766799) (.fork (leaf 43432789811215) (leaf 43433863553039))) (.fork (leaf 43433863667727) (.fork (leaf 96217938911367) (leaf 120295719821861886777966726))))) (.fork (.fork (.fork (leaf 120295719893919480815894662) (.fork (leaf 120295719893927177464438922) (leaf 82208726765350394861289480))) (.fork (leaf 82209907429028706310520840) (.fork (leaf 82209907429036952849072140) (leaf 82209907429036952849072136)))) (.fork (.fork (leaf 82209907429036952849055752) (.fork (leaf 1204243) (leaf 14844816416771))) (.fork (leaf 14844950634499) (.fork (leaf 28039358603267) (leaf 45631544647683)))))) (.fork (.fork (.fork (.fork (leaf 85222151577731) (leaf 85222285795459)) (.fork (leaf 116008879808643) (.fork (leaf 1220629) (leaf 15944596496389)))) (.fork (.fork (leaf 29139004497941) (.fork (leaf 46731190542357) (leaf 29138736029701))) (.fork (leaf 46730922074117) (.fork (leaf 46732801155093) (leaf 46732801187861))))) (.fork (.fork (.fork (leaf 83418980840616371454885892) (.fork (leaf 86321931657349) (leaf 99516339658901))) (.fork (leaf 117108525703317) (.fork (leaf 99516071190661) (leaf 117108257235077)))) (.fork (.fork (leaf 117110136316053) (.fork (leaf 99516339626117) (leaf 122108149311589196837830788))) (.fork (leaf 122109329903209914249134212) (.fork (leaf 122109330011298504329281668) (leaf 1237015))))))) (.fork (.fork (.fork (.fork (.fork (leaf 17044108140551) (leaf 30238650343447)) (.fork (leaf 47830836387863) (.fork (leaf 30238247673863) (leaf 47830433718279)))) (.fork (.fork (leaf 47832447000599) (.fork (leaf 30238650327047) (leaf 47832446984199))) (.fork (leaf 84022336846697872777953286) (.fork (leaf 84023517438318590189256710) (leaf 84023517546408279781031942))))) (.fork (.fork (.fork (leaf 87421443301511) (.fork (leaf 100615985504407) (leaf 118208171548823))) (.fork (leaf 100615582834823) (.fork (leaf 118207768879239) (leaf 118209782161559)))) (.fork (.fork (leaf 118209782210711) (.fork (leaf 118209782145159) (leaf 122713866609000723063652486))) (.fork (leaf 122713866717090412655427718) (.fork (leaf 1253401) (leaf 13745439023113)))))) (.fork (.fork (.fork (.fork (leaf 48929945346069) (leaf 84626873552489231146975240)) (.fork (leaf 84628054252200188107210772) (.fork (leaf 84628054252196339615170568) (leaf 84628054252200188107210760)))) (.fork (.fork (leaf 84628054252200188107194376) (.fork (leaf 84122774184073) (leaf 101715094462601))) (.fork (leaf 101715094446217) (.fork (leaf 123318403314792081432674440) (leaf 123318403422882320981606548))))) (.fork (.fork (.fork (leaf 123318403422878472489566344) (.fork (leaf 123318403422882320981606536) (leaf 123318403422882320981590152))) (.fork (leaf 26) (.fork (leaf 154) (leaf 2080612379)))) (.fork (.fork (leaf 1946378259) (.fork (leaf 1946378251) (leaf 3959660571))) (.fork (leaf 2080595987) (.fork (leaf 2080595979) (leaf 3959676955))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1812094987) (leaf 3959644179)) (.fork (leaf 3959644171) (.fork (leaf 698225385127853240133640929290) (leaf 10671595675)))) (.fork (.fork (leaf 10537361547) (.fork (leaf 12550627475) (leaf 14698111123))) (.fork (leaf 12550627467) (.fork (leaf 14698373275) (leaf 1015176725534081272640691126410))))) (.fork (.fork (.fork (leaf 1286173) (.fork (leaf 15944730714125) (leaf 33537051025429))) (.fork (leaf 51129237069845) (.fork (leaf 33537051025421) (leaf 51129237069837)))) (.fork (.fork (leaf 51131384569883) (.fork (leaf 86322065875085) (leaf 103914386186389))) (.fork (leaf 121506572230805) (.fork (leaf 103914386186381) (leaf 121506572230797)))))) (.fork (.fork (.fork (.fork (leaf 121508719730843) (leaf 124527476834463938610626700)) (.fork (leaf 1302559) (.fork (leaf 18144022454295) (leaf 18144022454287)))) (.fork (.fork (leaf 52229017165851) (.fork (leaf 17044242358287) (leaf 34636696870935))) (.fork (leaf 52228882915351) (.fork (leaf 34636696870927) (leaf 52231030431771))))) (.fork (.fork (.fork (leaf 86441664369572614550765582) (.fork (leaf 87421577519247) (leaf 105014032031895))) (.fork (leaf 122606218076311) (.fork (leaf 122606218076303) (leaf 122608365592731)))) (.fork (.fork (leaf 125132013540254747425161358) (.fork (leaf 1318945) (leaf 35736342749209))) (.fork (leaf 35736342749201) (.fork (leaf 35736342732825) (leaf 35736342732817))))))) (.fork (.fork (.fork (.fork (.fork (leaf 35736342700049) (leaf 123708011454623)) (.fork (leaf 123708011454621) (.fork (leaf 123708011454617) (leaf 1335331)))) (.fork (.fork (leaf 54428308889603) (.fork (leaf 54428443107331) (leaf 54428711542787))) (.fork (leaf 54429248413699) (.fork (leaf 124805644050563) (leaf 124805778268291))))) (.fork (.fork (.fork (leaf 124806046703747) (.fork (leaf 124806583574659) (leaf 1351717))) (.fork (leaf 29140078370853) (.fork (leaf 24741763391493) (leaf 55528357437477)))) (.fork (.fork (leaf 29139809902597) (.fork (leaf 55528894308389) (leaf 55528088969221))) (.fork (leaf 55528894341157) (.fork (leaf 55528357404677) (leaf 88255274414894044026257412)))))) (.fork (.fork (.fork (.fork (leaf 99517413499013) (leaf 125906229502117)) (.fork (leaf 125905692565637) (.fork (leaf 125906229436549) (leaf 126945623549545180858433668)))) (.fork (.fork (leaf 126945623585573977877397636) (.fork (leaf 1368103) (leaf 30239724216359))) (.fork (leaf 25841275035655) (.fork (leaf 56628003282983) (leaf 30239321546759))))) (.fork (.fork (.fork (leaf 56628540153895) (.fork (leaf 56627600613383) (leaf 56628540203047))) (.fork (leaf 88859811120685952352403462) (.fork (leaf 127005875364007) (leaf 127005338427527)))) (.fork (.fork (leaf 127005875298439) (.fork (leaf 127550160255335989672951942) (leaf 127550160291364786691915910))) (.fork (leaf 22542605918217) (.fork (leaf 57727112241189) (leaf 57727112241161)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 89462576903014139050622984) (leaf 89464347826477860678582308)) (.fork (leaf 89464347790445215167578120) (.fork (leaf 89464347826477860678582280) (leaf 89464347826477860678565896)))) (.fork (.fork (leaf 1400875) (.fork (leaf 90068884532266470469812234) (leaf 90068884532267569981440010))) (.fork (leaf 128759233702948603344208010) (.fork (leaf 128759233702949702855835786) (leaf 1417261))))) (.fork (.fork (.fork (leaf 33538124898341) (.fork (leaf 59926403964965) (leaf 59927477723179))) (.fork (leaf 59927477723173) (.fork (leaf 59926403915789) (leaf 59927477723149)))) (.fork (.fork (leaf 90671650296583557193433100) (.fork (leaf 90673421238059478307651620) (leaf 90673421184014633310388236))) (.fork (leaf 90673421238059478307651596) (.fork (leaf 90673421238059478307602444) (leaf 103915460059277)))))) (.fork (.fork (.fork (.fork (leaf 130304812884139) (leaf 130304812884109)) (.fork (leaf 129361999467265690067828876) (.fork (leaf 129363770408741611182047396) (leaf 129363770354696766184784012)))) (.fork (.fork (leaf 129363770408741611182047372) (.fork (leaf 129363770408739961713229964) (leaf 129363770408741611181998220))) (.fork (leaf 1433647) (.fork (leaf 61027123585063) (leaf 91276186993368266130636814))))) (.fork (.fork (.fork (leaf 91277957943850287122169894) (.fork (leaf 91277957880799342247591950) (leaf 91277957943850287122169870))) (.fork (leaf 91277957943850287122137102) (.fork (leaf 97318524477583) (leaf 131403519221927)))) (.fork (.fork (leaf 131404458745999) (.fork (leaf 129966536164050399005032590) (leaf 129968307114532419996565670))) (.fork (leaf 129968307051481475121987726) (.fork (leaf 129968307114532419996565646) (leaf 129968307114532419996532878))))))) (.fork (.fork (.fork (.fork (.fork (leaf 129968307114531869905174670) (leaf 1450033)) (.fork (leaf 62126769446959) (.fork (leaf 62126769446953) (leaf 62126769446929)))) (.fork (.fork (leaf 106114751783085) (.fork (leaf 130572843752768134553338000) (leaf 92487031319405306755432466))) (.fork (leaf 92487031319406406267060242) (.fork (leaf 131177380490087439629828242) (leaf 131177380490088539141456018))))) (.fork (.fork (.fork (leaf 64325524299827) (.fork (leaf 29140480991253) (leaf 64325524299797))) (.fork (leaf 64324987297813) (.fork (leaf 93089501971846011145191444) (leaf 93091568025198314593337380)))) (.fork (.fork (leaf 93091568025198314593337364) (.fork (leaf 93091568007182266614972436) (leaf 93091568025198314593222676))) (.fork (leaf 134702322573477) (.fork (leaf 134702322573461) (leaf 134702859460773)))))) (.fork (.fork (.fork (.fork (leaf 134702859460757) (leaf 131779851142528144019587220)) (.fork (leaf 131781917195880447467733156) (.fork (leaf 131781917195880447467733140) (leaf 131781917177864399489368212)))) (.fork (.fork (leaf 131781917195880447467618452) (.fork (leaf 1499191) (leaf 34638307680279))) (.fork (leaf 65425170161715) (.fork (leaf 65424633258023) (leaf 34638307581975))))) (.fork (.fork (.fork (leaf 65425170161703) (.fork (leaf 65425170161687) (leaf 65424633159703))) (.fork (leaf 93694038668630720082395158) (.fork (leaf 93696104730989123407855654) (leaf 93696104730989123407855638)))) (.fork (.fork (leaf 93696104703966975552176150) (.fork (leaf 93696104730989123407757334) (leaf 93696104730988573316399126))) (.fork (leaf 105015642841239) (.fork (leaf 135802505322675) (leaf 135802505322663)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 132384387839312852956790934) (leaf 132386453901671256282251430)) (.fork (leaf 132386453901671256282251414) (.fork (leaf 132386453874649108426571926) (leaf 132386453901671256282153110)))) (.fork (.fork (leaf 1515577) (.fork (leaf 35737953558581) (leaf 35737953558569))) (.fork (leaf 35737953558553) (.fork (leaf 66524816023607) (leaf 35737953542185))))) (.fork (.fork (.fork (leaf 66524816023605) (.fork (leaf 35737953443865) (leaf 66524816023593))) (.fork (leaf 66524816023577) (.fork (leaf 106115288719541) (leaf 106115288719513)))) (.fork (.fork (leaf 136902151184567) (.fork (leaf 106115288703129) (leaf 136902151184565))) (.fork (leaf 136902151184537) (.fork (leaf 1531963) (leaf 67624059232283)))))) (.fork (.fork (.fork (.fork (leaf 67624193450011) (leaf 67623924949019)) (.fork (leaf 138001394393243) (.fork (leaf 138001528610971) (leaf 1548349)))) (.fork (.fork (leaf 35738221977645) (.fork (leaf 35738221977629) (leaf 68723839311925))) (.fork (leaf 35738221912093) (.fork (leaf 68723839311917) (leaf 68723839311901))))) (.fork (.fork (.fork (leaf 95509714816837451367415836) (.fork (leaf 106115557138605) (leaf 106115557138589))) (.fork (leaf 139101174472885) (.fork (leaf 106115557073053) (leaf 139101174472877)))) (.fork (.fork (leaf 139101174472861) (.fork (leaf 134200063987519584241811612) (leaf 1564735))) (.fork (leaf 35738356211759) (.fork (leaf 35738356211743) (leaf 69823350956087))))))) (.fork (.fork (.fork (.fork (.fork (leaf 35738356146207) (leaf 69823350956079)) (.fork (leaf 96114251522628260181950494) (.fork (leaf 106115691372719) (leaf 106115691372703)))) (.fork (.fork (leaf 140200686117047) (.fork (leaf 106115691307167) (leaf 140200686117039))) (.fork (leaf 140200686117023) (.fork (leaf 134804600693310393056346270) (leaf 64))))) (.fork (.fork (.fork (leaf 192) (.fork (leaf 4362592317) (leaf 4362592313))) (.fork (leaf 4362592289) (.fork (leaf 8657575999) (leaf 4362575905)))) (.fork (.fork (leaf 8657575997) (.fork (leaf 4362543137) (leaf 8657575993))) (.fork (leaf 8657575969) (.fork (leaf 792320313167227029817276104736) (leaf 12953575613)))))) (.fork (.fork (.fork (.fork (leaf 12953575609) (leaf 12953575601)) (.fork (leaf 12953575585) (.fork (leaf 17248559295) (leaf 12953559225)))) (.fork (.fork (leaf 12953559217) (.fork (leaf 12953559201) (leaf 17248559293))) (.fork (leaf 12953526449) (.fork (leaf 12953526433) (leaf 17248559289))))) (.fork (.fork (.fork (leaf 12953460897) (.fork (leaf 17248559281) (leaf 17248559265))) (.fork (leaf 1109271653573455062324326301856) (.fork (leaf 1597507) (leaf 54430456635395)))) (.fork (.fork (leaf 54430590853123) (.fork (leaf 54430859288579) (leaf 54431396159491))) (.fork (leaf 124807791796355) (.fork (leaf 124807926014083) (leaf 124808194449539)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 124808731320451) (leaf 1613893)) (.fork (leaf 55531042021381) (.fork (leaf 97926681079912863791333380) (leaf 97926681115943859833552900)))) (.fork (.fork (leaf 117111747322053) (.fork (leaf 125907840344261) (leaf 112713432342661))) (.fork (leaf 125908377215173) (.fork (leaf 117111478853765) (leaf 125908377247941))))) (.fork (.fork (.fork (leaf 117111747289221) (.fork (leaf 125907840311429) (leaf 136617030286625992909299906))) (.fork (leaf 136617030250594996665729156) (.fork (leaf 136617030286623793684693124) (leaf 136617030286625992707948676)))) (.fork (.fork (leaf 98531217821732469624815622) (.fork (leaf 127008023060679) (leaf 118210990497927))) (.fork (leaf 127007083520135) (.fork (leaf 127008023044231) (leaf 137221566956385805480247430)))))) (.fork (.fork (.fork (.fork (leaf 137221566992417901034094726) (leaf 114912455614661)) (.fork (leaf 128107132035271) (.fork (leaf 128107132035269) (leaf 128107132035209)))) (.fork (.fork (leaf 137826103698209809360273604) (.fork (leaf 137825513366366805143617672) (leaf 137826103698205960868233352))) (.fork (leaf 137826103698209809360273544) (.fork (leaf 137826103698209809360257160) (leaf 99740291233316286277107722))))) (.fork (.fork (.fork (leaf 138430640403999518663131274) (.fork (leaf 114912724033677) (leaf 130306155323533))) (.fork (leaf 130305886822541) (.fork (leaf 139035177109791426989342916) (leaf 139034586759936223286427788)))) (.fork (.fork (leaf 139035177055746581992079500) (.fork (leaf 139035177109791426989342860) (leaf 139035177109789777520525452))) (.fork (leaf 139035177109791426989293708) (.fork (leaf 52232238784583) (leaf 100949364644900102929465414))))))) (.fork (.fork (.fork (.fork (.fork (leaf 100948774286038799349235726) (leaf 100949364581849158054887438)) (.fork (leaf 100949364644900102929465358) (.fork (leaf 100949364644900102929432590) (leaf 100949364644899552838074382)))) (.fork (.fork (leaf 1712209) (.fork (leaf 62127843434513) (leaf 123709085556937))) (.fork (leaf 140244250453817950360633488) (.fork (leaf 140244250521373594172883088) (leaf 140244250521373594172850320))))) (.fork (.fork (.fork (leaf 102158438020456222074355730) (.fork (leaf 140848787191137255437123730) (leaf 140848787191138354948751506))) (.fork (leaf 1744981) (.fork (leaf 64327135043605) (leaf 102762974726248130400632900)))) (.fork (.fork (leaf 102762089264516544363790356) (.fork (leaf 102762974726248130400632852) (leaf 102762974708232082422267924))) (.fork (leaf 102762974726246480931749908) (.fork (leaf 102762974726248130400518164) (leaf 121510330785989)))))) (.fork (.fork (.fork (.fork (leaf 134705007206611) (leaf 121510330785941)) (.fork (leaf 117112149942421) (.fork (leaf 134704470319253) (leaf 134705007206597)))) (.fork (.fork (leaf 121510330671253) (.fork (leaf 134705007206549) (leaf 141453323896930263275028676))) (.fork (leaf 141452438435198677238186132) (.fork (leaf 141453323896930263275028628) (leaf 141453323878914215296663700))))) (.fork (.fork (.fork (leaf 141453323896930263274913940) (.fork (leaf 1761367) (leaf 52232775720983))) (.fork (leaf 65426915254343) (.fork (leaf 103367511432038939215151174) (leaf 103366625961301253300994070)))) (.fork (.fork (leaf 103367511432038939215151126) (.fork (leaf 103367511405016791359471638) (leaf 103367511432038389123694614))) (.fork (leaf 122609976631495) (.fork (leaf 135804653068499) (leaf 122609976631447))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 135804653068487) (leaf 122609976533143)) (.fork (leaf 135804653068439) (.fork (leaf 135804116066455) (leaf 142057860602721072089546950)))) (.fork (.fork (leaf 142056975131983386175389846) (.fork (leaf 142057860602721072089546902) (leaf 142057860575698924233867414))) (.fork (leaf 142057860602721072089448598) (.fork (leaf 1777753) (leaf 66526426882133))))) (.fork (.fork (.fork (leaf 48934106603545) (.fork (leaf 66526426882073) (leaf 66526426865689))) (.fork (leaf 103971162662587912732344344) (.fork (leaf 123709622509781) (leaf 123709622509769)))) (.fork (.fork (leaf 136904298930391) (.fork (leaf 123709622509721) (leaf 123709622493385))) (.fork (leaf 136904298930389) (.fork (leaf 123709622493337) (leaf 136904298930377)))))) (.fork (.fork (.fork (.fork (leaf 123709622395033) (leaf 136904298930329)) (.fork (leaf 138003542139035) (.fork (leaf 138003676356763) (leaf 138003407790235)))) (.fork (.fork (leaf 1810525) (.fork (leaf 105181121531399715726917660) (leaf 123709890928845))) (.fork (leaf 139103322218709) (.fork (leaf 123709890928797) (leaf 139103322218701))))) (.fork (.fork (.fork (leaf 123709890863261) (.fork (leaf 139103322218653) (leaf 121510330736797))) (.fork (leaf 139103053717661) (.fork (leaf 139103053652125) (leaf 143871470688569400049107100)))) (.fork (.fork (leaf 1826911) (.fork (leaf 69825364418639) (leaf 52232641437727))) (.fork (leaf 69825364418591) (.fork (leaf 69825364353055) (leaf 105785658228184424664186910))))))) (.fork (.fork (.fork (.fork (.fork (leaf 140202833862871) (leaf 123710025162911)) (.fork (leaf 140202833862815) (.fork (leaf 144476007398866557538517150) (leaf 144476007394360208863641758)))) (.fork (.fork (leaf 123710025212121) (.fork (leaf 123710025212113) (leaf 145080544100153216969933008))) (.fork (leaf 145079400388508748315492512) (.fork (leaf 145080544100153216969932960) (leaf 145080544100153216701431968))))) (.fork (.fork (.fork (leaf 145080544100152117189804192) (.fork (leaf 98) (leaf 226))) (.fork (leaf 6913040483) (.fork (leaf 7181475939) (leaf 7718346851)))) (.fork (.fork (leaf 6778806339) (.fork (leaf 6778806307) (leaf 7181492323))) (.fork (leaf 7718363235) (.fork (leaf 6913024067) (leaf 6913024035)))))) (.fork (.fork (.fork (.fork (leaf 7718396003) (leaf 7181459523)) (.fork (leaf 7181459491) (.fork (leaf 7718330435) (leaf 7718330403)))) (.fork (.fork (leaf 6644326435) (.fork (leaf 876496006111077417330701516834) (leaf 15504023779))) (.fork (leaf 15772459235) (.fork (leaf 15369789635) (leaf 15369789603))))) (.fork (.fork (.fork (leaf 15504007363) (.fork (leaf 15504007331) (leaf 15772442819))) (.fork (leaf 15772442787) (.fork (leaf 16309313731) (leaf 16309313699)))) (.fork (.fork (leaf 15235309731) (.fork (leaf 1193447346517305449837751713954) (leaf 1876069))) (.fork (leaf 64328745918563) (.fork (leaf 59930162520133) (leaf 59930162520101)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 64328209031237) (leaf 64328209031205)) (.fork (leaf 55531981545509) (.fork (leaf 107598678076773038304034852) (leaf 130307766132963)))) (.fork (.fork (leaf 134705812644067) (.fork (leaf 128108474425541) (leaf 128108474425509))) (.fork (leaf 134706081079523) (.fork (leaf 130307497681093) (leaf 130307497681061))))) (.fork (.fork (.fork (leaf 134705544192197) (.fork (leaf 125909316706469) (leaf 146289027247455171178430628))) (.fork (leaf 1892455) (.fork (leaf 65428391780451) (leaf 61029808365607)))) (.fork (.fork (leaf 65427854876743) (.fork (leaf 65427854876711) (leaf 56631493189671))) (.fork (leaf 108203214782563847118569510) (.fork (leaf 131407277777123) (leaf 135805324288227)))))) (.fork (.fork (.fork (.fork (leaf 128108608643271) (leaf 128108608643239)) (.fork (leaf 135805726941411) (.fork (leaf 131407143526599) (leaf 131407143526567)))) (.fork (.fork (leaf 135805190037703) (.fork (leaf 135805190037671) (leaf 127008828350631))) (.fork (leaf 146893563953245979992965286) (.fork (leaf 1908841) (leaf 66528037642343))))) (.fork (.fork (.fork (leaf 62129454243881) (.fork (leaf 66528037642341) (leaf 62129454227497))) (.fork (leaf 66528037642281) (.fork (leaf 136904835915977) (leaf 136904835899593)))) (.fork (.fork (leaf 147498100659037338362216616) (.fork (leaf 147497805479605312215908520) (leaf 147498100659037338227769512))) (.fork (leaf 1925227) (.fork (leaf 67627280851043) (leaf 67627415068771))))))) (.fork (.fork (.fork (.fork (.fork (leaf 67627146567755) (leaf 67627146567723)) (.fork (leaf 138004616012003) (.fork (leaf 138004750229731) (leaf 138004481728715)))) (.fork (.fork (leaf 138004481728683) (.fork (leaf 1941613) (leaf 68727060930661))) (.fork (leaf 62129722662957) (.fork (leaf 68727060930605) (leaf 110016824868412175078228012))))) (.fork (.fork (.fork (leaf 139104127590605) (.fork (leaf 130307497500845) (leaf 139104127393965))) (.fork (leaf 148707174052606756505026764) (.fork (leaf 148707174052606756505026732) (leaf 148706731317236538923385004)))) (.fork (.fork (leaf 148707174052606756504830124) (.fork (leaf 1957999) (leaf 69826572574823))) (.fork (leaf 62129856897103) (.fork (leaf 62129856897071) (leaf 69826572574799)))))) (.fork (.fork (.fork (.fork (leaf 69826572574767) (leaf 62129856700463)) (.fork (leaf 140203773452463) (.fork (leaf 149311710749391465442230478) (leaf 149311194236051052899713198)))) (.fork (.fork (leaf 1974385) (.fork (leaf 70926084202601) (leaf 70926084153425))) (.fork (leaf 111225898279995991999184976) (.fork (leaf 111225898279995991999184944) (leaf 111225344864161882050265136))))) (.fork (.fork (.fork (leaf 111225898279995991998988336) (.fork (leaf 111225898279995991730552880) (leaf 111225898279994892218925104))) (.fork (leaf 1990771) (.fork (leaf 67627817787491) (leaf 67627952005219)))) (.fork (.fork (leaf 67627683438675) (.fork (leaf 67627683438643) (leaf 138005152948451))) (.fork (leaf 138005287166179) (.fork (leaf 138005018599635) (leaf 2007157))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 68727597867109) (leaf 68727597867093)) (.fork (leaf 68727597867061) (.fork (leaf 66528306045013) (leaf 66528306044981)))) (.fork (.fork (leaf 66528305913909) (.fork (leaf 68727329169461) (leaf 112434676543674628493180980))) (.fork (leaf 139104933028069) (.fork (leaf 139104933028053) (leaf 139104933028021))))) (.fork (.fork (.fork (leaf 136905641205973) (leaf 136905641205941)) (.fork (leaf 136905641074869) (.fork (leaf 139104664461525) (leaf 139104664461493)))) (.fork (.fork (leaf 139104664330421) (.fork (leaf 151125025727869210456785108) (leaf 151125025727869210456785076))) (.fork (leaf 151124878140404171691163828) (.fork (leaf 151125025714356761367576756) (leaf 2023543)))))) (.fork (.fork (.fork (.fork (leaf 69827109511271) (leaf 69827109511255)) (.fork (leaf 69827109511223) (.fork (leaf 66528440279127) (leaf 66528440279095)))) (.fork (.fork (leaf 66528440148023) (.fork (leaf 113039213249465437307715638) (leaf 140204444672231))) (.fork (leaf 140204444672215) (.fork (leaf 140204444672183) (leaf 136905775440087))))) (.fork (.fork (.fork (leaf 136905775440055) (.fork (leaf 136905775308983) (leaf 140204310323415))) (.fork (leaf 140204310192311) (.fork (leaf 135805189939383) (leaf 151729562424653919393988822)))) (.fork (.fork (leaf 151729562424653919393988790) (.fork (leaf 151729341059218685667492022) (leaf 151729562420147570182111414))) (.fork (leaf 2039929) (.fork (leaf 113643749955258445950943320) (leaf 113643749955258445950943288))))))) (.fork (.fork (.fork (.fork (.fork (leaf 113643749955258445950812216) (leaf 113643491687329514818043960)) (.fork (leaf 113643749955258445145505848) (.fork (leaf 113643749955257345633878072) (leaf 152334099125940578825339064)))) (.fork (.fork (leaf 152334099125940578825207992) (.fork (leaf 152334099125940578019901624) (leaf 152334099125939478508273848))) (.fork (leaf 122) (.fork (leaf 250) (leaf 8523849851))))) (.fork (.fork (.fork (leaf 8389615731) (.fork (leaf 8389615723) (leaf 8523833451))) (.fork (leaf 8523833403) (.fork (leaf 8255332459) (leaf 8255332411)))) (.fork (.fork (leaf 8255266875) (.fork (leaf 935920755438411884356153589818) (leaf 17114833147))) (.fork (leaf 1252872095844639916863203786938) (.fork (leaf 2072701) (leaf 68727732084845)))))) (.fork (.fork (.fork (.fork (leaf 68727732084797) (leaf 68727732019293)) (.fork (leaf 68727732019261) (.fork (leaf 68727731888189) (leaf 114852675792886373586534460)))) (.fork (.fork (leaf 139105067245805) (.fork (leaf 139105067245789) (leaf 139105067245757))) (.fork (leaf 139105067180253) (.fork (leaf 139105067049149) (leaf 153543024963568506460930236))))) (.fork (.fork (.fork (leaf 2089087) (.fork (leaf 69827243729007) (leaf 69827243728991))) (.fork (leaf 69827243728959) (.fork (leaf 69827243663455) (leaf 69827243663423)))) (.fork (.fork (leaf 69827243532351) (.fork (leaf 115457138711701987074490430) (leaf 140204578889967))) (.fork (leaf 140204578889951) (.fork (leaf 140204578889919) (leaf 140204578824415)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 140204578824383) (leaf 140204578693311)) (.fork (leaf 154147487882384119948886206) (.fork (leaf 2105473) (leaf 70927023743041)))) (.fork (.fork (leaf 70926889525313) (.fork (leaf 70926621089857) (leaf 141304358969537))) (.fork (leaf 141304358772929) (.fork (leaf 141304224751809) (leaf 141304224555201))))) (.fork (.fork (.fork (leaf 141303956119745) (.fork (leaf 4210947) (leaf 4235779))) (.fork (leaf 4243715) (.fork (leaf 4268551) (leaf 4276483)))) (.fork (.fork (leaf 4301323) (.fork (leaf 4334095) (leaf 4342019))) (.fork (leaf 4366867) (.fork (leaf 4227341) (leaf 4243725)))))) (.fork (.fork (.fork (.fork (leaf 4227345) (leaf 4260113)) (.fork (leaf 4292881) (.fork (leaf 4309265) (leaf 4342033)))) (.fork (.fork (leaf 4227349) (.fork (leaf 4243733) (leaf 4210967))) (.fork (leaf 4260119) (.fork (leaf 4227353) (leaf 4260121))))) (.fork (.fork (.fork (leaf 4276505) (.fork (leaf 4325657) (leaf 4342041))) (.fork (leaf 4210971) (.fork (leaf 4243739) (leaf 4292891)))) (.fork (.fork (leaf 4342043) (.fork (leaf 4210975) (leaf 4260127))) (.fork (leaf 4227365) (.fork (leaf 4243749) (leaf 4210983))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4260135) (leaf 4227369)) (.fork (leaf 4260137) (.fork (leaf 4276521) (leaf 4309289)))) (.fork (.fork (leaf 4210987) (.fork (leaf 4309291) (leaf 4227373))) (.fork (leaf 4243757) (.fork (leaf 4210991) (leaf 4260143))))) (.fork (.fork (.fork (leaf 4210995) (.fork (leaf 4276531) (leaf 4325683))) (.fork (leaf 4227381) (.fork (leaf 4243765) (leaf 4325685)))) (.fork (.fork (leaf 4358453) (.fork (leaf 4210999) (leaf 4260151))) (.fork (leaf 4227389) (.fork (leaf 4243773) (leaf 4211007)))))) (.fork (.fork (.fork (.fork (leaf 4260159) (leaf 4227393)) (.fork (leaf 4260161) (.fork (leaf 4292929) (leaf 4325697)))) (.fork (.fork (leaf 4227397) (.fork (leaf 4243781) (leaf 4211015))) (.fork (leaf 4260167) (.fork (leaf 4211019) (leaf 4292939))))) (.fork (.fork (.fork (leaf 4211023) (.fork (leaf 4260175) (leaf 4211027))) (.fork (leaf 4227413) (.fork (leaf 4243797) (leaf 4342101)))) (.fork (.fork (leaf 4211031) (.fork (leaf 4260183) (leaf 4227417))) (.fork (leaf 4276569) (.fork (leaf 4342105) (leaf 4227421))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4243805) (leaf 4211039)) (.fork (leaf 4260191) (.fork (leaf 4211043) (leaf 4243811)))) (.fork (.fork (leaf 4276579) (.fork (leaf 4309347) (leaf 4358499))) (.fork (leaf 4243813) (.fork (leaf 4309349) (leaf 4211047))))) (.fork (.fork (.fork (leaf 4227437) (.fork (leaf 4243821) (leaf 4227441))) (.fork (leaf 4260209) (.fork (leaf 4292977) (leaf 4309361)))) (.fork (.fork (leaf 4358513) (.fork (leaf 4227445) (leaf 4243829))) (.fork (leaf 4211063) (.fork (leaf 4260215) (leaf 4227449)))))) (.fork (.fork (.fork (.fork (leaf 4260217) (leaf 4276601)) (.fork (leaf 4325753) (.fork (leaf 4358521) (leaf 4211067)))) (.fork (.fork (leaf 4243835) (.fork (leaf 4292987) (leaf 4325755))) (.fork (leaf 4358523) (.fork (leaf 4243837) (leaf 4211071))))) (.fork (.fork (.fork (leaf 4407683) (.fork (leaf 4432411) (leaf 4440451))) (.fork (leaf 4465183) (.fork (leaf 4473219) (leaf 4497955)))) (.fork (.fork (leaf 4505987) (.fork (leaf 4530727) (leaf 4538755))) (.fork (leaf 4563499) (.fork (leaf 4424069) (leaf 4440453))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4473221) (leaf 4407687)) (.fork (leaf 4424073) (.fork (leaf 4473225) (leaf 4505993)))) (.fork (.fork (leaf 4424077) (.fork (leaf 4440461) (leaf 4505997))) (.fork (leaf 4407695) (.fork (leaf 4456847) (leaf 4489615))))) (.fork (.fork (.fork (leaf 4424085) (.fork (leaf 4440469) (leaf 4473237))) (.fork (leaf 4407703) (.fork (leaf 4456855) (leaf 4473239)))) (.fork (.fork (leaf 4424089) (.fork (leaf 4456857) (leaf 4473241))) (.fork (leaf 4522393) (.fork (leaf 4538777) (leaf 4407707)))))) (.fork (.fork (.fork (.fork (leaf 4440475) (leaf 4489627)) (.fork (leaf 4522395) (.fork (leaf 4538779) (leaf 4424093)))) (.fork (.fork (leaf 4440477) (.fork (leaf 4489629) (leaf 4522397))) (.fork (leaf 4538781) (.fork (leaf 4407711) (leaf 4456863))))) (.fork (.fork (.fork (leaf 4489631) (.fork (leaf 4424101) (leaf 4440485))) (.fork (leaf 4473253) (.fork (leaf 4407719) (leaf 4456871)))) (.fork (.fork (leaf 4473255) (.fork (leaf 4407723) (leaf 4489643))) (.fork (leaf 4506027) (.fork (leaf 4424109) (leaf 4440493)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4489645) (leaf 4506029)) (.fork (leaf 4407727) (.fork (leaf 4456879) (leaf 4489647)))) (.fork (.fork (leaf 4489649) (.fork (leaf 4407731) (leaf 4473267))) (.fork (leaf 4424117) (.fork (leaf 4440501) (leaf 4473269))))) (.fork (.fork (.fork (leaf 4407735) (.fork (leaf 4456887) (leaf 4473271))) (.fork (leaf 4424125) (.fork (leaf 4440509) (leaf 4489661)))) (.fork (.fork (leaf 4555197) (.fork (leaf 4407743) (leaf 4456895))) (.fork (leaf 4424129) (.fork (leaf 4456897) (leaf 4489665)))))) (.fork (.fork (.fork (.fork (leaf 4555201) (leaf 4424133)) (.fork (leaf 4440517) (.fork (leaf 4473285) (leaf 4407751)))) (.fork (.fork (leaf 4456903) (.fork (leaf 4473287) (leaf 4424137))) (.fork (leaf 4456905) (.fork (leaf 4473289) (leaf 4506057))))) (.fork (.fork (.fork (leaf 4407755) (.fork (leaf 4489675) (leaf 4506059))) (.fork (leaf 4424141) (.fork (leaf 4440525) (leaf 4489677)))) (.fork (.fork (leaf 4424145) (.fork (leaf 4489681) (leaf 4506065))) (.fork (leaf 4407763) (.fork (leaf 4473299) (leaf 4522451))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4424149) (leaf 4440533)) (.fork (leaf 4473301) (.fork (leaf 4407767) (leaf 4456919)))) (.fork (.fork (leaf 4473303) (.fork (leaf 4424157) (leaf 4440541))) (.fork (leaf 4489693) (.fork (leaf 4522461) (leaf 4538845))))) (.fork (.fork (.fork (leaf 4407775) (.fork (leaf 4456927) (leaf 4489695))) (.fork (leaf 4424161) (.fork (leaf 4456929) (leaf 4489697)))) (.fork (.fork (leaf 4522465) (.fork (leaf 4538849) (leaf 4407779))) (.fork (leaf 4440547) (.fork (leaf 4473315) (leaf 4506083)))))) (.fork (.fork (.fork (.fork (leaf 4555235) (leaf 4440549)) (.fork (leaf 4407783) (.fork (leaf 4424169) (leaf 4473321)))) (.fork (.fork (leaf 4506089) (.fork (leaf 4424173) (leaf 4440557))) (.fork (leaf 4489709) (.fork (leaf 4506093) (leaf 4407791))))) (.fork (.fork (.fork (leaf 4456943) (.fork (leaf 4489711) (leaf 4424181))) (.fork (leaf 4440565) (.fork (leaf 4473333) (leaf 4407799)))) (.fork (.fork (leaf 4456951) (.fork (leaf 4473335) (leaf 4424185))) (.fork (leaf 4456953) (.fork (leaf 4473337) (leaf 4522489)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4555257) (leaf 4407803)) (.fork (leaf 4440571) (.fork (leaf 4489723) (leaf 4522491)))) (.fork (.fork (leaf 4555259) (.fork (leaf 4424189) (leaf 4440573))) (.fork (leaf 4489725) (.fork (leaf 4555261) (leaf 4407807))))) (.fork (.fork (.fork (leaf 4456959) (.fork (leaf 4489727) (leaf 1204235))) (.fork (leaf 1138707) (.fork (leaf 10200743947) (leaf 10201686040)))) (.fork (.fork (leaf 286731) (.fork (leaf 1335307) (leaf 1138723))) (.fork (leaf 1335435) (.fork (leaf 11543085067) (leaf 11543863340)))))) (.fork (.fork (.fork (.fork (leaf 11677319179) (leaf 11678081070)) (.fork (leaf 12080021515) (.fork (leaf 12080734260) (leaf 12214255627)))) (.fork (.fork (leaf 12214951990) (.fork (leaf 483339) (leaf 1531915))) (.fork (leaf 1138747) (.fork (leaf 1532043) (leaf 548875))))) (.fork (.fork (.fork (leaf 1597451) (.fork (leaf 1138755) (leaf 1597579))) (.fork (leaf 13422362635) (.fork (leaf 13422911560) (leaf 13690830859)))) (.fork (.fork (leaf 13691347020) (.fork (leaf 14227767307) (leaf 14228217940))) (.fork (leaf 14362001419) (.fork (leaf 14362435670) (leaf 1794059))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1794187) (leaf 15033171979)) (.fork (leaf 15033524320) (.fork (leaf 876555) (leaf 1925131)))) (.fork (.fork (leaf 1138795) (.fork (leaf 1925259) (leaf 942091))) (.fork (leaf 1990667) (.fork (leaf 1138803) (leaf 1990795))))) (.fork (.fork (.fork (leaf 10200743955) (.fork (leaf 10201751576) (leaf 286739))) (.fork (leaf 1335315) (.fork (leaf 1204259) (leaf 1335443)))) (.fork (.fork (leaf 11543085075) (.fork (leaf 11677319187) (leaf 12080021523))) (.fork (leaf 12080799796) (.fork (leaf 12214255635) (leaf 12215017526)))))) (.fork (.fork (.fork (.fork (leaf 483347) (leaf 1531923)) (.fork (leaf 1204283) (.fork (leaf 1532051) (leaf 548883)))) (.fork (.fork (leaf 1597459) (.fork (leaf 1204291) (leaf 1597587))) (.fork (leaf 13422362643) (.fork (leaf 13422977096) (leaf 13690830867))))) (.fork (.fork (.fork (leaf 13691412556) (.fork (leaf 14227767315) (leaf 14228283476))) (.fork (leaf 14362001427) (.fork (leaf 14362501206) (leaf 1794067)))) (.fork (.fork (leaf 1794195) (.fork (leaf 15033171987) (leaf 15033589856))) (.fork (leaf 876563) (.fork (leaf 1925139) (leaf 1204331)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1925267) (leaf 942099)) (.fork (leaf 1990675) (.fork (leaf 1204339) (leaf 1990803)))) (.fork (.fork (leaf 10200834072) (.fork (leaf 10939990040) (leaf 98966247473176))) (.fork (leaf 100065759117336) (.fork (leaf 10201030680) (leaf 12550602776))))) (.fork (.fork (.fork (leaf 10201096216) (.fork (leaf 13087473688) (leaf 109961363914776))) (.fork (leaf 112160387203096) (.fork (leaf 14698086424) (leaf 123155503644696)))) (.fork (.fork (leaf 10201423896) (.fork (leaf 15771828248) (leaf 10201489432))) (.fork (leaf 16308699160) (.fork (leaf 11543085091) (leaf 11544059948)))))) (.fork (.fork (.fork (.fork (leaf 11677319203) (leaf 11678277678)) (.fork (leaf 12080021539) (.fork (leaf 12080930868) (leaf 12214255651)))) (.fork (.fork (leaf 12215148598) (.fork (leaf 483363) (leaf 1531939))) (.fork (leaf 1335355) (.fork (leaf 1532067) (leaf 1597475))))) (.fork (.fork (.fork (leaf 1335363) (.fork (leaf 13422362659) (leaf 13423108168))) (.fork (leaf 13690830883) (.fork (leaf 13691543628) (leaf 14227767331)))) (.fork (.fork (leaf 14362001443) (.fork (leaf 14362632278) (leaf 1794083))) (.fork (leaf 1794211) (.fork (leaf 15033172003) (leaf 15033720928))))))) (.fork (.fork (.fork (.fork (.fork (leaf 876579) (leaf 1925155)) (.fork (leaf 1335403) (.fork (leaf 1925283) (leaf 942115)))) (.fork (.fork (leaf 1990691) (.fork (leaf 1335411) (leaf 1990819))) (.fork (leaf 12550766636) (.fork (leaf 11543273516) (leaf 13087637548))))) (.fork (.fork (.fork (leaf 109962706092076) (.fork (leaf 112161729380396) (leaf 116559775957036))) (.fork (leaf 117659287601196) (.fork (leaf 123156845821996) (leaf 15771992108)))) (.fork (.fork (leaf 11543666732) (.fork (leaf 11677425710) (leaf 12550783022))) (.fork (leaf 11677491246) (.fork (leaf 13087653934) (leaf 109962840309806)))))) (.fork (.fork (.fork (.fork (leaf 112161863598126) (leaf 116559910174766)) (.fork (leaf 117659421818926) (.fork (leaf 123156980039726) (leaf 11677818926)))) (.fork (.fork (leaf 15772008494) (.fork (leaf 11677884462) (leaf 100067638165556))) (.fork (leaf 12080078900) (.fork (leaf 12080144436) (leaf 13087703092))))) (.fork (.fork (.fork (leaf 109963242962996) (.fork (leaf 112162266251316) (leaf 116560312827956))) (.fork (leaf 117659824472116) (.fork (leaf 123157382692916) (leaf 12080472116)))) (.fork (.fork (leaf 15772057652) (.fork (leaf 12080537652) (leaf 12214296630))) (.fork (leaf 12214362166) (.fork (leaf 13087719478) (leaf 109963377180726))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 112162400469046) (leaf 116560447045686)) (.fork (leaf 117659958689846) (.fork (leaf 123157516910646) (leaf 12214689846)))) (.fork (.fork (leaf 15772074038) (.fork (leaf 12214755382) (leaf 548923))) (.fork (leaf 1597499) (.fork (leaf 1531971) (leaf 1597627))))) (.fork (.fork (.fork (leaf 13422362683) (.fork (leaf 13423304776) (leaf 13690830907))) (.fork (leaf 13691740236) (.fork (leaf 14227767355) (leaf 14228611156)))) (.fork (.fork (leaf 14362001467) (.fork (leaf 1794107) (leaf 15033172027))) (.fork (leaf 15033917536) (.fork (leaf 876603) (leaf 1925179)))))) (.fork (.fork (.fork (.fork (leaf 1532011) (leaf 1925307)) (.fork (leaf 942139) (.fork (leaf 1990715) (leaf 1532019)))) (.fork (.fork (leaf 1990843) (.fork (leaf 13422362691) (leaf 13423370312))) (.fork (leaf 13690830915) (.fork (leaf 13691805772) (leaf 14227767363))))) (.fork (.fork (.fork (leaf 14362001475) (.fork (leaf 1794115) (leaf 1794243))) (.fork (leaf 15033172035) (.fork (leaf 876611) (leaf 1925187)))) (.fork (.fork (leaf 1597547) (.fork (leaf 1925315) (leaf 942147))) (.fork (leaf 1990723) (.fork (leaf 1597555) (leaf 1990851))))))) (.fork (.fork (.fork (.fork (.fork (leaf 112163608428616) (leaf 116561655005256)) (.fork (leaf 117661166649416) (.fork (leaf 14698479688) (leaf 123158724870216)))) (.fork (.fork (leaf 13422649416) (.fork (leaf 15772221512) (leaf 13422714952))) (.fork (leaf 16309092424) (.fork (leaf 116561923440716) (leaf 117661435084876))))) (.fork (.fork (.fork (leaf 14698512460) (.fork (leaf 123158993305676) (leaf 13691084876))) (.fork (leaf 15772254284) (.fork (leaf 13691150412) (leaf 16309125196)))) (.fork (.fork (leaf 117661971955796) (.fork (leaf 14698578004) (leaf 123159530176596))) (.fork (leaf 14227955796) (.fork (leaf 14228021332) (leaf 123159664394326)))))) (.fork (.fork (.fork (.fork (leaf 14362173526) (leaf 14362239062)) (.fork (leaf 15034179680) (.fork (leaf 1794155) (leaf 1925339)))) (.fork (.fork (leaf 1794163) (.fork (leaf 1990875) (leaf 15033262176))) (.fork (leaf 15033327712) (.fork (leaf 1990763) (leaf 1925235))))) (.fork (.fork (.fork (leaf 97) (.fork (leaf 469803011) (leaf 10939834499))) (.fork (leaf 9866141827) (.fork (leaf 13087367299) (leaf 13087563907)))) (.fork (.fork (leaf 11545476112387) (.fork (leaf 37935634227203) (leaf 91818415939715))) (.fork (leaf 118482109776551452888604806) (.fork (leaf 118482109776551452888604804) (leaf 43432789794823)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 47830836371463) (leaf 47832447049751)) (.fork (leaf 84628054144109948558278664) (.fork (leaf 12550660251) (leaf 106113677910169)))) (.fork (.fork (leaf 106113677893785) (.fork (leaf 62126769446957) (leaf 33538661834773))) (.fork (leaf 134702859460787) (.fork (leaf 134702322458773) (leaf 35737953542169))))) (.fork (.fork (.fork (leaf 8657575985) (.fork (leaf 1630279) (leaf 56630687948871))) (.fork (leaf 61029271330831) (.fork (leaf 103972048137830297584173128) (leaf 103972048137830297584074776)))) (.fork (.fork (leaf 136903762043081) (.fork (leaf 136903762026697) (leaf 136903761928345))) (.fork (leaf 68725718556701) (.fork (leaf 16309379299) (leaf 57731139264549)))))) (.fork (.fork (.fork (.fork (leaf 62129856946281) (leaf 62129856913489)) (.fork (leaf 62129722695761) (.fork (leaf 138005018599603) (leaf 64328208916533)))) (.fork (.fork (leaf 112434676557187077582389332) (.fork (leaf 112434676557187077582389300) (leaf 112434528969722038816768052))) (.fork (leaf 69826975162455) (.fork (leaf 69826975162423) (leaf 69826975031351))))) (.fork (.fork (.fork (leaf 65427854778423) (.fork (leaf 113039213253971786519593046) (leaf 113039213253971786519593014))) (.fork (leaf 136905775554793) (.fork (leaf 152334099125940578825339096) (leaf 8389615675)))) (.fork (.fork (leaf 16980599019) (.fork (leaf 17114816747) (leaf 17114816699))) (.fork (leaf 16846315739) (.fork (leaf 16846315707) (leaf 16846250203))))))) (.fork (.fork (.fork (.fork (.fork (leaf 16846250171) (leaf 4325659)) (.fork (leaf 4292907) (.fork (leaf 4276565) (leaf 4325721)))) (.fork (.fork (leaf 4227453) (.fork (leaf 4292989) (leaf 4260223))) (.fork (leaf 4473317) (.fork (leaf 16643981323) (leaf 16644137080))))) (.fork (.fork (.fork (leaf 11543928876) (.fork (leaf 11678146606) (leaf 16643981331))) (.fork (leaf 16644202616) (.fork (leaf 136349643374616) (leaf 14228414548)))) (.fork (.fork (leaf 16643981347) (.fork (leaf 16644333688) (leaf 11543601196))) (.fork (leaf 136350985551916) (.fork (leaf 16308879406) (leaf 136351119769646)))))) (.fork (.fork (.fork (.fork (leaf 12550832180) (leaf 136351522422836)) (.fork (leaf 12550848566) (.fork (leaf 16308944950) (leaf 136351656640566)))) (.fork (.fork (leaf 16643981371) (.fork (leaf 16644530296) (leaf 15033983072))) (.fork (leaf 16643981379) (.fork (leaf 16644595832) (leaf 136352864600136))))) (.fork (.fork (.fork (leaf 136353133035596) (.fork (leaf 136353669906516) (leaf 15772336214))) (.fork (leaf 136353804124246) (.fork (leaf 16644792440) (leaf 15772418144)))) (.fork (.fork (leaf 16309289056) (.fork (leaf 136354475212896) (leaf 16643981419))) (.fork (leaf 16644923512) (.fork (leaf 16643981427) (leaf 16644989048))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem bankLink {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) bank :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.pinC 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 8] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [2, 4] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 8] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [2, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [2, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 8] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [8, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [16, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 4] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [1, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [2, 4] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 16] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [2, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [8, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [8, 32] (by decide))), ⟨(sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))), (sz.lift (by decide) (m.sepC 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 17] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 3, 5] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 17, 33] (by decide))), (sz.lift (by decide) (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 2 (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 34] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 10] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 34] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 18] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 34] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 18, 34] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))), ⟨(sz.lift (by decide) (m.sepC 3 (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 7, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 7, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [7, 11, 19] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 3 1 [2, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 11, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))), ⟨(sz.lift (by decide) (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))), (sz.lift (by decide) (m.sepC 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 36] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 20] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 36] (by decide))), (sz.lift (by decide) (m.sepC 5 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 21] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 13, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [1, 13, 21] (by decide))), (sz.lift (by decide) (m.upC 5 1 [1, 13, 37] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [1, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [13, 21, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))), (sz.lift (by decide) (m.sepC 6 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 22] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 2, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 0 [7, 14, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 14, 38] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 22, 38] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [14, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [2, 14, 22] (by decide))), (sz.lift (by decide) (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.sepC 8 (by decide))), (sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 24] (by decide))), (sz.lift (by decide) (m.upC 8 0 [12, 0, 40] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 40] (by decide))), ⟨(sz.lift (by decide) (m.sepC 9 (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 41] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 1, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 0 [13, 25, 41] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 1] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 13, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 25] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 1, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 1 [11, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [13, 1, 25] (by decide))), (sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))), ⟨(sz.lift (by decide) (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))), (sz.lift (by decide) (m.sepC 10 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 2] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 26] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 2, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 0 [11, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [14, 2, 26] (by decide))), (sz.lift (by decide) (m.upC 10 0 [2, 26, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 26] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 26, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 1 [14, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [2, 26, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.sepC 11 (by decide))), (sz.lift (by decide) (m.upC 11 0 [10, 9, 3] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 11 0 [10, 9, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 11 1 [10, 9, 3] (by decide))), (sz.lift (by decide) (m.upC 11 1 [10, 3, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 11 1 [9, 3, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pinC 12 0 (by decide))), ⟨(sz.lift (by decide) (m.pinC 12 1 (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [13, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [13, 4] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [14, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [14, 4] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 28] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [8, 4] (by decide))), (sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide))), ⟨(sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 1 [13, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [8, 44] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [4, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [28, 44] (by decide))), (sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 13 (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 5] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 29] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 29] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 5, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 29, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 29] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 5, 29] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 5, 45] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 29, 45] (by decide))), (sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 14 (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [15, 12, 10] (by decide))), (sz.lift (by decide) (m.upC 14 0 [15, 12, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 0 [15, 12, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 30] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 30] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 30, 46] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 6] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 30] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 6, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 30, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.sepC 15 (by decide))), (sz.lift (by decide) (m.upC 15 0 [14, 11, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 15 0 [14, 7, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 0 [13, 11, 31] (by decide))), (sz.lift (by decide) (m.upC 15 0 [13, 7, 31] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 15 0 [11, 7, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [14, 31, 47] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [13, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [11, 31, 47] (by decide))), (sz.lift (by decide) (m.sepC 16 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 16 0 [24, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide))), (sz.lift (by decide) (m.sepC 17 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 1] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 21, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 1, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [21, 25, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [21, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 17 1 [21, 25, 1] (by decide))), (sz.lift (by decide) (m.upC 17 1 [21, 25, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [21, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [25, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.sepC 18 (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 26, 2] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [22, 26, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [22, 26, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [22, 2, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 1 [26, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 19 0 [18, 17, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 19 0 [18, 17, 51] (by decide))), (sz.lift (by decide) (m.upC 19 0 [18, 3, 51] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 20 (by decide))), ⟨(sz.lift (by decide) (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))), ⟨(sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.sepC 21 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 21 0 [20, 17, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 0 [20, 17, 53] (by decide))), (sz.lift (by decide) (m.upC 21 0 [20, 29, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 21 0 [17, 29, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 0 [17, 5, 53] (by decide))), (sz.lift (by decide) (m.upC 21 0 [29, 5, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.upC 21 1 [20, 29, 5] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 21 1 [20, 29, 53] (by decide))), (sz.lift (by decide) (m.upC 21 1 [29, 5, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 22 (by decide))), ⟨(sz.lift (by decide) (m.upC 22 0 [18, 30, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 1 [23, 18, 6] (by decide))), (sz.lift (by decide) (m.upC 22 1 [23, 18, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 22 1 [30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.sepC 23 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 0 [22, 31, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 0 [19, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 0 [31, 7, 55] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 23 1 [22, 21, 31] (by decide))), ⟨(sz.lift (by decide) (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))), (sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 25 0 [24, 29, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 0 [24, 17, 9] (by decide))), (sz.lift (by decide) (m.upC 25 0 [29, 9, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 25 0 [17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 25 1 [24, 17, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 1 [24, 9, 57] (by decide))), (sz.lift (by decide) (m.upC 25 1 [29, 17, 57] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 25 1 [29, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.sepC 26 (by decide))), (sz.lift (by decide) (m.upC 26 0 [24, 30, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 26 0 [24, 30, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [24, 18, 58] (by decide))), (sz.lift (by decide) (m.upC 26 0 [30, 18, 10] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 26 0 [30, 18, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [30, 10, 58] (by decide))), (sz.lift (by decide) (m.upC 26 0 [18, 10, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 26 1 [24, 30, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 1 [24, 30, 58] (by decide))), (sz.lift (by decide) (m.upC 26 1 [30, 18, 58] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 27 (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [26, 25, 31] (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 31, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 0 [25, 31, 19] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 11] (by decide))), (sz.lift (by decide) (m.upC 27 0 [31, 19, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [31, 11, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [26, 25, 31] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 31, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 1 [25, 31, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [31, 11, 59] (by decide))), ⟨(sz.lift (by decide) (m.sepC 28 (by decide))), (sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [24, 12, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide))), (sz.lift (by decide) (m.sepC 29 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 61] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 13, 61] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 13, 61] (by decide))), ⟨(sz.lift (by decide) (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))), (sz.lift (by decide) (m.sepC 30 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide))), ⟨(sz.lift (by decide) (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))), (sz.lift (by decide) (m.pinC 31 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pinC 31 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [30, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [29, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [15, 63] (by decide))), ⟨(sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [30, 27] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [30, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [29, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [29, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 63] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))), ⟨(sz.lift (by decide) (m.sepC 32 (by decide))), (sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [36, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [40, 48, 0] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [36, 48, 0] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 32 1 [40, 48, 0] (by decide))), (sz.lift (by decide) (m.sepC 33 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [41, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 49] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 37, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [35, 41, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 41, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [37, 41, 49] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 33 1 [37, 41, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [37, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 50] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 42, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [35, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [42, 50, 2] (by decide))), (sz.lift (by decide) (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))), (sz.lift (by decide) (m.upC 35 1 [34, 33, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 35 1 [34, 39, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 1 [33, 39, 51] (by decide))), (sz.lift (by decide) (m.upC 35 1 [39, 51, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 1 [39, 33, 5] (by decide))), (sz.lift (by decide) (m.upC 37 1 [39, 53, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 37 1 [33, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 0 [39, 34, 46] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 39 (by decide))), ⟨(sz.lift (by decide) (m.upC 39 0 [38, 55, 7] (by decide))), (sz.lift (by decide) (m.upC 39 1 [37, 35, 47] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))), ⟨(sz.lift (by decide) (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))), (sz.lift (by decide) (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))), ⟨(sz.lift (by decide) (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))), (sz.lift (by decide) (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 41 (by decide))), ⟨(sz.lift (by decide) (m.upC 41 0 [33, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.upC 41 1 [40, 45, 33] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 41 1 [40, 45, 57] (by decide))), (sz.lift (by decide) (m.upC 41 1 [40, 45, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 41 1 [40, 33, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 1 [40, 57, 9] (by decide))), (sz.lift (by decide) (m.upC 41 1 [45, 33, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 41 1 [45, 33, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 1 [45, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.sepC 42 (by decide))), (sz.lift (by decide) (m.upC 42 0 [43, 46, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 42 0 [43, 34, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 42 1 [40, 46, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 1 [40, 46, 58] (by decide))), (sz.lift (by decide) (m.upC 42 1 [40, 46, 10] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 42 1 [46, 34, 58] (by decide))), (sz.lift (by decide) (m.upC 42 1 [46, 34, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 42 1 [46, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 1 [34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.sepC 43 (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 41, 59] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 43 0 [42, 41, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [42, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 43 0 [41, 59, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 41, 47] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 47, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 1 [42, 47, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 47, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 47, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [41, 47, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [41, 47, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [47, 35, 59] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 43 1 [47, 35, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [47, 59, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [36, 60, 12] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 45 (by decide))), ⟨(sz.lift (by decide) (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 41, 37] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 45 1 [47, 41, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [47, 41, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 37, 61] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 45 1 [47, 37, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [47, 61, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [41, 37, 13] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 45 1 [41, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [37, 61, 13] (by decide))), (sz.lift (by decide) (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 46 (by decide))), ⟨(sz.lift (by decide) (m.upC 46 0 [42, 38, 62] (by decide))), (sz.lift (by decide) (m.upC 46 0 [42, 38, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 46 0 [42, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 0 [38, 62, 14] (by decide))), (sz.lift (by decide) (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 46 1 [47, 42, 62] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 42, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 46 1 [47, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))), (sz.lift (by decide) (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 47 1 [46, 45, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 47 1 [46, 45, 39] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.pinC 48 0 (by decide))), (sz.lift (by decide) (m.pinC 48 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 52] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 56] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [49, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 52] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [50, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [50, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 16] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [52, 56] (by decide))), (sz.lift (by decide) (m.upC 48 0 [52, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [52, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [56, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [32, 16] (by decide))), ⟨(sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [49, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 16] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [50, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [50, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [52, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [52, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [56, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [56, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [32, 16] (by decide))), ⟨(sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))), (sz.lift (by decide) (m.sepC 49 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 33] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 17] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 33] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide))), ⟨(sz.lift (by decide) (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 33] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 33] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 17] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 33, 17] (by decide))), (sz.lift (by decide) (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 50 (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 58] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 54] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 58] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 34] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 34] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 54, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 34, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))), ⟨(sz.lift (by decide) (m.sepC 51 (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 55, 59] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 59] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 55, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [55, 59, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [50, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 59, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))), ⟨(sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))), (sz.lift (by decide) (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 52 (by decide))), ⟨(sz.lift (by decide) (m.upC 52 0 [53, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 0 [54, 48, 60] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 52 0 [48, 60, 36] (by decide))), (sz.lift (by decide) (m.upC 52 0 [48, 60, 20] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 52 1 [53, 48, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 1 [48, 60, 36] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 20] (by decide))), ⟨(sz.lift (by decide) (m.sepC 53 (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 49, 61] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [55, 61, 21] (by decide))), (sz.lift (by decide) (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 53 1 [49, 61, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [49, 37, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [61, 37, 21] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))), ⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))), (sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.sepC 54 (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 50, 62] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 22] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 62, 38] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 54 0 [55, 62, 22] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 38, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 54 1 [50, 62, 22] (by decide))), ⟨(sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))), (sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 55 (by decide))), ⟨(sz.lift (by decide) (m.upC 55 0 [54, 51, 63] (by decide))), (sz.lift (by decide) (m.upC 55 0 [51, 63, 39] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 56 (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 40] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 24] (by decide))), (sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 40] (by decide))), (sz.lift (by decide) (m.sepC 57 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 49] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 61, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 49, 41] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 49, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 0 [59, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [61, 41, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 41] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 25] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 41] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 49, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [59, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [61, 49, 41] (by decide))), (sz.lift (by decide) (m.upC 57 1 [61, 49, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 1 [61, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))), (sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))), (sz.lift (by decide) (m.sepC 58 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 50] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 62, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 50, 42] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 50, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 0 [59, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 50, 42] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [62, 50, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [62, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [50, 42, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 59 (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pinC 60 0 (by decide))), ⟨(sz.lift (by decide) (m.pinC 60 1 (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 62] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 60 0 [61, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [61, 52] (by decide))), (sz.lift (by decide) (m.upC 60 0 [62, 52] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [62, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [56, 52] (by decide))), (sz.lift (by decide) (m.upC 60 0 [56, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 0 [52, 28] (by decide))), ⟨(sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 62] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide))), ⟨(sz.lift (by decide) (m.sepC 61 (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 57, 53] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 29] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 53, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 45, 29] (by decide))), (sz.lift (by decide) (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 45] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 57, 29] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 53, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 45, 29] (by decide))), (sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 62 (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 54] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 46] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 54, 46] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 54, 30] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 46, 30] (by decide))), ⟨(sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 58, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 30] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 54, 46] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 62 1 [60, 54, 30] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 46, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))), ⟨(sz.lift (by decide) (m.sepC 63 (by decide))), (sz.lift (by decide) (m.upC 63 0 [62, 55, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 63 0 [61, 55, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 0 [59, 55, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [62, 59, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 63 1 [62, 47, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [61, 59, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [61, 47, 31] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 63 1 [59, 47, 31] (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 0 (by decide))), (sz.lift (by decide) (m.conC 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 0 0 1 (by decide))), ⟨(sz.lift (by decide) (m.conC 1 (by decide))), (sz.lift (by decide) (m.bitC 0 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 2 (by decide))), ⟨(sz.lift (by decide) (m.conC 3 (by decide))), (sz.lift (by decide) (m.bitC 0 0 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.conC 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 0 0 (by decide))), (sz.lift (by decide) (m.bitC 5 0 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 7 0 0 (by decide))), (sz.lift (by decide) (m.bitC 7 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 7 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 0 3 (by decide))), (sz.lift (by decide) (m.bitC 7 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 9 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 0 1 (by decide))), (sz.lift (by decide) (m.bitC 10 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 10 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 0 (by decide))), (sz.lift (by decide) (m.bitC 11 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 11 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 3 (by decide))), (sz.lift (by decide) (m.bitC 11 0 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 12 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 1 (by decide))), (sz.lift (by decide) (m.bitC 12 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 12 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 0 0 (by decide))), (sz.lift (by decide) (m.bitC 14 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 17 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 0 1 (by decide))), (sz.lift (by decide) (m.bitC 18 0 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 18 0 1 (by decide))), (sz.lift (by decide) (m.bitC 19 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 19 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 2 (by decide))), (sz.lift (by decide) (m.bitC 19 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 20 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 0 3 (by decide))), (sz.lift (by decide) (m.bitC 21 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 21 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 0 0 (by decide))), (sz.lift (by decide) (m.bitC 22 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 24 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 0 2 (by decide))), (sz.lift (by decide) (m.bitC 24 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 25 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 0 1 (by decide))), (sz.lift (by decide) (m.bitC 25 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 25 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 0 0 (by decide))), (sz.lift (by decide) (m.bitC 26 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 29 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 29 0 1 (by decide))), (sz.lift (by decide) (m.bitC 30 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 30 0 1 (by decide))), (sz.lift (by decide) (m.bitC 31 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 2 (by decide))), (sz.lift (by decide) (m.bitC 31 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 33 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 0 1 (by decide))), (sz.lift (by decide) (m.bitC 34 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 34 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 0 0 (by decide))), (sz.lift (by decide) (m.bitC 36 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 38 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 0 1 (by decide))), (sz.lift (by decide) (m.bitC 40 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 41 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 0 1 (by decide))), (sz.lift (by decide) (m.bitC 41 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 42 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 0 1 (by decide))), (sz.lift (by decide) (m.bitC 43 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 43 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 43 0 4 (by decide))), (sz.lift (by decide) (m.bitC 45 0 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 45 0 1 (by decide))), (sz.lift (by decide) (m.bitC 46 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 46 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 0 (by decide))), (sz.lift (by decide) (m.bitC 48 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 3 (by decide))), (sz.lift (by decide) (m.bitC 48 0 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 49 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 49 0 3 (by decide))), (sz.lift (by decide) (m.bitC 50 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 53 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 0 1 (by decide))), (sz.lift (by decide) (m.bitC 55 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 55 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 0 2 (by decide))), (sz.lift (by decide) (m.bitC 55 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 55 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 0 0 (by decide))), (sz.lift (by decide) (m.bitC 57 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 58 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 58 0 1 (by decide))), (sz.lift (by decide) (m.bitC 59 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 59 0 1 (by decide))), (sz.lift (by decide) (m.bitC 59 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 4 (by decide))), (sz.lift (by decide) (m.bitC 60 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 60 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 2 (by decide))), (sz.lift (by decide) (m.bitC 60 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 60 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 0 1 (by decide))), (sz.lift (by decide) (m.bitC 62 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 0 1 0 (by decide))), ⟨(sz.lift (by decide) (m.conC 6 (by decide))), (sz.lift (by decide) (m.bitC 0 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.conC 7 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 2 (by decide))), (sz.lift (by decide) (m.conC 8 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 0 1 3 (by decide))), ⟨(sz.lift (by decide) (m.conC 9 (by decide))), (sz.lift (by decide) (m.bitC 0 1 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.conC 10 (by decide))), ⟨(sz.lift (by decide) (m.bitC 1 1 0 (by decide))), (sz.lift (by decide) (m.bitC 1 1 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 1 1 2 (by decide))), (sz.lift (by decide) (m.bitC 2 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 3 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 3 1 2 (by decide))), (sz.lift (by decide) (m.bitC 3 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 5 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 1 1 (by decide))), (sz.lift (by decide) (m.bitC 5 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 6 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 6 1 1 (by decide))), (sz.lift (by decide) (m.bitC 6 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 9 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 1 1 (by decide))), (sz.lift (by decide) (m.bitC 9 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 10 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 1 1 (by decide))), (sz.lift (by decide) (m.bitC 10 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 11 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 1 (by decide))), (sz.lift (by decide) (m.bitC 11 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 11 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 4 (by decide))), (sz.lift (by decide) (m.bitC 12 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 12 1 1 (by decide))), (sz.lift (by decide) (m.bitC 12 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 4 (by decide))), (sz.lift (by decide) (m.bitC 13 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 13 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 1 2 (by decide))), (sz.lift (by decide) (m.bitC 13 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 13 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 1 0 (by decide))), (sz.lift (by decide) (m.bitC 14 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 14 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 1 0 (by decide))), (sz.lift (by decide) (m.bitC 17 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 17 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 1 0 (by decide))), (sz.lift (by decide) (m.bitC 18 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 18 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 1 0 (by decide))), (sz.lift (by decide) (m.bitC 20 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 20 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 1 0 (by decide))), (sz.lift (by decide) (m.bitC 21 1 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 21 1 2 (by decide))), (sz.lift (by decide) (m.bitC 21 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 22 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 1 1 (by decide))), (sz.lift (by decide) (m.bitC 22 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 23 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 1 0 (by decide))), (sz.lift (by decide) (m.bitC 24 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 25 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 1 1 (by decide))), (sz.lift (by decide) (m.bitC 25 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 26 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 1 1 (by decide))), (sz.lift (by decide) (m.bitC 26 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 29 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 29 1 1 (by decide))), (sz.lift (by decide) (m.bitC 29 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 29 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 30 1 0 (by decide))), (sz.lift (by decide) (m.bitC 30 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 31 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 1 (by decide))), (sz.lift (by decide) (m.bitC 31 1 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 31 1 4 (by decide))), (sz.lift (by decide) (m.bitC 33 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 33 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 1 2 (by decide))), (sz.lift (by decide) (m.bitC 34 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 34 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 34 1 2 (by decide))), (sz.lift (by decide) (m.bitC 35 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 35 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 2 (by decide))), (sz.lift (by decide) (m.bitC 35 1 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 36 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 1 2 (by decide))), (sz.lift (by decide) (m.bitC 36 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 37 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 1 1 (by decide))), (sz.lift (by decide) (m.bitC 37 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 39 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 39 1 2 (by decide))), (sz.lift (by decide) (m.bitC 39 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 40 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 1 2 (by decide))), (sz.lift (by decide) (m.bitC 40 1 3 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 41 1 0 (by decide))), (sz.lift (by decide) (m.bitC 41 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 41 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 1 0 (by decide))), (sz.lift (by decide) (m.bitC 42 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 42 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 1 0 (by decide))), (sz.lift (by decide) (m.bitC 45 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 45 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 1 3 (by decide))), (sz.lift (by decide) (m.bitC 45 1 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 46 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 46 1 1 (by decide))), (sz.lift (by decide) (m.bitC 46 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 47 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 1 1 (by decide))), (sz.lift (by decide) (m.bitC 47 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 47 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 1 4 (by decide))), (sz.lift (by decide) (m.bitC 48 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 48 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 2 (by decide))), (sz.lift (by decide) (m.bitC 48 1 3 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 48 1 4 (by decide))), (sz.lift (by decide) (m.bitC 49 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 50 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 51 1 0 (by decide))), (sz.lift (by decide) (m.bitC 51 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 51 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 1 0 (by decide))), (sz.lift (by decide) (m.bitC 53 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 53 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 1 3 (by decide))), (sz.lift (by decide) (m.bitC 54 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 54 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 54 1 2 (by decide))), (sz.lift (by decide) (m.bitC 57 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 57 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 1 2 (by decide))), (sz.lift (by decide) (m.bitC 58 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 58 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 58 1 2 (by decide))), (sz.lift (by decide) (m.bitC 59 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 59 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 2 (by decide))), (sz.lift (by decide) (m.bitC 59 1 3 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 59 1 4 (by decide))), (sz.lift (by decide) (m.bitC 60 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 2 (by decide))), (sz.lift (by decide) (m.bitC 60 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 60 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 1 0 (by decide))), (sz.lift (by decide) (m.bitC 61 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 61 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 1 4 (by decide))), (sz.lift (by decide) (m.bitC 62 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 62 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 1 2 (by decide))), (sz.lift (by decide) (m.pairC 4 0 8 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 8 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 11 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 11 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 16 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 21 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 22 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 25 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 26 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 28 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 32 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 32 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 41 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 44 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 56 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 11 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 11 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 16 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 16 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 16 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 25 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 26 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 32 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 37 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 41 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 47 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 52 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 25 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 28 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 47 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 21 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 22 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 25 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 26 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 28 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 32 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 41 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 47 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 32 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 41 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 28 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 35 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 41 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 26 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 32 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 41 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 28 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 35 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 41 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 32 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 32 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 37 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 41 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 47 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 52 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 41 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 56 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 35 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 41 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 47 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 35 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 42 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 37 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 41 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 41 0 47 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 41 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 42 0 47 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 42 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 42 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 44 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 47 0 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 47 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 52 1 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨extraU1, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 2] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [4, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [4, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [16, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 6 0 [2, 14, 38] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 10 0 [14, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 10 0 [14, 26, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [14, 28] (by decide))), (sz.lift (by decide) (m.upC 15 1 [14, 11, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 15 1 [13, 11, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 0 [21, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 25 0 [24, 29, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 25 1 [24, 29, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 1 [17, 9, 57] (by decide))), (sz.lift (by decide) (m.upC 27 0 [25, 31, 11] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [23, 63] (by decide))), ⟨(sz.lift (by decide) (m.sepC 34 (by decide))), (sz.lift (by decide) (m.upC 34 0 [38, 42, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 38 0 [46, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))), (sz.lift (by decide) (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 1 [42, 35, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [41, 35, 59] (by decide))), (sz.lift (by decide) (m.upC 43 1 [35, 59, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 45 0 [41, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [52, 56] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 17] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 55 0 [54, 53, 51] (by decide))), (sz.lift (by decide) (m.upC 55 0 [54, 51, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 55 0 [53, 51, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 24] (by decide))), (sz.lift (by decide) (m.upC 57 0 [49, 41, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [62, 50, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [62, 50, 26] (by decide))), (sz.lift (by decide) (m.upC 58 0 [62, 42, 26] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 58 0 [50, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))), (sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 59 1 [58, 57, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 1 [61, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [62, 52] (by decide))), (sz.lift (by decide) (m.upC 60 1 [62, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [56, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [56, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [52, 44] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 60 1 [52, 28] (by decide))), (sz.lift (by decide) (m.bitC 12 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 20 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 0 2 (by decide))), (sz.lift (by decide) (m.bitC 43 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 61 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 0 2 (by decide))), (sz.lift (by decide) (m.bitC 62 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 49 1 2 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 59 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 41 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 59 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 47 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 59 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 37 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 42 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 42 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 47 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 47 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 47 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 52 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 52 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 56 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 56 1 59 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
end Packed33Bank.Shared0


namespace Packed33Bank.L0Data
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def s0 : Replay.Store :=
  C5SharedInput.rootMap (Replay.get Packed33Bank.Shared0.bank) (C5SharedInput.unpackIndex 32 0x3b83dba0edd036e0d6e82b7602dc1cdd066e813702377006e0fae83d740eb836ba0b5d80d7075741aba055c195de095c015d0f2e83970197434bb052e012e8717418b808bb8217001743f3a0f9c079d86e702e74073a1d9c0d9df02ce0cce8267403383d3a0e9d81a706a74153a029c1c9dc1938093a089d004e0f8e83c76071c1b1d058e80c707477834701474323a091c011d0f0ec1c380c3a1a1d050e010ee1c1c0c1d020e8207000761fec0fed03f686fb02fb7e03ec1ded06f6817b067b413db00f60f7683bb40dd835db82bb00bb439da0cec04ed0476c01d83eda0f6d03b60db6f05b601b6875b41ad80ada196d825b005b43cda0e6c066dc34d814da026d0e360636c08d810da006d0fd607d6f81eb06eb4175a03ac1dad06d6c0b58335a09ad00d60f56e0eac06ad0d5682ab00ab61cac0cad0256822b002b787cb03cb40e5a1b2c0b2d0196c3a581a5a052d0c960496e012c1e2d0716818b068b60a2c022d0e16830b010b7f0416001687f341f980f9a1bcd82f300f343b9a0dcc05cdc3398139a01cd0f66076681b361acc0acd0166873303337813302334019a1f4c0f4d03a6c3698169a034d0ea606a6e054c194d04a68053079360e4c064d0d26829300937c3898189a044d0426002687e360f8c078d0dc682e300e370ec606c6816343318131a018d87a303a340d1a1a8c0a8de028c1c8d0646812302234011b0f86078681c343618161b80c3074341a1a050c190d8243004343c1a0e0c060df868302834041a1c0c0c0d0206c1018001a1ff507fa03fae1bf40bf501fa877d037d40beb0cfa04fa807d43de81debc0de835ea0af5017a0e7a833d604f408f5007a87dd03dd703ba0dba82dd406e83aeb06ba02ba865d412e802ebe1e740e75033a869d029d404eb0e3a063a811d410e800eb87ed03ed40f6a1bb40bb580ed076d41b6a05b419b5e09b401b50f5a83ad01ad4356b055a015a872d41968096b822d002d43e6a0f34073586cd02cd4066a1d340d35fe05341935049a804d078d41c6b031a0d1a828d40468386b830d010d4106a00341fd507eac0fa837aa0bd501ea0eeaf06ea02ea8675413a803aa1ed583b501b5435aa0ad402d5c39a819aa04d5046a006ac3ea81eaa07550daa05aaf80d5075541aaa0554195504aac02a83caa0e55032a0d2ae0a5402550e2a83150115410ab002a0fca83e540f28372bc1728072a1d9506ca02ca86656099401950f4a83a501a570d4a054a80a543928192b024a044a802543e281e2bf038a0d8a82c5406283a2a0d15814506454122a01141e15c1c280c2a1a15050a010a870560c140415040a800507f9783f901f9437ca0be403e50ef2c1bc80bca19e504f200f2e1ee40ee5037286b902b9602e41ce50672813902397c01c83eca0f6503b20db282d9603641d6506b281590659704b200b2879941cc80ccb0d3205328099438c818cbc08c810ca00650fd207d281e961ba40ba501d287690369702d20cd28269403483d4b0752035286a941548054bf872903294094a08a400a50f92c1e480e4a1b2505920192e1d240d250292864902494024b0f120712818943448144bc0448384a0c2502120412800961fc40fc503e286f102f1701e20ee2837140b88338b04e200e287b141d880d8be1ac40ac50162873103314098b0462006287d141e880e8b86d102d14068a1d440d4502a2c3288128a01450f220722f03220d22829140488388a0c45811102114008a1f840f85c0f08370a0b8501c20ec2c1b080b0a198504c200c2fc3d081d0a06850d42054280a161c840c8502428221002170f82078281c143608160a03058741034140a0a09040105e1e040e050302868102814040b0e020602810141008000b87fe03fe40ff21bf80bf980fe077e41bf205f819f9f04fc00fc87be41df00df21af982be00be439f20cf804f9c11f001f21f7907bc03bcc36f016f203790ebc06bcf02bc0cbc825e402f03cf20e79819e069e414f202781c79c18f008f20879003c0fdcc1f700f721bb905dc01dcff876e036e40b7219b809b900dcc3d701d7206b90d5c055ce02b81cb9065c812e022e401730f9c079c81ce436701673c06703a720d39029c0c9c824e601381e39071c818e068e7051c011c870e418700873041c001c87f641fb00fb3e1bd80bd901ec8776037640bb30cec04ec807643db01db381b606b6415b202d81cd9066cc09b011b200d90fac07acf03ac0dac82d6406b03ab20d5981560656412b201581e59c1cb00cb21a59052c012cc38b018b20459042c002cfc3f301f3207990dcc05cc80e661d980d9902cc86660266700cc0f4c83a640d3035320a9980a607264193204980899e00981f19078c81c606c641633018c0e8c834640a3032338246004643c320e18061986860286404321c180c19f020c040c800643fd01fd207e986fa02fa407d21de80de9c0bd033d209e900f40f74c1dd00dd21ae905740174f0e740674813a411d001d21f6983da01da436d20b680369c3ad01ad205690cb404b4c02d03cd20e6903340d34fe0a6802690e34831a011a410d300340fd483ea40f50375382ea00ea43b520da805a90cd4c135003521ea907540354f0d54055480aa43950195204a9822a002a43e520f280729c3650165203290e940694c0a503252092900940f14f838a018a434520a2802290e14c18500852082900140fe4e0fc807c90de482f200f243b9306e402e48672413900393c3d901d9206c90d64056480b261cc80cc902648232003270fa407a481d243690169301a40ea4835240a903293f04a400a4879241c900c921a4982920092438920c480449c109000921f8907c403c486e260b8803890ec483620162786620262403121e880e890344c3510151202890e440644e04880889004487c203c2607081b09058480c207427c1a100a12190904840084878260e0806090d048282008270e04060481024101000130ff807f881fc437e017e3c07e03be20df102f80cf8827c601f01ef1077881bc06bc705780178873c419e009e30478007887dc41ee00ee3fc36e016e203710eb806b8815c61970097100b8879c039c703380d38829c404e038e20c71811c021c400e21fb00fb1e07b01bb105d880ec076c41b6302d80cd8826c403603d6383ac01ac435620ab002b1872c032c4096208b000b1f0f98079881cc4366016620331874c034c40a6219300931c02603c620e3103180d18828c602301c310618810c020c7800c07f441fa207d01bd105e8c07a03ba20dd102e80ce8e09d001d10f6883b401b461ad00ad10168873403347e04d008d1006887d403d440ea30da805a880d443aa01aa381540654412a201501e510728c0ca034a20a5101280e28f062802288214400a03f220f9181e406e44172203901d91c1b200b22199104c800c8c3d201d2206910d480548f80a4072441922049008910048c3e201e2207110d880588e03101d110688814406446091001110f0883840184786840284404221c100c110208c102000221fe107f003f0e1be00be101f087780378605e019e104f0807807b87f0770037086b8415c005c21ce183380138411c200e01f61c1ec00ec21b6105b001b0875860d6005610cb08258005878798039840cc21a600a610130c38c018c2046104300030e1fa00fa103d086e802e8603a01da106d0816806687c134003421ea10750035086a860aa002a10e508328012870450005087c841e400e430d90059080c843a401a43c0a403242092100900f108388606201a210510808807087061002108208400403f8307e003e086f0417800783f0ee006e0817043380138201c187b003b040d821ac00ac1c058039820cc102600460803061f400f4103a086d002d0780d0075041a820540194104a0c02803c820e4103200d20e0a4002410e20831001106084000410fc083e001e07c3700170203810ec006c0816061980098100c087a003a0703400d4082a0405003903064002408220401003e03c1e000e021b0105800180874060d00050104808040078070700030086804140004030e0006008100410000003ff).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x162b183885c527a531f9305258592c3ae60cf30b7587c6c5c61212985f287e4c2da615a51314c264c12b20c1b0eb98292a44530a490b2a8db843c75342984b682232485316750eba4e0a63f261f0b0545875cc2de616eb060d8226c3b86099319e4c5d0c2da617529ee4cd14413252dc98658856226b931753055182fe273930b9b0ecd4a7263e720a5898e4ca8042ca921c98eec82e927d931e0905f285d943fca158906a48774a65930d431c648306c3ae60d4b068c82ae271930a9d0fc987a4c1326087d047182ae41a960b4b0eb985dcc57120b1b18d84b5263f2615730fb9875cc11e60c1b15c485c6c4b612e498eb9855ca6c9336710f7849926153a284905de87a4c1836091b0eb985bcc3e16170b10244a1266f623a711024cc1c413e13f898ba98238c11653789861485c524f13158104588562257130a9d0b758306c3b860bbd0f494d626153a1f931d448770c177a1e430f498ba262ea60c1b1344c75cc1a353a898fc985bac13d61d7304798346c2c361753047187a4a511308290b5c4c2263f2615730fb9875cc11e616eb060d85c6c3b8623098f498f4263c6617529684c7e4c58121d730f858346c60e2175304f88342c2e1608f30b79827ac12361dc30f1987a4a58131f930f0585bac183609f10ee187a4c60e21e33054585d4c2de6089a95f8c2f943eca17431cf84f7c6153a21310fc94d7c62d461ea30be84e7c6153a16b906a582d2c3ae617730b758306c12d61dc31978c264c45e3083d05ae4f3c6153a1f93041e8228c2ea628f185f287d942e861dc30b5c85bac4ee31d7306a54edc6153a1f930f858322c15161d73047985bcc2dd60c1b0ab58226c52613e718b5c8b9c619b209589b38c86c41a863a718fc98782c1a16170b0eb9823cc2de60d1b04f58246c6b6130718f0482f94135216a90ac44dec63f261f0b0545875cc2de616eb060d8226c6b631dc312d8c7a4c132608e318d8c2b4c2ea521b1854e8782c44a20a9d0b85898c42de6083d048d8264a79631e0905f287e4c12920d490b8a87d942ea608a318084bcc6153a1f930ab987dcc15e61d73047985bcc2dd60c1b0b8d82dac5263099305ae884c6107a08a31718c770c6c6317430ba9498c6153a1f930f058342c2e161d73047985bcc3cd60d1b04f58246c16ba1dc304c985d0c4fa308a30ba94ef463c120be5054e8782c183609f104c9826a42d46158905ae8322c7da308f30ab54bb462d3a0abd19a849b46100217a106308560265a30c010bf285a7417aa1dd50f2085f743d4209a1043a859f418f20a790ebc8756276a30b5d0b518264a66a31ebd051948d462af20be49ea8c20643fd21e649aa8c20043ee6084b14908560262a30a990fa24854612f20be49f28c57cc3fe61d730b79879ac1a361deb1f904894616ba3c518eb9879aa58a31dc31a28ce4442c3524518b7182d7270a30ca304c94a1462cea0b749828cfe441a15205186798312a7f2308f305f94be463d1a379199c88286a4f231d73060d4ee4618362b918eb98272a672317730f5548e4610a616c316d04b6462f060a329ac8c212c14b1259185cd830ea7323169d0f3e859f43b6521919a408582419f209050b9849a462fca08530f1d85cec3d360c5b04838589c17ce1655064e822742eda2de09f88c24242fca08a91af0859542eda1707064e8316c164d2d118b2c8208c4a23084b1c88c23cc13d5291198c082922622309090bf28214c1a760b0704938579c55c20a49044e822a4143a165506198234a702316c1051c4a046160e16549808c5a0c3ba5201184f28234a7fc315b30b2a4bf861802169d0baa8235413be1f6d11f0c32744ac20b7496f0c56cc11a535e1848485f9410a60a1d04548234c2caa1ee71b70c7a6c120d26e185cd8249a75c30a1d04694ab86124e15e715008327279c3169d04538339c2fba38e18ec9879f42f2530e185cd857ea41c315a50ee94fd863c120b490ba48774a4ec308010f0487d8411c21f9091b0c2f943f26204118108208a4ac3312105234e5863f261753068d875cc19d615829730c5dcc16960cb89330c55ac11e6171a9530c24242fca08530f1d87aec3dce2f209230c5f9418ca0c3105b6857243e3a3121045d4de864e4217e493d0c5f9414aa2a010b8e87b9c7b431e9b0b134b68617a608429ad0c2a743f2615731b508df0263430a9d0fc987c2c638236a18eb98780c12063f009550c5a74167a0cbd0bc94f2863eca0cb89650c34ac16561d730bb985bac12d60b1b1f90c81046c412f2185248234c4e430a710af2832a2564308011a0087822464308f30fb94f48612b208d90b2c4d48610020c81051b8d88252430919052c4c4862b361e269090c566c13f53e218f4d85a6c3c813621854e87e4c7842090310108e1042ea53c2185f282a743f260bc30fe18780c60431fb30ba948086153a1f930481883026f830be5054e87e4c2ae61f730579875cc11e616f30b7585c6c16d634c098e0c2f94153a1f930f858322c15161d73047985bcc2dd6156b044d8d306408217530fd98e1043f8620c186a182d727e831e090fff8597c2b112741848485f94175217a9052448d063c123c410fc94b50617ca1ea906488314272830be50ad482f8414a121418fa187f0a7c831fdb061d87a6c17361ee704938c9065402089c9120c218c2fb93c418ea98562258831e090fc987a242ea5384185f287ecc2d0608229020c2f942f6617430fe14de06141216090f388ae062c621e4099c0c7d0c2d220bc30afa8d6062dd625818eb9822aa73031d730ad54a6062ee61eea98c0c7a6c3c75218185ae8560416d616f3057949a0615920c9c9d40c7a6c1736169b061d8f2063c821e7105044d20618021d9b061d879042ce20a089040c7a6c2d353f018b7582f0a5e030be505e282ff42cb13b0185f287a94198a17149180c30043b360c3b0504858242ce2290185188790262030be50fb285d0c3d712e0185f285594102a1f790afc4a8062fca300104294880610021e0905778d0062b0215890fb9823cc191530018539879cc11a5) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1dc30b75827ac3ae608f30ff58342c2c3609f1135487a4a536b0801054e82d746ce21e6b04b5827c43ae61773049087ac42d621621060d82d2c103631011d544c2d610020a9d116a825545a6a34a50534859a4145e2f15164a8ff525a6b08010f0482a743f260c810470833842fae170905ae8d9c457e21e6b0ab5857c43ae608f304058306c2e3609930ba985c3479493fd5840082f94153a1f931a52831a414d2166905178bc54752a1f6512ca8db5413260ad30ba989a2454f136d5850d893a42ee61ed104958275245ab08010f0482f94153a1fff1032831a414d216690f8b8325c116e0b4f046785f3c105e0a2f0b1782cbc5e2a0d09164a8ea543eca15651b2a8b9563ae624a89b2ac7e4c14160d1b0ba98b6541326091b127485bcc19a21ed10b858573c13e21fb10f6782d342ada0acf04068ce562b5a15d5194c4f656732a17e496cac7e4c15a6259599cc8d562732b1efb04fd87a6c2b361e3b0f738341c4e8231c89d4ac2f942e2a082b0eb98352c73d12c958f0482f943f261fe504a4876942be23de50f054bc563c120be51f0a8264c1836091b0eb985bcc3e160d4b0b858562413e217650414822e27c2b1e0905f287e4c5fca15f10f058342c3ae608f30f858352c1a360a2b0ac485d94197233c90b8a4bf9617ca1f931a328b5943fca1ef91cf28f7963ae60d4b068d8d8c4197139e58f0487e4c2be61e0b0ee585bac13e20ba5187285d4c1636089b0bb985bcc16960a8b045c820a42b1130e58f0485d0c3b860cb90f6c82d2c2ee6088b0ac4820a42f213d6585198234a5acb0be50fc98d9942ea61f650ba185c541972277104154d9963c120be5068d8226c3ae616f3041582a2c6c8934658fc98328c2da60aa31aa285f4240cb08010f0482a743f2626b9165282a0411c20ce10beb85c2416ba367115f8879ac2ad615f10eb9823cc10160c1b0b8d8264c2ea60ca31e52c2a8c2fa12ca59d928d29610020a9d0fc9856042ae62f310eb98780c120616eb0ee14ec9610021e0905f282a743f261fff0f2a82d542aae16770f4f82f7c3fbe083f061f824fc15be38050f918d3145d8a2a790eb98346c2ea61f6512e285c54129216a504d2857c412160b0b0bb9833cc2b160c4b1ae2c77a42cb125c58615828ac2ee608f30bf58342c44f12ec58fc982b4c194615df0ad68eee4798922c599dc87b7a798b15f11eac8342a698b1e0905f287e4c748a0ca30b6982a8c6a8a17d10af88782c1a161d73047987c2c145636449aa2c782417ca080b0605875cc2ee61f0b06158d9162b1217650b8a4e9163c121f9317c285d4c1a36089b0eb985bcc3c160c1b0545827c46cf21e9297c2c782417ca1f650ba189a142be21e0b0685875cc11e61f0b05258352c145609eb0ac485c54680a1dc29342c2f94410a1d730bc58772c105616eb0b8a8770c3df20ba5056c85962410b1e090f858292c1a96158910828a2a43b862d0904f5820a411e616b90425825643eb216589082c782417ca34050b8a828ac11e60d0b0425827c410523d210b5c4d0165ce224058f4885ae2700b1e0905f287e4c13260c1b050d8586c123624e90eb985dcc11e616f306688282c3e160a4b06a58346c18161eab0515827ac2e1609f113bc856242eca08290b8a8c3e42ea617431f388770a61f30be50fc98574c3d4a1f0d0be849de63c120be5068487b44129215df0b8a856b42aca1fb105a687b7c2baa156d194c4b9e6539217149b3cc562419623a7985588b66254f31e0b05f5889e62be21ed10b688768a68f31f93065182b4c2bbe08230ad6827ac11e60d0b0af88eee63dbe0cd119dcc57542ada2d189edcc782413d61deb047985bcc1a161ff30af88792414a12eb98b8a833cc2c5526b98bfa8fce4797232b984008d6842b013cb9840082a742aaa1d550fa185a443f86358104fa4fce610020a8119344dce6153a1e9d04ce856743b3a0b9d17b4886c45e6209f10af88cf6410021e09068087ac42d6220d904a48ff6413260c1b050d8586c3ae6177304798346c19360a2b1e584ff66153a08a3041e8a46451522d990f494cf6610021e090ac08238419c2170915f88eb643d4616a31e7885f441a361d7304054eb663f260993060d8586c3ae608f3068d827ac2ea616831aac4c36611f20b44906cc20041a0208b116f44dd662d361d9b0f4d82e6c2c4e15e719204f56611e609eb1aacc7d0c3b852559840087824153a1f9310d8827c42be20ad10fa08b7a410520cb1055888164107a168319f48e16613262bf117444c1664d121752902ccfa64114629190f498b6642e861dc319ccc27ac473308f31eccc212c2cb12d998fc985d4c2bc60b1b0bb98206a63330cf30625859627d33080104c98986412361f410b79897a26533389913a08ab841736174705638dc6271331e3b069d87a6c173608c70ba38dc661a1a164c938cc7d0c2d221ff50628857d44b0215f2968cc35347d5208c718c089d0252330c1b0b0d875cc11e60d1b04f58f7c24c330993069e8286c2ee6176a910cc5a742baa156d13d082c742c4e09270f4d82e6c2d8e17270ec3824b42fba1e7d05da4cfa6153a083d0f41898a25bd31e091db8856224bd3170b0af84e7a63e860cb894f4c7d0c73e131e984058306c6be209929774c9ba4719239f09374c7e4c2e8620211974c99842ea522e986a5879ac404216b89a74c75cc2dd524e9860d8246c3ae616f30f8585c2c4ad12f698400878242d021e5104a887a242bee1ff71b244b5a66f623a7112b4cc1c42be139698400823042e8215f11828829425cd30a9d0b1e830f474d309931534cd14410453269840087824190208e10670826242fae276115f8857cc3fe61d730b79879ac1a361deb1a904cea63d260a7d060d875cc11d535a984cd8566c17b539a98f4d8566c2f0e0a4714284faa655c20d4d1b54c2e6c158d26a98b588aaa2755315e30f494aaa63d6215e29954c264c3c7a16589e54c75cc3c152ca98ae8827443b4524a98bc58596271531e21065c4a2a617ca1f650ba18770c2dd615eb0eb9833cc3e16) (ReplayFast.packedGroup 6 0x1ec905b682b244ac60c630ec98f3f411ce1e9b0acd85a6c13f61e411ab1c20642e092563860085f942d3a08530b618d30c173616db0b3d875ec11f60cfb05838249c3f4e1655044e87e0c2cf2081d0f59856447a462ea30b0487f6c1076163b0f4d8566c18b6169b0efd8596c110e16e70f208980c3b252ea3860085f942d3a3b230ebc82d641a720be90f2085a6c13361e9b0acd87d9c17b60bfb05c982dc42afa1f449d91c5b0c3ab20b791191c2a6414f13d23860085a742fba17270f9382a9c3d36159b062d87f6c3ece0bdb05fd8216c2c120b930f2082dc42dfa09410fa285864151e0b9f17e14ff0e2ee61e8a97e1c20043c120be50ebb87d5c3d9e1edf05df876fc3b521e610ee285cb414b2178b0625875cc19e615730f8582c2c2b0215890458827c259872e7d04114d30e2d3a08a71a8185f725187169d157083274173616270bed85fec114e0ce7118087a6c3b260b93050b8318c2fba157d1cc88850e3e8a081d05b84b90e10a6318317c18ab84193a388305cd8589c3c4e0c63067387a6c2b362aa10f7387f9c7ac92f838b4e8214c11da08d30f738579c3d360b9b0f7d87d9c114e17dd06318e00a630709090b4e8214c2eba08131c4187db43d9208ed05b682b2411a635031241c2e6c2bcd388384298ab84193a0b9b0b138f3843d361fa31d81c7b9c11a52b038f07820c42c1226fd1090820ea6a070c010b4e8766c3cb617fb06438339c79c21e411301c2e4c2afa17fd06a2858d4100a1fc09601c2dc43e8934038bf18234a48071f730ac04e00e180209090b4e8214c11da0ac90b8282064117a1e410ac98766c2fc60b9b0af38234a4bfb3efd0f4d87bec2c4e2681137e4fbf63bb61dfb05b8825124dfb0c010b4e825a416d21e04917ec7cf43f813cfd848485a743df616270fb3832742f260ac9045e85c125efb0c01048485a7412d2156905b482f3c18260d450efd85fec3d360b9b0f7d8ab8415921e04973ec2f943f2617b318104e9f63ae60a9a953ec22c42b01327d8ec9859141a093c7d85588562258fb1ed10af84d1f619e60b0a923ec7ac42ba22b20943ec7acc3c39307d8b618291c2f4e2c3c97dec2e6c3b0d37bd8b3082184694a2d490ac04cef6103a08d291dec242410da2cbd189e85b0c3fb60c3b051d858ec7c821e9b05cd87e6c18b61ee715708769c2dce3b3c965ec5b0c3c76173b0f4d8316c2c4e09a70fb382f9c113a0c9d1d9ec300c6c792b3d848487eb42f6a098705c387a6c3f361e3b051d8c4f62c120a09041889f725c7b0a750b7a4d8f610a6179305c985f4c647b0ab30469488f611e63c3d8b0d87a4a587b08430eba4d0f610e60be4921ec3004133609fb0f20827043d821e0497eec5a8c16b937dd84768234a4fbb0c7105244ef763c120be50ad487aa42b113ddd865187cfa5bbb0b9b11804d7763fb61e9b0efd4e7767c820a0894eec2004153a1f9306a5879ac16ba202105818e2a42d7132dd854e87e4c3c0609030ee14d37614ea0bf4926ec5a8c151938dd8f748596251bb1ea304f48986241bb1e0b0af84fd7673020c1a97aec2b942ae20ca893aec5e2c14b13b5d8ab68ce5256bb08010f0482f94153a1f9318b682aa4182a161504d485aa456da369d054087d8411c20ce10beb828044f3a285d0f4e820f42d063858942ec7e4c45d21d73060d8264c15a62ee893cecfa7445d21d7304c585e2c3c9616eb060d82f643b860993137482a8c6b893e9d854e87a7453d1369d854e8c1c43e16088b064582a2c3ae61773047985bcc3c16178b0b758306c2c16156b044d87a4c13261f231e8e826747be13d1d8400824242fca0a9d0fc98214c3ffe35590f0182b4c2ea6163304718810415c60ce305ae85fd4143e1ddf0aab859dc3d3e0bdf0fef830fc127e09010f8087ec415be1ef10b56833442cb21edf0bb4827e444021fc518768234c3dce0be70f4d8316c3df616270b9d85c143b2a1fa51c76c227451db0c1d05244c3b62fca176d04328ab8461c2170493b6c316c17cd3b6d8f4d87b9a56db0801054e829a42cd21f17183887d0c5cc2088a94b6c5dcc1695316d840082a7454da1e010b8082e7418ba30b49536c2a743f263f2d1d568b6b4465a09030581826742f3a1dc3190685bac13d61d7304798342c13e215f105688cdd25b5b08010f048238419c217d70500834046e7230b506a18b14471913aad840087824153a1f930f0188cb411c20ce10500834046e7232c9185a4fcb610020a9d04aa824043e021d9d042e88192465b08011b38827c42be23dcd05688dce4641a0d4316a48560412420d210b108cea411c62bcd1c16875cc1a963fcd055c4e0b63f260c1b04c982b4c54f13fcd8fc98292c1a3609591de6c260c2ea52bcd8ee1827ac11e635509ee6c200417ca1f93194689934619a3665145485d4c62ea08a31a32835043e822f750525879ac12b220210bec8770c519b298104a54c33610021e09054e884a47052358918448f4a42b1220d904ac832c4156215810fac8230440b226e905ae8770c69d21e6a9326c7e4c67d2204d04e9833645ce20a4b0eb98772c18360ba50f7c8264a409b1e0905f282a743f2636651446875cc3e160a4b06a5879ac1536158904ac82d74404217650414828a413061eb90ba9821f41165328d97fa8ec346cca288d0eb98cdd42d06220c9446c2f943f26082b060d85c5413261f6518d84ec3610020a9d0fc98274c441a1d7305f58306c13261ef9041e8768c4dd215d119068b52471922a0d8b1085602641b34751a52488363c120a9d0fc987c2c1a3633750ac485d4c3d3a082915f84bfd610021e09054e8b3d4705215890458820a419620ab1147889bd43ae6157319ba856043d3a08c112ac49bd63f260c1b15c487a4c132616d316cc4b3d617ca1f931b328a2a42ea6317504518cdd45eeb1d7304158ae242e2a176516f44cdd63c120be50f858352c3cd61589101085d945111317585f28264c18360a1b0b0d875cc2ee608f30f858326c14563ec90b8a4d1d610020a9d0fc985c043e0229b50f018240c3ca6))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x9989f03c5a742f5a0c9d044e8d8f4540f17fd0ffe85f72440f0c630bee4f01e10da0a310b044d01e1802169d0429825a42ad20b690482835143f46340293fdc592475b621510696821b42f5a1ead0ffa8c6ea4bf73fc304944e7ee2ae629dd0ac04c7ee3e160c8b0eb9823cc2f161f731a7d4ebee3c160b0b0eb9833cc2ae60c4b1a7dc296410020a9d068c8a48416ba38dd0ac04bdee102617dc9bbdc27c42be20ab1123e4adee3d060b5c99bdc2a7413fa26e29ebdc78243cd6156b0eb9823cc3c160c8b1cdd485ee10020a9d0430859842b0232b90579827f43bfa3c7b8b7982dac16b9347b8b7982daa48f71f930f35855ac3ae608f30b7585c6c40823bcd11b04eeee11d2158095ddc2a743f261e03048185f0a5b771f0b05858f1f413e139bb8ac48c1c47d7531bb856f82b3c75753ebb8558827c25d771dc505f24daee1896347d04f84eaee3c120be50b678567c16ae09770647822fc3b521e61131d875cc2ae61f0b0ac482ac47a760bf304798342c5fb53d3b840085f9414a20c5116a085c442cde15810bf085abc7bb6173e931dc200417ca15f30f05829444076303b0f588ac841a821dc50af84c0ee5fb60be4901dc2f9415622fdb8ee2827c26fb708010fff85d041a82096d0f4648f6e107a08229eedc75e43eda336b0b2a4976e2e2215889cedc7d0c3f5d29db8af987fcc3ae616f3068d877ac598526db8b3a823d275b73e9310a88b36c61b522db8eb987c2a79b70a9106284b36e13be34db840685b7a49b708ed1f654e36e10963f9105284c36e121217e50b4e8214c2d862ecb170d87db43d9208ed05b682b241a3a2d1b17e58d30c1736167b0ebd833ec160e09470fd38579c3c2e16550fc18234c3b66289b19cd858243fb6163b0f4d8316c2e4e16e70bee8e6441725339b8b4e85b0c16f208c30adc830342fba17270f938329c3d36159b0fcd87d9c17b60bfb0f6387d1c17261f450486826d4185a0b70944dc30042fca169d0ebc82d6456160d390bee82fa4154e1e41062d8216a5a370c010b4e855a416d22b03137e87dc47de61efa970dc30042fca169d13f5855a43ad20b690b6e8ac0c3ee22f9305cd833ec160e165519f985b0c67260b7893f5c30042fca169d04298b5ac3ece08e706738b12c3d36159b05cd85a6c19b60a7b0bbd85c9c3dce08bb04fd833ec160e09270f2085f742caa1f1d049885724138217050fd18234c3d6615911d914cdae180209071c258341a5ad70c010b4e8214c5b961fa305318bf2c1726232b05cd832ec128e09270af387c7411a6081d1d5585f742e4e1f27055387a6c2b360c5b0fed85a1c10b616b50f20824c4565616090406856d4535539ab919085c6a53570b9f1f554c6ae4d12178a90d5c57cc14a13eab9fc582a3a5d5734e90f854daae10a226ab8eb9857ca75570c010b4e85ff42afa2b2b0f2085a6c13361e9b0acd87f6c17b60bfb06a287d14180a160905b84acae2d860931116948cae1802169d04298766c2fb617fb0ba38271c114e23010f20824342fba09310bfe855f412fa1f4505b8830b4103a08d30f7387a6c3e761e4719694bf2e2d3a08530bf18204c11a617dd0af38f72e173608a696e5cf3843b260b9b0bf18304c144e09271f65c78743e392ecb8b4e85d7419ba0c6316658764c2fc62f831ba54b32e18021f67047387a6c2b36169b04fd87904126235629ba5c30042d3a08530bc98aa84117a364b0f20824c42e0a1efb0afd87a6c17361ee7040b8f5926c9708530b4d8766c3d360b9b0bf38579c7ac92c4b860087d9c11ce384b8f4d8566c2d3608bb19394fe2e180217e50b4e8214c58e633f3146982e6c1976167b0ebd82c1c124e1fa70af38785c2caa1d7905ac89fcc74162b0b0f8e889cc3c82169b04cd87a6c2b361f6705ed82fec3b260b930fd1855f4428608d29585c3004121208530b6187db43d9208ed068e8234c3f063991069c82e4c17d23e210fb34e82e180209090b4e85b0c2fba2973055387db43d9208ed062d87e0c10b60d3905f4879024fe717e304098be0c52e533f3860085a7412d215690eb482da45f260b9b1d7987d9c7de71e9b0efd8fbf418260d449d79c214c3af61fa70af38fdcc2fc60c1304698fbf43f461e9b0f7d824127ee709090b618764c1a8a1fa30efd87a6c2d9e1efb040689bf43f0608c9069c4a5ce1802169d146985f7417360aa7065d8316c10b632738f20889ce12620c110ae44b1ce180217e50b4e8214c2d862053146982e6c2db60cbb0b3d823ec19f60b0704a38249c2bce1e170eac8595416f230330bee85c9c3e4e0aa70f4d8566c18b60a5b0f7d87d9c17f6085b0f208250412623d330ae482844138217050fd18234c2fc60b930b7e8d8ca7a6709090f64834745f061fc10bf1876cc3b2615b90402835126c670c010429857243e3a339304e0858642e0a1fa305318234c103a2fc29819c300410260a99166987d9c15ce1e9b0fcd85a6c3bb61dfb05a385b1c170e1e410fa2824c416e226d3196985ff43f6926d385b68347455a7090d06164cb4e2d8622d38ae48284418192cd38b4e82e4c2cfa159111914a34e1802169d042985b0c3b361e5b0bed85fec2e8e09c704538339c79c21e410bee87e8c14c609310409824341726157d0bfe835143e8a080505b887f04185a0a11040e8303411a63b6d0f234814e139e080d0b674be4e2fb617fb04a28351418260b7099c9c214c2d8616db047d8249c2cce15910f8e829e43d660cc29f49c30041212169d1a49855a416d22f7d158182d343ee225fc9a49c30042d3a2ae30baa87d5411aa08dd056e8eb8c7625271397de8ab827627311304ef87db455c20c9d05cd8789c19ce159b1ef18c1f262273613057387e6c170e36e29b09c5f9410a62ee30f4d8776c3f761dfb0f738f78c11a617e30b6f85ed43b0e0b9b05838249c2caa089d0ebc8207413322c029ef1c5b0c3f4608ed0bc98ab8417361d870ad385ed418052ee384c38db8e2f6a16de9371c77f416b93ae3959e88ef255c70c0104848214c5c861f530bf18a30c3eda) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3a6e9177c93bc2fc93cef843c82ee42efa0cc29277c259419ca312f0f274c3be121217e51348829243dca3f11125b4edbe3d261e330fe14cdbe3f260d4b068d8d13a5adf0d1b0ba94d5be1a36256f9a7487f0a72df1e7d0bee4a5be104628cd0aec485be3c120c1b1274875cc2da235a69d37c2f943f261753068d82c6c3ae61773041587f2c11ca17149837c75cc2be60c509fd7c76cc11a52faf8bb98242a6f5f21510ffa8c2ba775f17e5042987f6c18761e9b05cd87aec3dce0b07065485954143a3eaf85328234a5d5f16eb060d8208c15a609929557c579c655f37dd157048abe3c1217e504b287c545f1e3a8f0ac44a2be139216549857c2164415f1f930bc58212c18961d730479833cc1a3609eb0f0d87f0c104609930f49878cc6361312f8fc98272c1a360b851b17c2b8c2ea5262f84a58a60410452a2f848485f9410a609c90b328d0be677a1f1c9217ce5841045382f85f28334410620a4f0ae289b3a5f9f0c010429826b47bae1e410fe885824706e1fdb1f20823b43d36081d1d814c73e2caa086504694fb3e769e24ce9767c5d4c6d9f0b430fe149b3e13463acf84c985fe4659f0a1b1167c5dcc15953ccf860087a8419420c789267c2f943f26099315bb8586c104608f304e9828ac2e293b4f8f0482f94102a162904c98addc1436161b041185dcc11e6098304f982fcc102208509327c213c3fea244e9527c75cc1995324f85f28571415461ea50efc4d13e409e17529227c850413d608f3042589a3a409f0be50ba18f2825f1f0be50fc9832443d5208b906a582d2c3ae617730f79857cc2dd60b1b04288208c4082175304c1820424d1f2a0f042c4ea3e3f261f0b0545875cc2de616eb044d8208c40820a830ba98260c2f1e1ecf0f08824e24e1f0c0105048582410e229009187c24242fca085305948579414121fdb061d87a6c17361ee704938983e11a63a0f8eb687c72541f0bc505f24c83e55ee1fc304118810469ee0c1b0eb9879ac1a3636209007c2f94122a08150428857cc17e61ff314ed875cc11e616f306a5879ac1a36161b0ef585ae46a420a9d06718790c45e20892957bc27ac56ee08f306718f0f259ef0bbd05ae4d3de153a1f930f498264c3c660bbd1eee820f46eef1753133082d7276ef08bd0bee4adde3f2616eb04f5875cc11e60d1b0b0d8e1442ea529779a3b8300262ef1e210628485de77ba0c509f3bc7824657231a10fe18562477ba1deb05f085bcc3fe608509a3bc279c60ee15e69c3bc5bac4ee20ab8983bc566c173609bb0ecd8dede3c8227b784388264419512bb78b4e831c4168a0945047e8244a6b6f0be50f628278c3d2529b795508c6de2ec63ce090dbc572c5e4e177305b98de5a4d6f09090bf28c44417360c3b050485ca4165224b7844e85954516f0b27062d85c1a416f0b290b2a4fcde2d3a0c75169b82cf42fb93b37860085a743fd217c10bee8b4de2d3a17b504be831d2726f33d706004a4de19e61e1b04c9484de3e7e0b2d045f4b8de1212169b0ecd87a6c17361fdb0b13834ec2c123ca7064e490de2d7a1f829c1bc58244b222ae0981bc30043f5a1609050482274178217710be685ed267af1ec10ee0828e27baf090904298766c6eb20b9b040e834ec2bce2ae11bee829226daf37bd040049b5e3d260c1b0eb985d2c1396177905c24b35e1802090910d387904146232270b0487f6c10761e9b0acd878ec15f609fb04b38292419f20d0505b6823b43c0a08190ab14855e17ca0a9d0fc98288c2c460c9f043982ff4178a15650f0c8324c772225a69c2bcbc9c3b0928578f0482f943f260d25043985c526f2f08010fd0829842b012b979a3d8cdea672f3c5119bd48e5e40ce08e9140b8ef726b2f0cf90f024965e3fb60c3b0b1d87a6c17360c5b0b9387b9c124e16e71f034aa5e10021e090ab987c2c592f25db0ac04d25e2be60bf30ff9875cc11e616f30f358346c10961deb173e87984662f0a9d19bd8596453b61fc3052c8e45e147a17bd05ae4c45e16ca1752908bc261c3b0e0b870f4d82e6c3f3617270f738249c15ce3e06960bc2f9419621d650ec24e05e11220c50940bc7c2c19161d73047985e2c2ad6337b0b2c4ef9e130615d895f3c20042b022b211343855ca5bcf15891af3c20043c1239410f24856042d620af09f73c5c6c5cf92ee78af985fcc3ae60cf3068d858ac5cfa17149e73c2dcc2ee60b8a9a73cf4243f8524e785a485c5271cf0a9d0ab987dcc15e61d73047985bcc2f1616eb0b8d82dac2cb22e7d16b3c2d74147a082292b3c2004153a1f930b2e8780c12060bc30b75827ac3bd61d73047985bcc2ae6084b0ff98919e2b02165905a08294260cf090305e14819e11d217e11c6d859626f4f169d042d8b29c18b61ffd0bfe8f69e154e17dc96d3c250c16b935a78f85856224b4f0a9d0fc98588c12460b8490d3c24242d361d9b0f4d82e6c3fb60d3b157085824794f0ac905244b29e2d361d9b1bac87a6c17361f670af38d8f455c12f2784e58572c3ae617730bc5825ac66f60a589e93c55cc3ee61d7304798782c191620489893c5d2c139617790ec24b89e1492081d1bee4989e19e217849d13c2bcc2b012a279cfd82002644f0909157083274173616270f1385bec3d36159b067c878ec1176243d0524824c42b912bc78600824242fca27fb0524878ec12760d3b059d85cec3d36159b05cd87e6c18b61fdb0f7d8241c188e16270fb382f6c10f60bfb0b0b8766c114e084705f3859542cf234070f2082504780e3e071543832741a5a1dad0f5682dc417ca09bf0b5f8567c16ae0adf0567825dc191e1f3f045f876a43cc21dc510c38cdec3fea2b870b378cae475f61eb104f84ae1e1802169d138385f742e7e0c63040c828d42e0a1ec114284861e3cd63d7b0eb987b4441b926878eb987f8443552a8784298b21c11a6176d0b9f4b21e2d3a17e3104387ab4123a0b711c834821e113a3b0705c94bc1e2be2347d062549c1e102631509d83c5a742fc6081d0ec982dc418c61f450abe85f72720f1db30fa285df42b72) (ReplayFast.packedGroup 6 0x55e10ec982e4c2e7a1762aaf0c214c3bc60cb30acc831e2b3c30c010f6085cc42ada0910a8f0c24242fca097b0abd87a6c2b361e3b041d8341c149220b705045eb864d021608ad70c242411921ec90b04832744dc20c3aa170c75b4189a08d305598764a99c317e50fc985bac13d61d7304798346c2c36175304c987a4c15464f610bd2832bcaec215aea7b0c2bbc3bde57618b718f3facec364610fe151d863c1230710af8827c43da21589055897a8411fe1f7f173e575863ab2177b06338f3baeac3159b04cd555862ec61d92b2b0cf6842ef5456185bf856b4137d596184d882112d2c315df0ad682b7ae2c30a9d2f308264c3d261ea3122857986153a15fd0f7e82d72ecc35a41069b55986100224e904f8885bc13a22a7cb530c566c3fcd4a618aea855b43ae952618b1383272c4c32b910bc25098619c60ae3058f571862fca166516cf531863ae60d1b2a30c2d0c2ea56461854e87e4cbf421753068d85c6c3ae608f3060d855ac59ee1e92afd0c2a743f261e430f1982d7493421e92a3d0c2f943f260d4b068d85d4c2e861f650b5c58e863f261e6b068d8d4fabb4308010f04879441aa20bf8aad0c264c659e0bf8a2d0c5c9c3d3609a6acd0c2f942b8a1e92a4d0c9e443cd571a18f0487e4c2e4a1f78a0d0d7a8417617ea1865182a32bd431e0905f282f246f1176a1854e85c2c74e216f305de8246c3d256aa1854e87e4c3c160d0b0b85875cc11e616f30f35827ac1236223f0f495928610020be5054e8ecfcec82095505aa8795c18ee083f0f808767410ba1da905f287e4ce3822b5f04bc9bf04154640213710924842ea60d1b058d85c6c3ae6177304798332c17161f4b064c8b8042da23664a490c2f943f261f650699832643d2627910ec55b8863c120be50fc985c5410560c2b0515875cc2ee608f30f8585a2c3b16174b068d82b2c1096161b064c87de42ea615f9178087a4c11e216d10499856243d220928a010c7be43cc25fc1978385962df831e0905f287e4c13260c1b050d875cc2ee61f0b0ec58292c1a96174b068d82b2c19321f790efc8c93c3fca16a5055285d4c2b1209590ba189012e383215120e093d04132541c18fc987c8c9c82203f33a093d043d2635b70f42856143bbe7cc10ba98346c3ae61e0b0f30827c2f9830be50fc982b4c194616d30aef85c54155a0a2b0b15823cc19e60d0b0af585bc410460cd10bfa88b1415bd4f418f0d833cc18967b00b3a0c782417ca1f93062982d9415c61e93060d8286c2c361e1b0eb985dcc11e60cf30f858272c3d5617eb05158312c2f0a1da30b8a8bc04196208f1044687d242b114e41949f9ec02ec837c4104c98786c19e60c4b29205690610021e090f28825442de1524185f2825e4f60142418f4187762f88308010f0485f9442a275810f28825441aa215f733c087adc3f8a15b70b8c9fe0480831e610f785fe063c16170b0eb985bcc79fe091b1acf59e0617ca1f9305518d6fc2bf216150b788782c2e161d730b79879ac1a36091b1a9f5d60610025b0124c08cb7471fe09eb061088e6293030801338093c04d102668118388322c502e08f306108598448056681840092a04184209211b5d85962950308013a40875cc2f162f010b308db5c2b023ce7064c5d206100215730ec5856041932166115365a20610020a9d043e8b5243e321e930ac08786c2cc23198a780c5f942f2e1fc50ecb59c06154636bf3d80c79845e015b01858c85c6471fe7d01055187a8c6b7e237ebe80c2f943b525500b680c2274193a0c1d17135540610021e0905f282a743f2640010fb08338414021709390087a4c2b0a0ae30f428f3fc3ae61e0b041585bc42e2a31e90b698dddae4030be5054e87e4c18360a1b0b0d875cc2ee608f30f358f3fc12960bcb051582d7418a60b650b8a820f44391400184008f7fc3d260c1b0f0d875cc19e6157306258adfa7bff080105f287e4c2b0a0ae30f428f3fc3ae61e0b0415827c42e2a16610b6985604735617529e7fc2a743f261e6b068d8917a71ff08010beb8cb742dd609eb0eb9823cc2ae6084b15bfc56042cc22f0091bfc20043c120be5054e87e4c497e175305b282b8c3d260c1b050d8586c3ae61773047987c2c3cd6094b0575828ac16ba358916df85c544f7e1e5106a8857e24f7f08010f048c1c43ec20ce104ec8560a5b7f2d3f05f24d6fe3f260ccb0565875cc2ee61e6b068d8286c6a7d36bf8fc985e2c18961d730679879ac1a361e1b1a9f4d2fe3d463ace925fc2a741a36171b0eb9823cc1836156b04c988e7c3d253b3f85f28debc12f2085912888cb725a7f0aa50ac14d4fe70be1752929fcf6843c75393f991f82f92527f1f930bc58312c3ae60cf3068d8786c13263e5f0f494c8fe12f20858911fc78cc11c622f10ee14d0fe153a1f9305698228c59ee1dc2901fc2f94153a1f930bbc85d2c3e9608cb0eb9823cc19e6082b0b758306c1916171b0eb58264c3d263071126f85d4c15c61e3304718ad7c16ba083d04bc8770a49bf0be5054e87e4c2da60ad304518f57c56be0b5d04bc8ae2256bf17e5050f87f1415dd3d5f85f28321412f2171492afc2ab42d5a1f3e94afc214c3dce0a171fd74f97e1546362e972fcf75c183a3758932fc2a743f260c8b0545823cc2de6156b044d8917e4fa20b5c9c2fc2a7413261e930f518238c16b92f9f8eb985dcc653e0acb0b5285b442bf1239f8f5187b8c16b92d9f8476828ca6b3f0ae30f494967e45de336f04274a67e3f2616eb060d8264c3d261f230f19828cc15061dc2994fc78243e1609cb160b85622693f17e5042982c1c2bce3eaf0b2a4827e11a615e50b2a4bc7e522209069b8fc2f943f26361f18388b7bc3ae60d1b0ba98efbc2e2a0a2b0b15823cc19e6161b0af58edba6c3f1f930f8582a2c3ae616f30b758306c113623090fe14907e5d5e1f929c0fc7e4c13a616d31d344807e3c122a7904f885624582e3a789df7c7e4c1a66173311f7c7a4c68a21fc296f7c782417ca1f930f05820ac2dd60c1b04f885c543f861e930614826143c66)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x158d0f8e517263d36159b0b138309c7d9549c9860082424120e0d07058387a6c2b360b9b0b4d878ec12ce0c3b06738582414121d932a248790410e20a4904189f32618621762ae64c28243fb61e9b057d877ec61b164c99fb08562289931609386482822b193270f04188292291933bdd0b8a5c326121253891a405832617ca15c53ed85fd26141235dd0ba25bd261586295ea7a4d9d2489a17749842987d4c49b56749854e82ef43f7a087d0fe185bac3dd609eb0ef5875cc2ee608f30b79855cc3e1608ab0ac58212c3fe6614904008782411c20ae104fa5852677ba4149840082f94cde2379704e28294418b20c5105a08aa5c3fc21de8b524c20743e6a092cb924c5f9410a60b0704938579c2caa2de10f8e531262c1263890504551262c620a310bb15112618020909052485dc43fa20bdb3ab087902c0931fff055f501262d3a1fdb0b1d87a6c18b617270b73954c2cf13169d0b4d8216c3d360c5b0fb382a9caa61538986389efc2c7130c010484879c4cfe15d898600824242fca08533b8482034cd121e410438879c414920ac9066487c742caa7e898ad987872bd13163b26448316c2ffa16e705c959a26121217e5042985824141216310fe882924165217290b2a87c74d9130c330f76532262d3a1fdb0b1d87a6c18b617270b7385f743ffa0b92b844c2a741a36171b0eb9823cc2dd6156b167b87f0aee13090912cb91ac2ce13169d0b4d8216c3d360c5b0fb382a9c540e0b92b184c7f0cbaa209eb04798212ccde14d09840082f94153a1f93042982d743cd6096b0ab5875cc2ee608f30af9820ac2dd60cab064587cac2e3608230fe18ef742ea609d30b21822442e2a0cd3053a8314412ca08d30510876cc13da1ef4b204c339cda6217fd05c956026180209090f738579c17ce1e9b05cd8316c3fb61d9b0b9d85824141267f18f20829c4f7e31fd1052456fc617ca15b10eb28c49ae7e31e0905f287a94760215a306428759417f20bd10ac4557c612121e3b14768a982f3e30a310b18857bad3e309090b4d8766c3d360b9b0fed834ec2c120a0906189dbc614e20a48ab78d7d443b0966f19bcb829628de308010f0485f943ffe1e5104a88354416a216890f9b82bdc3dee1df7040785804111209773cb89e9c4118a7f710412856dc87621ee332b85fdc62fca0a9d32b890ec4177a087d0fe185bac13d61d7304798272c1a16161b34e8876142b6e1fc50f5b9c54415460992aab8c76648ba16571a8e88a9a43d25797185f285ab42b5a1fad047b85ddc1a6e17c521d89c544fb622af70f498208c1436339125e85e9c6db622a010f738579c3d360b9b0fed981c41412547121d89a1c4e8e367910f49551c617ca1ec50ae2856dc46021eb6b438c7b8c2dc615b704b8823dac0e30be5054e834dc2f8a67910f499f6c48762715105de87ef411c6241f0eb985cac11560a6b3e9850ec6bda21f92bed8c5b8c19c67f50b6d8c2a7492621fc30b75827ac3ae608f30455829ac3cd60d1b06858586c16ba6ab13b5857ac63b527660b758c5c649d6363d105f25dac617ca0bc50f4959ac63ce21e40a358c582455c20ac918885aac6153a1f930fde98cc411c616e30ba98334c99616cb18406875da99631fff047b87fb43bea0b110b4885adcfe620b9b061d8282412e21ee30adb5fcc6121217e50429834ec2b760b0704938579c11a609e5040e8de842caa2a2f052458cc617ca7931069b5f4c63ffe1fed171e5b4c62d3a08a70673954c62fba0b930b9e8764af2631da9175d9d982d2631e9b0b93524c6153a1f933c1882ef43c660b5d0f35855ac3ae608f30b5585bac2e3608230ba982a0c97a21d770bbb820348463156d0aea832742c4e1e270f4d8566c2f0e0a4712145e0c68fa20823301882a745b4e79510fc9580c6153a1f9305698250c16ba1e6b0eb98306c112567d18ed4821428fa30a9d0b75875cc3cd62da6a5e8c7e4c3da60ad3064658f46188a08150fc25f746125a0a090b63937463d361fdabae8c79c414e22fcf05245174617ca16c50ec2567464dc21f1cb4e8c2f94102a0c153b30547463f2608c5105793b44bda37f510629953429da30a9d0fc99c544703e098305698264c1436161b0bb9823cc2b160acb04f582fe43f861de90bde82162a9a35151054e59346cf220992a268c2f94153a0b5d0f35875cc2dd61fc305e28907cc8c17f51b5289f942bea31d650ac45bd462ae61f730eb9823cc2dd63ee704115ed462e360b6b2b885ad4677ba0a5131a88df6c102163518f0485d243c921e8caea8c55cc3ee61d73047985bac2e364950a2a8c2d74f2a3156b2ca8c23cc2e365460a4a8cb9f43f8571519d4499d82a2a30b5d3230895bc3cd57e51854e87e4c2ea6241f0eb9879ac79fe0b5d04c98d14470816a51854e8346c2e361d73047985bac1836156b19788208a98a30c010bf285a742c121fdb041d830ec3d36159b05cd85a6c2e4e165b040382c1c3c8217dd0b2a8f5443f816791860d8586cf7231d730479879ac1a3609eb3b8854e4612861fc2b1c8c30042fca169d042985b0c3c823ccf0f50832843e060bb90eac8299411a61eb32b4887c72c32309090b4e85b0c143a1f291a4f8756479dd56918ab683032cd231ec50f4951a4610f217b9055085642d5230c010b4e85b0c3c8217dd047c8280ce9221de50f4c85d12e92316990ed0876e415f94491860085a743c9a164d0f5e9fc442b9215c10f3a878d2fe2317e5042987f4c3f4a1d62bb88c7f0cae230a9d0fc982d0c128617531c2082d729623171905ae5cc4612127e110524878ec2e761e9b062d8589c17ce0c9d044e90b8410a579118ab6830d42c9969118f38878729223169d33088214aa22309090fb39e84452217e1186008766c18760a090b04821c457016611869182c8c3b257a1184848339c2dce0b9b062d8249c2c76089d0b9482822b8230c01048485a7410a6311105cd8576c18760c7b0ab38339c536e0a090b04821c42e520c71069485cc4113a1dc10b138789c3d36159b053d85dec3dce157b0469878e416b2) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x7405313c82e8c11da560524948764aac0b5d791550828cc6c9617e70ff38205c3d36159b05cd878ec3ace083b226490de42c117405848485f9410a61f532e9485acc15661655058385c1c17360c5b061d82c9c2c120ac90f8e5dfe6180209090bf285a7410a65ae134b48b8dc2caa1e412a7485824141208310564830c4194216710f388ab84193a0b9b0b138789c2f7608a70ab385d9c3d36159b053d85dec2c0e157b357c85d74da6216b30b895abe62d3a08530bee8f384143231b705e982ce43ea61d592e74875f4a1d164f9bfa48779289f317fd055f5e3e6104250f8ac7cc782417e60c8b20d45c3e6fef21f92a87cc7e4cdef237973fbcc7dccb2a25d50b7bcc20043c1238e70ac082ba42cb2281704258562477ba08f3054882fcc18a14379850498e242e255d79860087d9c2dce1e9b062d85a6c3ace163b0f20828243ce216710b89545e6167a1fb5055f505e62ffa0b93057e87d9c3d361ea6bb3cc5a7410a608d3313c87b9c2bce175d0f4d82e6c3cce31b6b13cc300410a608d30f738279c2bce1e9b0acd82e6c3fb60b670ecd8d204da620a09335885c4ac0f30abf0b4e97a249f722f7ab7dcc57041a694fb985d187ff42f2557b98fbe87ed2cf731d730479879ac1a3609eb1b1052ee62d665e89055f54ee61a0a327d067c50ee62fca5a590b0487f6c10760c3b0f4d8566c1736169b0f73822ec3fce0b0704938595412ca2a0f040082a74b5720c6905348353c145e0d2f1bd756ae63ffe52390aff877fc3bae1ef70b2f87f7c42a21ff50f0482a7410a61fff2c6c944e411a60cd337748d87c3d3a15893fa89bce4be7316ed0fdf5bce610020c010fff85724533e1de10eb9855cc14961fbf0f08828443b5e1e411dee87a0c1042082314ed856043dd608510af485dcc1922094b0aac87762a27317e50fff858cc2dca09e53fa885c7c3ade1ee3044c89b5a8c73169d042985b0c12720a390419890daa4730be52a7485fd412f24ed92a1c930e614fe080d04df550e6f072643985cf820342b3d7839a41c960e62d7e68398406821fa90730a9d042993f6411da08d30b199fd443d3a4418a7ecc2a742b921f1d3924827b419a6361f377487a74fea2299f0eb985cac115675d90fab829d48bb175d984ba828cc3e4664d0a2ecc78243aee158905a182a442be971d9848485a742d8608ed0f6495b64486e0a38a76cc7b7c101a0adeab6cc24242fca0853047687b2411a6093904f282d62a5b30a9d0fc9879ac1a360a9b1fc482d7299b317e50429823b43eda08d304f2879bab1b30be50fff857fc3bfe1ef70b2f87f7c2af20a9d042987ffcc2b20c1b0b0d875cc11e61e6b04f58208c3f8645590f4e87a0cfea21fbf0ed7858cc3c2208d30b76857228ab317e5042987ffcddd220210669880443add615984c987a4c3d464f48af2cc2f941836161b0eb9823cc3e160a2b24645e96619da0d4cad2cc782412120be5054e87ffc19a21fd1041882b24186267190aff877fc3bae1ef704178597c3fbe0bef0abf8571413460993060d8286c2c361d730bb9823cc2ae61f0b0b4585d2c1396172b045582aac3cd60d1b056587aac18d60aeb05158562495320b5d10a8946643d4a0aa50ac18d622a3331e0905f282a7417f25ea10fbc875943dc61715042285f243f920c7d0bde8d3729533215105f287e4cde3216150ff287a942ea60801054e87ffc12da0c8d0f4687834127a16d505f68eb3c2b022a970fbc876c412516f1985f282fe43ef21d65246459c6610020be5054e94864d43215c5370c95464d832095505aa8577c13464d1984c98de4415195519854e87e4c3ffe0a230f118294c16fe0993050d85dcc3d560c6b04b683232dc330be50ebf8268c1326161b0479827ac2af232dcb50cc207c2fde0aef360c5486610020a9d0634879a4705e15ceb60cc7fd480327be92c0c88544883346f127a49d1c2b0330be504bc940643d4664d0a80cc57bc2d4664d0a00cc2f943d8a15c504778d2043dde0b9b15708203413dd7be98f0487e4c1a4a17250fcf833bc134655a0a1f4c34f43ff21f6b067985b2a9bd31fc330148c1642dd565e9848485f9419920c650b04875643fb61e9b053d587a610a609270af38eb843e396ee9b8a890ec29dd309090bf28214c3e3a09c9056482db411da1655261485d8c11a60c190b728d65ab9d30c010b3887a843f721de4aa74c214c3fb60c3b1f2087a6c173615b30f738cabaa1d30c01048485a7410a61609050487f4410620ac9061887904193a2ae10b388589c17361e9b0bed8559c19ce6d310f1d85dec2c0e0b932394859f4e4521f530ef25a5a612120b070b8382e6c18b60c3b05939eb82bcd30c0129348c444a2220b9b0aed830ecd75216092fe487604e6221730a934c2424199209c91c1b5f1a62d860cdb0bbd8581c18ce15910ef28330c3f717869848495ea417367249056482db42c12083b0b1d8566c18b609670b7395582af530c3b0ab38339c2c127cc90ec95aea61802169d04298766c1876156706739b4c43c8216090ec985d743fa65448a2d4c20043f865d5104f5856046f2e08f3058c8d642835315891dee82a4410a16ea9848485f94e5520b9b061d82824165217290b2a8a2dc3e3972a9848485f94160e09270b2a822a43e396ca9848485f946bc24f2905cd830ecfc220a090594859541a0e17070acd8316c3b8e0b270f7687c729e5317e5042982c1c2bce209ea394c5a74ba521d930bae85d8a965309090564834743eda1609261487ababa5309093698901241736160905649c9228a5308530469964a63dce45c904f3524a612121f67067385b9c3d360b9b062d85a6c3c7608270493858ec2c120a0905649a8a6c7123ecaa514d9a4417c972298600858241412638922249c0a419421fb8a614c242410760c3b0acd82e6c2af60927049c87b243e397029860087a842ee160298fe1822cc74fa16eaafe4c24242c1216050ec987d9c3d3647c98b4d878ec4e1e0a48b5e4c242414121fdb0f4d878ec168e16c7052482434183a162cbae4c30742c5a) (ReplayFast.packedGroup 6 0x17e50b4e8214c3ffe7ae50aff877fc3bae1ef704178597c3fbe21513e0a90c54f46a4135215a91ad43ea60be305c98764c2e7a17dd24e4825f42caa15b33f5a879043ce27dd0bf5ac266c2f3669f10acd87e6c3d8e1f47156951ad62d3a5fc53c9a9c4d417261d930b9e992d42fb942b5860087d9c2dce1e9b062d85a6c2c763c80b25ac24242d3a08530fff93514172642c505e9825f4b66a1e9b0fed87c1c188e16093e9a824d411920cf50fdf56cd61802169b05a385b1c3c82090d0f38878b2fa6b0c010b61828243ce21e410b4d87a6c3c8e160cbc9ac5a743fc65d792eaa85f72e26b0c012f4499c24790141358b938229c154e1e9b05cd8316c3fb60d3b042d93122f46b0c0105f287ffc2efe5a552fe28334cddaa1dbd27ea87d9c2dce1e9b062d85a6c2c761e410b048282410421671041887cc42e3e0bef0ffa9bf56198a5ed4a7eac300417ca169d0fff935143f460bef055f85ff4172608130fbe85c7c198a71d50fed828ec3d361f9b0b4d82e1c3c820875041085fd4a1f171d5850487cc4a48a08210ffa97b56b18a6f78b76ac300412120be50b4e8214c3ffe4d552eaa85f742e4e1f27055387a6c2b360c5b0fed876ec12f60b67042d8582414121e410668820c4119208210b3882fbc2e26171f06628764c3e460bd3050c82ce43b5e1f69055287fe496ab0ccb0565875cc2ee615730fc591f12baab0ba32b028764a9aab0c010b4e87ffc3ece08e70573975e43d36159b0fcd90124cf1217270ff382e1c14121e410bee8bb4413420ba328bc828cab4ab0c01048482f942fca169d042987ffc3ea66e950fb38239c19ce0ae70b7387a6c2b360b9b0fcd8316c2d360a7b0b93855ec160e0b870b1d879042caa16090504820843d4209a10b3885acc13ca09b30418823242e3e1d6f05ac82fbc3fea32b906628c684157e3bdd20bc85f743ffa1fb504de828e414c220670ed75ba56e62a0c010bf285a7410a61fff338a8582414120831061882afc912a1ffd05c985e4c2d6617e30f5e85954a48a0b0704d082e6c3b0e1fb4a44ac5f942d3a08530bee85c9c3d3609070f33859542ec616b30ec959c562fca0853061d90124173616b314085cc563ffe1de3227c82e4a862b0c01048485f94159216090fed830ec2c761e9b05cd8316c2d3616c70b938759c3dce0b070b73879042caa51e5042987ffc3ce25a152f9c8234ab42b169d042985acc2b66404905c9825f412597c158bf285a7410a61fd10b0487f6c10760c3b0b1d87a6c2b360b9b062d82d1c2d8e17270eb387b9c2cb608bb058385b9c2caa59e53cf285724ebca17d3046985acc2b66404905c9825f4185a158d04865d7962d3a179326a291b942fb979e58fff9c792b3cb1fff28f285724e3cb0a110fdf5479610a61fff25dc8214c3ffe08d30be98764c9a8a60790b8951b96117a22fcbd72c5a7410a64dc50bfa9fd943fa216090fed820ec1876163b0f4d8566c17360c5b041385c9c3dce08bb0ff38251c124e16e72ce297b12fecb17e5042994414ccca1f533a028778c939278690b2a820c413ca15b30b0487f6c10760c3b0b1d87a6c2b360b9b062d829ec15f61ee705dd855ec13f617a704b38249ce49216e705ac94ee43eda71d911c893ba2cccb5fc50669823b417ca09793582820043c120a9d0fc98214c3b7a54453162924a43e624d45216282f4c3f4659a53f528555416aa1e57063b82a7c107e1e3f056f8777c2ffa0b930fb19d6943ae616eb0fe182d0c2ea60b1b044d85dcc2de61dab054591692eb4b1e090f85856ac8b4b15890ef687b32b34b0c010ff1879c417261e410bfe938948c497ea586008782417ca0a9d0fc9942942c4609230ea9828dc3fee09bf040f823fc2ffa09c53a1282e4c3c82081304108327cb18a6cc50eb987c2c139615890eb285e12a14b43452f92990e4d24a7d24af92c300417ca17d7196e85fbc2dd609eb04e2875cc11e674250ab98212c3c82082123e25f4963eae0c01387c9d0946f2e1e410410859c4a28a6f7904f75a49618020be504069389416ae16bf0f7787904138a78f8a712d90941211762584008e39c472e1580a312c30042d860c0d0f238351c3d361f9b0b4d8209c1a4e1e41348887c72984b16e90bfc5d0962d3645c904cd590962d361d9b0f4d82e6c3fb61f07062387e1c2c120935046489b6abf8b08530469915142bce7e4505cd8d2028f8b08011bcb8560415d21658a5e2c78243f2615890b9282a7c12be0cef2e22857e29b8b17e534b49dfe42caa1fd12a7485822b38b08530fa99d0143bc672492f4487db4fd8b16c3060657b1611a608ed2b6291b142fb956c585d18aa84146546c5bba487f8cbd1232d2b562c5a7410260b930abe85d12c58b0d2f3ec250b162f460a6322a257316101a1f56b662c2f942be6178b0b2c82ba456421ea91e6d5631617ca0a611bcb8ac8416e61ea90ef687594152225fab7a2c75cc2ee608f30b79855cc3e16158b042587fcc968b3bdd20a48de5c16322566a1a2db2c412ed7d45840682e7aba8b17730f5582a329a8b38e10b4e5d5163c821f1d1ed085a6a8a8b08533b3c8234c18621ee726e885822a28b0be505628271411dd7e458429820c42c121fdb041d87a6c2b360afb0f73827ec19f208d30fd183412a48b0c010f208d6a42ee17c4585a1822cab88b0801054e85ba415d22180aa22c300410a60a090fed830ec2c761e9b05cd8316c2d360b470b638209c3dce09270b738790411a608ed0f8e878743fc663850ec985e8c121963858ff1832d43c597d85840082f942fca0a9d0fc98214c18d20a690b34879a43e2e173706a7828bc3c0278850f279bc143e620a090fed830ec3d360b9b0f7382c1c11a61655066982594158a08590bc58212c3ae608f304e58346c13d634e705c25e2162fca348105cd859ec3af60b070b2a8339416b222af04275bc163c120be50562821642f161d730f858272cade16b058b4e85f74c4f217270f938229c154e08ed0f4d8566c17360c5b0fed8589c184e0d3b042d85824d4520a08a882c5a742eba))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x67dd842987ffc11a64bad0fe88582410760c3b0acd82e6c11760947055f93776a9d208ed1969557762fca08530b61828243fb6083b061d828ec3d36159b05cd87e6c2d36095b066d87eec14f6177b057d877ec2c0e0b470b638209c18ce1d67045d82eec13f6088706638259c3fce0b0704a38249c170e165504b29c274a9d217f5322e9ed7411a64bad047687f442b920a1131ae83032f6bb08530fa9856cce492162d05b682432c6bb0c010b4e8214c11a64bad0476876043fa215910ae485704182209c10eac9e9743c5a650d0fda824342fba0d4d0abe859f412c61fb9047c993e2f4bb169d0b6185cd42fba0cc3262e8779413321745047c8798c2e094c5d8bf2833942b321fb8b22ec30042d3a08530b6187d8c2d6608d30669823b43e3a09ed0ae682f34973a1fd10ae4828442b820c0d0fda9943472dd4b9d860087904e2da1f93244e8567c2d7e09bf234e820c4a33a0b63051982a0c42a2669d0411931842dd5519d85f285f942d3a175d0689833942cde1e792b4ec7d0ccd3b4de90fc951a762fca169d0ae498f34b93a175d0689833943c8a0b910ed0572762d3a16c30bee8784c19f20c190f028303416c6097505195227618624490b84ec7ffc2bfe1dff0eeb87bdc105e165f0fef9ac74157d571d84298234c975a0aed3cf285722d63b7fed298e91fd49759531d8429825043fa24d1d0496856cc2c394d1d840082f942fca169d0fc98214c3ffe17350bee87f74d03a163304f285b942b661d6f0b8f858b43cf21ec5048682c34195a0bab0fd5875cc2de615730f858346c544e091b0ac08fd042ea61ee3044c8324c15465bf0b40ec214c11a6161d0b168243415da73ccbff6c214c3ffe16b30469937b43fa267edbcf297ce42b917bed8b4e82bb4e79a1fd50bee85cd488d963ed8f73960243d361e7136f6c7f6c14114ded860085a742d8674ed050487f6c10760c3b051d87a6c2b360b9b0fcd85a6c168e16c704138331c128e0b870f2087cd42c3a0a2d0486830c415da73cd0bee879f43f6a08750aea82832e9db0c01048482f942d3a1fff0f38825c4105a1e410b8f85a6c133669f10f6287a6c2b36157f0fed87c1c130e1e6705b3858241a260cd1041882b242eba1e7d05f787ed413467a4d069a555b6180217e70ff387a6c2b36169b041d8f202e2db08ed3c369b9b41412083b3530959b2dcdb0c010f3887f34ea89566d860085a743fb6083b051d953a43d36159b0fcd820342d36088705c3879043e6a650d0bee834d488db1e7d0fda5e1b63ffe0b0d0618832b42c121fab041d830ec2de6159b05cd8246c198e09270f8e857343c9a1f2315078324a975b0c01042987ffcad9a0a090fed820ec18760a3b0f4d8566c17361f9b0b4d8256c14f6177b057d877ec2c0e17870b638209c3d4e0c670f73822ec13f6088705238331c12ce1fe704a38249c3b4e1e4104698334cd65a40ad04769b8b43e6a5b350586830c4195a15c90bd58778411e65f2ca056c7ffc3bfe692caf96c2f943f2654e90bfa9a4b43aa60a370ffb855e4b1f16b2d854e87e4c3ffe1e030481857fca9d26e2d0bfa87cd42b865b3504f582c3411e617ab06565a4b63ffe412d0b2f953a4fa8a6e2ca096c7ffcfb9a0abf3716c5a742d8608ed2a7487c74845a15c9061896cd4196a17dd176899fd41819422d8600824242d3a16c3046498f343ab277cd2d9a832d42d4215a10bee8330c3f721de53fa4823e43cc60a330b5e85c12ef9b449104e69cf34d522096306a6828cc2aea1e34b9e6cbb442cc60d4cb1e6c5b0c3c220c0cbee6c7ffc3e6a5b35049682c3418620aed065685724175617ab0eb9823cc1a3609eb0fc985d4c42a2161d2d7085fd46d9d56cd86008242417ca08530fff879c412e21e412c0485a6c13361d9b34f88234c3d36159b05cd8334c3fb61dbb04bd8261c188e162705d38799c2fce0c270fc38582419a20831056482324c09a15ff0eff820bc3fbe157f0b8f82fbc3d8a09a330a682afada9b1f9324268324c1836161b0eb9823cc1a36400d04f585d4c16661fc2b0a6c5a743ffe1fbf3d26859d42c3a08f53f5a8760c8c9b17350bee5e93617ca0a9d0b4e87ffc15aa2ed10bee82d8c3b7a364b16c882a0c3b5e1f69055290fa43ff20b5d1e288332a909b1f9305719c2242ea5604d854e85a743ffe16c30f8e8ab8413da17cd0bfa92434101a2a0f328685f7416c60a190ede9718442a20a8306218208c147216eb0f75827ac3bd61e590eb985dcc11e616f30ab987c2c2e9608ab0f358346c2b160acb042585eac2c361ff3065694c34f11a748d3046879742fae15f704ce93236968a1f1eba46c2a743f260a230b118324af11b1e090fc9834942e4a0cef04d182fe2c11b0801054e87e4c2ea6570d0534879a44b3d570d854e82d742d460c930571856dc11de1f79261254c3610020a9d0fc9855543aaa0a9f041f878fca8c216f4b286c5a745da21fb50b9e82cf4b8c1490d8b5f8567c137e0adf05f282b3c12f20be5220682d8cb8c20a83041185bac3dd61d730bb9900341596173f16c88a83c3e7e1eef0b5785a8c13d20aa50ffc510363fba0a9d0fc9900343ae616eb0fe18250c8aa1400d854e87e4c3cd60d1b05ae85d4c3c8652d8b3fac760c4db547f58b4e8214cbaea16b30bee87f74fbe953f586008241c75020b06befac30042fca0853237a828243fb60c3b0f4d82e6c2d360b470b6382c1c124e1e410b2a856cc2c5a092d048687cd4c0920b6d0f8e51bd61802090905f285f94153a1fff0f38825c43c82169b34f887a6c9cea1fdb04838589c2f9a16090b2a820c4159209e50f8e875bc2bfe1dff04178597c3fbe157f05f785c7c3cf215c504d187d0c3fea67910fe18324c2dd61ee31128575d6180209090fff8284c84ea4e75065a85cd43c82169b0f4d87f6c2c4e1609050482b242f9a1f1d055f539d6180217e5042996cd43d361fdb0483828242caa1e710ad99fad43c814275860085f9410a60c3134f8858243c821fdb061d879c4196a1e9b05cd85b1c160e3fe10496501d61802) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1e3b041398e243c821ea104d09b24c3e3a1e1d0f5982acc82f16c938f138249c2b360b9b04438761c1a6a1fb4ac49d49a49b896893860085f942d3a08530f8a85acc11a64fb90bee935143efa17fd0bd185f4c3f6a6fb90ae45ac4e153a47c533788de5c3e3216590b7482d72ba27090905f285f9410a64b23065287c54199209c90fd2831942cca16c932f4858243fb6083b061d828ec2c761e9b0acd82e6c3f360c5b0b4d8256c19b6177b057d877ec2f0e0b470b6385c9c3dce165b045d8221c148e0cc704b38251c124e0b870b73823e411a6163325d1855e43fea6be331f187ffc2cbe7d4529345af8e3ffe1dff293494f8e101a0a7eb1f1c2a743f2608532e71949a4545e1f1d04068343413da0ab30f5994e8cbd12683d20b19ea8c9dc67ee38f018340c67020b6ea771d5c0ca5c60be5047b82adc2d6e1eb733c8891ec2b8a7160a971c27bc17ca15c53e71d9e44c2b15ce38fff857fc3bae1ef7041787f7c17de0c0105f285a7410a61fff0b3a99e44ff4615c530ac9b98c3ade696305a69e58c195a0b0d04d18243419261f630fdf94e8c11861eb30bee830b43baa1f35047a879042d7a1fc0bcb1c2eacf72217aab4b1c7ffc1a1a177f0596855fc82c7164d0f2685f543ac56e6384008782417ca0a9d0fc98b28463421f430ac487f0c2eca1e910b75857ac3ae60cf306a5822ac1a36162b0f5c85d4c2e2a0aa30fe48324c3bea087d0fa682c8416697fa38b4e85b0cbd121de30bee8aa843ffa17930f5e823d4141a0c74a5d1d8e8c545e6048a9d1d1a44180163a38fff83434157e0be50429949a43e3a17f5055987acc9546213704bc82b7c117e159f060091a44137e0be53d5185afc2cde1f3f0f7785714641d7aa3840082a7418d2563ca551c30042d3a16c3244e82e4c8092097d0abe876f42f720d45060688544172279110f20820843b421f31056f82d5cde460c5f27915bc8e2b3e7722a791c22fcee4709bf05f282b3c2d7e09770f0f9bf543ddd4b23a1dc901d4b20647032091884dc18620b6d0b048e0dc3fb6083b0f4d8566c168e08bb04438331c12ce0d0d22485048ef9864f032f819cd0c80461dcf0eef8317c11fe23510ffa824242fca54230564858243fb60c3b0f4d82e6c3dce0b0729615508e8846080d2b815108e2fca6969064e859542c4e09650f4d87b9cd185402385968573c3f3e15df05bf88d443fea09090bf299b0cfb860ac90b04830ec17360b07324185952fb870c0105f29c92417361d9b061d8582414121fd1041887cc43c8234810af78208413420d1f066290b0cad854ec385519db0ecf220c92ab61d390cc68566c38bf28214c3ea608ed2c9490b0cd2d252c38b2a82594d18542c38406876faf9870c3105b6858243fb60c3b0f4d82e6c104e09273ba49c922d1870c0104849920c2c120a090fe8820c415920c31046487cc49e065f03294194914104209a121a19cd0e19ae0b2d0b6b58d0ee286169ca1a1c2f942fca08532bc18279411a60cd33b2182cb42bde0d1f0ae29390c3b7d7143957082e6c190e1d873f21c21d42f6a1f3d069a5390e9d06169cbb21c2f942d3a1e7f058f877bc13461ec536a687f74177e080d10d38ab844d220c9d05cd8589c3c4e17db0ec38229c2ace1e9b0acd821d42fba0b63053d85dec3fce167d16c887564e4515783ab8185a7410a616c304068ab84193a0b9b0b138789c2f761d870f4d8566c10ea17b5053d8581c2f0e157b052385e9c3e7a0b590ef2859d43ea61f75050c828e410854e8384068ab8417361d870453821d42f6a1f3d0bee876f4bda952838bf28214c690216e505cd8234c144e09273ba45520e3d365260b241c7f6c187654e90f4d82e6c101a082704939dd24e4920b6d2b8157c0e3efe0b2d0ebf53c0e2eee0b2d047b55c0e3b7e6703859682efa8e071fff0bbf82cb4157e157f0618858243fb6083b0f4d8566c168e0cc706869140c3f7d650393c88324a8a0715d5067685932b2070be50bf287ffc169a413531f6957743ce20971383e92df42caa096533fe857fc3bfe1dd70f7b820bc2cbe1fdf0b8f87b14d806447d055f5b00e2d3a1fff0fe88582410760a3b0acd87e6c2cb60b8710a891bf42fea1fbf055f82f5414222d37063a8eddc3f8167fd84299bbf43fa21609041d830ec2b360b9b045d8331c124e61fd22fe823b416da08d30b599def28bfb0c010ae487c742b821fcd0ee685934ef7961fd8429920f49bba16b304695bbf610a647f525d68234c11da6e6ca37ec214c3ffe1fd10b0487f6c10760a3b0f4d8566c3f361607045d8331c3fce0b872fbe875bc3bca16330b59920f481fa0cad05869f5f281fb0bab33dc85eaabefb17e5042987ffc13ca08d3055f87ffcd6fa7d7d0abf5adf6f7da571ca5bec2c1ca7ea0b9b0fe8830ec2c117d7d8bf28214c3ffe0965223e825043fa216090fed820ec3d36159b0b0382d1c2d8e0a17045d82434ccfa1d6f04f299fb411a5667d8b4e8214c2e7232b90ef2858cc2d6615b3061685cd42fba1fdd33c89a8f49a120ca30f718324a88fb085323fa955b411a64ded25d65c1f63c8e09470f4d82e6c2d361e3b061d98e242c1177bd8bf282a745f9e080d0bfa966f413ca47f53c5e88d44d07a0941052e879742fae15f704ce85e7465ba0b6f1a748a89ab37b08530b618234c975a08ed0fe8858243fb6083b061d828ec3d36159b05cd87e6c15f608bb0bd38259c3fce092705c3833e42b921f1d0608890f42f9a650d062182d8c146578bd848485f942d3a08530b61858cc3ea609e523fa88d443fa216090fed820ec18761e9b0acd82e6c14f60b470b638596c2af617a7392482d643cda1ec9231c89b4c14861f570b9a87ad42fba1fc10fee85da4d07a0b9f371e978f642ae1f6eb71ec2004153a663d2b1ec29a44c9d663da66c9a8f42d22523d0edf5a8f63f26175313748d5baa47b0ca33e1e8260c96517c3d85f28208c2dd61eeb0eb985dcc149622e9064d8838412b1683d9e5c831ba907b085333ee87d4c8fea1fd10b04830ec17366049392487db42e7d) (ReplayFast.packedGroup 6 0x1f9b062d87b6c3b761efb04838571c2c4e0adb05ed87dec3c0e0c27053385bec3cf60be70eac919ac2caa0ce504f29f42c2ee208d30f8e8760419425ce90be9886441986175d060c519ae2fca08530f8a96ccca746287d0f8e549ae17ca17e511a8946cca3e6538b0f8a9f6ac173e0873043f92d2af0d7478b2d9989c3c410215c6b835c214c3c6277ab3f0894eac17360c33060387992ef5709090524878ec12761e9b0acd87fec2c4e0c27332554eae121217292ce89f842fb5709090bf285e9414ca722b0b18952ac93560a493f0882e6cc3d149ab860085a743c760d3b059d87a6c17361f9b0bad876ec12f60987046382e9c3cce1d9b0ba3879ec3c820d0d05ac8268493a61fb5052685cf43ac554ab86008242410a60d1d04269b4ac14921e3b049d834ec2e761e9b0acd82e6c18b60987053382d9c2c2e1d9b1a4082f9c3c8208d304d0918ac3f6a1db31cc882c4ada570c010b4e831c410e27e110f2082e6c2d36099b0b338785c693e1e9b0acd8261c16ce462b0ed982c4c3efa39910fda518ae2d3a16c305618e64416fa1fb4b915c30041212169d0b6196f2cb66615c70ee382f1c2f8e1e9b0acd82e6c3f361e3b053d82a1c2b0e15db046d82dec10ce0a4905ac85cc4b3c208710ee082f04dd955bcb8600824242d3a16c3336585ca410e261e90f8e82e6c2c4e1e270ecd87a1c3b0e1e9b0acd8790414f6157b0bd387b043b820bc105ac9bb2e3c721f830bae82cf4c26566cb8600824242d3a08530b61829248a521e3b049d834ec16761e9b0acd82e6c3f361edb04bd8589c174e0bdb043d82fec2df61e7b0b9887c7411f20b590ec087b043b820ab30bb8878e41a8a1f830bae826629697090904299292c14921e3b049d834ec3d36159b05cd87fec2b8e162706139992c3b7e57032d9987c743c3a16330fa98799446026fb33b25dfd4456ee5390b325c214c3c621e650fa9875b47d954a4b848485ca4e8967e110f1882e6c180e09271d0787992e89717e52b819012c4e1e08650b4d8766c3d360b9b0ae396cccc3d1404ba3c587c743c4e159b04038799419a62a0f33a951e2e10a60c332d99879943f8e0c5b050354e2e121217e5042994784e51616551eca8241c1a0e0b070f4d8566c17361e3b053d82bec3eb609db05dd85e9c149244c905ac9b2a4dd5259b3067c8334c2fa6087f05cf9642ae517090904b282ca414921e3b049d82cec3d36159b0fcd85d6c3db61dbb0f7d8571c2c4e0ba70f038309c3cf60b593e8587c74c1a60b9f2e85878c43eae0be5043994c2c13de0aa50f5754c2e17ca72330ae2827bafa177e8904295742e10a61eed0be987d4c19a6087f0ef282914b2172a0f3fa95a42e10021e0905f287d8411c20ce104c485f5c19ae09970b6b9cd0c10e61f4310078abdc3f856a0b848485f943fb6083b061d828ec3d36159b05cd87e6c2d360cdb0f1d87aec3f760a7b0bbd82bec3bf60a8705a385b1c2e4e0c670eb387b9c142e165b0fad8276c1776157b04fd8201c198e1dc70b5385e9c12ce0b07049382e1c14921dc935798343446a261f30b2a87b94b5e651f3bd7982f92c3e70be50bf287c54ade65b330f8e986448de556f385f290acc8de75af33d79c21ccf5455af38fab9b1cad5e70c010bf28214c14e20c1d0f8e919ccb3661d6d11878234cabe26d7313db879042c621fd53bb9931441a2217a50fec93dcccee67d733ae453dce2c265cc8bbb9ce6442e6a1fb4b3b9c5a7410a617dd262887fa43fb20c390ade826d4125a7d738acc832cc2f716d73860085a7416b21d910ec09a9243e6a091105098584c145a17dd067c856343b1a098d0fda822f4167a0b050f1c879928ce717e5042982434d7925b330f76828b42caa1f530b9a971ce15ca0d12b639c5f941a1a23512ad9921cc88e71ee530c885954d0e75b330f8e521ce2fca51b33bd98595415ca087f22599bece17ca1ec5048f5dece2fca0a9d0fc987c54b6661f1d30f4827b4143a0865047c8aedcfdc60be52259857143d8a08eeaad9d0acca36659b305cf926cab3676ca90eb69baa2936717e50f8a906caa3670be504399a0f28367087f05f2912cc1a2a08532619968cc11a670b3050e8208410e20ca90f3782c443e863e76a159c5f9410a61ee530c889edc2caa1f1d06199c2ca896717e52f69832943e2a0b9f3f995c2ce180217e50f20858c4ea657f3385f285f9410e66b332d99987a419a60a65043295d4ab6676c8904295acce180217e50429930ccb46608d3050e9f8cc4f6e1e413a99c7f54129a49330eb185e94140a0d110fe0524ce2d3a175d0b9e984ce2d6a1fb4a099c95bc11557e33b919879bcafa61f430b48831c47cee0ca9041087642b46708530fe9830cc3c99723385f2879bc3e8631a10fe18ef745d7215eaa619c300410a61e310b18823e43c82087125e9879943ea60cd306198aedc3e3a09ed30c895f4cf7a60bbeabe9c2f94123e15650f375ef4e123e1e6f04f195a7297a70c010bf285b0c14ca349f1dd7987a4143a09910b5082a84109a1fb504a28e64416266f48a4e9c5b0c3faa17d5048887e0c14321e38af69c24242fca0853365485954dd520cd304b282b941152230f0f7285f4c19f20b5905cf82f94fea657030682821cc3c120be537748d87ca032158930ac85a94bcb160d3a31c8e4dc12217f5385f2821cc96a63937051895d4eae066753b77487abc5cd250190f418a37296a709110b98918e4120a5703060c87f74ddd16d53848482f943b12164904399744a8aa736ab068d5e54e101a4a530b9387c9c114e0aa70f4d8566c17360c5b0fed8241c2b8e16270613834ec10b616092ec48282294a717e536c987f6c10760c3b051d858ecbd121e9b0acd82e6c3f360c5b041387b9c1176088705838249c170e16e73bc985954d1261fd135c95de4e121217e50429827242cca323d0f8e5ae4e121208530564833243e3a724905599e4d4ee916d93848485a742c120a090fe882b2418620cc9288285f742ffa76930f4d87c1c130e1f67069a95ee41725769386008214c2d36))))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x32e8ba93c567c924e2137056f822fc2d7e6927bed89d1c2924f0c01042998fb4c84e3111172f82e6c187616090504833443e6209710f3898e243c821e3b04a0828c43d361627064e82274103a08d3066985db485f564278600824249e8e1e9b0fed8241c188e16090504829c412e21e710524824ec1a760b3b0acd82e6c3f360adb043d87dec3d8e1d9b0ba3879ec108e1e4104868250414621ec105e082b7c2d7e17e50f778787c3e7e0b5704d199e4419261f63057185cfc2b2274c70b2a85a748b5216430fa1859bc10f20c790eac820e42b320cfd136d83474185974c78bf287e4c10a645a90fa1859bc13ca08d306699c3e4909a17531bcb85ba45caa0d1aa7a3c24243c761ebb052491d1e1802169d05388307414126bc90fed87a6c150e0b470b638759c121a0a2d0fbe9e51c2d420ab4bca3c5f94195237a12e395251e10021e0905f29d11c2d021e810f44857dc3fee08732e2387fd4f88e0be50abc99e44a48e6cb12cc35491e11ee4f033ed887a4af88f6cb12fc35711ea8e20b9b36588c442e88f0be5054e87e4c950e095d0aae8754c146e1f9d043987fd42af20bc53dc357e1e62220b9b0ecd830ec3b0e16092a0382822f70f748d060d8586c3c361d730479833cc2ae61f0b0ec582fcc13d60c4b1dee87f0c3e8646873b435661e18023111172f82e6c2fb60c3b0f438761cbd0f1609050493a1e8ff666b0bb43d9bc46f2e3817064c51a1e100266f11bcb82c6448cd4a878600824242fca169d0429977ec62220b9b0ecd8576c2fb60c3b064387a1c3b0e08a70b04828243e62540737fd91fec69021e410b988208410e21e7104d083284149208750bda824ec1676173b134887cf42b361f9b062d87c542f4a08650bee87dec3cf60be719688234c3b7a215128f9858cc3fea0be504399c6ecd2162a0f2d038e76cc1355a07a8dd9fd44c40e0b2d360382c7ac40f09af04b79d8946b423796b603dffec2add4c078fe18d3a4a5b154078600824242c627e110f208292413421e3b0bda87a6c109a5260bffdc7d0c3c326308b7fdd1fec1802169d0f2082684fc8547fb86008760417822d370bda85ad414e2097131c4894fc606d5dfb8600824242fea080d35058582414120cd10f98939ec14e263ed0f38825c414921e3b069d87a6c173615c70b138766c3c8209410b18828c4541e215122bd8334c85f70be5043982e7c3dbe080105f282a7481f60c690534879a43e2e1e4f05279526c2d4a6f04a07dc2a749af617d704ce8cb742dd61eeb04f5877ac3ae61773047985bcc2ae61f0b0ac58212c3fe64c8caebdc7ffcf2c60caca6bdc247c3eae597aaabdc5d4ccaf70ae30649515ee10a61eed1a17565ee10021f9322d49c3e4168615811bcb85d4c163231ab052c539ee12120be50bf285a7410a6526b300d85d64bcb6433b28f09bceca5760a3110a89caec3d361edb0f7d8241c2c4e16550594827941492093b069d85cec2b360b9b062d8309c2df608a705f39f42c11a61f1d0be9879b4432217690bf485f743b7a343d05e2946ece3760b9f040082a749d760a690ee78573c165a37aeb8ddddb6c2bbd51bb8fbf8cb743e3e5f0304f58278c44794ebb8edf92aec84c2670321d887a4c2d462e6917c852aeece067f50b95dd1f24121152bb8600824242fca0853301d82ca410e26ca937548595410660907068387a6c2b36169b0fad8276c3c8259e10ee082ce2de7709090bf2831c419ca2228b39dc2004153a095505aa8777c2bbe0aef04d182cb49a31433b8bf2832943e2a17a50532885441002090905f282a74541e549b38ad920ec18e20a490f1d824ec3d36159b2f6d8309c13da1e1d0b19821cce876583b0aaa82d543bbe15df05778268c165a09931fae83332e8771d7f196e85fbcbe0609a31ee4560ee3b7e67033b25520eec0760be5043996f6ac0770c010484829243c76093b0f4d8566c3db60bdb0b98876042ee15bdb848485a7410a617290438834a4bdb61e9b0fdd85dec2e4e1ee7050b8234c2c664b9b0b218230c2fba1fdd3f6d8577c19ae591abf6dddb6c9db55edb8ae38589cd0e54edb8b1998b6aedb70801054e8555416aa1ddf050f82cb413c635b71fae85b32c5b754db0beb85b5c3b2e734333c898324b34154db8b4e9036c3e3a61e90b1382e6c3d360c7b045385decceb540db8b4e96ccc2b8e1e9b0fdd85dec2e4e675b850b92e6c2c8608c30fe185f742dd61eeb04f5877ac3fba1d730bb9823cc2de615730f858562c10961ff3264699c0c99c1715b85f28317c3f3e087305969efa2bcb70c01048485f9410a60b0d0f18858c4873617290594831c410e20d292cd99f84452ee1e410652829941736099b042d8234c11f61e170acd8316c2c66087b05538a83c42a24b9b2a4d8590cc136169d25cd8590c118617dd0fee9ac6a9737169d063c876cc11fa1598a1cdc3004121217e50b4e8214c14921e3b049d834ec2e761e9b0acd82e6c18b609070b1387dec184e1d9b04538d20417ce1e41380d85954799e0ca505328590c541e08d30b198230c2fba1fdd2a4d88544c1366b1aaa4dc2004153a0c690534879a4149e393f0afc88b3c3f15609b8f0482f943f260b250b928317c183e087304f187f0c2f0a2b910b755ac6e3dbe0be50fc99646c2fae16d70ecb85e5c10e609e30fe199e44192616eb05518c162b2370be5054e821cc3f8616eb0f75827ac3bd61d730bb9823cc2de615730f8585d2c13961e6b068d8562c109617ab0b0d87fcc991a0b5d0fc987ffc99c21753065685b8c19260aa3047785de4dd61701b8bf29f7ac10a5601b848485f9410a66deb3835966cc14921e3b049d85cec3d36159b062d8241c2c4e0c2705f385954fbd709e53e858983adbd709090b4e8214c2d8644eb0b9482ca41a5252eb3c3587c742c4e1e270f4d8566c2d360a7b0bbd8319c100e270f0eac82ee43cca08790bbe87d4c198552eb8bf285a7410a616c30b2a9b2a4120e1f530f4d829ecbac144eb8600824242fca169d042985b0c14921e3b049d834ec1676173b0f4d8566c1736) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x9093f08830c414915c8f847082b842dae748f85a1857b4826615f4a247c32643ae61d8aac47c2004cde2379718bb83262a11f17e506729bcec2caa0a0912c882c1a9e1f0c69053482162ae1f0c01048485f942d3a085304b8904d4c7da39dd30078282411a61fdb041d830ec3d36159b05cd85a6c19b61ebb057d877ec168e16c70b5382c1c124e6bf72407824343e3a1d890572858b4145a17d30419830cc2caa1e13060985a842fba47470f20876443d6a09b504dc856f4128a0819047c5a03e18266d30a407c5f945eba6bf6a807c76a415e1600f842998fb4d3e242a70469830ec3ada59d0abfbc2f9416ca1784a3fbc268c19257bf7861d8761cd3ad6bf784848214c1a7609270af3829246fba1f1caefbc242473ba2ae1060e823b4149165f7854e87e4cc3ee3841041185d4c107a6503068d587de2dd609eb0eb9823cc79fe161b06495dbde2dd254f70f51926dc2ff21d7305658762c1a36177316208286ccaf61f8b0f758e4fc40820c98aa7bc2f9470821ea50f7588b3c153a60f70afc5c3de17ca0979207b583de3c7a0bf8a07bc300417ca17e5054e85a74c4ee0d37293b94edc2d2a0c55150091bc43dce09e70af387a743fba17c535289f9443d36159b05cd8b9a4130e0bfb0ecd8229c80ae17dd0bbb90d1412ee6791169b87a4c3faa1f633ed882b8c3c8208f70adb875c43d321f44a93bdaedc17c9627785f298edc17ca17e5054e82ecc18aa2a01237887b9c2bce0be731f687a74178a1e9b05cd8316c11ee7f513ed887f6c2e763bef0f4991324183662610adb5aede1a2a4b56a5dbc2424c52e0852a9dbc2f94c76f434505e291adafb6f169d3cab8216cce120c5b04098f69acb6f0c01048497a24c812670920db526de153a0ccb0b7588f6c2ff141b785cd828242c120d3b0618858c4149208710f2051ade17ca4ad70bbb97f5cf86e5ed705cd8766c18761d87043985f94153a5e37359b82d743cd6156b0eb9823cc3c160c1b0b8d91cdc144a08250f5b856dc3d260993055182b8c5881473785f297ac41a6d5b37845a87902d66f17e5219b828943d6e16e91a5f50cde2fca0a9d069b992843c7a16e904c987adc1836091b0fe2875cc2de615b704e585c2cd3a255710f78578de153a59d7069b879843de21e0b058585c2c3ae60cf30b79879ac1896091b195482d72f86f17e5054e82aa43f520d3725ab9d9843c16170b0f30875cc2de65fc10f358246c16ba1e3d04c957f5e2fca47d7055487ea496ae76a13b3051f5e687a5ed705cd8766c18761d873ceb85f94ed4275d70adb8209480820d36baebc5c643dc64eb11dc887a4af3af61d72cebc25dcd3af79570b048282418625406b0ebdfb5c1a6d41d7ae0b85e4afdaf76a1202057b5e12120853069d8249c2bce2ae1044e875b416da7c96b56bde55cd9ad4ad785f298d5c10e640d70ffa9c544cf223850b66bc24244b2e211738cb8582414120b9b069d8249c55c2089d056485ca4149140d7854e82d743cd61d730f1585aac10d60c1b0fff8264c19461ed51a1452d5e17ca0b1532ab8b9f2c6af17e50fee9095c11ee55570fd499c5cbf2d5557acab9c15acaaf0d1b1e549d982f2af505706005655e17ca0a9d049e858f412ee1d772b2b9865c174216590625821cc526d565784848261c3b0e1e9b05cd878ec124e2ae1044e87db451d94257854e92e5ce0ae093d0b1e859642f160c4b0eb9833cc1a361e1b173e8264ae0af343d202b5415e12c215610f205015e2d467e1704c957e5e2fca0a9d055487ea41a6e76612fe08242c127a1e3d2ea252e5e2fca0ba121cb87ea4ce2d4397854e9725c812e1e6b0ab5875cc11e616ab060d85c6c5cfa24dd0b1e8264ae32f08a706739685ac32f169d056a8b4dc3aee17dd274bc242410a61727045387a6c17361627069d8579c55c2089d314bc7db42eda7c979d7082922b92f0be504398d6dc13c60c1b050d875cc2ee615ab0f5582b342d9a24dd057a8b9a2812f0be50adb821cc2fca751705ca91c5cce2f1e61069b51c5e153a16a3360b8286c2ee61eab126e83234127a1e6d1d678ab845bba1eb6ba8bc5f943cc20d3704bb82094daa6511118889839c1736211704539785afc2f3791126e5785e2fca0c252d0b5385e13060bd8bb0bc2c642b015617963e8ddeacc2f1ed112745185e2b027a178f8c82d72b42f169d2e0b990242f260875063a87df43d7a17dcae0bca81c2d396c17854e87a4c132616e317ee5905e100208610b3085602b02f080105b58861c2de608610b308e89a802f169d04298204c2fc64fe78bee82e8c11a557e785bf85cb411fd47e7866b85b5c3b2e179704d18278c152553e78ae885602c7cf0be50ed489b4413e15de7848485f94a222311105cd8766c2bb60c3b0bb385824141273113fb383004121208532f349b39c14e2270f063885ca42e62089d0f608789c2b3608072e7387d4c3fa64d450b895739eb8221e64b673c242410a60a490f1d824ec3d36159b0b138309c113a1fcd055987872c1cf49470ffa9bd9afecf1655135b8bc7adecf0be5043994c9c2b3e0acf05f29f29c15be09790600824242fca2a0f2fd3829243c76093b069d82cec2e761e9b0acd82e6c3f360c5b0fed8241c3c8e16270fbd8309c3b361e7b05f385824141242a70f18858c42d7e09bf0f20820842e7e156d0f8e83274fa161e1d0b2a858cc194a63910f04825dc16ae1eef0b3799e443e8616913731834247ced5fa7bf0882e6c124e5ba70b9f55e9e2d3a0a130ed982df412595ba7860085f942d3a08530ab694eacdd5261e90f8e8282419a60a650fe9830743fb6083b0b5f87a6c2b36169b05a385c9c198e0d0d0526968cc178208350f2085f7410421dbd05ab826fc12ee16af387c8de5cec4942a79bc083002f94f0be504df8a83c12f20adf0acf85afca14e09773e7187bbad14f7d0b0b2a5229e3e3e35b70fbf5429e12121e310b0487f6c18761e9b05cd878ec128e311105249ac9c2ada7ec4b593c5f94c3d20865375454c9e12ee09bf150782b3c17ca09793a935349e19c6) (ReplayFast.packedGroup 6 0x4ebf856f9dafef2ae1d9b05cd87b7c101a4abead5fc20343dbd6abf84098881a957f0d3b04938579cb85e2ae0a15fc7b9c3eda5482ae5fdfb3ce39e15df0b968777aa97f1e0905f29fcfc2b120a91269f831443dea15a50bf9878a45d717f3f85f287e4c3fc209a50528877cc2fe6177306798252c2c564e172c9f5ccfec27e16911837822aa867f089b0ba95f4fe3cc21f0f0fd682b7a9a7f0a91062889aac9ebd653fb38497a24f31d793fa5a78c442b27f17150ba987ccca619713f8fd4944fe6f4e6ad6b09fc5a443e8609f4bf1fd88fc2cb15e3fb20b82964907e1658bb1fc2ba4ec2d563f8b4d8766c10b61e9b05cd8316c3ece15e70553990fac47f0801054e829448d0e6b132c4782d043d3a1de8b21fd705cce1217933f679c73c8dbd483f8400827c42be209210fa085602ffbf0801278782a72dfbf080105f282a7418d20a691c9f825e4b3bd5bdf8ef082a0c53b60a50b9efcae443c1553df85f285f943c4a162506128583c149e1e4f04bc831642f162f9f0fc55677e17ca0bc510575277e5c9216eab8efc7f6c2e767edeb0efc920c540141df8eb985caafdbf0bad31d757b7e13e215f10400878242da209d113c451b7e121217e5069d859ec11f60b0705e38289c124e16672c6f9537c14921ee530c85537e121217e50ec483194d14d58df8bf28214c9a9e1f1d0fa982794ee9e1eecbfafdc3e42d066f50b7afdb54cc1cd4f5f8fc9822ac1a3617530bf682d0c2be95b5f84008782417ca1fff044083204150217610fb08238419c20ae104c48245c112e0c5704ab8275c3bae1fd70b1b828041a020c8904bc9a97adcbf15f30ff9875cc2de61e6b068d877acee215a5fb3e882f92d4bf17e5315782e849bde7c5f0fd49c87af8bf745f0f3082d5c3f5a0b16ba2fc2f94f0be0b1522a98b9f2f0bf0be50bf29c67c3f2a2a010f738579c17ce1e9b05cd8316c178a1fdb0b9d9c87c17ca160931f6993bc1412628f226485b5c1836161b0f989cd0c2f2e1d730479938bcfb6209cb05f982114182a0850b8cfdac7c16ae0be5054e87e4c3e260bc53d8f87984162e709f2a4f82d7412861fc30b75875cc11560d1b0afa85d4c13da163332c795c3c949d549f8fc9879ac2ad61d73047985bac2e362eceb84fc5f94153a521f0b4b875e4132e571f05ae9c1bc3cd5571f868c8350c70ee1fc2bd8fc79848d5e0b16b58fc2a743f2608c5250f82d743cd6096b0ab5875cc2ee608f30b758306c16560cab0b3585c6c10461fc32a3087e4c18a60ad3064985f943ffe1e61058b820942f2e09e3059a87fb43de94a1fae0f9c87e3cc20b16a90fc2f942b4a4e1704c1898bab83f17e50fb882094144a17970ecb85c643dc61f932bf7875cc2f160ceb0b758306c727e0823064987da415a61582abf7c282c139608eb068d93b0c17ca1f930ba99c54416ca1e432603821142e9a564ea6f7c2f942fca0a9d0f4e8798416ae0b170fd487eb4e4de29db042882c54182a1615048a8208c895e16eb0f75827ac2d2e1d730bb9823cc1a96174b0ff58346c15960c9b04258586cc9de5cc53db7593be2fca1f95150087b9c2bce0be731f687a6c17360c5b0fed8766c2e761609294791324c51e734323f35edbe2fca4a6f3ab782094144a17970ecb85ba43d461df91c9f82a141925756f8bf291abc3af2099723d08f3c451e208b90ee98264c19261d990f0c879b42bc6179738d08ab84706e0b2d0efc82e6cf3e23480a537d76bc2fc9726f85f282a74147a1e83041e85a0c2d2e1f570406821cc2fca606f21d7875e4132e47a13837c75cc2dd62140b037c2f942fca1f95150087b9c2bce0be731f687a6c17360c5b05e2993443fb6173b39a198ebec51e1608a1d7c5f94db5e5daf8f129b35adb5f0be50bf287e4c178a46af041282894f55e17970ecb997dc2ea60d1b0eb9857cc2f160ccb04288e4fc2c2a0a850efc51abedaa64946bd57c5f94104a179705719db0ae55f1d73068d8b9f2c55f0be5054e944bc1a2a0ac504e295cbc3d3a58af13b0512be3d060ce914b7562be153a15f305f98a76c3ae608f3051e85a0c3b16084b062c91e841931572f854e87e4c4ec215f30ef982fcc3fe629db0eb985dcc11e616f30f358346c2b16084b0ef582d743f861e430bde85d4c18b209830ef4544bedc5e2e7d068d875cc2be62760b717d18bc4ec14e2f854e90ec42f7a087d11f7518be2be60bf30ff9875cc11e616f30f358212c3bd63316be17c3274b85f4bb7044e5b0be153a0b5d2de78208c3f8609830f0482f94153a1f9305ae8790c2f7a0a590bc58212c3ae608f3068d828ac2ea60d25059285c52b79f08010b75827ac3ae608f30ab98212c14b216590f8c8eeea9b9f084b1c6e8d542ab9f1e8306748b4428b9f4b4f05245e73e172659cfb8e785e4ad39f0b933f6785e4ae39f169d042982f8c3fc64fe6bf67c5a7410a608630bd19db3e2fba1de3046959b3e2d3a08a7067382e4c2f261fe311205cb3e3d6253e6a967c782417ca16eb0af5875cc19e61f0b0455858ac60e215890b8a878a42c521ef4a467c782417ca1e6b0ab5875cc11e6082b06458c1c46c89774f863285952ae9f3ed119bd59d3e13a21580a3a7c2a342be22faf0f555ad3e196209f0a5a7caabc10a5734f8f858322c3ae608f30bc587dcc2ad6614ea6a7dc53c2fc9754f8fb385b9c3d360c5b0b4d878ec2c764c48a4a7d8fb45401714fb5fb87b94693d614f854e9905cfc9f0a5925888200414b238dd3b0b5593e10020845053e834842f615a4fa51491fdcbaf54a4f84008782417ca088105408238415c20d01064485e5ccb1e748f05b282b8c16866791334e87f0c13da16eb3007875cc19ae0a0b0ba58272c8fee17b1394751e3e10021e09054e855543aaa0c7705a187f0c2dd61d730f85822ac2b1217ed0b7a5563e101a6cd6b2c7c2004b91e1e08bcc7d4a3c2c11598f950087b9c2bce0be731f687a6c17360c5b0fed8766c2e761609294798a3c19a2673abd47c5f943d5e1d790f3752a3e77ba4686b947c5de4afed528fac6482422c51f))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1e0f04c78763c162e171713a0878ec1a76173b0f4d82e6c18b61f670453a9604c8120be72e0b82e842f26e9c1200b82b141a1d80a1860082f942fca169d5660b04842ad21d6905b48225c152e174f0667878bc2e5e084104e78783c957e83410f1282e6c2bf617fb4310ba704122a0d15056282714129e164f7490831441622d5210627833941772f92104a28265418e22bc6ea90c78245a821f1173c08cdec6342e040fc90c5f9419ca0bb9489082513d24315f30ff9875cc2de61e6b068d877ad7d81912184ca877c44df9a121e6a08ef3382430c01048485f95278217610f708278414ae1557046b820dc3c6e1f810b8b87894422e92214310cde5df44315730fb982bcc3ae608f30b7985bac2e360b6b19bd95c44baa1922185f285f9410a6e9c1048a82b14138a1f9705cbbaf04173608fb04938579c55c2089d0bb6827b411a61633040e856cc3d66cfc10acb821e446461d794be087a5c2dfabfc10528831442fc21fe10548822445641bfc18fc9857cc53b61d7304c18b5bb9f831691138c8314414ea41df0af965f062d3a363d0fb387a6c150e17270b5a85f743baa0bb4f5e0c5a74114e0ce732049705c102622070bc964f062fca814105f285a74957e4e9705cd9705c19cef98176c082e84837e0b0f04c78763c162ee9c1046282b14138a64090bc98343cd57e090ef4e0c2f95d5820b151deebc7063e160c8b0545875cc11e616f30b75855ac1136bec199bd9dc43bd8309090bf28214c18da0a6d0aeb85bdc3f9e17df0b7f827fc2f7e168f040687894163a16276c208249bd58317e5796087ea4162e80c0f960eb30501821761044b8315c12ae1fd70b1b96d7c3eae0b1720df85bf5f301acc18600824242fca0a410b2085d443ea217890bfb8283c16ee0b370406878944b2e0808f460c789492221f67067387a6c1736169b04939e55c193a1f6d28886030617ca91410fd9a7d03be83a641422067d0610020a9d4320a990508820a510628af9041522089173c08cdede68209432b8882d7471ce09eb0ac0823cc109638dcf9a0c20043f865d5104f58560411e60b411ecc60d062ef61f7b0f4d8566c2c4e093b04f39f0bb9a830a9d0fe18208c3c862b7aeaa0c5c6c113608f30b7987dcc15169440fca0c5f942f4a093904bd855ec3d36159b0b4d878ec107679575e40645070c82a6414220af905a8818141854787894a27dbe41868d82c6c2e361d730bb9823cc1316178b05c587dcc2ad6337b3f1f699062be672af231761907c4822e7d068d85c6c11361d73047985bcc2be61f730545b490614a294410628789068c5e0a510628b710466f655cf3617771062ad60b6b047985bcc19160af34a207d106113a656105dc751065cfac040ca20c20043c121fe10bf08b25b0883c84106287e106120e0b076c20c7a6c1736169b3caba960390831e0916a087c45cf02337b18fdb8106657239410ac47010610021e0923178294418a20a910448b9e0466f670f90ac08e504168228170ac479e0610021e090ab582dac11e616f3064582bcc2b1239410ac072e062fc22be6c5c0c79ac2ad60b6b0eb9823cc2de61e0b064582bccbdbdfd818528831443fc217e1154b7b606199e1e9f061f824fc3dbe1f0f20dfbe6032b03080168c082a734b031d8738cb71606103a0c1d22e77e606101a4e97255fa4a0417361d87237f7260610a6179305c985e8c6479d1818aaa8755412021f013e7f706062d361d9b042d99e243d360b9b062d87d9c2bce0aa72ce77da062ada15d5052675a0619eac68106238edb45401c681864e8958419e9fa8184008cdec8c5e1e6b05b5831443ae616f30f0582bcda5032a0d057864a063b36375905cd834ec2bce4bb715706f2079a0217e4ee40c7e4c2dd609eb0eb9823cc1a36161b2abd6d2063c120be50fc9934fd4102478f05a187f0c2dd615eb0ef5875cc19e616f30455858ac3fe616f5052887ccc49cda0818f0487e4c2ea60d1b044d875cc2de615f30b7582a2c14a208230ac487f8472c197018fc98314d4a020a1f05feb8c04bc2e50ff5980af404194615df4580c57547e6e4230d980c5f943e1e0825235778c06f9fe795715af87c3c1546bd01d6808577dd8020a8321186b406bffeec00e680c2894f31d8d018fc9a2804104609830f69af804195da5018bf287e4ce67e0bfd7c0087c3c837e4a6f287f91abc144a0aef0551bb004150609830f69908c4195e15df5f00fb8042d5622db7d007b8061802168d0f8683344165a1ff10eef879c43c820bd51d9b858443f81fa018f55826ac2ee616f306158286c3d969c00c500c5bac3dd609eb0af5875cc2ee608f3067987c2c1596161b0b15a7006e7e20c92f600c7824104629db0b7587bac14a20c510eb985dcc15221f0b064d99323f00357ff70008208c2dd61eeb04f5875cc2ee608f335bf8562c109635c4f000c7e4c15060ad321188577cbfff08ad04c9926fccc2e65beabffc2f943d4a1f9332ff8208c15061ed30569908c42bbe1dd10b4687aac2ee6090b0fc5830ac83fd65ff84f5857aca59e08f3067985b441a16084b0b15907fe15e20a590b428ec02ddff169d2118857541706464d05da51bfe1802169d063a821d43baa0bd52d9b85f72c5ff15df04d89db6af9ff0be521bf9d3fc3b5261beba7fc7b7c15be0be520df87c3ce1fe087305fe943fae1ff17c505f2543fe2fca733f0637875e4195e6b7f0eb9857cc2f1616eb05288bc042db20822b5bfc7c2c149608ab068d85564a97d437f8f0482f942fca1f9305fe986fc3b521edf056f8203410e617c5399f831bccf7e16eb0f75827ac2bd61deb0eb985dcc11e60cf30b798282c3e160a4b04558346c13e60acb0685858ac3fe615592a5f8294418a20caf040882a442c923db905a48792461de1f2d0b8a82bc42f4a1fb105778221416ca35c8b3dfc208c3f860a8305a1908c42bbe08ad24df996fc2c921ed11877893a4194a099306518dc7acb7f1e090fc9856249a7e0ad31f67526fe3e16361f0eb98907ac37f4ebf0f87506fef2ae080d0ecd82e6c957d) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x9090429831b42cda097f064e857542c4e1e270f4d8566c2e4e0a4779e8cfcdc94c1b3d18bf282e55aaa193d1860085a745a6e097d0f3e82f54cd621e2ceee8c30043c1217e50fc983494164a1725052f82c3d2502f61141a093a5d1ea20b9b0fcf85f6c18761e874b6891abc14121609064a826543e620cd15aa89c56c4602270f166baf204c13609a1065082cec2f6a1f9b1ced879ec65a196d18bf282094144a0c1f06778268d55a21ee30b8c886dc1709aad1854eb934539a2bcd10bc587e2c3ae617730f3582b2c16ba16e90efc6f34614b20b1923e267346153a15730579875cc2de6178b0b7582dac5ace1658f268cde5c3f4215732e22875cc19961df8ec68e7d44121208530636859b414be0c9d73a88589c3c4e097f0f4d8566c2baa172705238fcdc3ae99f51d3a8824951ea2e751042f63d462ada0c9d0b1387a6c2e4e8b00f3a8c22b5faa1a751a74ba2c0576a21f9f40c86ed463c120be50fc9822b5faa20b250ed48a15d66a3082b0515875cc11e6157306858212cbc7dfd51f7489677c937e0c1b048d875cc2de615730b85ba6436aa34e8706007554610020be5054ebc94412aa15550eaa82d543cae0c7705ef820fc187e1e3f048087c043b3a92817b0893a5c17361e5b0bed830ec3d0e1d870673a2c0410e60bc50aefbe9443e1e08ad24df8c1c43cc28651cb80ad203f4a30c010504858243e6247fb0f208d2043ce271baf928c2f94153a1f9358c8b2144144616230aa9828dc3fee159d0529821cc178a0c93060d8286c2c361d730bb9823cc2ae61f0b057582fcc13d608230ac18ef746f2efd80e428c200418021e095dc8b6e443ca2095106a882d4415ee15f70b0082c2481ee92817b0893a5c173617db061d87a1c3b0e8b010bbb93c0c115a5e87069b6ee462fae5b5eedc8c2f94153a1f9350c88780c12060aff04ce85e741786f611274b85bac3dd609eb0ef582e6c3ae61773047985bcc3b0e15730f858762c2b160d0b042587fcd16020bc50ebfb26458622e9919838822b4bc7dc9919dee92d14b11df1918b85978fb632316030feb877dc2ffea1919507b0647fd22b290c0c8c7985c521fe919f288c6856422c84110bb7ba46115a0993065185a8cddd1f691860d893a5ad231d730ab989b43cd230b2d349369a463e160c8b0545875cc11e616f30b75855ac11367710e548c79ac1a365710f948e2805b901b291e2488de5db822fa20f148c2f9410e6fc90e148c2d043c421580fe48c2f1539223bdd4fa0672463e160c8b0545875cc11e616f30bc585bac3ee6156b044dbfc438923cf110f858322c15161d73047985bcc2f1616eb0fb9855ac11362a0f05fe82a743f26ff110f018c19bfe232e7d0fe18208c153a28171c8b99bc39e233bdd7388adc43ee231643063c6dc4617ca087305e2a7d03ce230be5054e85e7410e60bfd05e28aeec2dd609eb0ef5875cc11e616f30ab98762c10961ff325479623b86230be570888580c106e0bf70f178757c147e0aff05ff8263c10fe087304068aeed250216eb0ef59e55c3ae616f36e08ad8443e161ff30b7e8ef7418a21f1105e28959bc223fc1171088ef7564221e0906288b5043e22158973c08e504bcc232b8fb08c579de421b611fcc0a4a0454021ee70af387a6c17360987045391bfbb42317b504c38761c3d360b9b0f73bc84654024abed908cde5c15e62b971ad0788462be63e510eb9879acbcc1fc118645bd0446341dc1185f2821cc577616eb6608c75cc2ae63796fa08cfb44bcc1b411848485f9410a609736f60ba784124a1f2504528315c2cae08770fa787a7c133e1d5f05af8237c19be179f0b87820343f521e257c20859542fcaabe11bcb855cc3ee60af30eb9823cc2de616eb0b8d82dac5cfa337b1f908208c10dedb6156f06af8617ca17e574e0824541a2acde10af987fcc3ae616f30f35877ac66f63e517b50821bd5bc31d790457737862fca0a510628b548410de1d790457bf605b882d5410eb98cdec2dd6db6104117a7862fca169d40f0857743bba09370507859fc171e080d0fd4ba30303c30be50bf2b8384101a0a7f0f6f82a3c16ee09cf046b8277c18fe087f0fab82e7c3f521e256e7082e84f2ae1db50b4d8766c10b667090f4d82e6c18b6e9c10fb38579c154e0ac50bc99005c123ddce1c31082f95d3820915068a82714158a09ef048f88c0417360d3b329f85f8dd24217e5052883145aa420a910448879bd97020ce53d478d27c3d5de0e18bf285a7410a6c0610f6e827742c0617030f818220c19061fd7061b85fdc2abe0c3f0bff831fc2b1e1fa90f12a188536c1db61d09087e4b36c3090905f285f9554c2d9613cab85a6c13361d9b0f4d8566c1736e9c10b1387dec1a760915064e8294418a21f6d0588b54841492176f0ee487b9410f21d790448b2e04175dd96185f2a25843fde916104e2a030312c391610628a85842d22176ec8b0c2f94122ae9c0d0b0c2c4412120be50bf2ba704158a0915044f8294446020ce50ef082e6c1a7608fb0b238224410f21f750ebc87db4175e0a490ee4b2e0354c315f30ff9875cc2de61f0b0f358346c3bd63bdd173ea030466f60be50bf28f9442edef6a105d7875e4158a09c55c308227c3fde09610bd2be504b5c2508edc30c300417ca17e5056282714113e1fef067285e95f28216550b088f884120dc061860082f942fca169d7e50879542eaa1f55046a82f7412ae1d570f3b85a7c147e0d3f04ef8223c3f521e25255fa0d0417361d870bda82ed4174216fd74e0824541a2a0ac504e28587c2ddef1a105379b97c2fca0a5106288778416222fe168d0a16843ab217a50ebc8c3bb0b430a7b0f3d87a6c3f360c470b1382cec3bce5c2f05ba7c6867ca2d5210628746862fca0ce55b50857cc3fe61d730b79879ac3bd61fc30b21821e43af20aaf7b50f35057f81b6a18bf287e4c14a20c510ef08bf85e5421d790557bf605aa82dc410eb985bad42420822f950c5f9461de08790bd28590c155e1fc31a74bf603f9430be50bf2a02842f2a1fa9058782cdc3e1e) (ReplayFast.packedGroup 6 0x1f937d4482315cb120a230b1187fdde0119d898ab987dcc7a4e1d730479832c43c160c8b43d888d03cb1321510ffa82f94153a1f9348c48780c120615f704c782f0d19121da90b758b9256611918985f2a7a24176e0b0f0ed4bfa274212082b6b48b64233d13a68967447ba27f302080d734473a2617ca087375f8a724477ba80c0cb44fe605cd134e972e0b69a263e6e0a7721a2b6ec3f51308010f04bf8242fea988905d0b72243ca2095106a882d443d121f37053b857dc3feefc898b0082c24e1eddc89c644ab2243cc20b0ed644e12243cc21d8ec644c2f94153a1f930f018240c131e157958d889b4309130be50abcae2272e123796ec44e5c244da1988985f2825e4868af089261cbbc23e1130be5054e87e4c3c06090304c782f0c3b5216eb0eb9855cc3b8ab308f784e3c245d76b708e784f91c4ce118f09cd84adc23ee13a6911dee6dc26191e080d054765c262ae61f730579975443ae608f30b7985bacf6a19b0985f2876a5e612080d0acfa0c23e6130b9f41846cc2613d61deb047985bcc1a161ff3488460c263c12a0f10eb987c2c1a362e7d4a84877ac7b7216f30ac487fcc79b59509e54887f0bca131e0904f58f6e411e6158906859ad3bb213082b0515858ac3ae608f30679855cc1a1617f34884c27c5f41215f0d084c78243f260b25142b7f8270ee2ee09710477826114e0ce720eb7b8263c120be50fc983494164a0bb70587855e43b5208730be2acd442e29fa0984008294418a20d4115067a8261802169d04098304c2fba1ebd05da822842d69e20985f2a302414ee15f70ffb834dc2af21dc56dd87b02617ca17c54d7885bc318132a0f6c047d026160e0927157082274121217e504299e4fc622215b314577602617ca0a9d0fc9bbfc4144616237804c763c2af21da90b49b802618361e1b048d875cc19e616f30ab98312de321eff185f282a743f26c7f10f018240c131e157957d887fd41785c7f185f2855e410e6ebf16df8c7fd5c5219bf18ab5bb1c3d7e3bdb11bcb6afc63c1215890ffa8e503e7e308010f0482f9410e62b5d4d78a94c42be209f10fa08350415a2daf10eb987c2c14961e6b0ac485564105217910ef982fcc2fe61ff30bb9823cc19e616f304a582f2c2fd6161b0b15877ac13261e932f508d0fc174a424116546fbc610021e6b0ab582dadd1621d73047985bcc2be61e0b064582bcc13e215810f04822c509e21588ed78c7fd541e19af18f0585c2ced421d730b798246c13266aa11e7f64bc6153afcf10b859da842de6ceb0fe78c7824153a15f104f887b44116215890f85875cc183631e90f4982d74177a37b0e278c7fd53e8184f18400878243c920ad1150685e43d1e30c010bc08310413bef61105cd8756c3b0e1d614bb8683c610021e090af98782c14a20c510af8827c43c920d410b10820a45641b771863187e8ced9d9771860085a742eaa1f551b7161dc618020be50bf285a7412d215690eb482da43e6e174f0f1785cbc108216dd0f07855e43b522ebb6ab8826543cc20be50439a94c42c9ea2716e38857ebaae3f6b17cb8879852162a53155388593bf2e317e50f8abe9c42c9e1e6145c085f951ce21f8f06328c444173617fb57388253c128a1f3104f88f49c1616205135896b9c6e69eba314bd8639c63ed216592fe08a05c2f1609d10eb9abcc42ae65edefd38c5f942f4a1f8f0f3087fd50c81aa718bf2a89c43df63d950f4d87b9419ca09e53e34689c6120a26fd0f9183345ed220992ee38c2e6dec2209cef638df93c1539ac718f35855ac3ae608f30f0585e2c1916c230f238c7f8d8301a4718b75827ac3ae608f30f358212c69f598718eb9823cc2ae61e6b0425bc1c6c82e34fad838d7b5c17361d9b3dfb781c63c3e1eef118082e6dec22173edfd8c22843c81dfb184f89cf7c2f09efb1ebd8859635f6316eb04f5875cc11e615735b5875ec6ec7e0a58cbd8d853c18960cf3058597b7b0f6316d10af87eec6f2221e40ddd8f46c41939dbb18400878243ca2095106a882d443bee080f69d8c5804161246b6f1d8c7e4c13261e93360b8328c9a4dbdb1d6d882a7415e62d491e3d6b6c6153a15730579875cc2de616eb060d82dac3d2609931a1f820f46111b9b18f049ff7cbf82178b062587b443ae60cf316dd6c6c693be0bc2e8d8c589c73521e26f0d8c78ec16761e9b0fcd8311c108e2850ef58c75cc2ee6178b05c5a3ac39d63091b1da863ac619320a58fb58f9ac417c9b6b18f858342c1096c230f358c2c545cfa0d1b0b8d875cc11e61e0b0bc587dccbc7daab18b75827ac3ae608f30f858342d046192b1ae0b91bfbc563ecb1253068ac62cea4a60e158c30041212175104688283d69621f76f658c291d59633121064e732c62ba224e97458b12c36963156d0ad6857542c9a36a91570712c6153a09930b518328c16ba646116b47a2c63cd6156b0eb9823cc3c160c8b12b4742c63b0e8f50c858c2f94189e087315ae702c610021e090490822c414b21589116d85e2b5e630801054e8782c16161d730679855cc3cd60c4b0ac08596414b20ce93d0b76cc62ae61f730eb9823cc3c160c8b41187ccc610021e0905f282c545cfa0d1b0b8d8226c3ae608f30b798782c3ee60a8b0af8a54c413e1f53184848214c3d5a6d00ca98c57443da22788d298c7e4d42628b8104c98e17c1546175331d085c6c11361d73047985bcc3c161f73054597b7b42630be5060d8246c42de1d730b7985aa42ae6170b2b30738c62fca0a2523578a8043dce0be70f4d8316c3fb6173b5e407e8c724620be4dd18c2a742ae60af30eb985bcc2f160b6b0b2c829642dd24b10c918c2a943ed21ff8d118d6d7d1861c2319838978fb046330712b0b7f0c612120853069d8249c4e820c6d053682c731863e691047bb0643686363ed7818879c414e21e4117e7829243c76093b0f4d8566c3fb60bdb0b4391fec2c11f03184298282473ba1fdb061d820743d360b9b0469878ecbbeddfd1a42682d743d4a1e6b1527976831fa3d8d16be8824958321d7d1eee8b06432fa3)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xcde9dcf487cec11760cbb0f4d8566c1736169b041d82b1dd3d20808dcf4c30c5cc91d9e98bf28319523d1e9e98f3887735f761c9e98600824243c2216111bdb8292323d30a651530787a6ede20808d0f4c34ec124e15e77a987fba759620cc6df74c5bc43c161d730ab9879acc82eae70c774c30043b360c3b0f20858c43fe1e6e984bba1ba34dd31e0b3dc88342b0dd3159f7d74c26fd35d1bae99deeb8123b5d3f4e9054e66ba62d7efce8f574c7e4c8fee73f11b1762ba612120d3b0b3d823ec160e0bc704938599d96d20a48fe74c7fd4dcbe97091bcbb2525fd91ace9844e85db467798ce9e874aeb23e9d315732ea88e39c3ae617bd13ae693a6153a178b0425875cc11e61e6b04f58cb7416b9a8e985f282bc417f20cb10b5288d03a1d30b190b5893ac3c1d3ee8905cf683a63feab368e074c30042d3a1d9b061d8321c3d0e1d870453b7824c812160905049705df6d21e4104d087ed43d7a0d34fdb4c30042d3a1d8105e087ed43efa16b4e5b4d11cc2fc98b6985cda9603e6d3215151b46cda6dcbe97091368bfb23c6d31691566468da63f26996905a9857dc65ba16eb04f5877ac3ae608f30b79855cc3e16084b0ff98de5d4ad33bdd3378859643feae048dcb4c300568620908ccb4fb9a4101a1d7744b4725a6a01e0be4c4b4c29fc173ed8a8d8b4c5f943f2a494ec8b4c5f943f2a2a010f738579c17ce1e9b05cd8316ce3bdee698bf2b9ea43ee2b1a90fca82094144ad469753497b5c17361d870453a2c043fea0b9f51347a9a63fea1e090fc9a89a41a4a0b250b9285d7d2da21f9ed134f0644e91a0c9f060d8586c3c361d730479833cc2ae61f0b05f98312c951dd46984008782417ca0a9d0f28835443d121ff70580856dc3d6e8069278185ddc169a09a30ffa99e44b49e1ee33b7bb7f4300d35ed705cd8761c114e8b010ebb7bea614b216590b0c85da418f20b390588877843f21e7a984008782417ca93a90f28825443d121ff7069b876a43cc20af10f058342c3fea7b90c9d4c2f954b520b0f0ed4879854212082b0515858ac3fea1d730479833cc2ae6084b0bf9a56a6cde2e0490b2c696a617ca0a9d0fc9b62a42b3a0a533a468763c3b521e617654626a62cea15d579e86c6a73152a8a94354878ec1276173b0f4d8566c18b61fdb04c382f6c2d0e0be70b04828245402b0715aa8bcaa43f3e0b2d062f61aa61212aca95838bcaa43f3e0b2d062f98fb4eba2f030f954ee2a4153a1f930ace8294ce91a0c1b0eb9855cc3e1637974e54cef75d9531ff546246b2a654021ee70af398fb43d360b9b0fed9fb7d9a52b8a905bf82cb411fdb8a98ffab0643b1531ff550c8662a63b3661df7f246a2a612128f295f9487f6c18763e410f4d82e6c3dce2a015838b16049e05bf298b0482824c7124f0358389877cfdbd8f298f1d824ec2e761e9b0acd8316c3fb6098705ed85a1c17ce160905048a80560e2b551278162ca62fcac3c905d987e5454021ee70af382f9c3d360b9b062d87f6c3b36173b0ffab14a39a53160931f6af205ff91b529cd14834dbaa5308016658856057de292f0e294c2a743f26be2905118588c2aa61d530ffb8567414a60893060d875cc2ae61f0b05f2855e477ba379746246f8a610021e0905f2aa8a43ca2095106a882d443d121f37053b857dc2c020b09387b855e53452d649069b668a617ca1da976046a8a617ca0a9d0fc9ae0a43c06090305a9878bc147e15c30b75827ac3ae608f30ab987c2c2c3615791dee85afd8852098f3cab98fb4899248a6e214c2f942f8a26d159846e0a642a20be56fe485d3c2d3ed0290587876a42f8afe88e814eff242c1263ed5e409fb7dca92ffc986689c56b7f9379570acf77f276f92a1c8cfe4c2f942f8abdb15078acc243ae69508dbe4c2e85e7921e6150a482f942d9e0c8f31f69132579027edf0f0f87bbc3e7e0cc551187cf261802169d0baa87d55c79309df51e4f27242dbdc3c985f2b4e243ee2c2490ffaad72513921f370ba7878bc2af2a190dae4c300417ca169d0baa87d5414ee169f051f855e5b39316df04efb27241742e290e4e4c2035b42189c9e664960e56393215121a2bb324c872a1c9f5649b97dee12fec9840082a7418a208910548b9e0575921d730b7587f0cae220943044d82d742de67f5f0545a7323759308010ab987c2d3991eac9840082f943f660b15173e9c3e41a36089b0eb985bcc2be60a8b7e64c314411220a914e64eafc42b01ecc9b21cae22359931f43055c7332642a2e8c905d0b632417ca0bc50f04a13243d12dbb0c264f8a442b3eb8c9a0df82e7bb19316bf4c64d06fc10fde8c98bf282a743f26f349046287894104a8f490f018240c16a615f704ce87c7c178616eb0f75827acde8a1deac7a4c2f9410e608010f04aed243ca2095106a882d443d12d3b0dda4e2d25ec220b9b0ec3b3a25bba2159ec5a4c2e7d9d11f349dca482edc12be9d48c9a4c20ac14561d730479855cc3cd6084b1bcb8d3eb3a930be505cfbd84417361d8772a4821cc2b3e4a6f47e87952617ca1ec50ae28307c46020ceedca4fa5242d7ef251043f7a5278292b14967447252739223bdcc4a4d779c3e2a30eed8a4c2f94158a09c57038a85278622b290e0a4c20059c921e08ff24c24242d362e371bac87a6c2e526dece724c794412a20d5105a8bf223ac930a773cab825dbcc931e11792485f938c930d1b0b8d875cc11e6178b0fb9a6fc3d4930be50fc982a943ed2d248f924c7db418ca15c8e924c5c5477ce3116f124c5c6c11e64dcee124c2f94153a1f9305118588c3aa61ff70abc8a83d70918c49860d8286c2c361d730bb9823cc15d60bf304f5bf6056711b849f42485a4d98220c1af424fee243fea0be5402482c54182a16152f2c85a4bc09308010528b0a4418a18049cfc48312c19e61e1b0b4967e2610021659052cb5e242b021e2153c483143af13080105a0829454f130bf304798586c2d25fb898ab9875cc18361692cdc4c33ac2dd6b388d5c4c5dcc11e60aeb04f5ace262b060822e9c4c2f94153a) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6f5f483cc7fd5bcb1e079c6dca01e4527e88b8c03cc5f943f260a1f0412b1ee42bbe09a304c98306c2c361d7304798346c1456cbb90ba971ee7b7726f5f583885fd5bcb1dbb99500a45a5d77315e71ce49e55b97731e0905f287a941546171504c98306c3ae60a0b0be5822ac2b5641a10666878a43fea613f0472636e63bbe0be50bf2a3ae43d4a0aa304c98306c14361d730bb985d2c1596deb9050f9c684104a097105fc8334410121fdb0f4d85a6c3dce79571500acc03bd7392b90f6fac5a4101a2e5f3cab63ae63f261753068d82c6c3ae617730bc5820ac2dd60c1b040d87a4c2bc6d2b9555cc2f94154a1f690b8a87a14727dd2b98ffa890bb25731e0905f287e4c18360a1b0b0d875cc2ee608f30f858292c1a36094b0f55828ac77ba17531d80875942aca1edf0ac485565d4920caf645cb24e42bbdc8b985e89fa8311731e0905f287e4c6b6e09e3060d8286c2c361d730bb9823cc3e1615ab068d82b2c14563bdd046685b3413da0a290f98856242d4a171505b285a14110a17530f6f8296415be0aa3040682e84fa7e0bf91f20833443fe1c3399bcbbf0e3067362ff050f7f4e610028b294d78af6c4c7ce15ad0b5689b45aa521e7f6a9cc7ac5e7e21580f29cc7fd4dfbda5398bf28214c2d361d9b0f4d82e6c120e15e715008c73b9273156d7b6c624e678a215f2f89cc854415be16bf6aec644e63ba2474ef09cc20042f161f8b0625875cc2ee60cf30ab987c2c13960acb05858c1c551d2d0e933a7658e7df620800f31cc55cc16e61f730eb985dcc11e61e0b06658572c191626275474628e61582bfb0f91cc24243dce0be70f4d8316c2c4e173b1c76608e6178aa038fe1cc2004153a2f01052c833a411d24616e61cc79ac16d61d730b798782c15e6e439840082f943b5263e73967857c37073e83913a0760e6e27e17e4cc1cc77156821e8398f1d834ec2e761e9b05cd8316c3ece08a705f39e73b4073f3694594700e62c42c968c01cc20043c1215890408820a41a82c968d7ecc57cc2dd60c510fe182c45ee21d7d9fe18bd8432fb30be5050a878541a2a2e7d7aec85c6c113608f30b7987dcc151626d169207cf677b6226d14fe474f6617ca1e610ee2a7d0347b31f710ffa82f9412f2a1490adf777661802169d0baa87d542fbe163f71e47d7665dce0be4daecf4565abb3337b0f35855ac16d61d73047985bcc2be60c8b05798ef746f2e0c510548a9b63e3b363ed209a9d53cf39d91d9a5aa92f13c3b31fdb0b1d87a6c18b617270f7385b9cd39d9ed9ba468306d18921d730f858ef73edb31759572c6db662ada0bfd636c65b66101a271305da69b661122e780e36cc242410a69e596e6c829b42bae1fcf0bef85bfc13fe1f1d0b138249c3d360b9b0b4d8761c197e080d3caba5f43b9b30c010484b53642dc215e10bab85754101a23e0ea6cf43643e9e099f05af8337c3b3e080d064e8589c124e1e9b05cd85a6c2e4e1d873caba2c03a1b30c010b4eb85651eb2c7590f2a85d543eaa0a77046785a7c147e0d3f6ce463d662d3a0853069185c8c2b7ef6810406bfba38eb3c3594dacaad643c5e172f7eac66d66107e1e3f7eac6ad6617ca8b2969acbf565c6b216bee9acc2f94137ee359a0df8a83d92b1c3598434b3564159dfd59f6ac87cdc2e9e0ccf50c87b567aab20adf66acc2034837e2ae105cdb42c3aab38b295cac82f942b3e41bf1507821cd46d1b959f8ac8231417ca895920dfb256610e6f368c4acc25ddb151f159c8ac825dda2b3b88950e464566101ab070f0acc5a7410a61703044187afc101ae2b0ef2cc2e852b019e598beb828dcb6bdae59d40ca36643c760d3b0b9d87a6c17360c5b0aad8589c2fce1d9b045382f9c193a1f1d0bfa82034103af45910a882b3c137e0adf0b6f82f943f2642a7046282ff5fe320b530beb857dc10e6fae8fa2cc2e85db3221510f5faa16418461637040782cbc3ebe093f05ff82ff5c521a8598bf285a7410a608d30669829945b22166305fe85f74541e1dbd77cc826fc15bee798f7ccc2f94153a0a2f05ce9ff7c3f16084b0439aae23cf330be5054e87e4dfe321e03048182d4c2fae15f704ce82f0c10e616eb0ef5a93a43ae616f3052c859642ae61f0b0ff9aeba3bb3309770acfa8723db330c010bc08310416c18d998600824242d3ab8190f4d85a6c3d760a7b0bc385b1c2e4e1ee7050ba3a642eaa1f55066a858fc167ea3c94f4c85934198e0ac70acd82e6c3c4e0cbb400c67a6612121df106188a3b414598e998600824242fca169d0429b4c65790242a705ca822543d2a08257d8cafc643e3a1e2704938566c173608bb05dd855ec148e1fe75cf48292414e20ca90ff8a3ba42c6216a104c8828b4171a178d16c8978f5b1321703064187d7414321638ec4cc5a7410a6c7190b3a8234c17fa0adf2bd385f7417061d750bfa82b3c2d7eff19adafac7237e330c0104848307414920c315cf487fc419761e710ee682e6c3c820ac73c8871c66101a565747a87ec6617cabb198611858dc101e0b2f0faf824fc17fef31984bcacc6617fad8a8e98cc5f94f2ae841905ca822543d2a1e25051285fc417e21ebf0adf83004121208534d0ca0464183a081d05248234c3c22b9e90bc1832ec157616bb05cd87e6c18b617bb056382dec182e0b3939e685b041431811986008242410a61f1d64f48789c48c2159b05248291c198e096713db87904186a1675047a8353417a60b830eb1668663d7e0c01048482d6538321f1d0f138566c1176157b5cf482924195217210f208330470219c1984848214c183a081d05248234c3c22b9e90bc1824e415761f9b05bd61067d0321ebf5ff46e06612121f3b0b13a0063d03379570adf6a06612121fdb041d830ec3d36159b05cd878ec11760927400cee7a451da1f1cdff4c30041212fbe97bf487c74183acde905247dfa612121e2704938566c173608bb061dae7a5c3d1fbe986008242415821df1061882924183a1f1d0b138789c3d36159b0b4d85b1c3fce1e41045085c84145ad9e9153085e345b21) (ReplayFast.packedGroup 6 0x90250434831a414d21f170b9b822dc1a9e0b4f0467828bc1a5e8a256692829543f5227417e188583c541e1e3b059d82e6c3d361f9b0ec38229c188e084744d4aa0939a4b0be50bf2a4a05ec22b61105cd8761c2e8e0ac704bc82f1410b2178b0fc58212c18961d730bb9823cc19e61f0b068d82b2c14561e1b53128573dca7208ad05968583c3b9e3bdd58b4ae5a4104a0a250f27baba4149da6258b4e855b42baa8f51786285ed44f42173d7b40827341a198a2585f282e853b8a160f0abc85f143b52c4253fef8212c11e60bf304f5bcfe4115a15cf0ab6857543fea0a510411877841506d680e212c9d04ffbe084b047982fcd504a15d544126a0962b9e08ad729c620962adae1b10ef087fd414a190258f0482f943f2681c5049283494164a085705db87edc2e9e169f04af85d7ddb8a0ba10abca7714161e17c50ed485c55778b082b0615828ac2c561d730bb9823cc19e615730ec5879ac2b16084b0bf9a4d25867216590ffa988fb3b8bc6450bf27b71617ca17e55ae282c3c3f528238dae2c2f942fca17c5501c82aa414aa27417e18878ec16760b9b10a887a6c3f361d87045385c54188e084759a8a26a4115a1f9ec0e2ebb1412ae0a77051f834fc42a2d8a8d762ca83c2fca0a9d0fc9a63142aa60a370ffb8303c2e5e08df0ace8294ce91a0c1b0f0d8246c3ae60cf30b79855cc3e160c4b0b85be31540720a550fd489d05f8621d8f0f1d82cec173621510f4d87e6c3b0e08a774c88311c108e89a905bf7e31617ca0ba10abca72a3318bc0c5062b85edc3abe21517e747c3162d3a16c3169b831d42fba45a104017031642a29f45044b87cdc3c5efce8cfa2e6515f68a165105fbb4fe31e8b08ad4d78af6c410020be5320bab1c59962fa450ac07ed162fcaf979501c829543f5227417e18878ec16760b9b0f4d87e6c3b0e08a706238211d13528d450afb8cb74131e1d7f0456abec31a8b08010f04bf3a43ca2095106a882d442c020b090bbb834dc115a46b6cca2c2e85f2f20a9d4f22857dc133a179d68a2ccb7549d216eb0ef5875cc2de615730f8587fcd4ad19e458400878242fcadbf10b288794412a21ff55374b25a41a6ec6458fd4a4a04f2adfa45fe78826a42d523071605887c2c4c921d731de87c916180209090b4e8214c193a42310b13b46c43d360cc10f1d87b9c3c821f21045082ed4167a2219060e82074149208d3046482f4cf4b1f8458ab68575416e9d84584298249c2bceace9157072116f2aea038c422c34b42b5a16ad0fd6820043c12fce90fb082384162e0cd70b6bb8ec42c3608f305f9879842f21f785840085f94153a1fff0f2a825542aaa1d5505aa8795c2aae0c770b3b8333c3d3e0bdf0fef830fc127e09010f808767410ba9f05055482954152a15950bca821543f5217a913a08f6543e1e1e3b049d834ec1676173b0f4d8566c17361f9b062d87b6c12f60c470b1387dec2df61e7b042382f9c15bebe850696a00137d0b1ff50f6f8214c101a1e617142855b4163a86850f968777c103a08d30669ad2030d0b2b5d1057926fc18de0a590b0cabf643ae61d8b064cb942410460a83515878a162bbe08ad15ae882bc937e0c6f0b2c829642ed2161957ec875cc3b160d1b064c87c15ca120cf9041187f0c150616430bdc875641672efa90b08877cc17e617f3059885dcc11e60cf30f0282b2c2c36162b757482bbb3e0b0adf0bf2bc0141a5af2050f87a5c143f2a9678cb82d6afc17ca17e50fff85b0c3feaea0505a68b97cf2ae9a050aef87b7ddb02f611274ba0d04acaeb3d105cdae5a56602ce310f2d830ec18f6174704e38569c112a0a1f057782434134693d10401877542f6a1f350accb381477ba1ea90ad487c2c1116478f0eb985dcc2dd60cab0b3587f0cc27e1fed0b21831bc3dea0b11063c738163f26f291468087f0c16861753068d875cc2f16082b060da6e25557247f6cd02f1c643dbdea058eef82cb42bbeb6d90f6f7c81617ca1f2d0456876a43bbe15df2d5f8b97c3cc21ff57c028a8043dce1de70f4d87e6c188e08470f6f857542ada167505ba96f7c3ae9f805af6b87b7c17364e972b2b8796c18760ce743287c0162fcaa3f9062a82e5537f21f0f7bfca0016d2c215ad0b568777d06721f050fc98798456bab7f8fbfcc7fd577f1b7f9fbbc87a4c13260ce3065185d4c1a36deb1058d6efe63dbede5945fc66fe63f5a76bf0ffa87b7d17f3080d6aa87cfe7f2f2e5397e7474fe6122e08b70b3bbf3a347f30c01048482f951af21da97cfc85d4411a20917045b859dde7b2bdb11368b54a42fea1f770abbad2c416edf9f9840082a758ef215550eaa875743cae1f010ece8217415beff79697cbbbe43cc22b5d0ffa882bc483e448f052c7bbe63f261753068d82c6c2e36089b0eb985dcc11e616f30f058306c171615cb0fa582a2c3d26099338d08798456ba0c99100f74be7b1f21e615e7c8264c3e465abf0ffa8d1e379f30be5060d8586c3c36091b0eb9823cc19e616f30f85828ac1896170b6fbc85c5413e21685052c763e63c121f930ba98346c11361d730b798782c18360a8b04c98798413e22a7916e47fde63f260c5367bc77de63c1224e904f8825245b91cf798f3087fd56901f779860d8786c3ae60cf30ec58312d1d61c779e9bc82d5c159e08014d78af6c5165263e71368b54a44abed539045f74de746f2f979729ca2ca346f315ad0b56be5e410020a9d7e9c831a42b9e1dcf66bcc798573618d79c2bc821a4112e0cb706678783d16521fad0b67615e772f2f9798ffaa796372f308010bf282a75ca72fce90f2a825542aaa1d5505aa859dc3e021d9d042e87c3c15be1fad4c3c82bbde8f2da7904c9a99e4143e0825683ca59e6b31eebb91500699e617ca0b652f2c85a943fea478eed3cc782417ca17e504d18577d8f720825050f82b8c16ca1e93060d979643ae616a5057c87c2c13960a9b2bfb8562414527c44fa3cc2f943f26e079060a8585477ba5e5905458264c2de60aa3219f661e62fca0a25683c85a5414e6598f529c9e55ba0f3))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1e6b19bda79932eab0d373658b60e34eab87554c1c82f930eabe35540f0a6d551cca8354cdaac85ed4c82844105f282c542c2a09a962ca9233c66f5e355e52aa399503c283558f30821fc17caee89040693a5dc4aaf409108b9705c3efe0b9b0f43b7824c8121f230fb1ba8243e3e09b168aa875fc2e5aaab115dd828543c2afe54e8aac5a7410c6156d0aea85f743efa96d8ff2ac5cb541e2db3104f8b7ec43ae6090b068582c2c3e16174b04e585dcc11e60cf30bbc9658415960bf30625ade95c0921ff8e52ac2f9524aa0b1540f0bc70460e19255e62aa0783c4ab080d274b9595de8125c1705cd8339d38abde096b8a9902358ab172d721c731563c121e6153208294418a286415f208b9f5a0aa337b0f35855ac3ae608f30f798782c191680391ca087925f501d0558400878253922dae94ad485e2c3f160c4b0eb985dcc19e609f30585a89931f2b0be505ab825dc2d7ed39573cac76a43b8ac7958f30a9905088286415f208b9f5a7b1eb958685823cc17e60c510548822457591d395d1ca8323b272b169d5bb88214b472bbd9505d0ac84571ca166edecac2005bb32337b0f35855ac16d61d73047985bcc2be60c8b05798ef75f991c595ed74af1930b2b0be5068abccc3732b0ac15732766563c121f93069282c942e4a085705db85d3c2d3e095f0f8482a2412a6159f707482f943ffe0ba1684a85bf5392a0c5f67849e55c66f609fd0587879ac12d6156b0ed4877143ae617730479857cc10560b2b0655859ac3e5617150ff68270c3d860c51053a85bd411220b34ce4ac2f9466f61e6b0eb9857cc1056b8c90587876a43b8a88950b8a87e7c13860a510ef082e7c101a156d0aeaaeec3112b0be50ee285cb59871d095c594ae32417ca0b0f0ee29f515e812211705cd87a1c114e0ce76f0499024b82eeb1505cf75c562d3a79cf0ff187b9c2fba1e9b0f5e8589c176a0bcd044e7ac57d4120c1f39a7b4c54f39e42bf791c74c5618be172d04d887e7c70ae3b5d053182c642e320cd148ec833bb5a2b1e0905f287e4d4fca0ba17ff2b3854164a085705db8353c153e169f04af85d7c2b3e15793ea2bd02417361d9b05e282ff4f2ae0b0f0ed4aef1450adfe15973e85c6c11e6156b19bda52935c2b1da952527385610020be50439ba854130217370467828bc1a5e0acf6d0aae856101a1eceed0ac2ff5342b8a250f677a85617ca0a9d0fc9ab05412ba1553051b87fdc2b3a0a5304df855e4541e9c156e0afd69414fd9c158bfa82ff53db1ac1585f282a75702a165d0beb857dc133a179d0abc82f94178a0bfd68a26e057d02a0adf4c0ac2ff52cc9e81590a8b4055602a17f57ad287d5b602b0bfd4f2c74057c02a80150ebb78056541eb31905febde13002b080d7ad27ff9610d208970f9b85d3c199e1e2f0b9785b3c42a20bfd714885fd5cfcbf5a504e769f9617cacbe504348225c3e6e174f0667878bc2e5ef318e5f2c2f95cbca173706a78233c145e0d2f043982b3c17fa0be50abcb37942f8a1da946f2be7e39bcb6f5f0b0763796115a1f2d0ae78773d8e321ecef2f2ec7942dbe0be50abc82f9410e689e50be282b7c16ae0bfd7374627977cca0c8ef8f2e0b9417c9b1e585f2b079410ae0a9f0b4fa0b9383cb08010f0482f955dca1e810b44829dd05c9aee5eeec82f94153a96e50b2e85f5d05c996e5840087825f1caf4e5717282a043ec208e1058b82f942af2b2e50bfabcb97b74a1f56d972e7964b4be89392f3078b9617cabce50f87a0b9610e6fce59507a139379cb0be50abc87fd519ca1edf2d5fb6e9319cb0bfd40c87d39617ca0a9d04ae828dc3b1e08730be2a139617faa038fc72c7dc57cc9b8e5d472858dc101e0b2f6f326a39617ca80e5043487cdc2af2d0e58b67b129417fa09cf1029a6a9301cbddd95f32aad94159ec765056fbdd942feaa7650b9f7dd9617ca0b5704bb855e5cecb9b654a5269d97129217e4e3b2c24243b126d532c4985fd536cb0b5704bbbc4e356cb09096c1c9563d52ca93650ec49e54b26cb090944b2996dd2aca16090504a959410e20a49069d85cec17360c5b0453b782417ce7ececab2c7f6db0cae1d8d2b2c30042c621e410b4d958fc3d361fdb300d8282352cb41352e0bbc76312cb8ae905cd8766c187608a760748582414125c17741c98e237ccb0bfd37af77996127ea3d8cf32c782ce55ea6e8d732c242411920d30c732c2f94162a3bdd17558aeeb2ccb097705ab8567de14a0be4c332c20ac14561d730479855cc1a16aa659368b90e394cb15730f858346c4da247611828bf603c4cbd88950e46899700720d090f24b00e57591bc6598d08c1c417ca1f935238ad29410461fc310208350d08ca384104e9a93a45cf184658fc985d4dc4926a3cec32da4c4b82d98659ee59705bd0cbffa50f96b802535e2bdb104c987a4cbc7e0ce30b7185e2c3ae63cfeffd2cc1c43e5a1f0b0eb98306c13261e93067185b8c4cbdb7a584008782413a216d10ac08562416322c170b7c87e63b74b17e559d2a3a9418ae17b70f4f885457b49b3a585a785f3deb4a17e504b9bca95afb2179545b46f6978b4ae5a5565285f951b4a17955552636976b4af5a5c55282f936b4bdec152c082e6dafb1e5a58484831253d49c5a5e752824943abe08df4cd276696138697d8ccd2e529466f6156b04798322c2e3630716f527469618ea08750eea91933434b94a519bd855ac11e6171b6f52cb9f549499ea585f2821cc17fa9024e752c5f951d4baca5555285e55f8620b9b0ecd8761c114e0ce72d0b91bfc2dfa9aa585f2821cd0949aaa585f2bca95154b08737a527ca96121208534b44831b4193a1627049387a6c1736169b0b938761d2561eca58b7ea5293594b17e505d9a329612e6f4a585fea1293694b082b4c38828ab294b1ff568ac792962e5a5816d252c7fd5a7b1c4a58ffaad043094b0be550528275c15ee17cf052f82f7c15fe1eff7852c25e4178afce8e852c5f942e3a0a55058e68296153aaf250eae82a7c107e1e3f10a88a83def09af25840085f94153a) (ReplayFast.packedGroup 6 0x1fad0b568783dd0ca0bcedb46c814c2fcaa68d04b9b1a334d1b868d6346f9f942d9d868d85f2855e42d9e1ff505f2b9e5580c1aa8d85f285f943b8aa28d0b12b78241736d7d9043f68a3772ea17eee146f523417c9828d864595d3ce69dbc8de84682f93b91b0b171a4b9697bd91b948d043f87b7d191b0be50547875dda91b1da963ca652363c6e1ff70607b9ad3891b9f55069b612363aee1ecf05f282a743f26e9e10ed4b823412ba15530607b42363b8a1e61427a782363dbe087f50d2702363b8a1e616aba7fc36180209090ba887d4418120b36d786c2e84180209090bf287ffd301a16e10af082124192e155705eb82e043f020b8904b9a2c35961b080d046b62c37b9ea1f7161869705c2e4e1e9b0aad87583861b08536d0682b5d8c1af60d548685c9c114e1e9b05cd87c1c130e0c470b1387d9c2bce0b9305f18234c2fa60ba34b06a7355a149a90dc486a18341725890d8b4e9c73c3fc61ee70bee87a6c17461ebd065e8261c188e15c70b1382ed42eea0bcd0f7682c73ec1b1ed70b96a1655f9a9960d842985f4c17a61f74e306c5e4d0c1b0ae70fcd82d6c3ac1da0de50699b3c1736164752067283610a6e40d0b9387c9c114e1e9b0acd82e6c130e16270fb385a1c2bce0b930bc9b26042f460b1d046987e343bc616b505da79037881aa40dfc228235b881b0c470b2387a6c17361ee773fa660362fca08530fffbbfd4176609730b39831cc105e1e5f0fef8234c2bce0b9b0ecd9e55df9aa1e8ef7fafb3d565eab5f54bfa87a7c17ca1da96aba65fd75beac7f4f3fad9024fd9ede08e3fac200417ca0a9d0ed4b55d412aa0b554c1a89d05f862173b05cd8316c114e64096f0482f9cfd9e93950f91972fc2bbe913905776b7d617ca080d0ed487b7daae9b5f5840082f94153a0c690534859a4169e1da95cfac7e642f16084b0625875cc11e60cf30f858352c17e60b0b5d0a878242fca1ff571b48294418a2084f0f6782a45afb2158905cd87f843c921e870ec38229cc812de090bc782bc4b82eea090ebc8793d1a6a09b172da8773b65eba2f505a78583d742ac5b4d17ac5f95b9ea1e9f0f8787ea4ed7ddcf58ffaba70339eb1ff575607b3d63ffe082f0fefbf855294a337b0ab5823cc19163bdd6278713d6114eca34c27ac2a743f26d57505118567414a653e30bf2b705412e6df74d87ac5f942f2a27416f04990242e76276d3f677fdd6c8125c176b8a77dd614fedba56bec82e6c3b361d870ba382b1c114e0ce72e0b87fd576eae5b5735aa715376eb0c01047f8343566ea15d50ab68593514720bb4d9bac2dfcafcedb315532a83c412160d0b0eb985dcc11e61f0b04f9824ac3d560c6b05f9bf60530e9d575fcba87fd598a9e5758bf285895bc12939532047e5d63feadf40dcbac2f942fca0a9d0fc98240c1a060bf70f17828fc133a179d0b298794d8b6a098f0ed48798410fedba56bec82e6c3b3615db0b7d85fec3b0e0ac704538339c11f25c17543a85e544e82e5b551dab7824c812173b0fbf87c8c18b60be7200b9fb3c3e3e1d7f04d887745b66263e70f058242c1a161d730bb9823cc3e1609f30565824ac3d560c6b05f9be8c43fea9875b5a88e5a43da9a8758bf2b1cd43fea1d7f0ee8b4ed42e5a1f7f59dab25a43e62efb50f8f83094d58a680ef7dac7824196216b14dda875cc2be60a5143da85dcc16e6088b16f361ed63ffe0b2b0655859ad17699bb58fff834ac11560a6b45dac2cd43fda16f4d9daf8ed43c15d3b5d078857c5c76b1d7375ca68ed62fca179513a0bf0c5cb6a173b05cd87dfc18b608a76f04990242e5a0be73f67875fbcb6b17e50bcaae0e38b6b17e50f12b60e3f36b0be5054e87e4c3c060903051f826742f3a087f043982ff43b8616bf527485bac13d6080d6062875cc11e60d2d0fd6855cc3e160d0b61188263bad6b080d043facc63cd6b0be5054e87e4c12ba0a230b118248c2aa6159d0529b0ad417fa0873501c82e853db217f55052829fb856b0be50bf2878942c4a0c250ec78207c193e1da90f30b84e414fe080d7744a4a049d2ed7d92e0b82e6c2bb61d87056387fd58e6a0b7f0ee8aacd5216ae6394ec4642d72c72ef350eb98272c2f0a25a7065882e657a6a17f8f79ac20043de615f30f058332c14a235e77d1885fe416820810e39ac30042ada15d5064ebc915a362b9951dae6acd617ca1fe50eb2af4d417f21df90668877443ed20b7f0bd79bbfc76b9bd35866582b2c3ae6177304e5877cd19d18d3585f282a743f26ad15661a825742aba16230491828dc3fee09bf791a876a43fea0be5053f82035dd12e2557a048845c9d2e0ba1047f82e6cb82e1e876f04990243b8ad155750482dfcafce0c9f6d98ab15541e209b10685875cdbf6208f304e58759417e68ce8e51af7824802e6408f91ac763ca7c6d838e91ac214cf2ae7db70b4d8766cce121e9b05cd85f8c3ece15e727dc8234b986be8357eea879543cae0c77066782a7c107e0be504bc87b7c15be90797744660d63fea9580f41ac200417ca0a9d0434831a414d21e690f8b85cdc1a9e08cf0567855e43d9e0be50406bba253b8ae2557a048845c9d2e0ba10b078773c17365c170ee287a1dbc12640968aa87e65d41215cf0bc58312c3c9e1d7306798ca7c13620b0b0f68b25a3fbab2151060085a75b32af1d50baa87d5412ae0a77051fae7542feaf40905cd8761c2dbeeca505da6e75753aa1f7104ef8d36dd1e1a9d58b6f8277c101ae0e0f8eac30042d3aacd50ab4875a416d208970f9b878bc108220537a0482e6c2ff6d0e50fb88242417ca17e50ee2bf3545cfa0d1b0b8d875cc11e6178b0fb9855acc82e337b7838b1924189e094f0672af354128a17290694bd103f9abae1505f26f3562fca0ce517c967356179a0d3505da6b3563fea8cd4e66af929466f58cd58400878251f2ae0d50fb08238419c217d74f2ca4354b4be1f91058b82e8556ca099719bd85e6412d6296d71b464356672e15f2f06ac20043c12a7550f28825442bee97554faac2f943b8a1e6164b48782c3ae6)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xdb6cccf6c78243f261fff6a7682494164a0857052b87edc2e9e0a9f0b4f8297c2cbe155f0faf8567c17ca09790f89821cc17fa0bc5517682f943cc21da94676820ac1456162b59a8875cc11e60cf30696855cc109617f34ad485fd55e4a0b9ed176c5f94161e1fad0fd4a80b5908a1d9b05cd8579c5402b8c8c676c2f942af21da9142b753b617ca169d6bb6b63b413ba1603061f85ffdd6d9d8ed85f2b23b4199e172f55b6723b7a1da167705fb8303d36d9d0ed8fffa03b42bfe1dff0fefa6db301db0be567b6bddb417cab76d061182ffdd6d9cf6d8aab82ff5b059f76d849fb6db36edb215145b675db617ca1fff0bb08245c112e1dd70feb858ddb6db097945b666db617caeb6d8abcbb6b356db09790f17a263316dbfd6d04eb82bdc2f9e0bdf0bef82bfc3dfe80ad05f27f5b61002ad6d04c0828bc1a5eedacd6b6c2a743f26d66d04ae8288c2c461553051b87fdc1a7e159d0529826fc17ca08735736834b43f5a16ad22b08763c11fe17c505498306c12361d730b79855cc3e16170b320ba08c35cdba02d05d08a83c17fa1ff54f6c759b61002c66d054085f5ddb59c66d8bf282a743f26bdad0b2e857dc3abe0a3f04ce8594d38da098f0fd485afc3f5aa02d3cab8766c173615e71500a632338db0be50bf287dc42d7efdad04b985eb5405a0ba10ffa8771417ca1da94836a01b44e820d3b0b9d82e6c18b608a705f3b95d4d072a28cc836c5f942c4aa28d0406a353300db0be5341ca8a35551a21170f918298c3afee3ad0fbf85cb5a85a86652b0baaac541e2090b06858aeec3ae6177304798785413e6092b0f55831ac17e6ca654c3a78eb743d20b9b04538339dfee9fdaded9682f937b5b080156d687a05db5b0bfd66d66b6b617fa9b2ce6d6c24243ffecb2d7f56859443f120917045b827dc2fee0a0f0abb85f9416ee080d50d6a6a9412e68c2d05f2876a541d21ff57626686b617ca1fad745682cdbfd5b080105f282a743ffeb8ad0634829a42cd21e690f8b85cdc169e08cf0be7820bc2c5e0b2f0567b2ab42f5a1fad6d968583b955b0be50bf2a80b41742acad0439a0cb42c1e1fa93cab8766c173615e71500906fc3d9dacad85f285f9412e694ad0b07876a5d85994ad85f285f943c4ad235411682b143c9db8add45687f5c3beefb2cf456c21cd1659a8ad8fffac2b43bae1ef74a526c2b617caff2d04eb82bdc2fbe09ff4056c21cd6659ff2d84008782417ca872d0f288254414ee080f0439825dd4e5a6cb15762875db4e5b0d2d0fd6ad4a30e5bf9797d96ff854541ee32ced96c21cd06599b2d950782f9410e6e32ce596c325db0598b2d85f285f15c659b32d865fa8cb5605a832cf196ff0b52949a32d84ffb88b4197d832d85f287ffc2f8aa52d04eb85f3c2fbe0cff057f827fc197ee84d0ad6b3e3412fda52d854e87ffd525a1e5d0beb8757c17fef9b50aff6a4b610020a9d0fffa98b418d21f1705a78233c105e0b2f056782ff5cc5aba1547168773c2d5a9a155016638b63e5acd790ae787b3c2b5aa0a4f316c76a417c9a62d8fffbe8b43baeb318fd16c2ff5f05a0be5062b8255c2c6e0b574f2c85fd43b528845606287d5bc45b09d7057b8297d7859822d8bd6b80b3f85b1f137bc26f0b63ffe16f76816833fbd85b0be50ee294f7d73e98c2d8bf282cdc3f52acc0ea16c7c2c19161d7304798782c3ee6aa64fc16c2f943b52c08cec16c5d841a2e0a57041b878dc17ca09794a526c0b62f5ae84ce816c5a3c3f5ae84cf016ebc35405b0be55d8c87ffdb99acfcd052b87edc2cbedba505cf73f362fca0a9d0fc987ffd679a095d0aae8554c146e1e370ffb8303c11be1dff10a8bc79415521fa95e468763b679b1fff41e6820dc17ee15ff6dd2821fb079b0be50439885451b9a1761068b8325c2aaeb318c6e6c7ffd859ae5cd0f7b820bd7999e5cd848485f95959a16510bc4822dc2cee0b776366823142f2a1f956158bd29559820c250b12876dc136e828d0ee88c1c59d9a0cf76c22a61956d99cecd8b96826c599aabee8db66c5a75b08a0b9b0ec38229da349c6cd8bf2aab35f9aa0b377f8687ea44b2ef4a4d566e32942fc9cacdedd2b4b343d9e1edf516674b362f6e0b4f0f4fba133459b1d7753c670b363ffe091779728775b799b1fdf598c773363ffe17f54666827dc101a0b76c666c2f95f69a09790fffa9334fa8a165ed266c2f94153a1f930fffb033412ba155d0aa9828dc3c6e08df0eff821cd419a1d8f0be2a7933419b874d0bf2703363ffebf4d5d0a820bb7e9bb01505f2bdd34107e087305fe82f15ef09f74d8fffb9d342beed6b50aff79d363ffeb5d9365887bdb0e9b1fa97e727ed363ffe9b4d658682f5b369b1fff65a6a3e343cbdcb4d8bf2b493412e6080d7aa6823142f2a1e2510a882004173eba15764682204150217d7051bb99331a9b087f46467d537ca9a167905cf87d5d0919e54d90a882e7c2fca8d35055487ea44e820d3b0b9d82e6c18b608a73204b782417ceb0f50f91b13d5caea51455d26ae85410fe9e4d8400878256c9a1e5104a887fdd8919b64df326828dd8f1a1d8ef326c20043c12e84d0fb082385b919ba4d840082a7412aa0b550f87972fc2bbe0aef0f30a44e3a49b0be50fff857fc3bfe1dd70f7b820bc2cbe1fdf0abcad763d89b0be5050a878541a2a2e7d7aec8346c2e36089b0eb9823cc2de61ef30f0587dcc1516a58cf426fbe34197eb04d6826af6942f7db04dc826b4136101a17bec826c2f951b1a16270f4d85a6cf2ae168f0ee287fd58519ef8ddbc6a3e343b3dcf8d85fea3d131f1b1f13400a85e7b6f1bfe1553c685fd5ad6ae764d3c6ff355f719c78d85f2876a57919fb8d8bf2ab63415520a550bca87ea44e82958d064785cec17360c5b045382f9c151ebda57ad2b95d589ea0ba128a2a73d35b1b98150ffaa85231b1b09090429831b414dad0a4cac6c5f9414aafc30d2c6f899410021e096cd289b4414a20c51401c879247282d280c4c6c7ffc152e1f4f0fe7830bc125e1f2f05f2ada3417fa0bc505f2821cc2d9e) (ReplayFast.packedGroup 1 0x5f287ffdebda0869064b822dc1a9e082f0b1782cbdb6d9f5ed8f0482f943ffe99ed0b2887a241a2e1f370f7b877dc101e))))))

private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check : (ReplayFast.runProg 8 (ReplayFast.evenMask 8) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = neg 8 ||| neg 20 ||| pos 36 ||| pos 38 ||| neg 39 ||| pos 45 ||| neg 56 ||| neg 60 ||| pos 72 ||| pos 84 ||| pos 103 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 8 ||| neg 20 ||| pos 36 ||| pos 38 ||| neg 39 ||| pos 45 ||| neg 56 ||| neg 60 ||| pos 72 ||| pos 84 ||| pos 103) :=
  ReplayFast.finish_target 8 8 (ReplayFast.good4_fromStore2 (Replay.init h0)) pr check

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  C5SharedInput.rootMap_claims (Replay.init (Packed33Bank.Shared0.bankLink m sz extraU0 extraU1)) _

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 8 ||| neg 20 ||| pos 36 ||| pos 38 ||| neg 39 ||| pos 45 ||| neg 56 ||| neg 60 ||| pos 72 ||| pos 84 ||| pos 103)) (b8 : f 8 = true) (b20 : f 20 = true) (b36 : f 36 = false) (b38 : f 38 = false) (b39 : f 39 = true) (b45 : f 45 = false) (b56 : f 56 = true) (b60 : f 60 = true) (b72 : f 72 = false) (b84 : f 84 = false) (b103 : f 103 = false) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [17, 41, 72, 76, 79, 90, 113, 121, 144, 168, 206] := by
    by_contra hno
    have : (neg 8 ||| neg 20 ||| pos 36 ||| pos 38 ||| neg 39 ||| pos 45 ||| neg 56 ||| neg 60 ||| pos 72 ||| pos 84 ||| pos 103).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 17 : Nat) ||| 2 ^ 41 ||| 2 ^ 72 ||| 2 ^ 76 ||| 2 ^ 79 ||| 2 ^ 90 ||| 2 ^ 113 ||| 2 ^ 121 ||| 2 ^ 144 ||| 2 ^ 168 ||| 2 ^ 206).testBit k = false
      have h17 : (2 ^ 17 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h41 : (2 ^ 41 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h72 : (2 ^ 72 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h76 : (2 ^ 76 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h79 : (2 ^ 79 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h90 : (2 ^ 90 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h113 : (2 ^ 113 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h121 : (2 ^ 121 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h144 : (2 ^ 144 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h168 : (2 ^ 168 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h206 : (2 ^ 206 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h17, h41, h72, h76, h79, h90, h113, h121, h144, h168, h206]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 17/2=8 by decide, show 17%2=1 by decide] at ek; simp [b8] at ek
  · rw [show 41/2=20 by decide, show 41%2=1 by decide] at ek; simp [b20] at ek
  · rw [show 72/2=36 by decide, show 72%2=0 by decide] at ek; simp [b36] at ek
  · rw [show 76/2=38 by decide, show 76%2=0 by decide] at ek; simp [b38] at ek
  · rw [show 79/2=39 by decide, show 79%2=1 by decide] at ek; simp [b39] at ek
  · rw [show 90/2=45 by decide, show 90%2=0 by decide] at ek; simp [b45] at ek
  · rw [show 113/2=56 by decide, show 113%2=1 by decide] at ek; simp [b56] at ek
  · rw [show 121/2=60 by decide, show 121%2=1 by decide] at ek; simp [b60] at ek
  · rw [show 144/2=72 by decide, show 144%2=0 by decide] at ek; simp [b72] at ek
  · rw [show 168/2=84 by decide, show 168%2=0 by decide] at ek; simp [b84] at ek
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
  have b38 : CertH5.Sinz.extAssign p w 38 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (38 : Nat) = CertH5.slot 37 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (37, true, false) (by decide)).mp ⟨i, (coord (q i) 37 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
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
  have b56 : CertH5.Sinz.extAssign p w 56 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (56 : Nat) = CertH5.slot 55 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (55, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 55 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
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
  have b84 : CertH5.Sinz.extAssign p w 84 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (84 : Nat) = CertH5.slot 19 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (19, false, false) (by decide)).mp ⟨i, (coord (q i) 19 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b103 : CertH5.Sinz.extAssign p w 103 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (103 : Nat) = CertH5.slot 38 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (38, false, false) (by decide)).mp ⟨i, (coord (q i) 38 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  exact Packed33Bank.L0Data.block (CertH5.Sinz.extAssign p w) result b8 b20 b36 b38 b39 b45 b56 b60 b72 b84 b103


namespace Packed33Bank.L1Data
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def s0 : Replay.Store :=
  C5SharedInput.rootMap (Replay.get Packed33Bank.Shared0.bank) (C5SharedInput.unpackIndex 32 0x7707ff41ffa07fc1bfd87b703b7417fa03fc06ddc3bf835ba0dfd056e016ec39b819ba04dd02fe046ef0cfe006e87d7413f81ebb03ae0dae807f43ab81abb81570657412ba015c1e5d839707bf40cba1a5c0a5df012e0e2e8317408b810bb002e077e81bf43f381f3b81e706e74173a039c1d9d836706bf40b3a199c099de019c1e9d074e81a706a760a9c0afd017e80a707277064e024e8227401383e3b078e038e86c702c77e031c0d1d028e864702476011c1e1d070e8187068770e7e067e828740438383b060e020e800743fd81fdbc0fd809fa1bed047e05f6c07d83bda0ded04f600f6e1eec0eed007e81bb06bb61f7c0f7d0176873b033b7c01d83eda0f6d03b60db6c0ef806da1d6d0dbe06b6e096c016d0f36839b019b60b7c037d0d36829b009b7871b031b408da086c006d87eb03eb40f5a1bac0badc07583afa1dad06d602d6c3358135a01ac1eadfc1d580d5a1aad05560156c3958195a04ad04560056e1f2c0f2d06be81cb06cb60b2c032d0e96834b014b7864b024b4025a1e2c0e2d818b068b4145a022c057dc32f8385a0c2d02160416c00583f9a0fcd03e60de6f82f300f343b9a0dcc05cd867302734039a1ecc0ecdc0d98359a0acd01660e66c1998099a08cd00660fa6f07a603a686d3412f802fb06a602a6865341298029b879f039f43c9a0e4c064d8693029340498389bf062602268213400983f1b07c60dc680e343b181b1b816306634131a018c1e8d83a301a34351a0a8c028de0c8c088d004687c301c361b0c0b0d018687430343702860c868243402183c1b03060d06828300837c3818181a040d04060006c3fe81fea07f50dfa05fae03f41df506fa817d067d609f401f50f7a81bd06bd780bd073d419ea04f4067d803d07dd41eea07741b75c16e806ea1d7506ba02bac32e812ea01741e75fe06741a75053a809d071d60c740475043a801d07ed707da03da86ed41768076b0eda06da816d43368136bc03683d6a0eb50d5a055ac0568396a0cb5025a045ae00b41f35079a81cd06cd60b3403350e9a834d014d7c3268126a01350f1a071ac0c68346a0a35011a0e1ae0c340435001a87f503f5607d41bd505ea80f50775783750175433aa09d40ad580b50735419aa04d408d5c01a83eaa0f5503aa0daac16a806aa1d540d55f81550655412aa01541e5583950195438aa0c540455c10a800aa1f9507ca03cac3728172a03950eca06caf02ca0cca82654032834fb0f4a053e809f40d28152b80a5072541e2a07141b1582c500c543a2a0d140515f0c8a048a804543428142b010a0e0a830540828102b800507f9438fa07e41be582f900f9418fa0de405e5e09e401e50f7283b901b961ae40ae50e7283390139704720db282d941ac80acb0cb204b2805907997f073203328699414c808fb01320e328319408c810cb801907e941f4a07a41ba582e900e9410fa1da40da5e05a409a500d287a903a9606a41aa5015287290329702520452802943e481e4b03920d9282c9406483a4be0d2405250c928249004961e240e2503128689008970e120612810941048004b0fe207e281f143788178bc0788338a09c500e20f62c1d880d8a1ac505620162e1cc404c5046287d103d160744007d0fde07defc0f78377a0bbd01de0da2c1688068a1d4506a202a2e19441dbd04a28051079160e4406450d228291009178711036f40b7a1b840385836102614030a1e840e85c0d08350a19bd04de00dec3d781d7a06bc1f05f0782038286c1406083a0b068202828241402083c0b838101814357a0abc02bd872f028143ff20cbc07f9e1bf80bf901fc877e037e605f819f904fc807e07be7077c037c86be40978117b057c005e80be033e7fc09f011f200f90fbc07bcc0ef036f20b7906bc02bce097801790f3c839e019e61a780a79013c871e031e7811e021e400f21fb80fb981ee06ee4177203b81db9c1b70337201b9075c035cc0570397204b9045c005cf87ce03ce436720b380339874e034e40a7219380939c02703c720e39031c0d1cc147004721c39021c041cf001c0fec87cf437b017b301ec0eec837640bb033b383cf0276403b21ed80ed981b606b6415b039b3f066c046c86d6406b03ab306ac02ac8656412b002b38796039640cb21a580a5980960716418b204580859e00581f9907cc81e606e6603981d9906cc81660666704cc00cc87a641d300d330d4c054c81cf405301933e04981b3d044c802607c660b3c07190d8c80cf02c67018c0e8c874f40a301a7b008c070c8186434301433c383008320819000c07f4c0fd037d20be901f40ef4e09e801e9077481ba02ba602e81ce9007407b4fe07681b6905b480da075a60568196904b4879a039a703340d34829a404d008d30434003487ea40a780f53c3750175203a90ed406d4c0b50335209a900d40f54e0ea806a90d5482aa00aa61ca80ca90254802a03ca7c0e5036520b2901940c9ec12783a520d2902940c94e092801290714818a068a60a2802290614820a07f2783f201f2437920bc803c98772037240b9219c809c9c03903d920ec903640d64c0590199208c800c9f87d203d240e92013c1b4982d200d243a920d481949c129002921e4907240324c3490149202490e240624f0424002487e241f100f130dc405c480e243b101b138662026241d1206881a8982a200a2439101913e04880889004487c203c2607081b09058480c20742704840f1e878240c103413050401048702418100813c101000121ff107f80df8c17e007e21df106f802f8e19f001f10f7883bc01bc61af00af101780678ff02780478838f401e01ee303b8031e86dc416e006e3875c035c412e21a3c1e71839c019c434e20a700271e1c700c71051e811c021c600701fb107d881ec06ec705d801d8876c40b60336304d800d887ac41d600d63e1ab00ab10158872c032c604b00f31039886cc02cc701980698864c41c600c630d180518870c418600863c106000621fd107e803e8c37a017a203d10ee806e8e05d009d100e887b403b4606d01ad105680168fc39a019a200d10fa80da8c16a006a21d5106a802a8e1950095100a887940394606501a510528809407147831401144047a08501c3d801407e441f2207901b91c17203b220d9102c80cc8c132003221e9107480d48f82a407244192204900891802407c441e2207101b11c16203a220d1102880c88c122002221e1107080308f0d080508830f40420382306080208820443fc037c380f8077841bc205e019e1827807b8415c005c3f87380338409c2043c08e1803803d840ec21b601d61c1ac00ac2196104b000b0c3cc034c2083d001e0130f0e3006308118410c000c30fd007d081e843740174380e8076841b4205a019a18268006843d420ea006a1f0d50055080a843940194302500450802843e401e4381c806c84164203201d21834801484324209201e21e06201fdd0d108288008861c200c210210820803f0703e00de082f0407803b8306e002e0867002707e01c01ec1076081b006b060ac002c10e6083f701f7702600460803043e801e8303a00da082d0406803a83c1a800a82194104a000a0c3c801c8206410d200deee0a4004410420801007e0607801b8101c00ec0f836001604330201801e8182f703a040d021a800a81c050007ba1c8106400eeec090011020ddd02ee0040f0f80078081c0433b8360305800180834040a001203804007804140202001c0181000277410000003ff).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb0905768798c143a0aa3196485cb42d921f2d0696833241c263349063585f1a65931e631ad0823b418d6090714d082eac118630c986e38384a41930ab704988242463122fc1070d4ed26179a09cd0fdb4cd2618020aed043585dac3fb60abb0b638a6841a8221498631830f43e7a1f85046a87be414412a49867882912649308a307094892618020b0905768798c3e5a0cc9060285fa412ba0d410fd1821ac11460c6b0be38384a6713258905d587b6c120e308118c4496263fd60bdb067885e1263130c010576825a42ed217f89b44c797414412689858482bb43db609070663823b414c60cc904ae8301271130c01058482bb412d20d690bb48223c2d461f8505ed87f6c17560c6b0f6d8d684199217f89c84c2d942cc61f531f604842617a61eaa9f04c218c1b0a08049b04c5f4410112609851985eca74131fb104188e08264130bf30b6c488263ca6166c9e04c300c2cf6084714b84902618d60bba9c04c7eb41c252809858482f3443e23b7106018286c12360d1b058d89e0417560c6b0b35825ac1b8e35a10fc38271c69e121f1860185c6c15360bab04b58241c170e0cc7041387db411da34f1855e8f5c249e30b0906e6834d41b7617bb05d5859ac2e360d1b1db8c24241c120931153848dc6116a0a749eb8c798c14c60c6306498e5c614a60e1294b8c33f413693171860085eac13b60d410be082f042ff13a718f968384a54e30d7105244c9c66aa216829138c342416ca16a9065487a2248e30a1b05d582f6a50e30ced0b31826f41b7a1f0297d8c27a414b137b186158f0442fe13bb184d982022576308f3062c4cec63c5a3cb091d8c23b446420e1296d8c7db46b63086d0524496c6161217650f318319414ca0a49070982a6c4d63096b04134eac617560dc69558c7f4c101532b186be87b8a45630d210b404f2c6159a16551de84d2c62eca1edb04ed82eac3f56171b06e382cec44822f909398c264c1c253b3186f48296256631e890bd285f9246633f910bf24f4c61a120c2b0b15830cc3c660bb30659820243c920d509718c5f9414660a8a9318c2004724216809518c79e41089323186d5821ac17560c6b048385f1c5b01383191c887b8a50630c2b0619880c615e60a589fe8c7f4c16552fd18bd9828cc2de60a589de8cd744448235a1063587dec2df63ed09ae8c5c6c11360bab0635833ec3ef63ed18b7a834325da317fd05c882dd412a20975194082cca45a30aed0b2a878b44e420d6d048382c1c17560c6b0f7d8221c17760a4d04ce87f74126933518b3182ff45d823f210f714d54617a61fca92a8ca64410113951840085b04198208091208835425ca317ab0fd58206a4ca30bab0fd587eec2cf622109128c31ac2df53c5185e9823ca58a3085d052c4d14617a609b29228c2924152a23a10b8d4c146196a09b49028c36c43d113f91861c831625f233c01054a4de4617a60dd293c8ca6443fe13b91841485f925723168104d887a2247230bd30b954f6462d020bb106e887a224b230b930f714e64616b2165894c8c342416ca0aa9045487a225d230c330f654da4615da0b5d15884ea46100208610b3085a0245230c010bb282bb412aa1e5506a08267413420da10b9a85f742d721eb9043c8256256231f5d04c94cc463f720b649188c2f4c1ba616809688c200410660af3101085a025223089905224c4462f720b649088c2ccc19660bd30f1982b2c2e56162b12104c84617a60aca9108c32d41b693c11861982eca58231fd304454d04612a22411940882eca70230a330b794a04618661f329808c2f4c161520118f318300c5a412fe186358246a6fc30aed0fee85f7416a52be195808242412f21ff90b584b7862eca1e630b8d82a6c1756096b069d8241c104e0a95047687db4165a30609970c2c242eca1729103082a54165a1f3b0476825ac3e0d20e1852c85a0c15e60c33061549d8659020a489db0c2c242eca1e63044d85cec160e17c71ad0829243eda1729063682a543d260e129b30c5cec1529266194d0831ac6b412a6186a982a5264c30c01057685e5410aa0b9f0b96823b469420db49830c354c1c252061858485d943cc60c6d0b948384c152a0dc711d0c2eac1a753da1863582c1a5b430c6d07094d686160e17c71e00823b253430aed054385b1c133a2ea1843187f7414c526a1868482d242e921f129950c20041a1216e10f708594269433fc10b3d492862cc61ee30b9582f4c17960b7c9f90c7b2c186608aa9b90c2d0c3e2527218bb28325478020b6d1190c371c7a430bab04834b48611260cfc9a90c244c1c2525218b6182e5a72430ced0b318374c74423ac09f10c33b42cc61fb31fa08e88617a609bd06de8940244430aed052e8357414c534218fd2858e2484336811de04e0861002340106844c086186608329010c386418b13fc18fd58341a5f831fab04ed4df0617560dab06a04ef0619da16631ae0836f45d8221810f714d70616ca0ced0b318220c150609bd1f60c234c3dc52ec186768598c1b7a2e409d60c2d9419da166306e9820cc2c660bd30619878cc3f9608ab06e58e5027e830b6506768598c3f660c730b3982f4c18661e330fe587b2c195639419b4087b8c11a6218105418b90613fa0c1c9b20c3424123e1e889d20c34243ffe0c1f0f44489061612176506d485ea4149124418684896042cc5284185b2832a4132209509fc0c2d942d520a1106a849e061436091b05d5831ac1b8e0b0716c0cf0043ed935818661826724b030ae30f444e6061a121663054487b8a43030b650469879f42d05368185b287d4c17fa0a829540c5cc41a81328185e985e2a45031fd304154f2062cb216389640c2eac2e353481860e85a041b961e330b194c206199208ec9040c2eac18d60dab048d89c061a821f7107044ac061802086b048d835042ee20e089a80c2eac1b5525018fe58220a72030b650492879142fc921018600821ac12360e09048485dc454030b3106a04c80616ca0bb90fac4f0062eca30010f314d0062d021e890419830cc18e53001856987b4c1c25) (ReplayFast.packedGroup 6 0x3a75840087ffc19821f410b168203258eb08790b968f25415293875854887a2250eb0b33065982f4c3c66172b0b1589aa24f6b0cb50fda4eed66bb2311116da8fad2476b0bd30fd94f6d61b22095096dac2e7c6b6b177504cf496d62eea0b9e9cdac384c536b1f2d1ad24c6d615e6281106a84fad61612176505768798c180625a513aa85cb42d921f2d06968332412da24d512328eaa418d6165b05ad8336c2e760d7b062385f1c164e0a95047e8384c16a621d51e1a8242414360b1b05d5825ac110e09c704ce8df8418c53c3585768300c18f21ffd059c87dd4133a0887064385a1c17561fab0b358331c103617db04fd823ec18c60a45057a828d43f1a0cf090eac30042eca0aed043c83564418a17d904ce82fa43d0e0d4104b5879aa49ab0c010576835a42ed220c918c485bc46b0a1eda93aac30042eca0aed152a835a416d217690b8e883242de2243906358336c2e760a951fc28300c7fb20c78952ac30042eca0aed0f318ac54198e0ac70b638989417561fab0635836ac2dd60a5b0bad8221c1b8e1e9b04ed8336c2e760b0706a082674152a176d0458827242f820c0504618384c3ca6085118744f25618020d3b191282cea492b0aed060182a8c48ca099d04618221c14c60bab05c382af2562b0c0105768798c4f4a08c30b618919418c62f6506358266c1af60b070be385db41c261fad18f282674110e0c870f4382eac3f56096b050d87aec3cd60c3506a0822c441ca09090bba858d45bc93de59810822aa5bcb0def12f24d79616660d5092f2cd09410ed39e59aa887eca53cb0bd305994c79618020aed0f9e830f441ca0d4106d585eac17561fab050d8206c2fb61f850522827e412120cf09072c300c11622eb897b2c300415da1e6304358306c3fb61f7b06fd82a1c42020d41057a8267411621f3d061e820f4148a0cf10fc687eb41c260dc705d585a6c12f63eb89232c2bb43cc608a30551881961c26099d0be38de9618d60a8693d2ca68410c60c6b045185a8c1c0e0b071ad2c59b42ed925a58576828741a3a0ac313528218c114624291c5249a9618020cc7056382eac3f560dab04ed8350411623b189c52c300415da1e6305318888412ba392506a0822c4180a1edb06ed82eac18d60dc7071389cc2724b1e6306d5821ac17560c6b061385f1c4e61262586008331c158e322585d587eac1b561e9b1f024d0961802176505768798c4c0a3f85115c831ac1336165b05ad85cec160e0c470be382c9c152a087906ac8a114628a20c50bb68b8141a820dab0bd582eac3f560cc7040d85f6c10c60c630461830f45a520e129062c300416121e63060185cb42d921f2d04b68384c11fa37e10bec8318c17d237c106634c51618020b0905768300c133a23050f4385cb42d921f2d04b5823f43cd617d905f483502508b08a30551890a446093f85860082bb412d20d6905b485da448720c6b18c28331c6b0b0bab05ed896242d461f8498c2c798c16b60c470be38d214114616a307098962411860bab0f6d87fe2690b0b0906018218c3f0a08c305ed82eac1c1e1edb0bba8c62411fa1f490bec48c1618020aed115c8267418d61e8704cd825ac3cd63e0586a08b81611620b1104e4498161802176505768798c18062c39115c831ac13d6099b0b2d8236c19b6173b06bd82c1c2f8e0b2704ac82a5418f23c7904ce8221c190e1e8705d587eac12d60d6b0f6d8331c2fb61e6b06a082d041162377904e485c442f820c0504618384c11460c63069e8e5e26ef30b090b64825b448520a21045182d4c10c60b390f7c87e1272f30c010f31827242eda3fd90be083064180a08c30b618384c3f5a24689e3cc300415460899135c8331c3d8e0bab0b35836ac3fd60bdb0bbd87bec2f760d410522822c419e229b91f5c87cf4166929b98696825b443730af50fc64fae618062eb984e485c443ee926b985768318c2fba085117b448ae618020aed0f318300c10d6176b060d87f6c3ef60dfb054385b1c53420d4104ce8230c2d8608b1055182bd418c60c3d0f9e87e14148a1ef90678828843f1a17110fd687dd41c263ab104bd4b0e61a1e17750707490e618361fdb0bc287e142d460cf09fecc798c180609eb046d82c1c3c8e08510bb687ae43ca608029aecc300416120aed1d6c835a42ed23889106487c342de233889d6cc300415da21990bca87e5410aa091d058e8c66461b128d992048d68261b33d5905cf85cb46b4208ed06358341c2d8e1fab1bcc8f0227ab339590f63859ac2f7639989cacc5d943cc6259905d587fac3f360bdb06e38de641c2608a304cf834d417760c6b0b9d82c1c152a1f6d043c87eb42d322a489bccc300c11861f2d05318d68418d60bbb0bc3834d41579259986dd8e6661a6a099e94ccc5cf41839319992788a02243330c0105848798c4a5209e3045188aa42e5a16c906968332456320ac3043189a24158e0bab0fd5836ac13b60d411d8cc5fa418092b19860085d9415da1e6306018eaa418d609eb0b2d82d6c11b60cdb0b9d82c1c188e0a950fb6823f413721fad0f29821446ed225e904848286c1c360b1b05d587eac12d60dab05ed82dac197609c706a08852410c525e9860085d9415da30e9043c835642fb20be906a0836ac2f560bab0fd58331c103617db0631833c4187a0a449874c300c12b20c7917b4c22643d713769860082bb4133a0887064387a1c17561fab04b58286c198e081b0bed879ac12120c6306a0833c41a7a0b4105228306410ee0def12344d1a63fa609729234c20041a120b65066b8339c121e0d9f049f878fc3d520d610fa28793418b208f30b7982f4c14660dd30fd985ecc2d021e8904d887fc24d5339090b414eaa615da0a8719a48267245530aed1ad0823b418d60907060d87f6c150e16c7108082eac10c60c63049382b0c133a0c3d1bf08b4a6148a1fad0678494a63cc63dc912148d68411da32c906358241c1a0e0ac30b6382eac3f56222106e38289c4e61242985768798c3e5a0e1306e385f1c17560c6b0f6d8331c150e099d0561889227b93)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xd730479837a42f312ee39d718ab8c4dc70c0f113e4eb8e171e287c9571cd8746ec60bd304798316412062b0d0b6587b2c3fa60c330405827cc790137638f7987fcc18160d2b17f68596414f208710b1c8321413fa0bfd06914c58e16ca387d060782e3c4586361d067485e6411e60af305e9830cc3f661e7306058c18a50c708ab1c844c18e2e560c8b053c8e4242fca0d0905b28598c1a4a0b250f4487b8c1b620991054285e4c2c5131a38599822cc17a60a330b9582a2c721217e49551c25a416d2176906c0833dc79861f769251c9644150538a385a485f9251470d6112914c28e10f20a951a58834ec17560dab0b8d82b6c1a820a4904bc82fa4116217f89291c300415da334304b482da42ed20c0f05c78360419ee3cc30fbb88b0c19d20e1119e18ac3415961ecb05e9830cc16660bf304f9835443cb20d03066c4cf0e16ca0ced052c823cc19e60bd30fe987bcc159617f30f2c833646402097d0692830741632315c9161c9c7442393cc3858485d9410f20a951a5882cec63121ff90fd585b0c17d60d5b055887d243db13343860085d9475fa26431c1e8b80c78860d4105a088474185e087906674d90e2c920a489321c34641632287d113e82dd458853c43934185d925887080106848e60c561a0acb0f658372c17a60c330f1982ccc13660c730b19835442d021f4105088814413e139838400830042eca37030b4082d041a82268386d5821ac3cd60bab0635825ac1a760907066385f1c3d0e0a9514a68fc0e2f9e08790ba74dc0e19da0dd30419858cc17a60c330f19823cc3f9608ab06e58296472120c1d0bce85a0a5c07176506e78353c3d3e0879054a8880e1a76173b0f9d82eac18d6096b04438371c2d8e1f0714a64bff610020ced0b3185fb4137a0dbd044187f2c1856162b05e9830cc3c660dd30579832cc5dfb16811b7ec296411820d509d7eccbf470f92afd86de8220a65fb0c0105848a1f444fa271d05a0833a41a820dab0435879ac17560c6b04b58241c198e089b0be387a1c529a0a490f6f859242e5a35a10b2685b343e9a09df06ef8e7345e1a2b0d17e8489f63d3e207d06cf4b1f619d20e1118da8296270fb39bd143ec5cfc3fbe207d860082c24139a2bbd06a08f8f45cd92bbd8576879ac773a096b045e87cf44b7b1e8704ce4e6f618020b09169e835041b56086b0f3582eac18d6096b04838331c113617c70f438a534149216490f4f87b7c2e5a35a10b2685b343e9a09df06ef8c574739a2b0c969ec2c241682211d0f4f827345cda0d9f1f1ec5cb41492171b044d82a6c17560c6b04b58241c198e0a8704138a532707b0c01068482c242eca0a951a58834ec17560dab0b8d82b6c1a820a4904bc822c42c9217f90fb485e6411e60bd30fd9881445fd926dd8f7e8307275bb0c01058482bb43cc609690bb482adc179a20c9052485c6c3e360a9b05d587eac12d60a1b0f6d8241c10360827070487fe43eda0af104618e02262bb0d09062c8807411e60db105e987ecc3d112a5d86768598c1b06178306424b1763fd217f89a2ec2c241b56086b05d5831ac1436089b1ad0824244f3b0cc905244ee761b56086b191882eac18d60cc70be38f5c46b41399d8400834242cc608f3067985bcc17a61fd305198374c3f661ef30b9585fcc2f6616810f44879643dc617b106be827c43c920ad8938ec200419da0d19058c85a041ba6163305e9878cc11e60dcb15868adb2423b080112768ac3466d9361d858585c2c17a61fd3047985b2c561a0c58960ec374c10660bd30619826cc18e62790900ec316478a22fed860582c2c14f208849df6c29243f5a3a7099f6c7bc4150923ed8b1985a027bdb080105b28ac342d9609cb06e5893b43fa60a330f1982e942e160b2b0705858cc1a460a790b4085ec42d0924ed840085b2c13960dcb0fe9828cc3c66170b0705858cc72d92b6d96c68296266db0c59047982f4c1ba60c0b05858e5b62d020a790bd88221242db1681068c831625cdb0b091ad0823b418d60907068385b6c17561fab04bc85c6c3d3631710524822c413913fad860082c242eca3f8d052485c6c3e36089b064d82a6c17561fab0635859ac12d60a1b0f6d834ec14f6090706638206c10b617db0693821ac150e0c7b041382a541372224d06a082d04549a294d1b66823b42c9a16cd0fa6833c47259352d84d98c8444d19392d85b2830fc3fbe1eef0fb387a7c141e1f570fdb8277c1bbe1ea906b087d14739a2b0d05ba8df342f9e2631134687ec43fe137cd860082bb47e9a099d0f6f82b0c2fd21f55060282f04442139cd856588c3417a617d11dd84fb3617a609111af24db363cc632cd070982cb43dbd32cd85768228c719a1f4d0f36833c45a9938cd8fb68bd3418c530cd8404898242de53f4d85518a4425e9b0aed045187eb410c60cf1056182914187a099c96a6c2d4c148a163d059c85a62529b0aed04e6823b43eda3d711b26c7cf4117a099c9d26c2b0c13392a4d85e682cc41211224d860082bb43cc6096906b485da43ff21f8504618c9227f1b16491dda8c4442c9a0bcd04e687d3416ea37f49ec6cd1a42c512d8d8574830726b1b0d0913468ffd4531b1fb3063982f4c186608f304198b2324d1b09b30bd982f4c14660dd30b798b23618b208010676824644042308d860e8bec42d013f0d8551826725e1b1ff1040482ec474113b0d84be83072561b0ced059e8a662461b0d09056587b2c17a60c3304d9831cc7fe9310d8400833b414c209610b40898c42c660b3d0b9e878cc781b0dcb060e4b0363c660dca9a06c33a42d01240d86768598c137a0dbd0641480362f3a0c1c9ffac7a2453223bf49bfac7a7c141e33f49dfac2ec43fe12bf58fa282d9267eb0d0905b28383c3dde1f670fab87edc1bbe1ea906b08add417a60dd30fd987a24176234f50f99830cc176626749a7ac20042eca0d5104a88a104152217cf0b40838442e9e2c750f6f4add610020b650599826cc1aa22e751f3a87ec470421f410fa2820227ceb267505b24b9d616ca0bb1133ac7d143fe1) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x985047285a124d770a4d070487bec65770bab050d48aee12460a8c9e5dc2d941a8a08849a5dcf6842ed924bb86d287a2271771663068982c4c101920bb86e9820cc17a60c330fe58a18c2d052b3b84558372c66b5233b9138835444a763a750688494ee1a1217490f248203262770dd3041982f4c18661fcb04558f0ea74770c1d0f658c8ee186608ab1cb54f0ee72120a82961dc58a43d11343b85b2890ee3e8a0b769c1dc2f4c18660acb0b95830ac56b52fdb858482bb418060c6d05948e2ac12b23b2a9eedc2ae4117216a104284976e18020aed060183504133a1e790b5e8ab6c1aca0a9906224ab6e193217a10b9c824f279b70c01057682c341a1a1f5d17ad827243f820ab5066a4bd6e2eca1e63054987c9417852b5b85418cd6e19da166306fe87bf43dc62181060e4e56e16320c1c94adc2c246f360a490b8d82a6c1756096b04838209c11da1f6d14f58798a58b717050bf24d16e3c5a175506864e16e3ee2166c942dc2bb47b361e62902dc2c24198e359b13b04de6e1802086b048d838241212097115404f66e3f06084304314d66e161216c704e3831ac12d60b07058d87db41a520e08934dc300416120aed0f318ed8418d617eb048d8316c168e16c71b4583824121209710694835c43c5216b10fb682084120e0d0705d587eac14b6175b06e38356c1c260dd906ac8886c7437086306318c86e2cba1fc2910dc798c2e460c530f4c85ae248370b090bb28256c1ab60bab0fd585c6c1c360b3b05248fc2c1c1133eb98408242247d70b090fa485b24121208ed1ed08246a53d7092d04868384c14a608629775c3424532208090ff885f443d120bb11a35821fc2f7e39089275c25642eb60a471d954c3ae3f5617aa9075c7f0c10c53f6b9e9085d6a5ed708710f424ddae40d6089693b5c23a416f93b6b8619831cc5321336b8fd58289a46d7090704764f5ae2eca0aa511554d5ae17a6172b1cb5c37f43dc5296b8b7485a0262d70b650b3187fcc2e561ee305fe87e9412712a6b8400834242ea208d1047c4b1ae401a1f029a35c342416ca0bc91dc84a1ae3ffe162c9835cc33414b1206b8400834242ea21f5105f849eae3eda08ed04368efb267570801068485d4411a217789ad5c289416f925ab9e9085c6a73571e6306e38249c445521ab9005821b464612eab85e987f4c79560d0b071282f442ef122ab8f968264a79570d090fd982c2c58661e889c55c5d943cc6173b0be38b0ac15292f2b8709825941529272b93b0834ea76570ab90f9c858f41005232b858485d945bc20a490b328cb847115292b8b3187fcc2e562b4a9f15c5cac3dc52e2b8b958d8ae6aa20a829315c7f7413393a2b9da585caa54570bd305998254244570b5307094f0ae3fa60db29615c32941c25342b8be3890ae74e235a09c15c34242eca1ea50ff28f52c68961e889be5c2c242eca0dab043582eac18d60d3b1ad08d72e3d920a9492e5c2c242eca1e630f6482a947012176c9765c30043cc608cd1005835043c62090915058286c4f021f2d05d587eb4619130cb8b9282a5241970dfd05414fd2e3fa60d0a97a5c300413420aa10b5c4ed2e17a6090a95a5c7b8c16ca0bfd1a104f52e16ca166304c8832a414721ff3040582f4c3fa60933059987f2c3e561e510b418da043dc60d7d06884d12e2cc61fb30b3982f4c3c661fcb065585a0c6d02167d0f71835f42eee090f044882f625b170c0107048242412e22a0094c5c384c125a176c90c5c5b7418393e8b8590825425d17227104a84da2e4442268b8fe18a68275170b090bb28ed8418d6091b0704834a41252388b8fb682a5461171f0704b587cea7e170929054a4bc2e16ca0b4506d749c2e15da1f351185829741339230b8576834d4107a1f349a85c2c241b56086b05d5831ac14360907044d824244f3a08ec9d05c5d7411f92a0b84848bf846b41220b86008373412120e090fb68308415e20b8d069a4802e16121e6304358c8c418d61fad044d85f1c6b423a7105244b7ce6c3a08849af9c200418c21e610b404a7ce16ca3fad0fdc8b9cc75ba2af29b79cb034561926f399088ac3275e709790bfc4abce18020b091da48bdcc3dbe1fb71a2e83504549a2e6d050d85cb44ec12f738600881f4577a087706a08a93446e70a1b048d82c6c17560c6b04b58221c1b8e0b0704e38a5325ce70b650b7887aa477660c4f13d9830fa44e7080106848374c3f6624739c3a85a0270e70801059987ccc17a60c3306e982bcc42d927b3903e822fa77673db304fb831bc40fa0a6e9ed9c2d941a8a31b30bfb837bc40fa1eee98d9c8ccc546616a714594bace16661f33065982f4c18661e33056585cac15e6162b1c8483584416528b38fb3881f419cd20b386768ac3414b228750541831645667179d0f6e8307246671697066b881f43ead353385d287b8a4a670dbb05dd85eec17560c6b0b358221c1b8e0b070f638a5325467383304348283c40fa090e9619c2d941b620da504424e0ce16ca22130fb283394134a0ba506d28864c1ac226e31ee94cf4e2d021e9104a84f74e1a12166315a98eb8c733a271d0bcc8316415d20b3d1ef68ac3410e20acb0f6582f4c186609b30f1582aac18e608ab0ff8827c43d121ee30f26835241afa372095a9c342419da166305a08384419d236530b2487a243f66279305e9826f464113653860082c2415da0a490b8d8226c17560c6b06f587b6c10d60d4104b485da463121ff90b6182ac24f271fb3063982f4c186608f30f658ac3414b1359386be823624b2708010b408e0847d9a0dd290c9cb84c45260d61104982dd459260d19058c8b10a45270c01155182bb259273be305e98374c3f660acb1f898824e181e2e029f89c3424561a0c59057985bcc18660a330f9985ecc1aa235138f448944e10020d091fc0879242d0217b104f84b84e18020b090bb282e3c185e30a306674884e19da16631451835841432316317718ef8c17a61ff314f1836f42f7a16389df1c200419da0b330479835442f320c59046082e7463c529e385858dd8a63c7) (ReplayFast.packedGroup 6 0xbdb0fed82eac18d60a1b18e7824224edf0e0912388311256df1fff19a782bfc19da166319178307415961ecb05e9830cc12161f0b0fe5831cc15060afd05c9858fc70de312f07044d1be3cc609e314da4e1be1612166314978b2dc140a17171f6387b8c3e1a0913055f85dd4595e21af0524824a41a5239ab1e9087db2435f0d0905b28592412620d310f44836bc1b7e0ca90f228cb1a595f0b090bb287c6c15362de10fd5825ac3fca081b0fad8349c104e17fd1bf3878bc1a522f4b05784d4be42022f0a9297c35c42ee230369497c2424625f0a1b05d585c6c1b8e0927165b82d942e2e37769917c33b42dba09dd06ee82a0c3f96082b0615858ac17a61fd30619878cc1ba61fb30bc582dcc15e60cb31367820041a121ee106f0879d2639f1e63044d85cec2f8e3f4f070949b3e44e23acf840082d94480e35f305a28354410b209510460889cc12220de89067c9e742ed93f4f858485d941ae20a650524823241529334f969b8598c766e2c7705028869c3dc6091315274c53e2eca1e630b9d82c1c2f8e0a95183085db2549f080105b2833b4751e1f1b044d82a6c3f560c6b04b58349c7df60827056e8307415961ecb05e9830cc166608f3063987d9c44e23e8f0b4082514694d3e8f840082d946be609451b7e4ea3e3ece228e9547c2424486e0e089147cd6dc16ca0ced197b8a23c49ee09089447c300415da3e0f07048286c1c360b1b12db82eac3f56096b050e836ac1a8e09c706a08a43e10c6310f8b9882cc43f853e0f9d0782b7478ee36b7121b4e83e16121765067682bb4183a3ec7056587c3417a61fcb054182bf443ee092906948e6ac17560d3b04838251c198e0a950bb68318c10c60df904868c86a43ef0c0105848292415e21e31040d8c3ac1a8132f7967b824244eee0e08967bc2d9419da24f7850d896dc17560add06e38249c183a377784a289d9a4eef0d09058482d9419da09710fb8829242c9209311e3b8307415961ecb05e9830cc3e160c73113887a241b4a390104574f1de12460dde963bc3004596e0add1f7d831ac113636b712db824241c1233b706a085dc418dd33b78584878c414920d7106374d6de3ffe17de92dbc2bb414360b1b05d5825ac110e09c7137d4dade15da0dab0f3582eac12d60cc70f4389bea596f0ced0b3183074159616cb05e987f4c3f960b2b054182e4c16453b378676858cc62761e330b6e8f0325a6f1fff14138899c18d6089b0b9d87fec1c0e0b070be382c9c7bce09090704880dc17ce35d6961bc35c4438d3437993882b2a486f0c01058487dc4538d303790e383502406f0c01058485d943cc62a670bba8a79c1a8209710fb88bd5c149135d78400830041612371719ab8f35c1a820b410f1885a041492313b0494834a46fcd3cd7858485d943cc61fff04b887dc42ee20a490f378bd5e199208c90bb682a5456af0d530b364cd5e10020c01058485d9419da16630f3187ffc434e1ee304898384c5f2e0c1d0b6e8248c6276168105a08350412e21f71052482efc199208c9153085db25f2f080106008342416120b650bb28798c3ffe0acb0f658372c17a60c330f1987c2c18e61633113885a0416820d4104b8829242c9209310664823243d120a9506d28354c7202176d05574dc5e18020b090710835043c620b310524835c416e209290694833b46fce0a83189d87f2c18560bd3061982b2c15e60c1d06ee8e05c434e0c230b374e05e16ca3fe7049782d14480d3fe785b2825145d4d37e78b318798c15fa0b9305a98d4843dc53de7858d8d39c12d61f3d04e38318a53cf0b090bb28798c12120e090b98878c414920929069482a542eda2ce78f4985ab269cf0aed050d82c6c1756096b04438271c133a08bd063149d9e15961ecb05e9830cc3e161fcb063985a0c15060afd10334a59e19da172b045582f4c18661fcb0f658862c15052a67858488dcc73f522678576836ac3cd60bab04b58331c3d0e364d06314819e1a120b0905b28598c3cc61ee311388244c2e260e130bf287a941b4a0b530f44831b46c8521a787118288c7d8d2ea786768d29c2dba0ddd1553c2a0c62760c2b061982bcc480d34a7840082d9419da16630f3183074159616cb0f6582f4c3fa60c33059987c2c3f961f8b063982e2c115616830541889c43dc61713057e87a442fca0913045a825443d4a0e13049082d4c3d5a16749413c5b1c7df61f3d06314ff1e18020b0906e385f1c104e0bab0635825ac1436086b054d824241c1229c786a082dc4438f1e3105244fb1e19da1663060e8831c15960b931b154cb1e1a120b6504928e4042c86090506d2823e414621e889063c33b4183a0d231fe885b2a4e8f0b0906d5821ac17560c6b050d8226c12120e09069882dc4149131478bb2833b42cc616450f6282314158a3e07060e82b2c2d961ecb06e582f4c3fa60c330f19823cc12161fcb0b8582cac18e608ab0b1985a0c15060b93040082d942cc61fff0b8b82dfc1bfe17ff057f836bc3ede0d230f7187c34124a0d13055f858fc7e0e1f050b388a5ac3f313f078bba89c1c1a0a24069383c20041a120b65047c87de413a20ac119d885a041b7e0d1905188841e497608849f03c33b42dba0ddd054187f2c18560bd306198374c15e617171203cd7cc18b138078f6287cda500f09d30f9b4c01e4ff609d69003c7aa46ed53ffb8fcb82c646ff72ebb05b249fee13aa0a8c9dfdc30044a662373069a8382412120c2112fdc7dc41a8139fb84848d68419923b6090fdc5dd419ad3efb857682a1c2d8e26fb84ce8ebee18c6165d04314cbee133a22fb85d58221a79f71e2d0b2a823b4120e0d0705d587eac3f76167b18284bdee3d521e509bbdc33b47af616830fe582f4c159626dc9ebdc33b41bfa317b0455830cc3d9626dc98bdc598c3dc60cd70bba8a1ec7b7616d70f168a82c6b420c6b04358246c177627bb07044a1ee10960c4b05e987f4c1596082b19ad49eee180216550b98834d447770da106a04f6ee2cc60b13068982fd24b7716c30f988218c121209c704b582c6a5d77)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xc3eb588c37bc2eea1eeeb988c7f7ca62317750b9f58c463ffe0aff2a9093582ba230b0905768300c3e5a16c93c888e82c3db17911858485d943cc61f2d0b648384c17b21e6506ac5f846115a170caf08c2c243ffe1e310498833243e920aff0f9b82a7c17fe09ff0b2785c5c15be0daf05ba82d942f726be105b295484157e08ed1ad08241c1a0e0c6b05d587eac56021fbb0b3d87dbc196a1e450bda859f4417616831af987ba450616be1aa9096b8297c30a8327e08e0c43f9563e1858485d94119208a504848256414360bab052d5978615e20e08a2f0c2c242eca1e630bb687b2419920d2d0f9682a54f0421fc3070987fa414ca3af2ab70c30042ee209a1065c83592b5c30b090bb28262447d6786125d08d42c152a4d610484838243c620cc90698823b46b4209070683831ac17561fab055d82eec150e1fbb0b3d832d418020ced0576835041b42163f069a85cd43cba16d504ce85ed415ba167d1a1b830729ac31e63050d8246c4f020bab06358354c1b8e242aa4b0c300416120aed0f31824241c121e310498833241a620d4104768d6842ee20907063582eac18360b470b638fbec2e36175b0f1d8318c8a4217dd2e108278c1ac97861858485cec3e760c6b04b58246c3e0e33eaa030c300497423b61102d831ac2fd6091b3f50824248f821e8114ad85ac297430b09046487b24541563a185849268418d6314f0664834b412120e1b058d87eac12d60d4704e3883aa9343091b05a385b1c1212728104315fa8618020aed0f31821ac12360b470b638fbec1a8209090431828741526310ea950c7a2444e20d910f285f286161217653450831ac12360e090494834a4152a308b0bb65a286161217650b9d82c1c152a17290bb65fc861612176510309748418d6091b1bcd8382412520a95059d87cec3f56096b0bfd87c1c2d5a176cae90c5d943cc6173b0be38bcaaaa43163f3290c5dd4157d452185769248410c60a1d0fe15248616123efb12db831ac12120cc918a75788616120cc70b638271c17560c6b04b5836ac2e360c07058382c6c12120e0906649f086486e35a4ae10c300412120e09121b887dcbf820aa1065c5e08616120e1b048d87eac18d60d5b058382f642d92176cafe0c300413420af0a7e0c2a0c10a621090fe559f06145a1f12a3e0c2c2412120df904318331c17560dab0b8d8b62c14917dc186009fd0416116dc1860082c242eca0ced05768598c3cc61fff04118c51c52ce267f0f8e832743f7a0a7d06098205c1c3a0de305f187dfc766e620106b78869c1bfe1ee305e68274c8b0255813aa087c944b7617250567835f42d061fcb05e982b2c183a09230fdf9ad04fe830b710fb8829242e36089b05d5831ac1436086b152683502d6830b0907048286c1756171b0bbd87bec14920af5043682132ea830b090f579810418d6089b0583969041492584107048386c16361fab04b58351c138e08630fe187cfc3c5a50410476569061a120b650bb285924114a0acf06be85a0c3f960a2b05e9828cc3f660a8b0f4483694a40158418584834a43eda1f3f2820c5dd4107d6041860082c2410d6091b05a385b1c12120e0904318c43c11921fc306a08de6c121a1f71052485c6c3e365d8185d587eac120e0a071ad2556062eca5281054a5160618020b09069d82cec2e760bab0fd5831ac1b56171b06a38246c2d8e090907048218c621e0d4104b88292412627281869887f0aa5030ced0f529cc04183a0acb0f6582f4c18660b330f8587f2c18e6168306be82b3cc10252010f5758206ae020c6b05ad82f64182222711af983542ae03091b0b638242410c6093105fc8906c13b17301867685b7413ba0ddd049182a0c3f7e1fcb051582f4c14661fb3060582c2c1b16178b0545948043d5e0a7912dd9a8041c120a1b05d585dec3df60af5042687ab446e16a0185b287ac4128a0884a900c89c472016201858485d9419da0a051b3f837fc13a62cb70b6e8377415061fcb05e987ecc3fe62eff06358226c2e7625ff054a87a9418ca08650524828bc2c920d390fc88d9024bff17650ff28bdfc71fe08f106b88cbfa5dff091b05a385b1c5602290f04844cbfe1612089b070382c1c14921ec91ad24e3fe1c120a1b05d582b6c17b62a3097bfc2c242eca21010f92831ac11360a4906b88382414360b1b05d5825ac17b609c7042285be410c5367f85e6837fa4cff275f106f889fa54ff0909131f8382244ff17650fff8ecdc50fe0a7f04e982dfa50ff17650fff8defc3d1e2fbf84e98793a6f7f0b090bb2833b42cc634df1d1f8274c78020dc70be38209c17560c6b04b58286c10d60a9b04848382413a22437131f831fc3ede171710d38248c3dc60c1d056587b2c17a60c33048587c2c3f960c730b418344c2e26313f06d78e4fe5b16093105244c4fe16ca1e45047c8241444e217e4931fcc77c16113a3f8fff82f9c15fe0b090bb28798c3ffe16d306698384c1b8e17c7041382eac18d6096b050d821ac153609090704890dc177e21df0491879bc63bf2c3715804877e16ca0ced0b3183074596e0acb0f658869c17a60c33188f87b8a69bf1fff1e2f85d9413a630df86e6858fa41bf17650fff833fc13a617fe93afc798c3ffe2a5f0ff1833fc74be0a3f065f85dd42ffe285b0b638816c18d6172d0583823b24cbf285b0bff4e97e1b9a0a3e952fce17c3ffe345f1e2fc2bfc2f9a17de9a2fc3734179a163e9c2fc2c243cc61fff16cf87f34105a0a8f053f85db4160e0c6b05bf8a09c17bd2d9f860082bb42cc62b6f06b485da42d4e3b37110f827dc434e1ee306768cc7c2dba0ddd054187f2c10560c2b0b1582f4c3fa60c330f1987ecc16e60af3065989b3a663f0b6506768598c183a0acb0f6582f4c1866311f847987c2c3f960c730b4185c4c128a2271162d8901a443f0d0905b285d9419da1663050289dbc11e2088f165b85b741bba0c23054187b8c3f960a2b048982f4c14661fb30ff982a2c51de1f850f5287f9410ca25b11064833dc2c9216f7069c87a24124a17c905a285f9251df) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xce6a934c33b42cc669a90ff68360c17060ae3049b83424187e1f3d2f108318c15460ca328e49a72416de087f2a64826bc1c425da935d482f4c3f66164b0f44826b419196ba985b282ccc11e60a590b748e08419523db4aed4c2d943cc235f31c1085f4c195209ad06d2836447b1969a98f319baa4560208f106358381c160e17c71cda5baa616ca0ced0b3194724f2520913379485fb42dc60c370f768a1c412de16af0fe5820ac1856162b0f22952a617a61fd30619878cc1ba61fb305b982bcc196622711d678d7cc1a322ffcb794ddca49e5321fb0fab5dca6d6226728ab94c5dd41bdd67298600914a486520ca30fb88350444ce1e9ea994c7f4c189617f4a194d5924121209d10698935229a532ea105765d4a61a82176d1e90836aa8a5369c930945e4a63cc64e510709834c41b8e32bb0484584a618020b090f31960a41c420d412a64836ac10d62747065182eac18d64e5111338286c11760a7b0663821ec3e5a0909056a8218c3e92089313da87b7ab0530c01356487dc41a820dab05d58331c18020b090f318328c3ee20c63043198e841a821f3d064987d0c11260dab043582eac18d60a1b045d829ec10f60909056a832d43e921fb50f6f5a72616ca094505a2824baa3931e6304988242414360e1b05d587eac15b60dc704ed825e41c2608c304025ab26a5920ddf0bba824faa5937cc9063785dd414dd7cc9ab2482424126278c93418822baa9930c0106a08b94415e178c986768598c3e7a5e2106318208cf6920bd30fe595d242d060a830bce8e8eaae9308f3052c960c46be57b49868482d942cc61fb30b9587aac3d121ee306d2836b41bfa0852a6a4c200419da1e9504ca82e542f3e1f9f0f4f87cf4bc420c6305318208c14860a8d0bfa939262c960bd30425559263cc60a1b048d82eac18d60c0706e382c1c736952498400833b43dd216e91a405712618021e6307048286c12360b1b05d5831ac12d60dab0bbd87bec180e0dc705838271c1a820e130f9685db42cda0ca335c48218c3e860af4b5c4c328c106a0c4cb9c4c200416ca176506768598c3cc60c690534859a43cd20aa7054b837dc131e09013a4487bdcc1121eb107048286c12360bab06358371c2e760e13054a8244c3d4a09450fcc823cc15e60bd3061982c2c2e560c2b125183212e91317651580831ac2cb60b5b0b9d82a5410ca0d591c15823dac1130d0905b2825143f3208f305e987ecc16162106b384c2bb4133a525104438321c150e1e870f9682eac3f560c6b04b58286c120e0a07044d879ac12127c2107045642615da0a1d3e04949442e861f2d2f049788410c55e09bf68888841326392506138289c1c4e0bab0fd5831ac2e361747070d8a9fcc3a20908be04c2c242eca1e6304f1924842ca60a53054a85cec3e760c6b04b58246c3e0e0909066485db2ffe30c01058485d9415da1e6311f59e1846a160a9506a09358412120e090498833241a620aa10bb887dc46b4208ed06358241c1a0e179b054382d1c118e0bab0fd58296c2eb61e3b06ad99bc4143a3efb0b298368acde30aed0f31826745342081913458224c3fb209e304ac95b84147a4960b678c300416120b650bb282bb43ffe177f047f82f9c3fae168f060f8297c62225071054a834ec1676173b05d587eac18d60dab0b8d85d6c110e0dc706a38246c17762a7f0484838243cde1e310498833241a621eb106a082abc168a0e2106d0999c41aea17df059f834d42e6a1e550f9e82672cce30b6505768798c3ffe787104f189a2c143a0d9d1f7d9b70418a62f4b04178269475820a191af994542f0e31e6307098244ce7a20add3418541c63d4a0c01058482d943ffe505104e8878c412620cc9069887d24155e6b3104438321c150e1e8705d587eac18d6096b050d8366c12b60947066387d6c12761f47044d8596c3cd60e0906a0890dc1c420aa10bb8879bc3c8a0b7505768798cf9620a1d29588594c75f552b1a7288368c2e8672d0be58c798c8962165306d19394415ba09133418512c63cc60863052187f0c13c6089305b287ffc10321fd9046782564144a08e92b7082be415fa0d0b114082a0ad6631e6305ba9034413c6091339e882b74cc624d30b698c9dbc1ac94d318fff994c4aa631f3d0bef594c618020b650fff8318c198e09c705d5825ac1b560b1b06a0838241c4217710f3787914d0616631860082d943ffe0aa30651879bc3c8a543106a0836ac2f560bab0fd58286c103665e0aa18c3884d0616431868487ccc18e652a0ac18d40c42cc568318b31900c46be6503184198c8ec627540318400834246e0616810b74829644f260af30f44889c418660d910f9982542e7a30aed04ce85d0ce5a27ed111108264c724a0c2705138389c17561fab063585c6c2e8e0e1b1580987461c12243706d15fb4618020cc704e382eac12d60dab0ba382c6c1a820e090fb885dc41b4572d1860082bb43ffe3efb12db8dadc10c60c6b0704835043d8e0e2706d0859ac6d2209930bdd9434614ba0b350bef5034618020b650bb282bb43cc61fff27288299412a61e650b2990a443cde082f070485f7c3c8a1eb11133835041c4209a106d0898c4c2a2099d06ce9b70414321e6128a8cd8743d0961518f9e8318c127a0cc705d58361a9ca30aed0f318384ca4a20dc70be38287417560c6b04a389a2aa4a30c010f318384c1b8e0bc70be382eac3f560c6b050d87d1c10d62b011f7d838244bf60da2a828c242414360e1b068d82c6c17561fab0b35825ac110e0dc70f4d832ec144e17bb04e38798c8522759107095f6462fbe0aed1ef395a447e1975918fff97c4418020aed04e48d6dc7bce569104ce878f43fba1735053182cd48d221f433b48c7f042da956918ba1822f414c54691857682ad42d6a09930ba182e8c133a62918f1e82cd285231e630fff99242b9231e630fff9e24411860e133248c594c7bce17debc48c20147c120978b448c5d94bc220909048d831ac2e766311054a57c46155a0b3eb788c2bb43cc60c0305ec87b642d263a0abd88c22fc2eea) (ReplayFast.packedGroup 6 0x1ee31888829b447d60d75106559f1618020b090f3187ffc3ee20d411fe3836ac10d62747070982eac18d60a1b06dd8241c128e0c270484824c4199251c5057f5c71617aa099ca8e2c7ffc2eda35a105c6835d42c7e54c50be18f5ac6222167d0b41830ac18660d4b05a65cb1610020ced0b31826541b2a08ef0f2f85d7c72d60a74aa62c2bb46d220b350b2e829747ad568c58bbe89ed2918b1e630b299fd12a18b0c01069d882042e757f45860085d943cc6454507048286c12360bab0635836ac2ef61efb0b9d82c1c1a820a9506a982134149a0af50bea8d6dc1a5a176ca2a2c300416121fff0fb8835041b56274705d5999141436090705c6824241992176d057f59916180217650f319c21417560a1b069d83824152a1f7106a9936141a816c45860085d9415da1e630fff927642efe08ff05f387f5c2d1e0c1f052f8c4449c726f3924829b414dd0a698504f187c8c18c608630b2e826748b02083d054a8354c9b0a0d410fb889aea9b0b17ab053589d1c3f56166b04fd823ec4371698585769d064960a430506318218c2cba5a8504ce5ba1618020cc704e382eac12d60dab058d89c02b50b0b0905768798c3ffe4d2906319e9a41126083d384282eac143608bb053d824249e0a0ad50fa4821d4167d70858600836ac2ef61efb06a082bd43ee20c4ca782c300418060e090fb8835041b560bab04bd833d2960b0aed06519fb44eef2099ca182c30047bce226713805b416110e0a870f4382eac18d6096b050d8226c3cd62a8ea482c300416ca1fff05df9c5e4e83209132afc82b74c80a0cc704e382eac12d60dab058d8350412120e09071085dc412621eb10f3782abc16ea54058f229d7e2c80b0c0105b282bb43ffe4d29046182abc2fbe1f3d063182a8c3c7a1e6f0f2290fe414360d1b05d5859ac1b5617bb06a085cd41c420d75341850fe61c121eb12a648388416ea75f9aed4900c2abf30c01058482d9415da1e630fff99de4eef2099d04438321c3d0e0bab0fd5825ac14360d9b04ad87d1c3cd6090907048350413a209310fa4838842ee20aaf06d1879bc3c8a086305218224c10321fd90467823a4144a0af9307cc242c1a160bd30fe98374c19e66818bbbcc5d0cbc120862b3bcc300415da1fff066382b1c3d8e7ed105d587eac2cd625b71b5b8221c144e17bb070483504133a369106d085d0ca1a20992b8bcc300416120b650bb282bb43cc61fff04f1956e4198e0ac70b6387b1c138e0bab0fd5831ac2cd6096b06d58296c110e0d5b0b9d85eec16360d41054a824241c120e2104d0836842ee216530f328254c12621f490f37820bc1ab20aaf05ba898c43c8a3e210bef889c4c2a2099d045e82cd411ba1ed90f308b1f4119d55b9a05c830042eca0aed0f3187ffcb17209090704824c41a6217df315c822f418c60a630b298228c3eba0a952a6485cec1b420c6b05dd82cd2c573176505768798c133a088705d5834ec128e0a950fe18594c10c558b98bb28798c123625b706358594c6cc140b98fff85c8caa620c62b79cc3004161217650664824241436091b058d82eac18d6096b06d587bec110e174706e385cec138e0d41054a9f7643cc61fff0fb89c4e4be220e12b89cc2bb43cc6165306a9896dc18c6083d0526538e62eca0aed0f31878c412120a1b070d8246c16360bab0fd5831ac12d6177b0f7d8221c2e8e0dc705b587a6c2e7609c7054a9cf6497b209c923ec8324c1c26165306a9896dc18c6083d0fc68303415e947d985768298c9a5269d904ce52f663ffe43d8b9ecc7ffcfbb209c921ecc5c44167d7dd98f3187ffcc9221e630fff8384c1926086326949f6441b4569d984ae8da2293b30aed0f319afa41aea4cd90f188242414360e1b048d82c6c17561fab0635825ac180e088706e387a6c144e0d7b05838271cf5d26ce8a66cc5d943cc659092cac8278cf812172322c098e84152a09310f328354c12120a1b070d8246c16360bab0fd5831ac12d60a5b056d8371c17360d5b04ed8211c1a8e0b0718a78271c1ab278910b9697444402245e0acacdd06412261f2d05b285ee4dcb16159857683824b89232fb050d5b966ce1208010684833b42cc61e63056e971248cd25e210f58934a4f4d2089304619f6648b32099505ca8259c12ae08ef0f2f85d7c3d3e1f9f0f9e8318c10464b9905e987f2c15060dfd0f7187cac19561fd30f198792c2ce66398a5ccc34243f66164b31ccc7a24135a168cbeccc300419461f710631835043e7a6919248c5166618020d0905b2833b42cc6749906c185e0c15c60e17049b830fc135e087f0f9e82d148c320c6306a082a8c1c420b6f2ed49aea417a61fb3058587a241b4a0a84ba4cd3ca4f1326b112e8c91c62f1330c0105b287f9c50e216af0fe5830ac168a0bd30619918641ba60af306a083884d0314719867383004b06246191af9835041c42177134e4900c4195d5d19860082d942eea69190fb387f7c115e0d4105a2950c2d2335a1905845246618020c030fba825ec16f60bab0b35836ac180e170706a08e16c2ed9461986d5976042f555a1986d5821ac17560c6b050d822ec14f6087b048482b543e9227b4ba0cc798c1c2679290be39472418d62b00b40cc20046be616810b7482962c0330d090b3187a242f8a08ef070f834bca4921778b3f4c2d94d1226cf10bdc9f7a2d7d317653c309ffc4152a1e3126b082422fbd317652074878c412120a1b070d8246c16360bab0fd5831ac12d60c0704438371c3d360a270b9d835ec160e09c7054a93584f9d27ae98f318278cf812172318a78f79c2e5a0c030fba5f3a615da1e633674c384c3e5a64e93c7482672c9d3174311108264af1d3346f06518f79c7d7148e9857682a8c18c60c3d0622503a6161217650f319ffc41aea590937348278cf812172322c098e84152a093105328799412120a1b070d8246c17561fab06358296c15b60b9b06ad8276c108e314f06ac825e42d92172d37888b172dcd36709056e971243d626a692334c7e3ce7117a698fa185b0cf2516a69a93487d9c2eea))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5908b0c6c286c1c36091b058d82eac3f560c6b04b58371c144e0b0704e398a32d51b17650f3187c941186550cb146c2bb43cc64d2904318267493ea22212c5c8f5ac1c25448d86848598c3dc61f2b065587f4c3c6609730b398b0eafe1b17650f318242414360e1b048d82c6c17561fab0635825ac1b561e9b0513835ec160e09c712e582a54ca1a1f2d2a86deba41c25650d86008798c2eda314f06a9993a4fb2a25fb30ac58436161217650f318221c190e6d0505d587eac14360d3b04838281c5eae0908a506c30dc172e2a6b1d158e602841b177537fa8221c190e0a870f4382eac3f560c6b04b58286c1a760bfb04838281c11361e6b0484880dc1c116ff58bb296bd414360e1b048d8346c16363de705d587eac18d6166b04b58301c1b8e1e9b065d85cec160e17bb04e3927d4152a4e750f1897bd293eb0b090bb28798c3d920aa51cb885db2bdeb0b090f31833241192176d18a78294c960a346ead7ac2c2415da09090704878c419920d31046496424133a1f3d247a82eac11760dbb066385b54c5220c62a47ac30043cc60dab0b8d8301c486e0d4104d083684b6ea176d0b368794c14a66150adbac341c160e1fab0635832ec177616d5059a5f5d697426be8aebac7ffc2efe08ff05f387f5c2d1e0c1f052f82bfc7212172b045582f4c186608f3041987b2c98ea57b4a73ac30042eca0aed0f3187f942ca60e132b48826749a521e3d0f9e87d0c19260b353b488272298eb1765049887c9412120a1b070d8246c16360bab0fd5831ac12d60adb06e38276c2e7609c72e4882a52af6b0aaf33dac33b4d03224071af985c6414b21ee9060e54ed6161217650f31980d43fca08c90f6487c94154a0ac931f08242414360e1b048d8346c16360bab0fd5831ac2cd6096b06d587dac2dd6175b056d82f6c3f76177b04438371c3d360cbb0b3d82bec1a8e0d7b058385eec138e1e7907099a2d4866958b58bba822fad16b1e632f9a92e842eda177505298f79c157d5f358fff832d415fe0aed06018f79c2e46099d1110822f414c61f5d0fda823d43e694335b69a8972c6b6d5d359eed83002da6b1fff0b7a85f7c3cc64ba10bb6835d414a61e53309a858fc74360aecb09ac300415da0c0322728318c4b6e083d061e82b7411721f850fba8c44418a2345b06a0838842f421eb10f4f87d9ca86a1fef321a550d63dde4434b21ac377c886b0c3f05b28283c3fbe1f57063795014115d6035b3f49b114e6aa78e50b1f82d94153e0bff0b2782b7c16ea1fb9058485d94abaa0cc904848286c12360bab06358371c2e7651d4aaead94842eca7861047682a54120e0bab06e398752a3ab0a9530eac300416124b550484838243c620931066487ac43e6e09ff37aa953241c420da10b8b82d9415da1f6f063f836bc3c8a78d5055f553562e6a0d350f2e85b52f1ab17751ad0831ac17760a870b9a834d43cba099d056e9d7e2deab17650f318ac0414ca0c6b07098381c160e346eb5aac2eac46d54b55b29093582e6ab17650fff87c34da0a58e536ca87dc4e4aa4655054a82bfcdcaa1e3104848386c3f561e9b3a2a8798cf0aa7d950b298384adcab1e6324629e9941c261f2d3bb2519562e7650c50635878c412360908b92ac25ec1af60bab0635836ac2e36091b121b82422e8ab65211765551562cc61ee319a88b8aaf0ab1e6327ca8278c918a1e3104848246c18d635b718a785cb43dbd4f958f3187ffc1c267a650f18824241c36091b0fd5831ac3d360d7b0bef9f6569ac21f2d1f5c5b6562eca1e6306018382414360e1b048d8346c17561fab0635859ac1b561f6b0b7587e6c14b6175b056d82f6c3c76177b0f7d8291c2e8e1e9b05cd8276c19760afb06a38289c2e760d7b058385eec152a1ea53c72935841aea6c153b8a8384cf4ca1f2d0f18827242e226b150fba5dc563cc609e306a98c53c109a0d2d057a5ac5618020aed0f318384cf4ca1f2d0f40878c410a209c90fe082c442f8209593b0a83134a98a0b35057a826742e1a0c3d0bee8370c19721e7936985d85615da0c0305ea826741006421506b285a64188a1e7904e183012842b1765043287a6419716c15860082bb43cc60c0304118594c1c2609130f9685db43d5a098d06c691f943c6209c90b8887f043eea0b352a62898aa8fcb0c0106a0983942cc644e50f7787f7c187e4ee50498967942f8609930b3e8c444ddca16831ab587f2ab3cb0b650bb282bb4143a09a3043285f3c1b7217fd3772d2f842cc54ee58bb282bb4139242252972828741346086505c2831442f4152e585768300c133a1ea304bc87fa42ff21f750be185ad4132544e586988f36af1cb1fff057f563961b8e3fc705d587dc414360e08b072c7cb4d2ca776507048386c66d64764bbb2c30043ee2178d3a9451d9618020aed050d8386c1a364d6105d587eac2cd6177506d5832ec2f760d410bea95314133a16d50fee82cd2d2cb1fff0f7a834c41a9a090915058352c1c360d75061987eac3d3609c9060891a92f4cb0c010f3187ffccf8a0e09050d8386c12360d1b05d587eac18d6166b06d587dac14b6175b056d82f6c3c761fbb0f7d8301c1b0e0a4706e387a6c13b60cbb0b3d82bec1a8e0a2706bd82c1c3f0e0d4107098244c954a71a50f9693c942faa70850f7a834c41a9a09c906a583044186661a4b8d2c7ffc11fe48a4b0d2c2d942cc64d6106ba9229415c60e17049b87ee4c86146a58f9b82a7c2e2e3311321852a9619da16630fff826f41b7a177f26b093c941aea17d50b819c21418561ef506198352c1a9948a58fff9fc94183e4d612b9493c92fe4b1fff2e1285f7c9e4b0aed060187cb49ac2176d3e92827241a627085041a826746d2268c50fba5f49618020b0905768300c3e92422504ac95894e10a08350f5082e84133a0803065c835944ede1e7904e18264c2eba0c04ab12cf36c3d1a522512ed8370c2e1a09930f5a83352a44b36910f6185c32844b0c03044887dd2b84b1fff0bea9c214149a1ef50698832b41a9a09c904a58352c17a60c330b95830ac2cc6) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x89706b09b5f286fb0b6505f2916f472116d7d867685fc413660db305d985ecc17a61fd30619828cc1596172b062587d2c2f96092b061585bcc183a3909062c829643dba1f031edd8a1ac17ea276b06a1589f62eca0ced0f9487ea4162a2241044b8ddac113609b306d985ecc1ac20c6b05e987f4c1466164b05658312c2de60c1d2f4e8316415ba0ddd0fcb82f743e6e0a8d1f7d85a8c13ad63bd8bb283674d67a09d72ade87ea4eeba7ddcaadec86acc97a59bca2dec5cac68a2376aacdec7cdc9d7a1fa10fab9dd742eca0aed0f628efecda0a71c4a75ec5d94f7ba17f1044b87b14feba0c4b0fe9833cc14b21ee905cb87d5c46e654bd04848382412627dc0aa5edd0f4180164bd8576831543eae0cd7366e8267417aa7f3d049a87cf43e6d7f3d8584836ec17760bab063585c6c160e35a10fb685cb46b616b3d8bb2833b415da69dd3eee9a8f418ba1f9d052c87d5c19ae0cf30b799b3743fa60a3304ce8342c189617b3067c82fd42fe20b9706168225c3e6e0ac51ad08cb2418d6172314135a8f6180217653dee85fc4112e1f370f62990f43eae2bbd3a1ec2d842ec20d40b21ec5d943d8a7f5d062587f4c19e60a590f7482e5c3eae2373129982424f5ba093106358816c150e799cbdeec33b41b6617b30fe9828cc189616f3162885fd2fbbb1765067687ca43f5208971bb58c1ac1b660c5d042e94ca2d3bb17650fd0987743f52775cb0eec5d943eae1f37216e9dd743d8a7add063599b76150e16c73cce5eb76160e35a10fb6830b43d5a575d366e8335a85bb1765129987b14eeb96cdd85848798c110e0a8705d5831ac120e089b0be38d6843eda50dd8b9682cb481bb2da105245fd761bea17f506168290c4cc1775d86b08225aaebb0aed04ce9fa7446161735062a87b541bea4e49044658d762eca0cc53cce5f5761afa0ad8aeaec33b416320999060e8790c15f1655d868c85a028abb080106e985dcc2e5616811c84820c41012306b06d982ecc2f66352d0fe9830cc14660c4b0be5830ac2de60c5904188200419da0a0117d887b0419d21f190f6e87c0c71760b7ca22ec20041a120ced0b3182f142f8a0c6705d7821c43fe209b30bd982f4c14660dd3058582b2c2de60a851e5d8248c1a32308ca9cecd8245e19639d8400830c41012306b04d985ba44621759d8b7487ba4cb3b168122cec5c641839799d85769fa74504e0a630b9a87cd43c7a1f5d04ce5fa766c9a0aecaf4ec33b460d60c59058c8307410ba0c5d0bfa5ea7610020a6104b085a02953b080106e58e7343c660a6104b088fb2b93b0aed0f3182a8c1146549d84ce85d0c1c25449d84df8793410fd589d841885a02d13b0b650f548ea443fe1509d85b2890ec16ca0ced059e85cf416ee1f37054f827fc2c9e171706df831fc3d520d61060e879347399431d858485d9440b63b610635821ac2fd6091b0463824241c12295b280e8300416121e6320309f07416e22d8b06b8834a42d621f6d05e08341c3f560c3b210e8278c15264d2906d1508764d3616a4be0ec2c243cc60a490b8d87c6c17561fab04838281c3eda178d0529859b2e03b7fed0b1f54076152a3a8b139550076af9a0a94bff6c7cdc17fe67ecb7f6c2004480e35f3068c8bbf2cfdb0c01058485d94ca423b610635821ac1836091b055d826ec17760a87048483824e9da796d28b68ac041a82097106d082a8414920d350f8d8326c5bc21fab0b3587f943eb61e5b11488c4442c9e0b75054f827fc2e2e0adf233687dbc3c5e40ed050c949b2e9db0c01058485cc46f360d410524836842e360d3505d58383446d540ed860082c242eca796d28b68ac041a821f6f04b88368415420a49069a87c6c19362de10fd5859ac3fca1f5b0f2d88a443c5e17fd050c8aa9af2db516d060082bb41a820da12a6a545b618021e81061088c2c1a6a0c3505b8823c4486e25ab1105519b616ca09450fb7569b61612176506b88219448a1526d85b28234c721258310b958f144480d4c6d858485d943cc647ad33169af341492171b0f8d82a6c17561fab04b5834ec120e0a07041382a543cca57cd14c551eb616120aed0f318300ce55a0d290494878a4dd5a6e2d0bb68241c1a0e0bab0fd5836ac14b6175b0523830ec5b1609590f9c85a941572163d04f18200add5b176505768798c18060a953f90834ec13c60bab052d893aae55b0c01058485d9415da1e630601829242e361f1b044d8326c15360bab0fd5831ac2cd6096b06f58366c3db60d3b05fd8241c3dd6081b0fad824ec140e16470b6d8796c104e0959389682a5410ca1e652be682bc41c26176d0f4082a84adc20c9315f08200c143a1fe8b896c5d943cc61fe539e6974d44412176cb716d00b4e79a2d8b1a8082feacc5b1e630f98988b46f36442d063587a4c147616a4b116c2c241492171b0f8d82eac3f56083b04838281cd059442d8584834a46976379ab416c798c3e6216a504f1824b46b49402d8f3187a4ce79a16a50403825ac2c7557cd95ab8798acf9b166517ed82a54e79a176cb5e6dfc84125a7ca0b9e6cb39c3cc553cd868482c2416ca166304c485924a76a1f530469833942dca09e506f282f9416ea5d75366687cdc153e0bff04ff8593c2e2e0adf0f7185cac11560cab05e9830cc3c660b330419859cc3d120d911af982542d99b7d752106984343fbe478d242687a7c141e0c3f068482c2419da0aed0b31822bc3dde1f670f7185cac11560cab05e9830cc3c6608f30485820cc14161ecb0b3987a24929a0a4330c6824243c620d3104648277cb2121e432d265253616120ced0576929341bbe58e5232a9fc3413a21e31046482be4b2121ee92d26c267415ba0c1ca526c2004135a4c4d362685a0415821741052c5b13618e2684ca626c200411f20af90b3c85ba414e216813426c5e448919484d840083204150209371cc082e5c2e5608ab05e9830cc12161ecb3ec651e3612620909050d8246cc31a0bab06358371c1af66a8cbec6c2c2419da0aed19d58a9ac1486085d060e82b74133a618d0484878c41192) (ReplayFast.packedGroup 6 0xdc704939778c1c254953868482d94cca61e8906c89ee4c12a216750592822cc14522e30b329c2d942cc609110692835442e6608b30fe9828cc2fe60a8b3eae98e4ad8a71fff0599826cc1096174b06a8820243fe209f5129d830c410e2162d0b9787ebc12260ac3123253e4e9b260b91151585e2acf270a8d0fcf51e4e18660a4abdc9c364412a229e5320952e4e44ce3de727e154e4e92463b60b1c9c5f943dc61f9339625764e3f526d9395de973f29b270b910bfe879d2ab270d090bb285b14198a1ec50b9787ebc176e08090ff882f4440a17e93b14982962bd277a9d062c9224c14b176938b7499572ad270dab0435879ac17560c6b04b58331c2f8e1e87324958a4e10020ced06a89bfb4cf6a5bc3046085bb41bd16493bf4e8899c14c67ea338d19944a912708010ff8820242e420ac10b405fc4e602209b2af89c2d942eca1ec50b6283314196e0af70f7b85ee410b24b1384798baac19e553139bc887f2ac6270871044650c4e17a60d8abe89c7fc410120801068482f443fa22b90b289c2c242eca089b0b2d8236c2e761ffb070382c1c3c8e7a133b09829242cca2fdabb09c2c242eca0989045290072f42717650f319388c2eda09e30f329dc8c2d5942138400834243f623d90b609dbb0c17b54c13ac18879f441755413a9e69c072c82716630bc585cac3dc60bad06fe825d2e0270801068482d943ffe1f01044082b843dc209e10b4485c9c2d4e0a6706b38279c17ce0817048b83804160217b928f15778e2eca1fad0f3287c8c16a555e38599832cc17a61e33056585cac2c562b5ab8f1cbdec16c951e38bb29738c3f420d610fb38229c3f520dcd337155b8ea5c61764b371c339c2eea4ae30bb28274c2e2d4ae38bb285c5ca5c71ec5207e58b8ea79a7feca171c2f4c2e563908ae71c2d9419da616304f282514168a67630b768ca8419da0b330f998a1d417a60c330bce879f42ee60af3042c8c5ac3e31676386768598c65420b330b9987ccc1966287505e987f4c18661e33056585cac16e60af30b1583074150616fd0f6e87b8c10b20d7d06f45858e9cc639090b9582f4c166632a0a731cca84ecc70b330f99832cc17a60c330f1982b2c15e6162b10595498ece46232ab131c23b484c75a430fb65f18e2eca0cc50b62824ba98c70ced060e9ae8c2d060a8306be8342416ca0ced0b31830742dfa1edd062c823cc15e60bd3061985cac19161ee306e282f142fc96ba3840087f2c18560bd306198374c15e60c59052c85c64681975a385798bec45a2165a384be82ba441c179a386319668ee3460a62b4d1c318cfd460a62b8d1c2bb43cc61f23065195272fd470aed0f318330c3e8676a384ce85c8c1c2566a3857682a1c2d8e0c6305318328c6b0172a38fd896272a5470d0905b287f2c14560bd3051987ecc2f160a8b14c887a242fca0a290614859d291470d0905b282b2c3d960bd3061987c2c18e6299115985dc8e114a0a94ab91cba44561967238bb298c8c152a0b090bb28798c154a1ec911d858c8e3cc60d3b0f9d82eac12d60dc70f838384c3e5a08eca291c7f442d0179238bfa8202478560c4aa491cd0ac3cc571238fd9831cc17a60c330479820cc3d965222a711d288c2ec9762386638271c1756096b06d585c6c16362a8ea511d570c2cca38aaa911c33b4f53a4223862c8e56c10020c5917d899572e84708010684833b4132a0d9504ab837f415061fcb05e987ecc2f161e8905d6829d2df871775207e53f0ef7860908bbe1c274c15bd57c38bb287d3c10f21fcebde1ce4fc16115bc384008901c6be63e8b0f8c54f0e2eca08652d3682a541c122fe10b9d5370e2d463efabae1c7aa413e155c385848798c11360b070be38292474e2176cb8e1da10ca97a0ac3045e836ac14c66ec385d58331a9d870ced236185de2ad870b650bdc9eb0a8d87085d047c5eb0e2eca68c3044b98b0c500e7643216158b0eac860b64a161c33b4c9860c1d056582f4c13660d6133215930e57ea1efd06b08dec4150568c385b29390cec864c433fc182d14128a1f3705cb87e5c42020c6b0be390d0c15ba458305e98592ccf0608230b518c01a86870ced0b318798c183a0acb0f6582f4c1866084b0fe5822ac1506168306fe87b8c12263dbb070985b5c114625baa721ca01c2ec9764386ce9290aac8709e521be5990e16ca0df10f7285fc2b4870b09286e8798a94870b6527949ba0c3e8a08970f9b9510c81fa1f56a621c2d9413ca7f82aa21c2d94ff0609450fcb87d5cd0870aed2a5e879ac44ce096b0551896f2ff074f29374157e0e18020b091ef38a09c44ce6982b3c1c2c247df636b712db831ac1c120909044d82c1c486e09d704ea88aec111a1f970f56835c4419d45838fe582a0c6ef61f56b4c1c31ac1c120909044d834c42e620a4904b883502dd076cfd0b6b9b00ca2067afd0635821ac17760a870bb2833b4d6066483060e82b2c17a609b31c0382d94400e0896b241c5d9415da0d9d04ce87cdc2d8a1ec505cb8225c3dd21f573b8187e845fa217f0bb81c300446167e9d05aa85cd4b6071fd506a05ac0e3e6e4efd06768225c920617f104d985ecc17a60a33056585bcc183a0a5906ce87ba44a4229a0a481c7e84cdba1f56a881c5d9419da1f290fd482c54448208971bb58226c13660d61063582f4c60d60acb060e836743dd20b970f9b85b0c53416c038bb2833b415ba53fd0f9487ea4162a2241044b8ddac113609b30bd98358418d60bd3051987cdc7df60b0b0b2585bcc104644fd062c8275c17ba0a8ca9fec2bb4f5fa0c6b05dd82a1c2d8e099d3b7e87d5c2eca0d550f9b8330cfd3a0cc50bd187cd43f2e08230fd082c646c3a37faa77ed73f43ead76fd8fab87cdc198646fdbf4e8298af5fb0b090f318226c160e17c71ad087db4125a0d2d206e573f6a97a40fcb67ed8ef4c4fa537d387e9cdf4b1f944fd841185a8c7ff558fd8fab952f4577a1f36b87edcdf43eae1f37207ec2c2446e62533336e824241c120c6b044d82c1c6b421f6d0664834a41491737d9c0385d92a6fb))))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x62eb3db582b842d4e0a6706b38205c122e701306738229c86660d3d301558bae18020b090bb2859043c820ad10b6885e243c6e1737056b8325c2eea1ec511b982822a1d71ec5142d8331c2d8e0bab0635836ac160e54bd047685cb440b57b6b85b29deac11a6736aa5b5d96acf155736b8400833b4f35665ab3c558354412a26bab06c887a44aa562b0d2f3587bf466b60c1d1b81830ac2d020c3305798bec2bcd7080105418c4ec1856168106198230440617a6b8bad87d6c17561fab048387c6c178e6262a135c33b4150616830b7e8ec3298d708ab0655830cc3c6608330b399d2aab0d717650b9282f6412b60d5b05d587eac1b56171b070d952f4919577abbcd5996acf1566bab26555eeae10ee5bab8f629b64ad757172b0f95822ac17a61fd30619835cc11e61f73041987b2c561a7e92b2d5c2ccc85c67662bcd5d5aac7212172b0455832ac17a60c330f1982ccc106616732755c3544e9560950ab55dd98c1aa2095125558ac34cb464c62a555c7b2c1b960c330f19831cc2c6674aaae55c7db47ed61f38a655ce4248e5574ab84008342412220e1112395e2ae81560950ac55c34ec2e7648ab85d5831ac1b5654bd2815502ae1a1228410b48954ac561a298d2b95c98c47f021e88a395c20041a12766306a8825441b221e912a958ac34b06216811fc082304ea5727930f44554ae10020d090f658372c18661e330639858cc3d123f810b40504ae1c222592bf15c2b2c3d960dcb05e9830cc3c6609b30639858ccfa255a2b86a88254412220e111139548ae181e0aef04af87d7c1b3e0bb72199980aae85708012de5833b2c857164f056f8ac32f05730df05bb560ae15da1e63066187d0c40c9502b85dd99b72c0571775366e910ccf5960c6b05dd941caef9771cb040455f2e3cc60a63063187d0c72e15bcb8f4a826541b2a0b952bd954f2e1b56086b0f358dadc17560c6b04b58331c2f8e1e872cd15172e3fa209f0bce5c5d943cc616d306698384ae3973f4b06d95472e10022b0d3b3182b2c1b96095105e9878cc136616332365c8ac413e17acb84358c8c418d6089b0be39690c6b4162cb8bb28274c88666cdd0635821ac19d60bbb04c385b1cc7664f9328c58373a9197564b0bb25c32e1a120b650b319ee4cfa96742306fe82a0c3f960a2b0b1582f4c14661e330bc582a2c19660a7506a887e4c71457d4b86848598c3dc6172b065582f4c3c660b330fe5859cc1aa216830f44824444941614bb32587ebcdc96635d056f5b92e2eca57b3066282b7aac970ac527e15992e9f260dcf28c59492c176e43332b7182b7aa4977f8b0b979a12c2d061fcb0415830ac17a61fd30619942cc16e60af31d985a12e2eca0d7d06a7821e415be16c529995fe2e16ca09250b319762c2d06167d05898344c79f6179f061887fd418961fd306d9833cc1116698aaec5c30ac145652a30619828cc17a20bb3057982a2cd31709f1062c82c147201518b868482d942eca16630fff834f4a0e657b32a5e82edc15be16c5066285cbc3f5e530b0fe5820ac18560a2b0b1582f4c3fa60c330519878cc3f66178b0b958312c17660d4b0545832cc96a6559306a887a24dfa61749071282f443e1a17e504a682e943fea16430f7154c2e1a1216630fff9c82c166617330f99822cc17a61fd30619828cc3f66178b0b958312c2f960bb306a582a2c96a664732ac987a243dc66fd305e887c34129a0a2d0b2187fd2e4170d0905b282bb42cc60d5104a883644eee61e8904888389417a2174906a79a7ccebe60c8306fe87b8c2e560bd304d9823cc12161f0b2ac9827c42fca6fd30582838142f3208f90fb48290c2f460ca304ce879543efa0cdcbaf9c2d9449420b7d05d285f2c582217e4b4f9c598c3ffe096331798320c2cfa0d131e7d85e7c3fea084b062582f4c3fa6178b0465836cc14ea55930f2685eb2c5e70a03063a97dcc17a6164b3c7985e7ce1e61f9f37e998c4af1e716430f8987fd48f2616aab879c2bb479f616550fbe9c71412695f7384d98252c15564e72bbb9c2d942cc61fb30439829cc2ce60bd30fe9828cc3c66093304d982fcc3e16084b04a582f2c15561f8b0665837cc19561e59323987b8c124a5a730501939cc1a2208e9046c539ce3ffe0bd11350827c4101216433bd9569ce2cc61fff0641829d42cfa0d7d068985eb479f60d110f8685e7cdfa6253ab239c2d942cc6096305d2837f42fca35ab0641541ce18020aed0f9a85cd43caa09552d8182672ef67087104a655ece16ca17653799830541c2a73b30f5498ccae7670d9f2ed987a7ac7670c01067087a0411c15db38bba90cccd9ba443305db831ac2d8e62b327598e42415be172b3f4e920cc504e0a6305e98290cb4654eb3b659834f415be483314138298c14865a3305e993e4ca1662e02b159c2b7cfd3a28273f198298ad9670adf27c98b80ca1660bd30599823cc3f960d51052c85d642d0550b38fd987bcc2f16172b0f2c9254ade670b65319987aa41b3e1e9f0bba9b37488660c6b0b6382b7ca6677e9d2c9958cce9a660bb6a199d52f42eea086b0635910ca9a671e9f3a99d52f410d60c6b06cf85dd4886559339413920cc14c60a433f1993e4c8c660dcebf19c2d9415da0d450ba287ebc2e5e663385518e9328c6763d305e9968ce1366080904e89f0cc3f3e33b1362985e7af8670aed33518328c2f3e099d061882b0c2e5d4433844d82c1c2f8e42631ad0520ce2d8e2827053191d4cd1a67fd386e385cb4d6a96fd3860087e7c3c9a179f3d7e8595467620c6b049a8370419d60ca10fb058f4e1a120b650bb287ecc3de60c0b0bc58592c2e561e591c849254c1a9e4b530f448592476c2232b0635830942e4a16c7141385cbc14c6082305e88290cd1a6080906d982ecc3fa60c3306858312c191608f90bfa85f942cf2179f070299a8ccf2568d3858491d4c1b8e082705d5825ac120e0a9b047687db414921e2d043696d4a8ea77ea338d196d4e2f3e1e4d0fcf52d4e3cc60d913dc9859d43cea09130f56826b415fa1f6d0fcf8241c1756) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb07112087f34105a0d6cb593d4f1c838d4b27862c83464d0315327b0a59c32ac64f70273a93825fc830e6cdd3f4e82ffaea4f6927249382f5c830e6cdd3f4e87cdad24f1fe738095249efc4e167f20c39b374fd3a09febf13c2c243cc65a270fe6823b4160e0c6b281582dfaf44f22712b555689e830e6cdd3f4e9709ca78e622785b287d14a68e0b76ae13c2d94e84e1f4520e35d09e16ca17650f179071c10f20d610f549e6ac3d9d702785b285d943cc61ebd06098205c146e1eff2ee394f1c145e08790567837fcf7f60d610f549e6aaa78f21111f1090a1c81562e8aaee3c2d943e8a7bfb06ff5d71e3f660c730b3982f4c18661e330fe587b2c19562b5aa8e3c2b2c2e56335aa0e3dbb1c6be609ff2ccd5bb1e16ee1e4f0b4f85ffcf58d66c7846082c842d017ac786ff9131c157d6ac7b963889c4e6d572c78fd9831cc2ce60bd30619878cc11e61fcb041987b2c19566b46a263d351c3f660c730b3982f4c18661e33047987f2c10661ecb065594d1cce8e09ff158659d1e19da166335a3826f455f96b479c8482a0cfa8e1682a9a3c2dfcec8e434786359861afa8f0ced13c98accc480d4d479138827fc16fe1e2f30c39eb2c830e0c6b069e8246c17760a873b239e6accb566bab1c849991aec8f16451a97919b2cc8f0d5104a883044192242470f679891c2c8a736ab123d911c1c114247ad15931ac955674ab05e9882ec3f96497ab223c5d9410f262e3050a8245478020dc705e387f1c17561fab0b358256c3eb61e5b114882bb44616270b04ce825743fb14b8784ff82ddc2dbe0b7f0f8b822dc3c9e0dff0b4f85ffc157e17753d65952f4830e4287069e8f88444e25fdab0c3c5f1cc50d4187b0159eb2c78020dc70be382eac18d60dbb0543941caf50f0d3506dd82eec17560c6b06e398a1e78024432a143cd7cc2c6636f31c905b21e161217650f318274c97d6500704e287f14104a0a670f338795c3fee0aef0b778347c163e089f064f82fbc1b6e17750fd487b14b1560a950bb29841c6be60dd30419858cc17a60c330f1987f2c11560dcb1c848ac344842168304e7925ecc40d610785b285d94a0361ee504f29081c16660cb305e9878cc1596162b158688444bbb609cf3103c21e4129d42078bb28354412a24c5b04e7821e4129e5a2b2555931ac17a62b0d0fe5925ec2d0550078bb282bb4f7f60a9d0b4e82c5c2e6e0cbf06bb85dd43f5250eabdfdc2d942eca577b0bba822fc1b3e0877056b8343c15ce0b9f0f9f85cfc19ce0def0fd487b1495f61fa12a5e878d41b56086b0f358899c17560c6b04b59406c198e17c70f438251414c65c9d053752beef3360b65280d87b9413ca0b4504a2832bc14de210106358226c972608a3282d85d941aa20951262d836443d221fcf209582194af8638ab0fa755dee2eca0aed0f3191cec113a0c9d0f5e87ef410fa0c7d053e8205c142e1e37048f8257c3dfe1f3f0f3b87ea43d8a799b38bd525eecf361662b8bdc2c2416ca176530dd921eca97a0dab0bd5821ac17561fab06359406c120e1f5b044d87b9411da0d5104a885cb419224c5b0524828bc1b921665055c821e43d22412b0567521ee16ca7fbb0f579deec168a7b6abfddddeec12a267bb05c8828baef770b650f729406acf770c91058482d942eca501b04a287b941ade0d5110808219418220c6b044d8236c3cf61e91055c85ed410f2172d0567829241b92412ab0ddc2ccc19660bd30f1987ecc1596172b0b15889c472127b6b158682d942eca211105179776c159e087904a282d14d1760d6f0f5782d842e4a586b11f594f0ad1770c0105b285d94128a0b4506b787abc10ca17252c3582a543e2237c1069d51cee18020b650bb282bb4b5b616950bca87e5410aa1e9d06b385d9c2eae0cef06af8237c173e17b70fd487b1488667a6b063582eec1a6a09350fd0834f4a0361ee504f282514168a086f0f9797f6c179e55e30bb28354412a20c1106488c9849fb6783b04ac85c9410f2232abc1dc296c3cb60bab0b35829ec120e0c9b0fe39098c1b695fdb90889316c12a14fdb8bb282194dbb60b33065982f4c3c660acb0b1582a0c15fa0ab9043c82d3cbbb7426b358d5b76e2eca166306a882544182232612f6d821e4169e5a2b263592aac17a61fcb33cd85a0abdb71765119582ae42e4a0afd05a782a0c6aa25a2aad6dc2d942eca7b5b058a87ea4136e0c9705db82adc2cee097704538329c4482171b044d82a6c17560c6b04b58331c150e502b14138209cfd3a1fa105319406cb93a09450f5b5ed6e18020b650bb282bb4c5d6479b06b482da42ed216a704d385fdc181e0b8f062787e041a1e0ab722199e9ac3d8a0c6b06ed87f6cf336501b0f7282794128a0b4504fb85bdca0b6095106489316c19ee08650f9c9616c2f0a0e1506b88feb298b70d09142085a44aa562b0d1f1095caab0b71765043287ce4ef361784a82dc2ccc19660bd30f1982b2c2e56162b35f55de6e1c2a0c0918c459e6e84d632b0a3cdc3004161217653b0d82b842fc21fe10b3382d9c15ce0c17068b85e04194e1ec512999da6cf33735f32ccdc374c1066163305e9830cc3c661fcb04558372c561a335b189d5da6e16ca17650f319406c3dca094505a28219c3f4e511b06358236c160e17c71ad087db4165a1ead07098364c3f5a0d530f2990c6c2f4e0ab917b4821e4ea360da7069e9ac6c1aa209510708824441b221e911c105ac6e2cc60b33143a82f4c1afa3e2aa18dc2e445da20951045a90c4c1665751b85768f5c4198e0bab0b5d8221c186a099d0f2a824d2a2370aed054385b1c504e7e9d05518e93414c5761b8bb29eeac16ca0aed22199b37418d67e9d0b63980aca4561fa12199826dc2cee097704539406c2c8a094505a28a09c14c61eb7331985adaa0370b6528f582f9444e25feb8fd9831cc2ce60bd30619878cc3f961ecb06559afae561a2b5aa5f5c2c242eca1e630fe6820b41bce17d705478317c3cfe0d7f069f831dc2eea1ec506b68241c91560b06a8f5c5d94bdd61fa904539edaabdd7) (ReplayFast.packedGroup 6 0x9b70f5482a7c198a16c505d7834bc1ac254a7223385a042f620d1916f95043ed41e6e0ebf07d80ac2eea7a0eb707d583c16ee7bfb0fdb5583e16ca1ea92d075183ec0567a0fb66e9fa72b41f0d61247b5a83e2d2e0d5727949a79aa41f0801068494ddc1aea43f70fd09803c2ea21f510468833441512169706ab830dc126e500f8f8495b0ac01f4ff72ffb83584136d5ff7a5fb8358412ed4ff785b2833b42cc609bd06de859dc3f724ee71d4852fde16ca1fb929fbd1bdc6be563f7a37b8ea4287ef0b650bdc93ca4ebee7b113f7b5d7de16ca0ced0b31826f41b7a1677044187aa43f960bd306e987d14a9ed7ef7a77b8afd4aded6ef7a58b8899a9def42f72b7b5dbdeeb8e2270ab7bc7edc2eea0876a37bc374c10661633189d82f4c18661e330fe58acea85ef0b650f549d3dc2eea1eef247b5d3de1bde48f6aa7bc30ac2c560c330f1982ecc19667b76a47bc34248fae0bd30fd985cac721247770b158f4c43c661e8906598f6d28eef51c705415edde3fe2417704045adde100254a71c398cf4aa6ef41d72ebb92eda86ef0a870b6391bf2baef0d0905b28598c1b8a0bc50be28315c19de0e1f0b8f826dc3f721ea9273b82a7a82ef080106a8825443e8222b0a73bc7bbc16ca1f4506b09cc5c150e16c714139fa7414c608230521911dca2360aa30451834bcb05617ef06189e85a88ef0aed05d791174b42e1fef0bd899a8c194617ef04ce98e7415860d2ea7dbc300415da0aa30b51826743eba09350650830d2976f0b6526db8355c186e0937044b87ee43e8a69e6a6dbdeadc57ea17b72f5b82dda8b6f173b05838d6843eda0b090bb28798ca7263b6106a98d72abd6f0b650fdb82514168a1eb70b5b9585ca2357ab785b2833b42cc64b3704c182e0c11be09770fdc87aa41ac208bf05ff830fc10026cdd30c39fa7418d616c7053182dd48fae0bd306e996cdc2d0239512233826bc2d8609bf04189e48ab66f1e911a089b8da966f0b6506768598caa6e09bd06de859dc3f72721705ba8220aaa6f0b65289b85edc3f721fb705bb924de16ea479ab89bc7b2c812d513786b08c444e46d4137868487a2416ea3f80b71bc20041a1208090ff8834842e424fa7062c87924f86e0af2b91bc2d943d525b67211bc2dd4e6d57c37861987ccc14a16c3784d985ecc17a60a3306e99329a886f0c0105c082104173e61870635833ac17761f6124eb5ff5e1a120b650b3187d941b4a0ba52aeb87a228faf0801068482ccc13660d5104a8820243fe21e490fa0834843f923820a6ebc2b0c118676a2aaebd9f043dc565d78fe5858ac17a61e330659968aa93af0c01057685e543f2a3998a0ebc300416ca176505768250412d20d6905b485da42d2e17f705c78313c1b021f810b8e82adc3f721ea915fa9625cb6ae0c15070a835843c9e17652db39fd5cb52e7e97067b821e43eed7f578b7b91d5c19ee4c1704e88343cd94e17f8a3abc20e4f12e2292adabd6d9c2eca1e63060196e5c1ac21e4f3f2b9f8acb52e6197067b827dc10ca0a95069d82eac2eb60bdb0523822e43f0a0c5304015f95e2dee50570f529995c19ee0b752fed5995e1a1217650b32821943cca365304fb94e4c2c92712306358c5743d120ddb068c836c43ff23189160e85b0c13a277172d3385c3aa0af0b090bb282a54696229f3059d87fe4631209890fd585b0c17d60ab0adcbc5d943fca74970b7b83584fc5617653f4b87ddc114a3b61063587f6cc32e09f70bc287ac43fe22c1d0bd98e044cf696197b8919529c802d7e9784748296460d62793047987f4417a66ba706e99f44ab52f080106b09305ccdce352d061887f4417a21ff12df393e9c2d0174978bb285c943eee0d613c4bc2dd4f35558978fb0833ac18d6618706875425e15960af3204bd088c19d97f17862c829641a320b1929245dc5e15961ecb05e9830cc136608f3063997c9a962f0ca329e55cc5e18d6618706f758c5e3f960c2b05e9830cc15960af316465d45e2eca086b063594e4c76c21e651be55a45e17a60c3306e982b2c15e64117bd4e8b232fc2f0c6f04578840418d661870f6f5585e18d66187043b5185e19420d40bd0bddf2c11f15a178ff89fc4c15094a17ae0b82962e42f1fcb061582f4c18660dd335b35705eed260c58b60bc286418b14c17ae339099ae82f79cb054a5505e2eca1fff066285b143cde0aaf38919529c53227e2b200bd488c2de60a330bd99f44a9fcf0bd104045df9e18021f210450829128fcf17650f6282822b7cf0d0906e985f4c17a61fd30559823cc3d660c59052c88084143209190f38949242e121630acf3ddb9c11d969e78400834242ea21f51046883344146e0d373773c7c24dd054ee7a9898220aedcf090713288341acdcf77672d7351b9e2eca08650fc256b9e1a120b6506768b4446a5a0c3306398322c185629910ff882024176242130f448374c2c66094905e9878cc2fca08f306e58316414b20919061c8b1aaeecf0b652c3382b94155248a31ac656d9ea6ce0b64b5b3c7ecc17660af32f9354d9e17ca39090b95822ac17a60c3304d9823cc10665e92b2b3c7f2c18560bd3061987ecc17666f26b8b3dfa74a0e55167865e824d2c2cf0c01058482b443da217370f6b878b4159a16550686889446b415a678404826cc2f660bd305198374cbf4d42679a968a6344aa15c67856587b2c17a60c3304d9831cc4aa144678fe885ba460d558678400834246a5a1ff1040482ec415820dd13a9557e9e8aba16f3291153e9e10020d090b90826c418b21e8911da823cad74f08010676826cc2f660bd305198374c159616f30b408296418b20ae922ce5169e1ba6083305e9830cc13660c7337935469e10020d0905b282f947212172b0455832ac17a60c330f19826cc1066167304049f29c3fe152a785848798c3e9a27aabe53c20c42fa22b90b653d0d1c1bb54ca78b7999ed2e94f40a705b25529e19da0dd30b1982f4c3c6608f306e58296418b21ee91cad5029e144a08e9057c57c9e53225e92b793ca644a7394f2785848798c1136))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb75254f530fe1a121709054893b7ac87f31110f4f87f7cd73d583f86189e48ad07f0c01058482b4412120c96b01fc200411e60cf30b7982f4c3fa60a3306e987ecc16160d0b0bd98a644cfde4bef229154f7e942e0800b1efc374c2fa6083305e987f4c186609b3048585c2c18e633ed33f75677e1b824616b4efc2c241b8e082705d5825ac120e0a9b16d857b7e15d20ce932ce53b7e1a220a50bb6fc2b2c1b960bd30f19826cc2c666adf840082d943d52689d39518202285bf0b650fdc87aa4f6ed6cdfba6f940aa99bf54bd24cf5d37e18d64f26aa6fde37c448164dfaec985d9289bf1f4536435e37e2e36089b054d82eac18d6096b066382a1c104e79a2afafc200417660af3052c9488c15821e712f375ed7e1a425e6eadafc20041a121e89068887f243e825e6ea1afd3c9cc30d7d5f85b2833942dca09e51c849de7c11560cab0619878cc106616731d4893aaaa2bf080105b29c97c19ca16e504f28e424ef3e08ab0655830cc3c6608330b398ea44895d725f85b2835843e8a736aa12fc5bc416ea745eae2fc5d9413a6489f04315d17e16ca17b9065f828fc2eea6c8726275a17e18020aed0bca87e5418be0b5f24375fe7e1612176504d482ea41491779f98d182d92af3f0c010f9a85cd4184223baadcfdaa7cd73f2b0d056587b2c1b960bd30619878cc16660c730b19889c46be6095106c89ea7af33f0ced0b3182ef41169499fac729b414ec4679a2b0cfd83e4c031419f850d82c6c1756096b04438371c138e69a2b34fc5dd451b20934bd4fc7a44aa555a9fbfe782a7ad53f53f73ad752a7e3f42742ab94fc7f9c1c2e7012b14fc7d5c3dde75aebe4fc226c160e17c729535327e3eda17d50b365527e17e209b305e98374c15967a9d30cb5227e161216c704e38816c18d6096b058382c6c67d54f1f8576836ac3cd6226705d5825ac1b761e873f4e87cd42e6a1e550f1e82672fa3f0a1b068d9b47e1756166b044385eece2cd651f84d98e0ec1765791f861f9a47ab23f581f06765a47e3fbe761ea48fc2c241136165b046d85cec3ff60b070f239d5bc1491761f85ba9578c8dee35f325a7916bab43f1f6d05968e022943f4bef3d575c87e16ca1663050c826942fca641f0f718a4ac17fa39910f815907e16ca390105928ab8ab03f0dd3189d8dc0c17a61edd15d85807e19da08f3057982f4c18660acb06158a1c4183967ef85b2827c411f20db107128910297df0d190bd88dfeaa7df176536f782ffc13a67e0f045f5b7be2eca45ef04ff8274cfc1e173ea2f7c5d94e3de0a9f04e9927befc1e0deeb8f7c2d943f724cef31779f83c16ca7aef06b087aa416ea65ab066b916baf5df4aef06ba8335ca00d4aefab7182dd4112e479ab177c7cdc157e17753b379b3bed1de0b64a677c2d942eca09d30f9b82afc2eea766f3477c7aa491df0b7524b75c3be18020aed04358246c157609bb05dd82a1c86ee2827048483824fd3a636f06a083684166a1f5d0b6a58dbe18020aed0f4083084166a1e3d061a5d5becf9a1764aab7d488cf53a092f3cb7c296482de0c58b4b7c31aca055496faaf191bdc752245aeb0b7c2e44e15d416f84009d67419d95e6fbae182d92dcdf24073ac782962ecdf0b753593559be2eca506f04e982dd417fe1f3704ff8c444153e5c6f3ad7509be16ee54bd0b1f571be3f42446f06b0858fc970e652120e3511be18020aed0bca87e5490df0b9f29d78267aa0df0b652cc785bc4fb1e0b753dd798ebc2d2e1fb907079b21c3c9d7baf85b28355c3f72099f364385b7aa75f17753d4358ebea15e7311188893ca4915e6b113ad7d2abcabc676f722d7c200419da09510f4883644aa567aaf05e987f2c1506335b0f7e832ac183a1e332609859ccd15d7aaf84008374c3f6668aea557c200416ca08d305f28e424b062172b065582f4c3c660b330b39912be12a21e9106c89a2be826e1680a457dac44a7ed70af8bfe878e2a15f31113b6787e84dd9e0b652817859143dca09e5241782514168a0801060085d94fd9e6d93045787b7c3dde0c6f3d659861cbfb60c6b0be787f6c2d8e08653b1783674982624953bf383504168216810f489578c12a1762f8676908bc17a60b330fe58254415060d910f4887bf4aa560c1ca117c5d9419da0acb23bb83074cbae0add0ba78fbec2e4a087904519498a905f1f3736c987d5aa05f0d092fe782a24d3cd7fcfadd585d92bf9f0b650bb290f3c3ea608d305f29af3c153e5bab0f775af3e2cc665ab29e387b8cf3566baaa1e7d873c9b9e6d930f779ab1a9b9f176538e79f93ca78e163f0f67878bca97a08793a8b5c73e3dde51cfa199837bac39f17650f629fb3e157e43330b1f5bb3e3fbe4ecfa19985cfaed9f176506768598cbe9e16450f6282314899e09bd06de85b8c186e1eed04b78220c3f96082b0615952a42c5544cf840083424819e17510fa88234419a20a8937735033e153e6b270b1f57d3eee9e1eef2b7182a7aee9f5b4f0fef95b8cc5c663270b9f56d3ee89e624f39a752d3ee58e2270b9a7c2d942eca53c7292787b7c2f9e163f38a7821e42e9e7e4f05f28e424f35608ab18108d7cae29f176529e69853e863a1fe511955f93e9c9e35f339639e89a9c9f0dd30419858cc41760bd30619878cc3f9608ab06e5925eaa49f56e335935893e16ca094505a29f85ca00e4c4fa5c39071ae89f0801068485d443ea208d106689403ad09f0c0105768300c2f2a1f95048e82c74a2ce099eb7c7c5cac11560bd30619823cc10667136bdc7c2d942cc60a25047485f946b263532b1c7c22ac186675a2bec7c2d94126e1fb905ba9163aeb1f080106a899b1c12a1458f861f9b21c17fd598f840082d942eca1663290785914d11e0ae3049b825dc3f721ea906b082ffc198a16c505b7826bc88ce5c8f259385a042de62609371b5723e1ba60833160e82f4c18660db104d9831cc9fce2440b447cc44416ea0b6506768598cb61e09bd06de830dc2cee088327fb87aa43f9637912a7b56c3e10020d0905b285d942cc6410f05e285f1418ae) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb650fb387d5c3fbeb0214a10c7aa43e8aa42186b0b1086cb5678ab3cd59aeac7212725ecc10c2ecc18661f3304a8836443d227aaed810f80843f6dd02185769375c3cc5e021ffe087e84850ee5410be77ff061002629f158682b2c3d960dcb05e9830cc3c660b330639858cc44e244aed3e0d893cf23dc7c1ac8fb76030f830b6504f29469b77830dc16fc076f061a12166306e282f142f8a0c67062b85fdc19de0e1f04448322411c61eef24f782d943ffe1fa16960834f53d821fef377b952f4561a0b3d04db82b2c2d961ecb0f5487d1417a61fd3061982ccc3e16098b0fc58332c171617e50bd682c0c1c060951045a829d43d220dd4cf60c2d94561a0acb05e982ccc3e1651cf04db87aa43e8a8ac10bf285fbc16060d510608837bc2eea1e2d0b2a9679b15830b650fa287934edbdd2c1ab379473c16ca09b70fa295ca5b981fcc1b5bb9b0dc8b95dcc1a2db894cdd9830c6b04dd82a1c2d8e437714139fa7591820deef260c2bb4f3460ca306e38267417561f5d0483824d41b1a1f6ce460d3edc175e712370609e68cffa669def060c7fbc3c9a08710bf78b7cc676216c3068c82c6413a2619f069763d063e160c8b05e9830cc1ba65096f3a0c79342fdda741e6a08793c153e0b65056f8593c2e2e1f370b6f827fc17fe17b941a0b4d06721208ab061987b2d86832b0d2b9f60d0616ca7ecf05bbb75063d52473ecea0c5dd4121ded4185dd85e1cd09dcd418f27858fc2dbed540daa0d67fc19cdd541855f85dd4b3fde5418576b6504153a0917069b8213d0081d94185b2ac50410d216970fdca25061c1e5b3f0f276c506d0be81412a09834f42c7e602b055f6050734820a0f732087a7d9c820d754b2087b7b9c830b650fb387d5c3f72d641dd2095cfb2c83614f0bb2799061612098929e69f5d41aeaba418fb387d5cc87d9a4185849937cdf8698415920826248419b2418584aa104bf06b4410484838252882097105248226c15360c6b04b582a1c86ee08273f516d1061436c98120cf651061802173106a0836acad260bab050d931b41c119841b6829fa74933da841a48f831ac10d6091b05439c3bc12120e093f4e9e37c486d80418faf9097bff0309b321719947bbf030b090fa4832c3df030b6505f2889c473ca240cfbc0c7c2c19160bd306198374c1766c7819d489ab7b0f030dd30fd985cac75222eeb1208968ab57030afd044172e06c7ee75aec5c0c5d941136173b0be39fe7ce82de38184a2879bb47035b5f0b8487924f6be7aaedec0dc87ddb01dd819f108a645db030b650b3198c5c9e7e168305418da0413faf98110c085c4cc03e2330fcc0c598c3dc6638f2a2a666063ffe0b3f58c082bfb930322fb3f4e626066f4a7e9cf8c0d30fc2d01b18185b285d95e50279cb7740afa04162a17b941406fa0616ca17b921ffa6803dd030b650fff859149e3e502b3e8f831ac1136c6810fa2829db8d030c01058482d943ffe7f9f24658382412120aaf0f229cffbe5030dc70be382eac18d60dbb043582a1ce2cd828185b287ffdc902164505a287d149e3e502b0557829dcfa3e0c6b044d9232bc90317650fffa68043d8a16c50662829dc155e1e6f72809c48c5322c0811c84822acdf1e0c3304199ea7381030801068482d941ac254a73f8baac0415e616f30438830cc14660c8b0bd9827c43fa20bd10b4087a241a320da516f9835e42fc9ab01840082d943ffe54a73f8b9505c19e60af30b7987f4c18660a3306858322c2f660b4b04a6830c413e217b106d885a04d0fe3a40f280c2d94561a0b3d056585b2c3d960dcb05e987f4c18661e3304d9823cc3e16170b0639822ac2c6629911c849ea75ac0209f10bd8836c4a4923a414700c5e641c4a0b050bf27580610020d090fe882f442d021e89068c8b0cc16f21798cd00d3c7ca0567d1f06358226c2f8e53ff2b9f834f4561a0a63063182b2c2d961ecb05218208c17a61fd3061987c2c155609ab0639822ac7212840114c89d6fb08030d0905b28598c3ffe0a7724658382412124cdf055795e7c177e0dbb2dcf889c41756090306818221cfd465c9d0b5f879bcffae39010bf287b8c1c4a7c3f04295cffe4a5e1e6ea9ffc331cda3e1ec6a1ffc5d943ffe1f29064a82c54a0560c6b044d9fe7c9b7e0a76acffc5d94b5fe7eff3b7f8274cd57e0b15366f5fbfe14ce0a5705778c444b9fd76ff85b285ee43e6e0adf0b8b973fab5ff0bf706478593c2eca09d3355f90d7c162a696eae7fc5d9498fe657f247f85914f1fe09d326bf5e3fe2eca343b0fd49889a91ff1765385f93dfc8efe097f04bb87ea4ff9e0bfea7bfc5d94103e09b70fd496a7a8eff176529bf82c54d57e0b7f04ff9a2faa6ff176526bf82dfc13fe0b770fd49a2fa9aff4beb2815831ac86bd657f858485d943cc60c4904e28347c113e0b890bf1836dc3f52169f04e987b149e3e502b3e8f831ac1c120e07058387db4917e607f0bdd859ac3d8e0c630bc6859b298ff2bf52cdf827141a3e089f2c3f5e1fe16067d5eac3fdaefcae7d687f8b74838942fca0e050bbc581fe180271670f9a85cd4110e0c8704aa82eac3f560d4104838281c993d6bbf958687b2c18660c7304558a644f37d7dbf8f9a85cd43caa71c4a6dfd5cfceb7f2b0d0f65830cc115679bf9c8491cfab37f1765385f96afc162a4f270635821ac17760a870b639e674a0e60d3d054f827fc17fe573ead5fd92fcd57f0b090f319183c3f9a08ed048382c1c17560c6b06d58221c17767166b25fc2dfc153e09ff05ff9a2fe830e48bf869e95cfae17f17650ba98325413a60b7f20c3834f4a7dd4f3f8f859a45c1915573f85ba9aa7ace7f1e4d254e51cfe16ea725ebd9fcedac95395b3f85ba9b21ad67f176505b6832541ad9533f8bb287ea4f59654bcbe9fc300416120aed0f31823b479f609073b7382eac1382171b06e3835043e420ca1049a8297445a2086d0fd6829241c261f4904499f842f47f1e2d0b2a836d2d47f1e63058385f1cb43e35a0b11fc261c2d8e5326be1fc36b43d115c3f85ba9ca7ad87f) (ReplayFast.packedGroup 6 0xa3518531b0d463d8e166b057587d837aa3ad513351831ac3cf6e150d6a8c798d22a20887064382a1c17561fab0635836ec120e0cc70f5d85f1c18c60a632be587d0c1ada0e13050685c8c186a0934c8a8e8545c2a37a3f05736854614f61e7b05d5831ac1b8e9250ef28c5d943cc61fff4d2885d4c13a616d3066985a3c143e0a5f070985f1c18d6086b2a5eb468414ed9a51ccc8bd645e0a2d251057782d943d52ad10e928fa14544a1925194139fa8c86eda251840082d9419da1ea9568887a54172aa6615628c89049e4e0a9b0635825ac150e282721bb8209cfd46d021052191d4c2f3e583f0b977a14616ca17750f548367d5a21f051840082d9419da0c690534859a417ee1ea97fc8c5e6411e60af30b7982f4c18660a330fd987fcc3e6617b34ea0834242eca0b7530b78354412a208f704878364486be1e890635824443c9209bb05dd82a1c504e43770bbb827c4fd3a4fb7043c87bddfec2087172f087c3beb23e59105fb832dd3a82c5e0f2c8c5d9573220aef05dbbe6463f527532dcc8c2dd4a035d99185ba947ab33231fff0b478297da682573f158687b2c18660c731138908db43230a8742b070646a94e7f170479833cc15e616f305e987f4c18660a330f79834cc2fe61f330bd987964f71ee51104f8821c41b6217b171487aa462eca54bd4cb0821ac142a0915044a831ad1701e29184008374c2d660acb3d5785a043e660c332faf7b24619da166356888260c13da0d632c5a85d9417fe09d37048712462eca0b15112090ddc504e0a9b13589fa8b51237c9f063582a1c2d8e43776848ca09cfd3ae4c0f048c22fcb3fe435f0635821ac17761f7b0b7d82a1c2d8e7e9d05baa5c45cbc2f9e16f1065c461802087f0b7aa6c442caa1e2d06869677c12699b1184df912748b4ec78123eb836cc17660bd30fe9830cc3f660d330b458312c3e961f332d15a6043da234f273d7e6b4472a220b755710634462eca16c521bbb4084504d951185ba92dabca230801068482f443fa2f1810f446e44616ca176506768598c1b7a0bbd0b1b82e3c1abe1eed05f682d8c3ec6c5e10b3b87aa41ac2173f2cff90d7c18d6086b0bf585b6c3fb60bbb0b7d82a1c2d8e1e793f4eaa044162a224172f0a8f8486ee2827054d85efc1486096b041397274fd46096f0f5f821c4186245a7344e826cc1b660bb305e987f4c18661fb306998342c2d160c4b0fa587ccce94e0b754c08c8cec72a20a54d408c5d9519c20b750f5f830c5a7c21e4d0bdfacf84bcde1eb177f0825bc198a48e926e17bf861a120db10bd8a6f8417a60b3306a8a1f843fa617d304398d44b0fc31fff04c587e2c19968be0cdf0c7ffc3d16178b0465a2f861baaf3e18bd6829d367c3e3e104d974f868fae080971f0c2f4d3041a3e18bb282c5444824f2772f082a6c18d617bf04b582a1c86ee28270f268209cfd461ebef2f0c5d94162a54dee2f0c5d943d8a64defcf0c33b42cc61fed04c18360c2f060bff05b285d943d8a16c50662825dc135e0b6f0f5483584c07e08bf0bba9f83cf5966cdd21af9fa7418d617eb05dd85bec16ea8ce104df830c589c2eae131ef9723bd5c353df517082f4c16160a85152e836c41b32d0e1067c68b86100209330599826cc12160d5112899d29c19f208c106886338618021e2d0b2a823b4fa7e76e75de08cec389c30b650fb283695a1c208f90fbc82744186208e904df85b3ce1e633b0e870c242c1a160bd30fe982c2c2e664a1effb0c2d9419da166353a0bf9843fda081d06c185e0c1c2e0937061fae5843d520b7505b2822fc2eea7e0f4890916dc4a666cdd0fd0821fc18d67e9d04dd90ddc504e1f45599093edc137e449d05b79169ddc4247d7043882ecc17a65a17061982c2c1b4a1f33250f6158686ee5c9d14136e58612ee58b5326f665863cc654bd3421836ac10d6226705d5831ac11460cc70be395a441c25816184389685bfcc3c661683085a5412ce09570607823bc3cbe0b650bdc8367c3d3e6c3f3f076998616ea742ae330c200416ca0ced0434831a414d21e69055382a5c1bee080f050787ee4121e0b650bba9f83ca67e912122db894ccd9ba1fa1065b87c3c18d67e9d0fa2826ec86ee2827599085e649f6e0b0f047985bcc3dee0bd305198f2ac10e217b30be8979bba0c33111060082bb5b782dba10bca87e541ace0d5706afa5e841aea45b7063582eec133e48bf049a65e870f4216f105cf8d6d4886d87a184cfbee86173e17752bbd76e8618020aed40d0835a416d217690b5385a5c171e1f81161c916dc18d61fdb44a085bc416120b650bb287d15a34239090b95822ac17a60c330479820cc3d967a9d15869045cdf1e0cf704fb82195234217850694878a4b955d1a1eea082d93234317650432890e343430d8d0b6a824d303430b7557507fa8610020d090ba887d44bcddeea1b39f8ac335d4308010684b3085a54216e10f70827843fce729f59509c78c2ca208a70fd0a6904174e2b0d05cc85b2c5562616ed950c9bcc1665d2a1840083425294217510fa8830dd6942bca185b287d141ac25e6f04d982f4c15962b0d7fc06d286112e21fb326f65287494244df05b269287a1427bfb5c50bbe054141b8a19886996acf1560b6505f282b941552c7c124518ac33a143a92177c09efed41430d617f9085cfb014317b114b57fc8616ca7e0f0bba9b375224245b712999fa742f7e0c6b04dd90ddc504e0a43041193edc12de0871599087afc3c9a65671206833942dca8320d990c2bb419861e2d0b2a826743c7a669ec190c79348fae45a70ff89685c17a60db305d985ecc3f660c0b058587f4c18660a33053c8bdac1a161f330b79b5804eb1e0af8d490c2d95a2420be53dfd97fac5321d121d7109efeb22431775366e9fcf48b6e7e9d063585b1dbc43437772608a09bdc431e4d356f6b8861a120d6132d58354412a279ab35d58e42564422b0d056587b2c17a60c330499826cc18e65b5f1fc087924a395b221840083424e58e591f3737823cc19e616f305e987f4c14660d330bd9a8e039843)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x164f62f0832dc1ac21798d844fac25f4129b094044a82263e2e1f3760586022610020d090bb2b0d042ea21f51046887c9dfec27fcf066285b14112e1f9705cb9283413e2088527619757412859b098570ad503d61308010bb2833b4162a1fa97e8487a54172a0b67056f82edc1ac2ac50fe84f3424a0560c6b685882b843e4ec340e684c5c5c3e6eab30fa84c5d9416a217270f4b82d5c116eb9090fd4bb4c4192db9098bb28ac35e2120cc50b6287b14aade0c96f884c5d9593e22203208b9ea74a4460d97052c83164f2de0857669885e5c10ca30cb04cb638262eca1f15068aac8250c120b510b9382d5d86818609dd04be82616cea9f0dd04cac3554120ae10f9395cfb541359ff066bb4d058be21716d904c7a9c3d2e59ff0487788263ffe0be70bf387f5c106e168f74f87702662220c01058487ffdd0120c410570821243e4e1ea705b385f9da3421765065387ea43e2e09d3249b7a0263ffe95f1680487f5c106e168f4cf874026161217654ef882d442f121e9705ab82b5dc7e21645058a85c54c2ce08b73175833142d8a08570bcbb18c41862299175f88375cd47e898145f87afc63c9a087177509527b17e30aed351f831ac17760a873edf78fc62ecabdf168d08325c3f52c9f0def8c5d9413a608b6cef8d67fd1be2090f06cfb57c31be30a5705fb82bbdfce1d5f1866ba4ec32be31fff0b93ad50417cdc5f185b2903f4114e0b750fa2bcdc333e30a1f74f8c297d3301a9f1acff8367b93e30b090fff85e24106e683f11b9822dbc3e31fff06baafbc4106e1775056b6fbc616ca9af10bdc87ffd1de25729060f63bc617fe1fff4b78a75042d1d96f18b8b82b7c3ffefaf1329085dfbf5e31fff2dcf887ec3fad9af18fffb2bc559a217e6e578c2d943ffedcf104e28299c14ae0bf705778287c1a3e089f0fdcbeec3b9e3176566b88274c2eeae8f10b2282c543d8a31110400837bd3a82a5d10b80822043fce0e1779b8663c62e7ef9d0f478fc3c413720def0673bc743e1e3311106f785d95fec21f290fd48890411360a9b0635825ac150e282721bb8209d89220a4350c8a3444d392a3714ea085cfd0ee308010684aadc42ea21f51049ba274356e3f371070ba2dc7bb620976f9b8c20041a12fe710b7087b852ba1a3718400833b43d2a0b9505db91d4c2f3e172f06b0960fb9ae30b650fff85dfc11fe0be70feb85a3c183e0a5f0fdc96e7bf2e30b65067285b9413ca39093bcf85cac11560cab05e9830cc3c66093304d9820cc2ce6ad30ff38fe9c417beae716738973fc1a7dae71c738b39c62eea0d3ec738c2d959162090705d5836aca97a0c770fa282dd54c61fa71cdd8827bdf7620d7505f7973fc3f420b650bb285a7c13a69c710b2282514168a1f450bd782cbce3860db6ce38c342416ca17655bd8bab443d8a0cc50b62836dc2f5e0b2f63188a64580e22b0d059e82b2c2d960dcb05e987f4c3c6609b3047987c2c2e16163371d8701c6df1e8f413f8b9529c11e60af305e9830cc3de60c2b5ec0b06436f6317651c8482c0c2d3ee0b137c7833142f5dfbb185b285a7d28426c86cdd8f4d0527620d756b2085d94ca4209d36ed89401b2763d1a176d878ec7ac02a3b184f8836c42f621e892924a3803bb630b650f54be8c3db63176558d887ca4192a0b150fd488905a1621fb7054d831ac12d60a870413821dcb9fec0b14688a86443f4269c96cc86c6c7f9621fb70bb2b02c413a61ec57fb0beac416eaeeb11586a9f03dd631765056587b2c1b960bd30619878cc16660c730b19889c46be6e2b0fd58c7e8416ea17653ad78ac3415961ecb05e9830cc16660c731138b8ac61aa20951262d92aac7e05fcb18bb2b02c413a60b7528037b2c62eca1fff0b778317c2cbe099f69a0b46842f6e1fa912da85d94173e61870635bb50413a60b757dd0722c616121e630fe6820b4d67dd0b18bb2832549e4de0b1ef2885a7b41633b6b0f65702c62ffe16df06ff82d942ecab7310f9487ea416ee1fb97d18858fb6e630b650b1f85ee416ca6521055f9eb2cedfe1fa1213787aa43e8aad10d598c2dd4c85635f337377ccc6561a7a9d208b9488cf2de0c590b1785dbcf8c60c1923739b04c4cbded3185baab4c7ea62cb80e698c2004bdbe0cecfa98c20041a12787f1d488354412a25b5f0f248fe048d95b9318fff87fdc151e1e8f0bc78293da2621e4f04e68383ba2632c390bb28befc3c9e0b650fdc8383c16ea0b654a1091cebdc630b650bb287d15cc6216c521bb831ac86be173ef318ee4442d5da631cce882d938c630c732b919c48bf4639ed105b26e8c61a12166306e282f142f8a0c670b338315c2cae08ef070f85c7c11120c890bb18238c62221eef62f0826dd68624377063590d7c1bddb4318bb285914162a0cc50b6282ebc1a5e9bd10b9e82cf4561a0acb0b6587b2c1b960bd30fe9830cc3c660b3304d98242c12961e2b0b85831cc2c667a9d05b287aa485bec7d17710821c412862df33ac787de38fa31fff04a68831c18624bef300c66f4610020b650fff959bc3d520d613f8b9529c11e60cf30b7982f4c3fa60a3305658342c2f660b4b6ae882534186209f1405085de3aba308717e6065746114e2eb338f169747d3a2173f06cfbe74616ca0877066ba67463d52a420f4e8c345c126e0b377cf06274779420896f8e8c335c121e0b6506768598ca00e1ea9576887fb419c60b374f68c7d141ac2ec90d768c367c2e7e4dbec768c300416121e3505318331c138e0bab04b5836ac163654bd056885b448fcdead18fd083004161217650fffb794417c20811042487a9c16ce17e704c085e041b1209d36668ab3462eea0ae6e668ee6442de2a4d13f4e8221c175608eb0fb0693463cc6bd510b73a8d4516a2ef51044382a1c17560c6b045d836ec14f60907066385f1c18c61f2307098324c2e86d35150d09acfbdea3cf5161a88318b9ea30aed38d18328c1b8e099d05d585d0c3eba0d5d06dd829ec17f60907049a82ed41b1a16ad06b662d463dce1e4d43e0b4683a6a31e6306498224c2f69) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xd9e985bab47a333d30d1f06af85bfc3dda0b63623485dfb63d30cff6574747a743d21ebd4a1082d9343d30aed0f31a0ba50dd20843062185bfdd9d20b650f728a6443f660c7305e9830cc11e608330f65bccc30dd39ae90b1ba80a5fe52ece8cd74c7ffd25d2177f6574c597c16ca1fff0bef87d15df1192e98600a43a414822bf54c7460ba63ffe0de70beb829fc1afe90e8f674c7ffda9d217670bab8597c19bea968ea74f93a42dfe515ef274c7ffd51d22bf54c74ac9a42efeef890bef663a6182eef8904736a3a616ca1637046bb5e243f421f456210643a73ed209e705eb8323c10be0c5f0b3f825fdd1919f698400833b5dad20c690534879a4154e0a9705fb8203c131e1f8f0507a0da4196e0b650bb287d142c9eff495064827342d8a1ef76bc482bdc3f424b130bcc60da62eca0dcd6bc48593c13a6a5c8f6b4c33b42cc6a9690ff68338c1c2e0937044f8237c187e0bff0bb28274c139ae96906bab7a23d2d3ddb136436a5a610020d095934822042dc21ee105338359c3fcea0290fb3ad9a42e2e09cd6bc487e84561a0acb05e982ccc2ca1b66986ba82c0c2e2e0b650bb28274c139ac5e16e048229c3f422b0d056582f4c16661ea905286c9a62eca0ced0b31a56a42fda0c37068f8357c3dda0b636234859dc3f521fdf06e6b5e24a97a086b063585f1c78024ecee234c2d942eca16f10fef827fc13a609cd6bc487e8416ea1f4505b287aa59f52d7a911208226c15360c6b04b582a1c104e8d112988b98c39f5317650b62b98c42eea98f0ebd4c2d94a622e6317718894cc148616c30f5fa36a42f7e1e4d7524bde04a73a656723eb836cc1766240d05e987f4c186616e5069985a2c18961f4b0f99a1e0530218da9be4f831ac150e16c76848656a70b520a570b77a432413dd85a984008342416ca1765465482a043ea208d106ab87d5d4052a2a9044b837343f52d7892a5e8ac3410d61e6b0f9b82b2c2d960c6b04b58274c3d8ac5e14cb082f4c3fa617c70f43a3b4444ce1f97048585c2c1046d02104a28dfec150a0b9706cc87d946755a2a985b287d14561a1f3705658273417a6d78904d987e85fd418ca9ca5485a54133ead490b6f652a72252d0a90f4fbe9c42c9ad04905b2858fc561a1f4d0b6687d143d960ddf3d9f8277ba153bf297d38b7e24159a174d06e694273fe53a0b115866fca610021765067687a54132a0d9505ca834041bda77c353948273415bda729ebc487e8415be0b650bb2b80a4176e1ea905baacca4162a1f457fa46cca616ca17650fff95ecc2c8a0cc50b6287ebc2e5e0d9f0bba90d7cf5960c6b0bf582eec2df68ce10bcf830c4c5961f531c848380c2e561f2b05e987f4c13661f8b0665979bc1b62087179f0644a6100217650676a80a43d2a099506ca82e541a020ded0f4f82b7c13a609cd6bc487e85c0520bb705b285d943d520b757c148234c19ca16e504f28e4250e92779f7fa485cac1b9e0951068a82c54102a16c505e9832442e5e08f305e587f2c18b20a59060c823a41b3e17753d3582df5570216b8fc14c2d942eca1f457fa482c541b3e177521af9b374f5960c6b05dd988fbc053f9910bb2680a616121fff4c64aef2416a21f890b9387a5c106e08d70bb2bef24116e09d37aa482d943d5248ef05babe5c3f79309cd045b6ef2610020ced0fffa672418d20a690b34879a4154e0a9705fb8203c191e168f06c78213c141eedc904e68593bdb93d7890fd08593c16ca176504e9a9724196e1ea973a46972616ca17650f62a6585fe9209450f7b6672615da1e630fffabb243e3a0c1305098205c146e1f7f041fbfb25039309cd06ff7fb261bfe176504e982dd597027bfad764c7ffd6d920be70feb95cfb6d93c6c904f382f5c18be0d7f746471b2745920a5706ab834dc3e6e176504e9a2b24139a1f56c564c7d5c43f6c5e1044b8afd416ea8770d164f5324b87efcc8c164c5a7d8161fcc98f31b4d05a4929249040985ffc2eca6cef7a64ecd243d8a0d76ea64c5935099209176e24827342e2d84c9c924827341b9a343b66a4663263d4e9048f464ed92417bda8c98bb287ffc2d8a0cc50557b94043cdd90c98577b7e242d3da0c98bb28593c198aff4984e6bbe237e930b650bb287ffc106e0a1f057f829dd2a921ec50be6baa45c701e74985b287d14be26ff90c3a4c2d942eca09e51c84bbe242e560cc505e987ebc11e66c16d9a4c5d9415da864904e9827355a920a9d132f835ddaf120cc71a80952f35a93f6496fc473526b87e85492b9f7d5262eca0c970fd498bab2a9317650fffb99243d8a0a76c2a4c20041a1217650fff82d442ea21f510468833442d2e0a5706ab82f5c3fae0a37069b87c243eae1f3704e982734acde6e830fd4835d50ee1f64984e6bb2c36c931fff053fb7e2416fde6498fffbe92415fe8649bc15b02c3f4931fff77c4a7e24139a0a76f524c7ecc18e60bd30619826cc1066c780e924fb2c5fce192498fff85f7c133e083f05ef8235c147eb448ee24c2d94133e083f05ef8383c3ece17b95a24fe9c42c9a1eef188887d5c3fbe1f67682482d943d52c84904ef85b342c7dc849a477a1f0472123de51d48741267692163ec824c2b843e4e1667060b8345c16ca17b92b9f77e26139afe70cfc4c5f35df13ead16bc46be263ffe1f7f067f829fdab1217deebc4c2d9415da1e630fffb56243d061f8304218204c122e0b17069b85cdc109e1f1f0faf85bfc19fe1fb969a0bf6242eea0cbefec4c5d955b121f290fd4936fc1aedad898bff85d95a3420d770f629717bab131fff70f8ae6242cce1657060f967fc1bddb98986768598c3ffe9e890ff68207419c60e17068b824dc166e089f047f8c4442eca0bff04e9b7a278bc28b70cf44c7ffd6d120c170b1b85dfcb3fe173edb44c2d943ffedc090ba987d4c11a60ce50b72827941bca0be51c849de7c2e561f2b0455832ac17a61fd30619878cc126609b304798242c3c56170b041987b2c2ce6e48905338799c3cae8df1050f7922610020ced7104a3825ea12b0890634829a43d4e) (ReplayFast.packedGroup 4 0xa4998fff87dfd0392083efc4cc2d9415da1e630fffb4465be320c9d0f5e8304c14260a170f1b8257c3dfe1f7f630c87ee5f962083eef8cfbc64151ebbe8f78ce3c655e330c0f0627ae7a31e3317650fffa6c6416ae0837059bb1864192e1fa9046b822dc13a662eacd8cc7ffd7a32177f047f833fc2fce0a5f0b2fb186416ca1fff0fdcabe257e9217dede8cc2d95f232f11905b28798d62321e83040985bfc3f72d3410bb2828fd4112d1a17a647e46616ca0d17448c87ee42de208e72d9f87c5b12339e1906537c4663ebede18d88ccc44521d1d11985b287ffc15c217270b5382f9c102e09176f0cc5ee521d19e1985b287ffd8c320b6705ab8303c10be0a5f04af87d7c2f72b268e30cc30041612ebe90b22ae7a560321e410fc4858dc3c6e0d0905b285d942f72a029059e8ac3411ae08b7056585b2c3d960dcb6bc4833142d8a0bd30fe9830cc3c661fa1042b85e5c136608f30f8585c2c18e608ab0b19b58045322390951d86c06700320c17482482d943f721ea93adf6006616cadfe90f5ebdfa3bfd30b656bf4a6fa416cab7e90b7fbdfa63f72587edbf4cc44564d1d7e985b287ffc2efe0a7f0fdca80a55192c5e8ddf4c2d943cfe9be98bdca0ba3d7d3311106768598c3ffeb9e961f4a0fa43d7a0c170b1ba67a387d31e7f417460fa63ffe9de9041ba37a4116d9de98fffad7a43efe0dff46f4c5d9413a6d9e8daf4c5d943ffec5e96cf48274d63d1c5e98fff82bfc3e2e82c8dcf4c2e3d7261))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0xf7992b94894cd51221fef0f2685fbdd982ed10fbccc20042eca0cc50b6282ebc1a5e7f172a53833cc2de61fd305198342c2f6693990bd887bc42d0216e90bbc64e66100209f116f987f44cab9839985b2834f4561a0b3d056585b2c3d960dcb05e987f4c18661e330599826cc3e160b8b0b1985f9416060e033dbb8254568620def0bba90d7cd9ba799f5d18831ac504e1e9143f0acc85ce81be99fc4cbba642d4eaf18f74cc7ffd6d3217e70473827343e2db6998fffa9a64106efbc9046b69a6616ca1fff524ca6a643d06de19047f66a6616ca1fff5a4c85dfc17ce0a5f0bdca80a42fbe2b0d057f87b2c199a1ecd0be6830cc177e16bf053b831cc3e8a2991339f6d266622290e9051f827342ffd) (ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xbc50be28319c2cce16570bfb823bc19de081f060f8387c123e171f0f8f8222419121763047187bbc16ca17b90bb282a7c139a09d36bc487e85b8b209b70fd49473bb8b30b650bb287d15c0b21f29058a889042e36089b054d82eac18d6096b066382a1c504e08273f4eb1244104679a350c885fbc3fde0baf0f26a0583c0b30b650f54a0e64acde) (ReplayFast.packedGroup 1 0x5b287ffd32b208690f5387a5c1bee168f06c78213dbc319959868482d943ffec15905a882a243e4e16970feb828dc1a6ede18e0acc34242cc61fff5f4c827141b8a))))))

private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check : (ReplayFast.runProg 8 (ReplayFast.evenMask 8) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = neg 8 ||| neg 20 ||| pos 36 ||| pos 38 ||| neg 39 ||| pos 45 ||| neg 56 ||| pos 60 ||| pos 72 ||| pos 84 ||| pos 103 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 8 ||| neg 20 ||| pos 36 ||| pos 38 ||| neg 39 ||| pos 45 ||| neg 56 ||| pos 60 ||| pos 72 ||| pos 84 ||| pos 103) :=
  ReplayFast.finish_target 8 8 (ReplayFast.good4_fromStore2 (Replay.init h0)) pr check

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  C5SharedInput.rootMap_claims (Replay.init (Packed33Bank.Shared0.bankLink m sz extraU0 extraU1)) _

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 8 ||| neg 20 ||| pos 36 ||| pos 38 ||| neg 39 ||| pos 45 ||| neg 56 ||| pos 60 ||| pos 72 ||| pos 84 ||| pos 103)) (b8 : f 8 = true) (b20 : f 20 = true) (b36 : f 36 = false) (b38 : f 38 = false) (b39 : f 39 = true) (b45 : f 45 = false) (b56 : f 56 = true) (b60 : f 60 = false) (b72 : f 72 = false) (b84 : f 84 = false) (b103 : f 103 = false) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [17, 41, 72, 76, 79, 90, 113, 120, 144, 168, 206] := by
    by_contra hno
    have : (neg 8 ||| neg 20 ||| pos 36 ||| pos 38 ||| neg 39 ||| pos 45 ||| neg 56 ||| pos 60 ||| pos 72 ||| pos 84 ||| pos 103).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 17 : Nat) ||| 2 ^ 41 ||| 2 ^ 72 ||| 2 ^ 76 ||| 2 ^ 79 ||| 2 ^ 90 ||| 2 ^ 113 ||| 2 ^ 120 ||| 2 ^ 144 ||| 2 ^ 168 ||| 2 ^ 206).testBit k = false
      have h17 : (2 ^ 17 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h41 : (2 ^ 41 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h72 : (2 ^ 72 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h76 : (2 ^ 76 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h79 : (2 ^ 79 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h90 : (2 ^ 90 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h113 : (2 ^ 113 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h120 : (2 ^ 120 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h144 : (2 ^ 144 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h168 : (2 ^ 168 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h206 : (2 ^ 206 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h17, h41, h72, h76, h79, h90, h113, h120, h144, h168, h206]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 17/2=8 by decide, show 17%2=1 by decide] at ek; simp [b8] at ek
  · rw [show 41/2=20 by decide, show 41%2=1 by decide] at ek; simp [b20] at ek
  · rw [show 72/2=36 by decide, show 72%2=0 by decide] at ek; simp [b36] at ek
  · rw [show 76/2=38 by decide, show 76%2=0 by decide] at ek; simp [b38] at ek
  · rw [show 79/2=39 by decide, show 79%2=1 by decide] at ek; simp [b39] at ek
  · rw [show 90/2=45 by decide, show 90%2=0 by decide] at ek; simp [b45] at ek
  · rw [show 113/2=56 by decide, show 113%2=1 by decide] at ek; simp [b56] at ek
  · rw [show 120/2=60 by decide, show 120%2=0 by decide] at ek; simp [b60] at ek
  · rw [show 144/2=72 by decide, show 144%2=0 by decide] at ek; simp [b72] at ek
  · rw [show 168/2=84 by decide, show 168%2=0 by decide] at ek; simp [b84] at ek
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
  have b8 : CertH5.Sinz.extAssign p w 8 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (8 : Nat) = CertH5.slot 7 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (7, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 7 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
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
  have b38 : CertH5.Sinz.extAssign p w 38 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (38 : Nat) = CertH5.slot 37 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (37, true, false) (by decide)).mp ⟨i, (coord (q i) 37 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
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
  have b103 : CertH5.Sinz.extAssign p w 103 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (103 : Nat) = CertH5.slot 38 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (38, false, false) (by decide)).mp ⟨i, (coord (q i) 38 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  exact Packed33Bank.L1Data.block (CertH5.Sinz.extAssign p w) result b8 b20 b36 b38 b39 b45 b56 b60 b72 b84 b103


theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.H2 :=
  (Packed33Bank.R0.main Packed33Bank.L0Proof Packed33Bank.L1Proof)
