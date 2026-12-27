import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1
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


namespace Packed32Bank.R0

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
((∃ i, q i = (fun h : Fin 6 => (47 : Nat).testBit h.val) ∧ s i = s 0) ↔ True) →
  (∀ z ∈ ([(59,true,true),(19,true,true),(21,true,true),(25,false,false),(47,true,true),(42,true,true),(42,false,false),(7,true,true),(38,false,true)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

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
((∃ i, q i = (fun h : Fin 6 => (47 : Nat).testBit h.val) ∧ s i = s 0) ↔ True) →
  (∀ z ∈ ([(59,true,false),(19,true,true),(21,true,true),(25,false,false),(47,true,true),(42,true,true),(42,false,false),(7,true,true),(38,false,true)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

theorem main : H1 → H2 → OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.H1 := by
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

end Packed32Bank.R0

namespace Packed32Bank.Shared0
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def bank : Replay.Store :=
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (.fork (leaf 130) (leaf 469803011))) (.fork (leaf 738238467) (.fork (leaf 1275109379) (leaf 2348851203)))) (.fork (.fork (leaf 4496334851) (.fork (leaf 738254851) (leaf 1275125763))) (.fork (leaf 2348867587) (.fork (leaf 4496351235) (leaf 1275158531))))) (.fork (.fork (.fork (leaf 2348900355) (.fork (leaf 4496384003) (leaf 2348965891))) (.fork (leaf 4496449539) (.fork (leaf 4496580611) (leaf 638797008801739530532833755139)))) (.fork (.fork (leaf 9060786307) (.fork (leaf 955748349207967563039883952259) (leaf 1089541))) (.fork (leaf 11545744547843) (.fork (leaf 20341837570051) (leaf 37934023614467)))))) (.fork (.fork (.fork (.fork (leaf 20342374440963) (.fork (leaf 37934560485379) (leaf 37935634227203))) (.fork (leaf 78582687194285503361908741) (.fork (leaf 77524764762243) (leaf 81922811273347)))) (.fork (.fork (leaf 81923079708803) (.fork (leaf 90719172731011) (leaf 108311358775427))) (.fork (leaf 90719709601923) (.fork (leaf 108311895646339) (leaf 108312969388163))))) (.fork (.fork (.fork (leaf 117273036364967636236304517) (.fork (leaf 1105927) (leaf 12645390409731))) (.fork (leaf 21441483431939) (.fork (leaf 39033669476355) (leaf 21442020302851)))) (.fork (.fork (leaf 39034206347267) (.fork (leaf 39035280089091) (leaf 109410601984131))) (.fork (leaf 83022725570691) (.fork (leaf 91818818592899) (leaf 91819355463811))))))) (.fork (.fork (.fork (.fork (.fork (leaf 109411541508227) (.fork (leaf 1122313) (leaf 13745036271623))) (.fork (leaf 22541129293831) (.fork (leaf 40133315338247) (leaf 22541666164743)))) (.fork (.fork (leaf 40133852209159) (.fork (leaf 40134925950983) (leaf 13745036271621))) (.fork (leaf 22541129293829) (.fork (leaf 40133315338245) (leaf 22541666164741))))) (.fork (.fork (.fork (leaf 40133852209157) (.fork (leaf 40134925950981) (leaf 22541666230281))) (.fork (leaf 40133852274697) (.fork (leaf 40134926016521) (leaf 110511187370119)))) (.fork (.fork (leaf 110512261111943) (.fork (leaf 110511187370117) (leaf 110512261111941))) (.fork (leaf 110511187435657) (.fork (leaf 110512261177481) (leaf 110512261243017)))))) (.fork (.fork (.fork (.fork (leaf 118480929112868742923075716) (.fork (leaf 1138699) (leaf 14844279480323))) (.fork (leaf 14844413698051) (.fork (leaf 23641312026627) (leaf 41233498071043)))) (.fork (.fork (leaf 85221614641283) (.fork (leaf 111610833232003) (leaf 1155085))) (.fork (leaf 15944059559941) (.fork (leaf 24740152582149) (leaf 42332338626565))))) (.fork (.fork (.fork (leaf 24740957921293) (.fork (leaf 42333143965709) (leaf 42334217707533))) (.fork (leaf 24740957888517) (.fork (leaf 112709673787525) (leaf 112710479093893)))) (.fork (.fork (leaf 112711552835717) (.fork (leaf 112711552966797) (leaf 119690002524450360552145028))) (.fork (.fork (leaf 1171471) (leaf 17043571204103)) (.fork (leaf 25839664226311) (leaf 25840603766799)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 81605370723245044522893318) (.fork (leaf 113810124955783) (leaf 113811198697607))) (.fork (leaf 1187857) (.fork (leaf 9346855575561) (leaf 44531361898509)))) (.fork (.fork (leaf 44531361898505) (.fork (leaf 44531361882121) (leaf 82208726765350394861289480))) (.fork (leaf 82209907356971112272592904) (.fork (leaf 82209907429036952849072140) (leaf 82209907429036952849072136))))) (.fork (.fork (.fork (leaf 82209907429036952849055752) (.fork (leaf 1204243) (leaf 14844816416771))) (.fork (leaf 14844950634499) (.fork (leaf 45631544647683) (leaf 85222151577731)))) (.fork (.fork (leaf 85222285795459) (.fork (leaf 98416693764227) (leaf 116008879808643))) (.fork (leaf 1220629) (.fork (leaf 15944596496389) (leaf 29139004497941)))))) (.fork (.fork (.fork (.fork (leaf 46731190542357) (.fork (leaf 29138736029701) (leaf 46730922074117))) (.fork (leaf 46731190509573) (.fork (leaf 46732801187861) (leaf 83417800140907063963435012)))) (.fork (.fork (leaf 83418980840614172431630340) (.fork (leaf 83418980840616371454885892) (leaf 86321931657349))) (.fork (leaf 117108525703317) (.fork (leaf 117108257235077) (leaf 122108149311589196837830788))))) (.fork (.fork (.fork (leaf 122109330011298504329281668) (.fork (leaf 1237015) (leaf 17044108140551))) (.fork (leaf 47830836387863) (.fork (leaf 47830433718279) (leaf 47832447000599)))) (.fork (.fork (leaf 47830836371463) (.fork (leaf 47832446984199) (leaf 84022336846697872777953286))) (.fork (.fork (leaf 87421443301511) (leaf 100615985504407)) (.fork (leaf 100615582834823) (leaf 1253401))))))) (.fork (.fork (.fork (.fork (.fork (leaf 84628054144109948558278664) (.fork (leaf 84628054252200188107210760) (leaf 84628054252200188107194376))) (.fork (leaf 84122774184073) (.fork (leaf 119307280507017) (leaf 119309428007063)))) (.fork (.fork (leaf 119307280490633) (.fork (leaf 119309428007061) (leaf 123317222723171364021371016))) (.fork (leaf 123318403422882320981606548) (.fork (leaf 123318403422882320981606536) (leaf 123318403422882320981590152))))) (.fork (.fork (.fork (leaf 26) (.fork (leaf 154) (leaf 2080612379))) (.fork (leaf 1946378259) (.fork (leaf 1946378251) (leaf 2080595987)))) (.fork (.fork (leaf 2080595979) (.fork (leaf 1812094987) (leaf 6107127827))) (.fork (leaf 3959644171) (.fork (leaf 6107127819) (leaf 698225385127853240133640929290)))))) (.fork (.fork (.fork (.fork (leaf 14698127515) (.fork (leaf 12550627467) (leaf 1015176725534081272640691126410))) (.fork (leaf 1286173) (.fork (leaf 15944730714125) (leaf 51129237069845)))) (.fork (.fork (leaf 51129237069837) (.fork (leaf 51131384569883) (leaf 85837127663781805736230924))) (.fork (leaf 121506840682651) (.fork (leaf 86322065875085) (leaf 121506572230797))))) (.fork (.fork (.fork (leaf 121508719730843) (.fork (leaf 124527476834463938610626700) (leaf 1302559))) (.fork (leaf 17044242358287) (.fork (leaf 34636696870935) (leaf 52228882915351)))) (.fork (.fork (leaf 34636696870927) (.fork (leaf 52228882915343) (leaf 52231030431771))) (.fork (.fork (leaf 86441664369572614550765582) (leaf 122606218076303)) (.fork (leaf 125132013540254747425161358) (leaf 53330676293663))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 53330676293661) (.fork (leaf 53330676293657) (leaf 53330676293649))) (.fork (leaf 106113677910169) (.fork (leaf 106113677893785) (leaf 1335331)))) (.fork (.fork (leaf 54428308889603) (.fork (leaf 54428443107331) (leaf 54428711542787))) (.fork (leaf 54429248413699) (.fork (leaf 124805778268291) (leaf 124806046703747))))) (.fork (.fork (.fork (leaf 124806583574659) (.fork (leaf 29140078370853) (leaf 24741763391493))) (.fork (leaf 55528357437477) (.fork (leaf 29139809902597) (leaf 55528894308389)))) (.fork (.fork (leaf 55528088969221) (.fork (leaf 125905424130181) (leaf 125905692565637))) (.fork (leaf 126945623549545180858433668) (.fork (leaf 126945623585573977877397636) (leaf 126945623585576176900653188)))))) (.fork (.fork (.fork (.fork (leaf 1368103) (.fork (leaf 30239724216359) (leaf 25841275035655))) (.fork (leaf 56628003282983) (.fork (leaf 30239321546759) (leaf 56628540153895)))) (.fork (.fork (leaf 56627600613383) (.fork (leaf 88859811120685952352403462) (leaf 127005338427527))) (.fork (leaf 127550160255335989672951942) (.fork (leaf 127550160291364786691915910) (leaf 1384489))))) (.fork (.fork (.fork (leaf 22542605918217) (.fork (leaf 57727112224777) (leaf 57727649128457))) (.fork (leaf 89462576903014139050622984) (.fork (leaf 89464347826477860678582308) (leaf 89464347790445215167578120)))) (.fork (.fork (leaf 89464347826477860678582280) (.fork (leaf 89464347826477860678565896) (leaf 128154696961127348041973896))) (.fork (leaf 128154696997159993552978056) (.fork (leaf 128154696997159993552961672) (leaf 90068884532267569981440010))))))) (.fork (.fork (.fork (.fork (.fork (leaf 128759233702948603344208010) (.fork (leaf 128759233702949702855835786) (leaf 1417261))) (.fork (leaf 33538124898341) (.fork (leaf 24741897609229) (leaf 33538124898317)))) (.fork (.fork (leaf 33538124849165) (.fork (leaf 90671650296583557193433100) (leaf 90673421238059478307651620))) (.fork (leaf 90673421184014633310388236) (.fork (leaf 90673421238059478307651596) (leaf 90673421238059478307602444))))) (.fork (.fork (.fork (leaf 129363770408741611182047396) (.fork (leaf 129363770354696766184784012) (leaf 129363770408741611182047372))) (.fork (leaf 129363770408741611181998220) (.fork (leaf 34637770743847) (leaf 34637770743823)))) (.fork (.fork (leaf 34637770711055) (.fork (leaf 91276186993368266130636814) (leaf 91277957880799342247591950))) (.fork (leaf 91277957943850287122169870) (.fork (leaf 91277957943850287122137102) (leaf 129968307114532419996565670)))))) (.fork (.fork (.fork (.fork (leaf 129968307051481475121987726) (.fork (leaf 129968307114532419996565646) (leaf 129968307114532419996532878))) (.fork (leaf 1450033) (.fork (leaf 35737416622121) (leaf 35737416622097)))) (.fork (.fork (leaf 35737416605737) (.fork (leaf 35737416605713) (leaf 35737416572945))) (.fork (leaf 132504104607919) (.fork (leaf 132504104607917) (leaf 132504104607913))))) (.fork (.fork (.fork (leaf 132504104607889) (.fork (leaf 92487031319405306755432466) (leaf 92487031319406406267060242))) (.fork (leaf 33538661834789) (.fork (leaf 64324987297813) (leaf 93091568025198314593337380)))) (.fork (.fork (leaf 93091568025198314593337364) (.fork (leaf 93091568025198314593222676) (leaf 1499191))) (.fork (.fork (leaf 65425170161703) (leaf 93696104730989123407855654)) (.fork (leaf 93696104730989123407855638) (leaf 93696104730989123407757334)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 132384387839312852956790934) (.fork (leaf 132386453901671256282251430) (leaf 132386453901671256282153110))) (.fork (leaf 1515577) (.fork (leaf 35737953558581) (leaf 35737953558553)))) (.fork (.fork (leaf 66524816023607) (.fork (leaf 35737953542185) (leaf 35737953542169))) (.fork (leaf 66524816023605) (.fork (leaf 35737953443865) (leaf 66524816023593))))) (.fork (.fork (.fork (leaf 66524816023577) (.fork (leaf 106115288719513) (leaf 67624059232283))) (.fork (leaf 67624193450011) (.fork (leaf 1548349) (leaf 35738221977645)))) (.fork (.fork (leaf 35738221977629) (.fork (leaf 68723839311925) (leaf 35738221912093))) (.fork (leaf 68723839311917) (.fork (leaf 68723839311901) (leaf 139101174472861)))))) (.fork (.fork (.fork (.fork (leaf 1564735) (.fork (leaf 35738356211759) (leaf 35738356211743))) (.fork (leaf 69823350956087) (.fork (leaf 35738356146207) (leaf 69823350956079)))) (.fork (.fork (leaf 69823350956063) (.fork (leaf 96114251522628260181950494) (leaf 106115691372719))) (.fork (leaf 106115691372703) (.fork (leaf 140200686117047) (leaf 140200686117023))))) (.fork (.fork (.fork (leaf 134804600693310393056346270) (.fork (leaf 64) (leaf 192))) (.fork (leaf 4362592317) (.fork (leaf 8657575999) (leaf 8657575997)))) (.fork (.fork (leaf 4362543153) (.fork (leaf 4362543137) (leaf 8657575993))) (.fork (.fork (leaf 4362477601) (leaf 8657575985)) (.fork (leaf 792320313167227029817276104736) (leaf 12953575613))))))) (.fork (.fork (.fork (.fork (.fork (leaf 12953575609) (.fork (leaf 12953575601) (leaf 12953575585))) (.fork (leaf 17248559295) (.fork (leaf 12953559225) (leaf 12953559217)))) (.fork (.fork (leaf 17248559293) (.fork (leaf 12953526449) (leaf 12953526433))) (.fork (leaf 17248559289) (.fork (leaf 12953460897) (leaf 17248559281))))) (.fork (.fork (.fork (leaf 17248559265) (.fork (leaf 1109271653573455062324326301856) (leaf 1597507))) (.fork (leaf 54430456635395) (.fork (leaf 54430590853123) (leaf 54430859288579)))) (.fork (.fork (leaf 54431396159491) (.fork (leaf 124807791796355) (leaf 124807926014083))) (.fork (leaf 124808194449539) (.fork (leaf 1613893) (leaf 46734412161093)))))) (.fork (.fork (.fork (.fork (leaf 55530505183301) (.fork (leaf 42336097181701) (leaf 55531042054213))) (.fork (leaf 46734143692805) (.fork (leaf 55530236715013) (leaf 46734412128261)))) (.fork (.fork (leaf 97926681115943860034904130) (.fork (leaf 97926681079912863791333380) (leaf 97926681115943859833552900))) (.fork (leaf 117111747322053) (.fork (leaf 125907840344261) (leaf 112713432342661))))) (.fork (.fork (.fork (leaf 125908377215173) (.fork (leaf 117111478853765) (leaf 125907571875973))) (.fork (leaf 117111747289221) (.fork (leaf 1630279) (leaf 56630151028807)))) (.fork (.fork (leaf 56630687899719) (.fork (leaf 47833655336967) (leaf 56629748359175))) (.fork (.fork (leaf 98531217785703672605851654) (leaf 127007486189767)) (.fork (leaf 113812943986823) (leaf 127007083520135)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1646665) (.fork (leaf 99135754527527676485877828) (leaf 99135164195684672269221896))) (.fork (leaf 99135754527523827993837576) (.fork (leaf 99135754527527676485877768) (leaf 99135754527527676485861384)))) (.fork (.fork (leaf 119310502125765) (.fork (leaf 128107668906183) (leaf 128107668906181))) (.fork (leaf 128106595131529) (.fork (leaf 119311039013001) (leaf 137826103698209809360273604))))) (.fork (.fork (.fork (leaf 137825513366366805143617672) (.fork (leaf 137826103662177163849269384) (leaf 137826103698209809360273544))) (.fork (leaf 137826103698209809360257160) (.fork (leaf 99740291233317385788735498) (leaf 1679437)))) (.fork (.fork (leaf 59928820162629) (.fork (leaf 51132458639373) (leaf 100344827939109294114947140))) (.fork (leaf 100344237589254090412032012) (.fork (leaf 100344827885064449117683724) (leaf 100344827939109294114947084)))))) (.fork (.fork (.fork (.fork (leaf 100344827939109294114897932) (.fork (leaf 121509793849541) (leaf 130305886871749))) (.fork (leaf 112713566560397) (.fork (leaf 139035177109791426989342916) (leaf 139034586759936223286427788)))) (.fork (.fork (leaf 139035177055746581992079500) (.fork (leaf 139035177109791426989293708) (leaf 1695823))) (.fork (leaf 122609439695047) (.fork (leaf 131405532717255) (leaf 113813078204559))))) (.fork (.fork (.fork (leaf 139639713815582235803861190) (.fork (leaf 139639713752531290929283214) (leaf 139639713815582235803861134))) (.fork (leaf 139639713815582235803828366) (.fork (leaf 1712209) (leaf 53331750412361)))) (.fork (.fork (leaf 53331750412305) (.fork (leaf 53331750395977) (leaf 53331750395921))) (.fork (leaf 53331750363153) (.fork (leaf 132505178595533) (leaf 132505178595529))))))) (.fork (.fork (.fork (.fork (.fork (leaf 132505178579145) (.fork (leaf 102158438020455122562727954) (leaf 140848787191137255437123730))) (.fork (leaf 140848787191138354948751506) (.fork (leaf 1744981) (leaf 51132995625029)))) (.fork (.fork (leaf 64327672045651) (.fork (leaf 51132995510293) (leaf 64327672045589))) (.fork (leaf 102762974726248130400632900) (.fork (leaf 102762089264516544363790356) (leaf 102762974726248130400632852))))) (.fork (.fork (.fork (leaf 102762974708232082422267924) (.fork (leaf 102762974726248130400518164) (leaf 141453323896930263275028676))) (.fork (leaf 141452438435198677238186132) (.fork (leaf 141453323878914215296663700) (leaf 141453323896928613806145684)))) (.fork (.fork (leaf 65427317907539) (.fork (leaf 65427317907527) (leaf 52232641372183))) (.fork (leaf 65427317907479) (.fork (leaf 65426780905495) (leaf 103367511432038939215151174)))))) (.fork (.fork (.fork (.fork (leaf 103366625961301253300994070) (.fork (leaf 103367511432038939215151126) (leaf 103367511405016791359471638))) (.fork (leaf 103367511432038939215052822) (.fork (leaf 1777753) (leaf 53332287348821)))) (.fork (.fork (leaf 66526963769431) (.fork (leaf 53332287348761) (leaf 66526963769429))) (.fork (leaf 66526963769417) (.fork (leaf 53332287234073) (leaf 66526963769369))))) (.fork (.fork (.fork (leaf 119311307448473) (.fork (leaf 142662397308512430458568856) (leaf 1794139))) (.fork (leaf 67626206978075) (.fork (leaf 67626341195803) (leaf 67626072694811)))) (.fork (.fork (leaf 67626072629275) (.fork (leaf 138003542139035) (leaf 138003676356763))) (.fork (.fork (leaf 138003407855771) (leaf 138003407790235)) (.fork (leaf 1810525) (leaf 53332555767885)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 68725987057749) (.fork (leaf 53332555767837) (leaf 68725987057741))) (.fork (leaf 53332555702301) (.fork (leaf 68725987057693) (leaf 105181121517887267174711324)))) (.fork (.fork (leaf 139103053717709) (.fork (leaf 121510330736797) (leaf 139103053652125))) (.fork (leaf 143871470702081848601378972) (.fork (leaf 1826911) (leaf 53332690001999))))) (.fork (.fork (.fork (leaf 69825498701911) (.fork (leaf 53332690001951) (leaf 69825498701903))) (.fork (leaf 53332689936415) (.fork (leaf 69825498701855) (leaf 140202699514015)))) (.fork (.fork (leaf 144476007398866557538582686) (.fork (leaf 1843297) (leaf 53332690051153))) (.fork (leaf 106390194929471084095537232) (.fork (leaf 106389051217826615441096736) (leaf 106390194929471084095537184)))))) (.fork (.fork (.fork (.fork (leaf 106390194929471084095471648) (.fork (leaf 106390194929471083827036192) (leaf 106390194929469984315408416))) (.fork (leaf 98) (.fork (leaf 226) (leaf 6913040483)))) (.fork (.fork (leaf 7181475939) (.fork (leaf 7718346851) (leaf 6778806339))) (.fork (leaf 6778806307) (.fork (leaf 7181492323) (leaf 7718363235))))) (.fork (.fork (.fork (leaf 6913024067) (.fork (leaf 6913024035) (leaf 7718396003))) (.fork (leaf 7181459523) (.fork (leaf 7181459491) (leaf 7718330435)))) (.fork (.fork (leaf 7718330403) (.fork (leaf 6644326435) (leaf 876496006111077417330701516834))) (.fork (.fork (leaf 15504007331) (leaf 15235309731)) (.fork (leaf 1193447346517305449837751713954) (leaf 1876069))))))) (.fork (.fork (.fork (.fork (.fork (leaf 64328477483107) (.fork (leaf 57731139264581) (leaf 64328745918563))) (.fork (leaf 59930162520133) (.fork (leaf 59930162520101) (leaf 64328209031237)))) (.fork (.fork (leaf 64328209031205) (.fork (leaf 55531981545509) (leaf 134706081079523))) (.fork (leaf 130307497681093) (.fork (leaf 125909316706469) (leaf 146289027247455171178430628))))) (.fork (.fork (.fork (leaf 61029942616163) (.fork (leaf 65427989127267) (leaf 57731273482279))) (.fork (leaf 65428391780451) (.fork (leaf 61029808365639) (leaf 61029808365607)))) (.fork (.fork (leaf 65427854876743) (.fork (leaf 65427854876711) (leaf 56631493189671))) (.fork (leaf 131407277777123) (.fork (leaf 135805324288227) (leaf 128108608643239)))))) (.fork (.fork (.fork (.fork (leaf 135805726941411) (.fork (leaf 131407143526599) (leaf 131407143526567))) (.fork (leaf 135805190037703) (.fork (leaf 127008828350631) (leaf 146893563953245979992965286)))) (.fork (.fork (leaf 1908841) (.fork (leaf 66527500755017) (leaf 66527500754985))) (.fork (leaf 57731273269289) (.fork (leaf 66527500738633) (leaf 66527500738601))))) (.fork (.fork (.fork (leaf 57731139051561) (.fork (leaf 66527500509225) (leaf 132506789404873))) (.fork (leaf 132506789388489) (.fork (leaf 132506789388457) (leaf 136905372803273)))) (.fork (.fork (leaf 132506789159081) (.fork (leaf 147498100627510491568734376) (leaf 1925227))) (.fork (.fork (leaf 67627280851043) (leaf 67627415068771)) (.fork (leaf 67627146567755) (leaf 67627146567723))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 138004616012003) (.fork (leaf 138004750229731) (leaf 138004481728715))) (.fork (leaf 138004481728683) (.fork (leaf 1941613) (leaf 68726792233005)))) (.fork (.fork (leaf 110016824881924623630630988) (.fork (leaf 139104396091621) (leaf 132507057823949))) (.fork (leaf 139104396091597) (.fork (leaf 132507057627309) (leaf 69826438291503))))) (.fork (.fork (.fork (leaf 110621361578709332567834702) (.fork (leaf 110620845065368920025317422) (leaf 140203907735783))) (.fork (leaf 132507192058063) (.fork (leaf 140203907735759) (leaf 132507191861423)))) (.fork (.fork (leaf 132507192107241) (.fork (leaf 141303419363561) (leaf 141303419347177))) (.fork (leaf 141303419314385) (.fork (leaf 149916247450678124873580752) (leaf 149915694034844014924660912)))))) (.fork (.fork (.fork (.fork (leaf 149916247450678124873384112) (.fork (leaf 149916247450678124604948656) (leaf 149916247450677025093320880))) (.fork (leaf 1990771) (.fork (leaf 67627817787491) (leaf 67627952005219)))) (.fork (.fork (leaf 67627683438675) (.fork (leaf 67627683438643) (leaf 2007157))) (.fork (leaf 68727597867109) (.fork (leaf 68727597867093) (leaf 68727597867061))))) (.fork (.fork (.fork (leaf 66528306045013) (.fork (leaf 66528306044981) (leaf 66528305913909))) (.fork (leaf 68727329300565) (.fork (leaf 112434676543674628493180980) (leaf 139104933028069)))) (.fork (.fork (leaf 139104664461525) (.fork (leaf 151125025727869210456785108) (leaf 151125025727869210456785076))) (.fork (.fork (leaf 151124878140404171691163828) (leaf 2023543)) (.fork (leaf 69827109511271) (leaf 69827109511255))))))) (.fork (.fork (.fork (.fork (.fork (leaf 69827109511223) (.fork (leaf 66528440279127) (leaf 66528440279095))) (.fork (leaf 66528440148023) (.fork (leaf 140204444672231) (leaf 151729562424653919393988822)))) (.fork (.fork (leaf 151729562424653919393857718) (.fork (leaf 151729341059218685667492022) (leaf 2039929))) (.fork (leaf 66528440393833) (.fork (leaf 113643749955258445950943288) (leaf 113643749955258445950812216))))) (.fork (.fork (.fork (leaf 113643749955258445145505848) (.fork (leaf 113643749955257345633878072) (leaf 152334099125940578019901624))) (.fork (leaf 152334099125939478508273848) (.fork (leaf 122) (leaf 250)))) (.fork (.fork (leaf 8523849851) (.fork (leaf 8389615731) (leaf 8389615723))) (.fork (leaf 8523833451) (.fork (leaf 8255332459) (leaf 8255332443)))))) (.fork (.fork (.fork (.fork (leaf 8255266907) (.fork (leaf 935920755438411884356153589818) (leaf 16980599003))) (.fork (leaf 16846315739) (.fork (leaf 16846315707) (leaf 16846250171)))) (.fork (.fork (leaf 16846119099) (.fork (leaf 1252872095844639916863203786938) (leaf 2072701))) (.fork (leaf 68727732084845) (.fork (leaf 68727732084829) (leaf 68727732084797))))) (.fork (.fork (.fork (leaf 68727732019261) (.fork (leaf 68727731888189) (leaf 114852675792886373586534460))) (.fork (leaf 139105067245789) (.fork (leaf 139105067049149) (leaf 153543024963568506460930236)))) (.fork (.fork (leaf 2089087) (.fork (leaf 69827243729007) (leaf 69827243728991))) (.fork (.fork (leaf 69827243728959) (leaf 69827243532351)) (.fork (leaf 115457138711701987074490430) (leaf 140204578889967)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 140204578889951) (.fork (leaf 154147487882384119948886206) (leaf 2105473))) (.fork (leaf 70927023611969) (.fork (leaf 70926889394241) (leaf 70926620958785)))) (.fork (.fork (leaf 141304358904001) (.fork (leaf 141304224686273) (leaf 4210947))) (.fork (leaf 4235779) (.fork (leaf 4243715) (leaf 4268551))))) (.fork (.fork (.fork (leaf 4276483) (.fork (leaf 4301323) (leaf 4334095))) (.fork (leaf 4342019) (.fork (leaf 4366867) (leaf 4243717)))) (.fork (.fork (leaf 4210959) (.fork (leaf 4260111) (leaf 4227345))) (.fork (leaf 4260113) (.fork (leaf 4292881) (leaf 4309265)))))) (.fork (.fork (.fork (.fork (leaf 4227349) (.fork (leaf 4243733) (leaf 4276501))) (.fork (leaf 4210967) (.fork (leaf 4227353) (leaf 4260121)))) (.fork (.fork (leaf 4276505) (.fork (leaf 4325657) (leaf 4342041))) (.fork (leaf 4210971) (.fork (leaf 4243739) (leaf 4292891))))) (.fork (.fork (.fork (leaf 4325659) (.fork (leaf 4342043) (leaf 4227357))) (.fork (leaf 4292893) (.fork (leaf 4260127) (leaf 4292895)))) (.fork (.fork (leaf 4210983) (.fork (leaf 4260135) (leaf 4227369))) (.fork (.fork (leaf 4260137) (leaf 4276521)) (.fork (leaf 4309289) (leaf 4358441))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4292907) (.fork (leaf 4227373) (leaf 4243757))) (.fork (leaf 4292909) (.fork (leaf 4210991) (leaf 4260143)))) (.fork (.fork (leaf 4292911) (.fork (leaf 4210995) (leaf 4276531))) (.fork (leaf 4325683) (.fork (leaf 4227381) (leaf 4243765))))) (.fork (.fork (.fork (leaf 4276533) (.fork (leaf 4210999) (leaf 4358455))) (.fork (leaf 4211007) (.fork (leaf 4260159) (leaf 4292927)))) (.fork (.fork (leaf 4227393) (.fork (leaf 4260161) (leaf 4292929))) (.fork (leaf 4325697) (.fork (leaf 4358465) (leaf 4227397)))))) (.fork (.fork (.fork (.fork (leaf 4243781) (.fork (leaf 4211015) (leaf 4260167))) (.fork (leaf 4227401) (.fork (leaf 4260169) (leaf 4276553)))) (.fork (.fork (leaf 4309321) (.fork (leaf 4342089) (leaf 4211019))) (.fork (leaf 4227405) (.fork (leaf 4243789) (leaf 4211027))))) (.fork (.fork (.fork (leaf 4325715) (.fork (leaf 4227413) (leaf 4243797))) (.fork (leaf 4276565) (.fork (leaf 4211031) (leaf 4260183)))) (.fork (.fork (leaf 4342103) (.fork (leaf 4227421) (leaf 4243805))) (.fork (.fork (leaf 4292957) (leaf 4227425)) (.fork (leaf 4260193) (leaf 4292961))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4325729) (.fork (leaf 4342113) (leaf 4211043))) (.fork (leaf 4243811) (.fork (leaf 4276579) (leaf 4309347)))) (.fork (.fork (leaf 4358499) (.fork (leaf 4227437) (leaf 4243821))) (.fork (leaf 4292973) (.fork (leaf 4211055) (leaf 4260207))))) (.fork (.fork (.fork (leaf 4292975) (.fork (leaf 4227445) (leaf 4243829))) (.fork (leaf 4227449) (.fork (leaf 4260217) (leaf 4276601)))) (.fork (.fork (leaf 4325753) (.fork (leaf 4358521) (leaf 4211067))) (.fork (leaf 4243835) (.fork (leaf 4292987) (leaf 4358523)))))) (.fork (.fork (.fork (.fork (leaf 4227453) (.fork (leaf 4292989) (leaf 4211071))) (.fork (leaf 4260223) (.fork (leaf 4292991) (leaf 4407683)))) (.fork (.fork (leaf 4432411) (.fork (leaf 4440451) (leaf 4465183))) (.fork (leaf 4473219) (.fork (leaf 4497955) (leaf 4505987))))) (.fork (.fork (.fork (leaf 4530727) (.fork (leaf 4538755) (leaf 4563499))) (.fork (leaf 4440453) (.fork (leaf 4424073) (leaf 4424077)))) (.fork (.fork (leaf 4424085) (.fork (leaf 4440469) (leaf 4424089))) (.fork (leaf 4456857) (.fork (leaf 4473241) (leaf 4522393))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4538777) (.fork (leaf 4407707) (leaf 4440475))) (.fork (leaf 4489627) (.fork (leaf 4522395) (leaf 4538779)))) (.fork (.fork (leaf 4424093) (.fork (leaf 4440477) (leaf 4407711))) (.fork (leaf 4456863) (.fork (leaf 4424101) (leaf 4440485))))) (.fork (.fork (.fork (leaf 4407719) (.fork (leaf 4456871) (leaf 4424105))) (.fork (leaf 4456873) (.fork (leaf 4407723) (leaf 4489643)))) (.fork (.fork (leaf 4506027) (.fork (leaf 4424109) (leaf 4440493))) (.fork (leaf 4407727) (.fork (leaf 4456879) (leaf 4407735)))))) (.fork (.fork (.fork (.fork (leaf 4456887) (.fork (leaf 4407743) (leaf 4424129))) (.fork (leaf 4456897) (.fork (leaf 4522433) (leaf 4424137)))) (.fork (.fork (leaf 4456905) (.fork (leaf 4473289) (leaf 4506057))) (.fork (leaf 4424141) (.fork (leaf 4440525) (leaf 4489677))))) (.fork (.fork (.fork (leaf 4407759) (.fork (leaf 4456911) (leaf 4407763))) (.fork (leaf 4522451) (.fork (leaf 4424149) (leaf 4440533)))) (.fork (.fork (leaf 4473301) (.fork (leaf 4424153) (leaf 4473305))) (.fork (.fork (leaf 4424157) (leaf 4440541)) (.fork (leaf 4407775) (leaf 4456927)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4407779) (.fork (leaf 4440547) (leaf 4473315))) (.fork (leaf 4506083) (.fork (leaf 4555235) (leaf 4440549)))) (.fork (.fork (leaf 4407783) (.fork (leaf 4456935) (leaf 4424169))) (.fork (leaf 4424177) (.fork (leaf 4456945) (leaf 4489713))))) (.fork (.fork (.fork (leaf 4506097) (.fork (leaf 4424181) (leaf 4440565))) (.fork (leaf 4407799) (.fork (leaf 4456951) (leaf 4424185)))) (.fork (.fork (leaf 4522489) (.fork (leaf 4555257) (leaf 4407803))) (.fork (leaf 4440571) (.fork (leaf 4489723) (leaf 4522491)))))) (.fork (.fork (.fork (.fork (leaf 4555259) (.fork (leaf 4424189) (leaf 4440573))) (.fork (leaf 4407807) (.fork (leaf 4456959) (leaf 1204235)))) (.fork (.fork (leaf 1138707) (.fork (leaf 10200743947) (leaf 10201686040))) (.fork (leaf 286731) (.fork (leaf 1335307) (leaf 1138723))))) (.fork (.fork (.fork (leaf 1335435) (.fork (leaf 11677319179) (leaf 11678081070))) (.fork (leaf 12080021515) (.fork (leaf 12214255627) (leaf 483339)))) (.fork (.fork (leaf 1531915) (.fork (leaf 548875) (leaf 1597451))) (.fork (.fork (leaf 1138755) (leaf 13422362635)) (.fork (leaf 13422911560) (leaf 13690830859))))))) (.fork (.fork (.fork (.fork (.fork (leaf 13691347020) (.fork (leaf 14227767307) (leaf 14228217940))) (.fork (leaf 745483) (.fork (leaf 1794059) (leaf 1138779)))) (.fork (.fork (leaf 1794187) (.fork (leaf 876555) (leaf 1925131))) (.fork (leaf 1138795) (.fork (leaf 1925259) (leaf 16107044875))))) (.fork (.fork (.fork (leaf 942091) (.fork (leaf 1990667) (leaf 1138803))) (.fork (leaf 1990795) (.fork (leaf 10200743955) (leaf 10201751576)))) (.fork (.fork (leaf 286739) (.fork (leaf 1335315) (leaf 1204259))) (.fork (leaf 1335443) (.fork (leaf 11678146606) (leaf 12080021523)))))) (.fork (.fork (.fork (.fork (leaf 12080799796) (.fork (leaf 12215017526) (leaf 483347))) (.fork (leaf 1531923) (.fork (leaf 1532051) (leaf 548883)))) (.fork (.fork (leaf 1597459) (.fork (leaf 1204291) (leaf 13422362643))) (.fork (leaf 13422977096) (.fork (leaf 13690830867) (leaf 13691412556))))) (.fork (.fork (.fork (leaf 14227767315) (.fork (leaf 14228283476) (leaf 745491))) (.fork (leaf 1794067) (.fork (leaf 1204315) (leaf 1794195)))) (.fork (.fork (leaf 876563) (.fork (leaf 1925139) (leaf 1204331))) (.fork (.fork (leaf 1925267) (leaf 16107044883)) (.fork (leaf 942099) (leaf 1990675))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1204339) (.fork (leaf 1990803) (leaf 10200834072))) (.fork (leaf 10939990040) (.fork (leaf 95667712540696) (leaf 98966247473176)))) (.fork (.fork (leaf 10201030680) (.fork (leaf 10201096216) (leaf 13087473688))) (.fork (leaf 109961363914776) (.fork (leaf 112160387203096) (leaf 116558433779736))))) (.fork (.fork (.fork (leaf 10201292824) (.fork (leaf 14698086424) (leaf 10201423896))) (.fork (leaf 15771828248) (.fork (leaf 10201489432) (leaf 16308699160)))) (.fork (.fork (leaf 11677319203) (.fork (leaf 11678277678) (leaf 12080021539))) (.fork (leaf 12080930868) (.fork (leaf 12215148598) (leaf 483363)))))) (.fork (.fork (.fork (.fork (leaf 1531939) (.fork (leaf 1335355) (leaf 1532067))) (.fork (leaf 1597475) (.fork (leaf 1335363) (leaf 13422362659)))) (.fork (.fork (leaf 13423108168) (.fork (leaf 13690830883) (leaf 13691543628))) (.fork (leaf 14227767331) (.fork (leaf 745507) (leaf 1794083))))) (.fork (.fork (.fork (leaf 1335387) (.fork (leaf 1794211) (leaf 876579))) (.fork (leaf 1925155) (.fork (leaf 1335403) (leaf 1925283)))) (.fork (.fork (leaf 16107044899) (.fork (leaf 16107462768) (leaf 942115))) (.fork (.fork (leaf 1990691) (leaf 1335411)) (.fork (leaf 1990819) (leaf 12550783022))))))) (.fork (.fork (.fork (.fork (.fork (leaf 11677491246) (.fork (leaf 13087653934) (leaf 109962840309806))) (.fork (leaf 112161863598126) (.fork (leaf 116559910174766) (leaf 11677687854)))) (.fork (.fork (leaf 14698266670) (.fork (leaf 11677818926) (leaf 15772008494))) (.fork (leaf 11677884462) (.fork (leaf 16308879406) (leaf 12080078900))))) (.fork (.fork (.fork (leaf 12550832180) (.fork (leaf 12080144436) (leaf 13087703092))) (.fork (leaf 109963242962996) (.fork (leaf 116560312827956) (leaf 12080341044)))) (.fork (.fork (leaf 14698315828) (.fork (leaf 12080472116) (leaf 15772057652))) (.fork (leaf 131953475846196) (.fork (leaf 12080537652) (leaf 16308928564)))))) (.fork (.fork (.fork (.fork (leaf 12214362166) (.fork (leaf 109963377180726) (leaf 12214558774))) (.fork (leaf 14698332214) (.fork (leaf 12214689846) (leaf 15772074038)))) (.fork (.fork (leaf 12214755382) (.fork (leaf 548923) (leaf 1597499))) (.fork (leaf 1531971) (.fork (leaf 1597627) (leaf 13423304776))))) (.fork (.fork (.fork (leaf 13690830907) (.fork (leaf 13691740236) (leaf 1794107))) (.fork (leaf 1531995) (.fork (leaf 876603) (leaf 1532011)))) (.fork (.fork (leaf 942139) (.fork (leaf 1532019) (leaf 13422362691))) (.fork (.fork (leaf 13423370312) (leaf 13690830915)) (.fork (leaf 13691805772) (leaf 14227767363)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 745539) (.fork (leaf 1794115) (leaf 1597531))) (.fork (leaf 1794243) (.fork (leaf 876611) (leaf 1925187)))) (.fork (.fork (leaf 1597547) (.fork (leaf 1925315) (leaf 16107044931))) (.fork (leaf 16107724912) (.fork (leaf 942147) (leaf 1990723))))) (.fork (.fork (.fork (leaf 1597555) (.fork (leaf 1990851) (leaf 112163608428616))) (.fork (leaf 116561655005256) (.fork (leaf 13422518344) (leaf 14698479688)))) (.fork (.fork (leaf 13422649416) (.fork (leaf 15772221512) (leaf 13422714952))) (.fork (leaf 16309092424) (.fork (leaf 116561923440716) (leaf 13690953804)))))) (.fork (.fork (.fork (.fork (leaf 14698512460) (.fork (leaf 13691084876) (leaf 15772254284))) (.fork (leaf 131955086458956) (.fork (leaf 13691150412) (leaf 16309125196)))) (.fork (.fork (leaf 14227824724) (.fork (leaf 14698578004) (leaf 14227955796))) (.fork (leaf 15772319828) (.fork (leaf 14228021332) (leaf 876635))))) (.fork (.fork (.fork (leaf 1925211) (.fork (leaf 1794155) (leaf 1925339))) (.fork (leaf 16107044955) (.fork (leaf 942171) (leaf 1990747)))) (.fork (.fork (leaf 1794163) (.fork (leaf 1990875) (leaf 16107044971))) (.fork (.fork (leaf 1990763) (leaf 1925235)) (.fork (leaf 16107069552) (leaf 16309420144))))))) (.fork (.fork (.fork (.fork (.fork (leaf 38387613732) (.fork (leaf 38924746820) (leaf 39193231434))) (.fork (leaf 39327498320) (.fork (leaf 39461732434) (leaf 39595999320)))) (.fork (.fork (leaf 40401535092) (.fork (leaf 5374525) (leaf 5456529))) (.fork (leaf 5538459) (.fork (leaf 5620389) (leaf 5702319))))) (.fork (.fork (.fork (leaf 46847615557) (.fork (leaf 5784249) (leaf 5800635))) (.fork (leaf 48189956681) (.fork (leaf 5882565) (leaf 48995361355)))) (.fork (.fork (leaf 49800766029) (.fork (leaf 50606170703) (leaf 6259443))) (.fork (leaf 6341373) (.fork (leaf 6423303) (leaf 6505233)))))) (.fork (.fork (.fork (.fork (leaf 6587163) (.fork (leaf 6595163) (leaf 113))) (.fork (leaf 9329221763) (.fork (leaf 9866092675) (leaf 13087318147)))) (.fork (.fork (leaf 9329238147) (.fork (leaf 9866109059) (leaf 10939883651))) (.fork (leaf 11545476112387) (.fork (leaf 37933755179011) (leaf 20342374506501))))) (.fork (.fork (.fork (leaf 90718904295555) (.fork (leaf 108311090339971) (leaf 8246941245443))) (.fork (leaf 12644987756547) (.fork (leaf 21442020368391) (leaf 79187223900077411688054791)))) (.fork (.fork (leaf 78624276406403) (.fork (leaf 83022322917507) (leaf 91818415939715))) (.fork (.fork (leaf 109412615250051) (leaf 40134926082057)) (.fork (leaf 110510650499207) (leaf 110510650499205)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 92919001325701) (.fork (leaf 85221748859011) (leaf 94018647187587))) (.fork (leaf 42333143932933) (.fork (leaf 42334217674757) (leaf 42334217805837)))) (.fork (.fork (leaf 86321394720901) (.fork (leaf 112710479126669) (leaf 119691183188135269272494218))) (.fork (leaf 43431850270727) (.fork (leaf 43432789811215) (leaf 43433863553039))))) (.fork (.fork (.fork (leaf 25840603750407) (.fork (leaf 43433863667727) (leaf 87420906365063))) (.fork (leaf 113809185431687) (.fork (leaf 113810124972175) (leaf 113811198828687)))) (.fork (.fork (leaf 44533509398537) (.fork (leaf 82209907429028706310520840) (leaf 120900256599719085723467912))) (.fork (leaf 120900256599719085723451528) (.fork (leaf 28039358603267) (leaf 46732801155093)))))) (.fork (.fork (.fork (.fork (leaf 46732801122309) (.fork (leaf 83418980732527781374738436) (leaf 83418980840616371656237074))) (.fork (leaf 117108525670533) (.fork (leaf 122109329903209914249134212) (leaf 122109330011296305306026116)))) (.fork (.fork (leaf 30238650343447) (.fork (leaf 30238247673863) (leaf 47832447049751))) (.fork (leaf 122713866609000723063652486) (.fork (leaf 122713866717087114120544390) (leaf 122713866717090412655427718))))) (.fork (.fork (.fork (leaf 13745439023113) (.fork (leaf 31337759301653) (leaf 48929945346069))) (.fork (leaf 84626873552489231146975240) (.fork (leaf 84628054252200188107210772) (leaf 88520954929301)))) (.fork (.fork (leaf 123318403314792081432674440) (.fork (leaf 123318403422878472489566344) (leaf 3959660571))) (.fork (leaf 3959676955) (.fork (leaf 3959644179) (leaf 6107389979))))))) (.fork (.fork (.fork (.fork (.fork (leaf 10537361555) (.fork (leaf 10537361547) (leaf 12550643867))) (.fork (leaf 10671579275) (.fork (leaf 12550660251) (leaf 10403078283)))) (.fork (.fork (leaf 12550627475) (.fork (leaf 14698111123) (leaf 14698111115))) (.fork (leaf 33537051025429) (.fork (leaf 121506572230805) (leaf 88521357615255))))) (.fork (.fork (.fork (leaf 122606352326811) (.fork (leaf 87421577519247) (leaf 105014032031895))) (.fork (leaf 122606218076311) (.fork (leaf 1318945) (leaf 106113677910161)))) (.fork (.fork (leaf 106113677893777) (.fork (leaf 106113677861009) (leaf 125736550106432867944038544))) (.fork (leaf 1351717) (.fork (leaf 125905692598437) (leaf 126943852662114104741478532)))))) (.fork (.fork (.fork (.fork (leaf 126945623585576177102004386) (.fork (leaf 56628003266567) (leaf 100616656707719))) (.fork (leaf 127005875314855) (.fork (leaf 100617059360903) (leaf 127005875364007)))) (.fork (.fork (leaf 127005875298439) (.fork (leaf 127548389367904913555996806) (leaf 31338833174565))) (.fork (leaf 57727112241189) (.fork (leaf 59926403964965) (leaf 130304812884139))))) (.fork (.fork (.fork (leaf 129361999467265690067828876) (.fork (leaf 1433647) (leaf 25841409253391))) (.fork (leaf 61027123585067) (.fork (leaf 91277957943850287122169894) (leaf 129966536164050399005032590)))) (.fork (.fork (leaf 131177380490087439629828242) (.fork (leaf 29140480991253) (leaf 64324987412517))) (.fork (.fork (leaf 93089501971846011145191444) (leaf 93091568007182266614972436)) (.fork (leaf 34638307680295) (leaf 34638307680279)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 30239992635415) (.fork (leaf 65424633258023) (leaf 34638307581975))) (.fork (leaf 93694038668630720082395158) (.fork (leaf 93696104703966975552176150) (leaf 105015642742935)))) (.fork (.fork (leaf 135802505322647) (.fork (leaf 135801968320663) (leaf 132386453901671256282251414))) (.fork (leaf 35737953558569) (.fork (leaf 136902151184567) (leaf 136902151184553))))) (.fork (.fork (.fork (leaf 136902151184537) (.fork (leaf 1531963) (leaf 67623924949019))) (.fork (leaf 67623924883483) (.fork (leaf 138001394393243) (leaf 138001528610971)))) (.fork (.fork (leaf 138001260109979) (.fork (leaf 138001260044443) (leaf 106115557073053))) (.fork (leaf 139101174472877) (.fork (leaf 134200063987519584241811612) (leaf 106115691307167)))))) (.fork (.fork (.fork (.fork (leaf 140200686117039) (.fork (leaf 4362592313) (leaf 4362575929))) (.fork (leaf 8657575969) (.fork (leaf 12953559201) (leaf 55531042021381)))) (.fork (.fork (leaf 97926681115941660810297348) (.fork (leaf 125908377247941) (leaf 125908377182341))) (.fork (leaf 136617030250594996665729156) (.fork (leaf 136617030286623793684693124) (leaf 47834058006599))))) (.fork (.fork (.fork (leaf 43435608825863) (.fork (leaf 56630687883271) (leaf 137221566992414602499211398))) (.fork (leaf 48933166964805) (.fork (leaf 57730333745221) (leaf 114912455614661)))) (.fork (.fork (leaf 110514274869385) (.fork (leaf 137826103698205960868233352) (leaf 99740291233316286277107722))) (.fork (.fork (leaf 138430640403998419151503498) (leaf 51132458688581)) (.fork (leaf 100344827939107644646129676) (leaf 130306960629963))))))) (.fork (.fork (.fork (.fork (.fork (leaf 130306155323589) (.fork (leaf 130306960662733) (leaf 121510062301325))) (.fork (leaf 130306155323533) (.fork (leaf 130306960629901) (leaf 52232104534087)))) (.fork (.fork (leaf 61029271330891) (.fork (leaf 52232104534031) (leaf 61028197523471))) (.fork (leaf 100948774286038799349235726) (.fork (leaf 122609573945487) (leaf 122609439694991))))) (.fork (.fork (.fork (leaf 131405532717199) (.fork (leaf 139639123456720932223631502) (leaf 53331750412365))) (.fork (leaf 114912858317001) (.fork (leaf 132505178579089) (leaf 132505178546321)))) (.fork (.fork (leaf 51132995624981) (.fork (leaf 64327135158341) (leaf 46734814781461))) (.fork (leaf 48933972254741) (.fork (leaf 64327403610133) (leaf 134705007206597)))))) (.fork (.fork (.fork (.fork (leaf 121510330671253) (.fork (leaf 134705007206549) (leaf 134704470204565))) (.fork (leaf 141453323896930263275028628) (.fork (leaf 141453323896930263274913940) (leaf 52232775720983)))) (.fork (.fork (leaf 65426915254295) (.fork (leaf 52232641470535) (leaf 52232641470487))) (.fork (leaf 47834326425623) (.fork (leaf 53332287348809) (leaf 53332287332425))))) (.fork (.fork (.fork (leaf 53332287332377) (.fork (leaf 136903762026697) (leaf 136903762026649))) (.fork (leaf 136903761928345) (.fork (leaf 139103053717661) (leaf 143871470702081848601313436)))) (.fork (.fork (leaf 53332690051161) (.fork (leaf 70925010329693) (leaf 70925010329681))) (.fork (.fork (leaf 70925010313297) (leaf 70925010280529)) (.fork (leaf 15504023779) (leaf 15772459235))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 15772475619) (.fork (leaf 16309379299) (leaf 15772442819))) (.fork (leaf 15772442787) (.fork (leaf 16309313731) (leaf 16309313699)))) (.fork (.fork (leaf 59930430972003) (.fork (leaf 57731139264549) (leaf 130307497681061))) (.fork (leaf 134705544192197) (.fork (leaf 134705544192165) (leaf 1892455))))) (.fork (.fork (.fork (leaf 57731273482311) (.fork (leaf 108203214782563847118569510) (leaf 135805190037671))) (.fork (leaf 108807751488355205487820872) (.fork (leaf 136905372803303) (leaf 136904835915977)))) (.fork (.fork (leaf 136905372803301) (.fork (leaf 136904835899593) (leaf 136905372803241))) (.fork (leaf 132507057823917) (.fork (leaf 139104396091565) (leaf 130307497500845)))))) (.fork (.fork (.fork (.fork (leaf 148707174039094307952623788) (.fork (leaf 1957999) (leaf 69826438094895))) (.fork (leaf 132507192058031) (.fork (leaf 140203907735727) (leaf 132507192107185)))) (.fork (.fork (leaf 149916247450678124873580720) (.fork (leaf 138005152948451) (leaf 138005287166179))) (.fork (leaf 138005018599635) (.fork (leaf 68727329169461) (leaf 64328208916533))))) (.fork (.fork (.fork (leaf 112434676557187077582389332) (.fork (leaf 112434676557187077582389300) (leaf 139104933028053))) (.fork (leaf 136905641205973) (.fork (leaf 151125025714356761367576756) (leaf 69826975162455)))) (.fork (.fork (leaf 69826975031351) (.fork (leaf 65427854778423) (leaf 113039213253971786519593014))) (.fork (.fork (leaf 140204444672183) (leaf 136905775440055)) (.fork (leaf 140204310323383) (leaf 151729562420147570182111414))))))) (.fork (.fork (.fork (.fork (.fork (leaf 136905775554793) (.fork (leaf 136905775554745) (leaf 136905775456473))) (.fork (leaf 136905775325369) (.fork (leaf 136905641107641) (leaf 152334099125940578825339096)))) (.fork (.fork (leaf 152334099125940578825339064) (.fork (leaf 152333840858011647692439736) (leaf 8389615675))) (.fork (leaf 8523833459) (.fork (leaf 8523833435) (leaf 8523833403))))) (.fork (.fork (.fork (leaf 8255332411) (.fork (leaf 8255266875) (leaf 8255135803))) (.fork (leaf 17114833147) (.fork (leaf 16980599019) (leaf 16980598971)))) (.fork (.fork (leaf 17114816747) (.fork (leaf 17114816731) (leaf 17114816699))) (.fork (leaf 16846250203) (.fork (leaf 68727732019293) (leaf 139105067245805)))))) (.fork (.fork (.fork (.fork (leaf 139105067180253) (.fork (leaf 139105067180221) (leaf 140204578889919))) (.fork (leaf 140204578824383) (.fork (leaf 141304358969537) (leaf 141304224751809)))) (.fork (.fork (leaf 141303956250817) (.fork (leaf 4309251) (leaf 4276485))) (.fork (leaf 4210951) (.fork (leaf 4276487) (leaf 4243741))))) (.fork (.fork (.fork (leaf 4325661) (.fork (leaf 4210975) (leaf 4210987))) (.fork (leaf 4309291) (.fork (leaf 4309293) (leaf 4358445)))) (.fork (.fork (leaf 4260151) (.fork (leaf 4276549) (leaf 4292939))) (.fork (.fork (leaf 4309323) (leaf 4342093)) (.fork (leaf 4211023) (leaf 4276563)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4211047) (.fork (leaf 4227433) (leaf 4260201))) (.fork (leaf 4276585) (.fork (leaf 4309353) (leaf 4276597)))) (.fork (.fork (leaf 4211063) (.fork (leaf 4260215) (leaf 4325755))) (.fork (leaf 4243837) (.fork (leaf 4424069) (leaf 4440461))))) (.fork (.fork (.fork (leaf 4424081) (.fork (leaf 4506001) (leaf 4538769))) (.fork (leaf 4407703) (.fork (leaf 4456855) (leaf 4424097)))) (.fork (.fork (leaf 4489633) (.fork (leaf 4522401) (leaf 4506025))) (.fork (leaf 4407731) (.fork (leaf 4522419) (leaf 4424125)))))) (.fork (.fork (.fork (.fork (leaf 4440509) (.fork (leaf 4489665) (leaf 4440517))) (.fork (leaf 4407751) (.fork (leaf 4407755) (leaf 4489679)))) (.fork (.fork (leaf 4489695) (.fork (leaf 4424173) (leaf 4440557))) (.fork (leaf 4555249) (.fork (leaf 4456953) (leaf 4473337))))) (.fork (.fork (.fork (leaf 12080734260) (.fork (leaf 12214951990) (leaf 1138747))) (.fork (leaf 1532043) (.fork (leaf 1597579) (leaf 16107266160)))) (.fork (.fork (leaf 16643981323) (.fork (leaf 16644137080) (leaf 11677319187))) (.fork (.fork (leaf 12214255635) (leaf 1204283)) (.fork (leaf 16107331696) (leaf 16643981331))))))) (.fork (.fork (.fork (.fork (.fork (leaf 16644202616) (.fork (leaf 100065759117336) (leaf 12550602776))) (.fork (leaf 131951596797976) (.fork (leaf 136349643374616) (leaf 14228414548)))) (.fork (.fork (leaf 16643981347) (.fork (leaf 16644333688) (leaf 98967723868206))) (.fork (leaf 11677425710) (.fork (leaf 136351119769646) (leaf 100067638165556))))) (.fork (.fork (.fork (leaf 112162266251316) (.fork (leaf 136351522422836) (leaf 12214296630))) (.fork (leaf 12550848566) (.fork (leaf 13087719478) (leaf 116560447045686)))) (.fork (.fork (leaf 131953610063926) (.fork (leaf 136351656640566) (leaf 13422362683))) (.fork (leaf 14227767355) (.fork (leaf 14228611156) (leaf 1925179)))))) (.fork (.fork (.fork (.fork (leaf 1925307) (.fork (leaf 16107044923) (leaf 16107659376))) (.fork (leaf 1990715) (.fork (leaf 1990843) (leaf 16643981371)))) (.fork (.fork (leaf 16644530296) (.fork (leaf 14228676692) (leaf 16643981379))) (.fork (leaf 16644595832) (.fork (leaf 131954818023496) (leaf 136352864600136))))) (.fork (.fork (.fork (leaf 136353133035596) (.fork (leaf 131955623329876) (leaf 16309190740))) (.fork (leaf 136353669906516) (.fork (leaf 16107921520) (leaf 16643981403)))) (.fork (.fork (leaf 16644792440) (.fork (leaf 16108052592) (leaf 16643981419))) (.fork (.fork (leaf 16644923512) (leaf 136355548954736)) (.fork (leaf 16643981427) (leaf 16644989048))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem bankLink {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (neg 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) bank :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), ⟨(sz.lift (by decide) (m.pinC 0 1 (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 8] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [2, 4] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 8] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [2, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [2, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 8] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [8, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [16, 32] (by decide))), (sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide))), ⟨(sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))), (sz.lift (by decide) (m.sepC 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 17] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 33] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 5] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 3, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 17, 33] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))), ⟨(sz.lift (by decide) (m.sepC 2 (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 34] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 34] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 18] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide))), ⟨(sz.lift (by decide) (m.sepC 3 (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 7, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 11, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 0 [2, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 7, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 11, 19] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 3 0 [1, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [7, 11, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [7, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [7, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 11, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 1 [2, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [1, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 19, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [7, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [7, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [11, 19, 35] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))), ⟨(sz.lift (by decide) (m.sepC 4 (by decide))), (sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide))), (sz.lift (by decide) (m.upC 4 0 [0, 12, 36] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 36] (by decide))), (sz.lift (by decide) (m.sepC 5 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 21] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 1, 37] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 5 0 [7, 13, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [7, 13, 37] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 21, 37] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [1, 13, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [1, 13, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 1 [1, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [13, 21, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 6 (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 2, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 22] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 14, 22] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [2, 14, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [2, 22, 38] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 7 (by decide))), ⟨(sz.lift (by decide) (m.upC 7 0 [6, 5, 3] (by decide))), (sz.lift (by decide) (m.upC 7 0 [6, 5, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 7 0 [6, 3, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 7 0 [5, 3, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.sepC 8 (by decide))), (sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 40] (by decide))), (sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 24] (by decide))), (sz.lift (by decide) (m.upC 8 1 [12, 0, 40] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 9 (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 1] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 25] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 25] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 1, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [13, 1, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [13, 25, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 13, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.sepC 10 (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 26, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 0 [14, 2, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [2, 26, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 2] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 26] (by decide))), (sz.lift (by decide) (m.sepC 11 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 11 1 [10, 9, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 11 1 [10, 3, 43] (by decide))), (sz.lift (by decide) (m.upC 11 1 [10, 27, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 11 1 [9, 3, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 11 1 [9, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pinC 12 0 (by decide))), ⟨(sz.lift (by decide) (m.pinC 12 1 (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [13, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [13, 4] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [14, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [8, 4] (by decide))), (sz.lift (by decide) (m.upC 12 0 [8, 44] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [4, 44] (by decide))), (sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 12 1 [13, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [4, 28] (by decide))), (sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 13 (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 5] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 29, 45] (by decide))), (sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 15, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 5, 45] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 29, 45] (by decide))), ⟨(sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))), (sz.lift (by decide) (m.sepC 14 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 30] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 46] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 30, 46] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 6, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))), (sz.lift (by decide) (m.upC 15 0 [14, 31, 47] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 15 0 [13, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 0 [11, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 0 [7, 31, 47] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [14, 11, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [13, 11, 31] (by decide))), (sz.lift (by decide) (m.sepC 16 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 16 0 [24, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 25] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 21, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 1] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 25, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 0 [19, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [21, 1, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 18 (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 26] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 26, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [22, 2, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.sepC 19 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 19 0 [18, 17, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 19 0 [17, 3, 51] (by decide))), (sz.lift (by decide) (m.upC 19 0 [23, 3, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))), ⟨(sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.sepC 21 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 21 0 [20, 17, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 0 [20, 17, 5] (by decide))), (sz.lift (by decide) (m.upC 21 0 [20, 29, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 21 0 [17, 29, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 0 [20, 18, 30] (by decide))), (sz.lift (by decide) (m.upC 22 0 [20, 30, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 22 0 [18, 30, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 23 (by decide))), ⟨(sz.lift (by decide) (m.upC 23 0 [22, 19, 31] (by decide))), (sz.lift (by decide) (m.upC 23 0 [22, 31, 7] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 23 0 [21, 19, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 0 [21, 31, 7] (by decide))), (sz.lift (by decide) (m.upC 23 0 [19, 31, 7] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 23 1 [22, 31, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [21, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 1 [19, 31, 55] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 23 1 [31, 7, 55] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 25 0 [24, 29, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 0 [17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.sepC 26 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 26 0 [30, 18, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 27 (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [26, 25, 31] (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 31, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 0 [25, 31, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 11] (by decide))), (sz.lift (by decide) (m.upC 27 0 [31, 19, 59] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 27 0 [31, 11, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.sepC 29 (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 21, 13] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 13, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 13, 61] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 30 (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 14, 62] (by decide))), ⟨(sz.lift (by decide) (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))), ⟨(sz.lift (by decide) (m.pinC 31 0 (by decide))), (sz.lift (by decide) (m.pinC 31 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 63] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [23, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [23, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [30, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 23] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 15] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [29, 27] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [27, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide))), ⟨(sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))), (sz.lift (by decide) (m.sepC 32 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [36, 48, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 32 0 [40, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 32 1 [36, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.sepC 33 (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 37, 41] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 1] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 41, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [35, 41, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 49, 1] (by decide))), (sz.lift (by decide) (m.upC 33 0 [37, 41, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 49] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 37, 1] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 33 1 [35, 41, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 41, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 49, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [37, 41, 1] (by decide))), ⟨(sz.lift (by decide) (m.sepC 34 (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 38, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 0 [35, 42, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 42, 2] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 50, 2] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 38, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 50, 2] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 35 (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 35 1 [34, 33, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 1 [34, 43, 51] (by decide))), (sz.lift (by decide) (m.upC 35 1 [33, 43, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 35 1 [33, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 1 [39, 43, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.sepC 37 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 37 0 [39, 33, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 0 [33, 45, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 1 [36, 33, 45] (by decide))), (sz.lift (by decide) (m.upC 37 1 [36, 33, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 37 1 [36, 33, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.sepC 38 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 38 1 [36, 34, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 1 [36, 34, 54] (by decide))), (sz.lift (by decide) (m.upC 38 1 [36, 34, 6] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.sepC 39 (by decide))), (sz.lift (by decide) (m.upC 39 0 [38, 35, 47] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 39 0 [38, 47, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 0 [37, 35, 47] (by decide))), (sz.lift (by decide) (m.upC 39 0 [37, 47, 7] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 39 0 [35, 47, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [38, 37, 55] (by decide))), (sz.lift (by decide) (m.upC 39 1 [38, 35, 55] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 39 1 [37, 35, 55] (by decide))), ⟨(sz.lift (by decide) (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))), (sz.lift (by decide) (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))), ⟨(sz.lift (by decide) (m.sepC 41 (by decide))), (sz.lift (by decide) (m.upC 41 0 [40, 45, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 41 0 [40, 45, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 0 [45, 33, 9] (by decide))), (sz.lift (by decide) (m.upC 41 0 [45, 57, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 42 0 [40, 46, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 0 [46, 34, 58] (by decide))), (sz.lift (by decide) (m.upC 42 0 [46, 34, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 42 0 [46, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 0 [34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.sepC 43 (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 41, 47] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 0 [42, 47, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [42, 47, 11] (by decide))), (sz.lift (by decide) (m.upC 43 0 [41, 47, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [47, 35, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [47, 35, 11] (by decide))), (sz.lift (by decide) (m.upC 43 0 [47, 59, 11] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 43 1 [41, 35, 11] (by decide))), ⟨(sz.lift (by decide) (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))), (sz.lift (by decide) (m.sepC 44 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 44 0 [45, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 0 [46, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 0 [40, 60, 12] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 44 0 [36, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 44 1 [40, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [36, 60, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 45 (by decide))), (sz.lift (by decide) (m.upC 45 0 [47, 41, 37] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 45 0 [47, 41, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 0 [47, 41, 13] (by decide))), (sz.lift (by decide) (m.upC 45 0 [47, 37, 61] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 45 0 [47, 37, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 0 [47, 61, 13] (by decide))), (sz.lift (by decide) (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 45 1 [41, 37, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [41, 37, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [37, 61, 13] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.sepC 46 (by decide))), (sz.lift (by decide) (m.upC 46 0 [47, 42, 38] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 46 0 [47, 42, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 0 [47, 42, 14] (by decide))), (sz.lift (by decide) (m.upC 46 0 [47, 38, 62] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 46 0 [47, 38, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 0 [47, 62, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [38, 62, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.sepC 47 (by decide))), (sz.lift (by decide) (m.upC 47 0 [46, 45, 39] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pinC 48 0 (by decide))), ⟨(sz.lift (by decide) (m.pinC 48 1 (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [49, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 56] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [49, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [50, 52] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 56] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [50, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [50, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [52, 56] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [52, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [52, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [56, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [32, 16] (by decide))), (sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [50, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [32, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))), (sz.lift (by decide) (m.sepC 49 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 33] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 17] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 57, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 33, 17] (by decide))), (sz.lift (by decide) (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 58] (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 34] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 58] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 18] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 34] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 54, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 34, 18] (by decide))), (sz.lift (by decide) (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 51 (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [50, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 59, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [50, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [49, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 59, 19] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 51 0 [49, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [59, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 55, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [49, 55, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [49, 55, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [55, 59, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 1 [55, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))), (sz.lift (by decide) (m.sepC 52 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 52 0 [53, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 0 [54, 48, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 52 0 [48, 60, 36] (by decide))), (sz.lift (by decide) (m.upC 52 0 [48, 60, 20] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 52 1 [53, 48, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 1 [48, 60, 36] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 20] (by decide))), ⟨(sz.lift (by decide) (m.sepC 53 (by decide))), (sz.lift (by decide) (m.upC 53 0 [61, 37, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [55, 49, 61] (by decide))), (sz.lift (by decide) (m.upC 53 1 [55, 49, 37] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 53 1 [55, 61, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [55, 37, 21] (by decide))), (sz.lift (by decide) (m.upC 54 0 [50, 62, 22] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))), ⟨(sz.lift (by decide) (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))), (sz.lift (by decide) (m.upC 54 1 [55, 50, 62] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 54 1 [55, 50, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 1 [55, 62, 38] (by decide))), (sz.lift (by decide) (m.upC 54 1 [55, 38, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 55 1 [54, 53, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 1 [54, 51, 63] (by decide))), (sz.lift (by decide) (m.upC 55 1 [53, 51, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 55 1 [51, 63, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))), (sz.lift (by decide) (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 56 (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 40] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 24] (by decide))), (sz.lift (by decide) (m.sepC 57 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 41] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 61, 25] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 57 0 [59, 49, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 49, 25] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 41, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [61, 49, 41] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 1 [61, 49, 41] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))), (sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))), (sz.lift (by decide) (m.sepC 58 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 50] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 62, 42] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 50, 42] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 50, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [59, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide))), (sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))), (sz.lift (by decide) (m.sepC 59 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 59 0 [58, 57, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.pinC 60 0 (by decide))), (sz.lift (by decide) (m.pinC 60 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 0 [61, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [61, 56] (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 52] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [62, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [56, 52] (by decide))), (sz.lift (by decide) (m.upC 60 0 [56, 44] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 60 0 [52, 44] (by decide))), ⟨(sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 44] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [56, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [56, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [52, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 1 [44, 28] (by decide))), ⟨(sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide))), (sz.lift (by decide) (m.sepC 61 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 45] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 57, 29] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 45, 29] (by decide))), (sz.lift (by decide) (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 45, 29] (by decide))), (sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 62 (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 54] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 46] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 30] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 46, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 58, 54] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 46] (by decide))), ⟨(sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))), (sz.lift (by decide) (m.sepC 63 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 63 0 [62, 47, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 0 [61, 47, 31] (by decide))), (sz.lift (by decide) (m.upC 63 0 [59, 47, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 63 1 [62, 55, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [61, 55, 31] (by decide))), (sz.lift (by decide) (m.bitC 0 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.conC 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 1 (by decide))), (sz.lift (by decide) (m.conC 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 0 0 2 (by decide))), ⟨(sz.lift (by decide) (m.conC 2 (by decide))), (sz.lift (by decide) (m.conC 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 0 0 4 (by decide))), ⟨(sz.lift (by decide) (m.conC 4 (by decide))), (sz.lift (by decide) (m.bitC 1 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 6 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 6 0 1 (by decide))), (sz.lift (by decide) (m.bitC 7 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 7 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 0 2 (by decide))), (sz.lift (by decide) (m.bitC 7 0 3 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 9 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 0 1 (by decide))), (sz.lift (by decide) (m.bitC 9 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 10 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 0 (by decide))), (sz.lift (by decide) (m.bitC 11 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 11 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 3 (by decide))), (sz.lift (by decide) (m.bitC 11 0 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 12 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 1 (by decide))), (sz.lift (by decide) (m.bitC 12 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 12 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 4 (by decide))), (sz.lift (by decide) (m.bitC 13 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 13 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 0 1 (by decide))), (sz.lift (by decide) (m.bitC 14 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 18 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 0 1 (by decide))), (sz.lift (by decide) (m.bitC 19 0 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 19 0 1 (by decide))), (sz.lift (by decide) (m.bitC 19 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 19 0 3 (by decide))), (sz.lift (by decide) (m.bitC 19 0 4 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 20 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 0 0 (by decide))), (sz.lift (by decide) (m.bitC 21 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 21 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 0 0 (by decide))), (sz.lift (by decide) (m.bitC 22 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 22 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 0 0 (by decide))), (sz.lift (by decide) (m.bitC 24 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 24 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 0 0 (by decide))), (sz.lift (by decide) (m.bitC 25 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 25 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 0 0 (by decide))), (sz.lift (by decide) (m.bitC 26 0 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 30 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 30 0 1 (by decide))), (sz.lift (by decide) (m.bitC 30 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 31 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 1 (by decide))), (sz.lift (by decide) (m.bitC 31 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 31 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 4 (by decide))), (sz.lift (by decide) (m.bitC 33 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 33 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 34 0 0 (by decide))), (sz.lift (by decide) (m.bitC 34 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 35 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 1 (by decide))), (sz.lift (by decide) (m.bitC 35 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 35 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 4 (by decide))), (sz.lift (by decide) (m.bitC 36 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 37 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 0 1 (by decide))), (sz.lift (by decide) (m.bitC 40 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 40 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 0 0 (by decide))), (sz.lift (by decide) (m.bitC 41 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 41 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 0 0 (by decide))), (sz.lift (by decide) (m.bitC 42 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 42 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 0 0 (by decide))), (sz.lift (by decide) (m.bitC 45 0 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 45 0 2 (by decide))), (sz.lift (by decide) (m.bitC 47 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 47 0 1 (by decide))), (sz.lift (by decide) (m.bitC 47 0 2 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 47 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 0 4 (by decide))), (sz.lift (by decide) (m.bitC 48 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 2 (by decide))), (sz.lift (by decide) (m.bitC 48 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 0 0 (by decide))), (sz.lift (by decide) (m.bitC 53 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 53 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 54 0 0 (by decide))), (sz.lift (by decide) (m.bitC 54 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 54 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 0 0 (by decide))), (sz.lift (by decide) (m.bitC 57 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 59 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 1 (by decide))), (sz.lift (by decide) (m.bitC 59 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 59 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 4 (by decide))), (sz.lift (by decide) (m.bitC 60 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 60 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 2 (by decide))), (sz.lift (by decide) (m.bitC 60 0 4 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 61 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 0 2 (by decide))), (sz.lift (by decide) (m.bitC 62 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 62 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 0 2 (by decide))), (sz.lift (by decide) (m.bitC 0 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 6 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 1 (by decide))), (sz.lift (by decide) (m.conC 7 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 2 (by decide))), ⟨(sz.lift (by decide) (m.conC 8 (by decide))), (sz.lift (by decide) (m.bitC 0 1 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.conC 9 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 4 (by decide))), (sz.lift (by decide) (m.conC 10 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 1 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 3 1 0 (by decide))), (sz.lift (by decide) (m.bitC 5 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 9 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 1 1 (by decide))), (sz.lift (by decide) (m.bitC 11 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 11 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 2 (by decide))), (sz.lift (by decide) (m.bitC 11 1 3 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 11 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 0 (by decide))), (sz.lift (by decide) (m.bitC 12 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 3 (by decide))), (sz.lift (by decide) (m.bitC 12 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 13 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 1 1 (by decide))), (sz.lift (by decide) (m.bitC 14 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 14 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 1 0 (by decide))), (sz.lift (by decide) (m.bitC 17 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 18 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 1 1 (by decide))), (sz.lift (by decide) (m.bitC 19 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 19 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 1 0 (by decide))), (sz.lift (by decide) (m.bitC 20 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 20 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 1 0 (by decide))), (sz.lift (by decide) (m.bitC 21 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 22 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 1 1 (by decide))), (sz.lift (by decide) (m.bitC 26 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 26 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 30 1 0 (by decide))), (sz.lift (by decide) (m.bitC 31 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 31 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 3 (by decide))), (sz.lift (by decide) (m.bitC 35 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 35 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 2 (by decide))), (sz.lift (by decide) (m.bitC 35 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 37 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 1 1 (by decide))), (sz.lift (by decide) (m.bitC 37 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 38 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 1 1 (by decide))), (sz.lift (by decide) (m.bitC 40 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 40 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 1 0 (by decide))), (sz.lift (by decide) (m.bitC 41 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 41 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 43 1 0 (by decide))), (sz.lift (by decide) (m.bitC 43 1 2 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 45 1 0 (by decide))), (sz.lift (by decide) (m.bitC 45 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 46 1 0 (by decide))), (sz.lift (by decide) (m.bitC 46 1 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 48 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 1 (by decide))), (sz.lift (by decide) (m.bitC 48 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 48 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 4 (by decide))), (sz.lift (by decide) (m.bitC 49 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 50 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 50 1 1 (by decide))), (sz.lift (by decide) (m.bitC 51 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 55 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 1 1 (by decide))), (sz.lift (by decide) (m.bitC 55 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 55 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 1 0 (by decide))), (sz.lift (by decide) (m.bitC 57 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 58 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 58 1 1 (by decide))), (sz.lift (by decide) (m.bitC 59 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 59 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 4 (by decide))), (sz.lift (by decide) (m.bitC 60 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 2 (by decide))), (sz.lift (by decide) (m.bitC 60 1 3 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 60 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 1 0 (by decide))), (sz.lift (by decide) (m.bitC 61 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 62 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 1 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 8 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 8 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 11 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 11 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 16 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 22 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 28 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 32 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 37 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 41 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 44 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 55 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 11 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 11 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 16 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 25 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 26 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 28 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 37 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 41 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 44 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 52 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 55 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 56 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 16 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 25 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 32 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 41 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 25 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 26 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 28 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 28 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 37 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 44 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 56 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 28 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 44 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 28 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 32 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 44 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 56 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 44 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 32 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 35 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 35 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 41 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 44 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 55 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 56 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 32 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 37 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 35 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 44 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 37 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 41 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 41 0 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 41 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 44 0 52 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 44 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 44 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 44 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 44 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 52 0 55 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 52 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 52 1 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 55 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 55 0 56 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.holeEC 5 (by decide)), ⟨(sz.holeEC 9 (by decide)), (sz.holeEC 11 (by decide))⟩⟩, ⟨(sz.holeEC 12 (by decide)), ⟨(sz.holeEC 13 (by decide)), (sz.holeEC 14 (by decide))⟩⟩⟩, ⟨⟨(sz.holeEC 20 (by decide)), ⟨(sz.scStep1C 5 (by decide)), (sz.scPropC 6 0 (by decide))⟩⟩, ⟨(sz.scPropC 7 0 (by decide)), ⟨(sz.scPropC 8 0 (by decide)), (sz.scPropC 9 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(sz.scIncC 9 1 (by decide)), ⟨(sz.scPropC 10 0 (by decide)), (sz.scPropC 10 1 (by decide))⟩⟩, ⟨(sz.scIncC 11 1 (by decide)), ⟨(sz.scPropC 11 1 (by decide)), (sz.scIncC 12 2 (by decide))⟩⟩⟩, ⟨⟨(sz.scIncC 13 3 (by decide)), ⟨(sz.scIncC 14 4 (by decide)), (sz.scPropC 15 4 (by decide))⟩⟩, ⟨(sz.scPropC 16 4 (by decide)), ⟨(sz.scPropC 17 4 (by decide)), (sz.scPropC 18 4 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.scPropC 19 4 (by decide)), ⟨(sz.scCapC 20 (by decide)), extraU0⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [1, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 8] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [2, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [2, 8] (by decide))), (sz.lift (by decide) (m.upC 0 1 [4, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 33] (by decide))), (sz.lift (by decide) (m.upC 1 0 [5, 9, 17] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 33] (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [6, 10, 18] (by decide))), (sz.lift (by decide) (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 10] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 18] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 18, 34] (by decide))), (sz.lift (by decide) (m.upC 3 0 [11, 19, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [2, 7, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 7, 35] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 3 1 [1, 11, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 1 [0, 12, 20] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [1, 13, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [1, 21, 37] (by decide))), (sz.lift (by decide) (m.upC 5 0 [13, 21, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 13, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 14, 38] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 22, 38] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 6 0 [2, 14, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [14, 22, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 2, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [7, 14, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [14, 22, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 7 0 [3, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 24] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 25, 41] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 9 0 [1, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [13, 1, 41] (by decide))), ⟨(sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 26] (by decide))), (sz.lift (by decide) (m.upC 10 0 [14, 26, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 11 0 [10, 9, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 11 0 [10, 9, 27] (by decide))), (sz.lift (by decide) (m.upC 11 0 [10, 9, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))), (sz.lift (by decide) (m.upC 11 1 [10, 9, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [14, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [28, 44] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 12 1 [13, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [13, 4] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [14, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [14, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [8, 4] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [8, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [4, 44] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 45] (by decide))), (sz.lift (by decide) (m.upC 14 1 [15, 12, 10] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 14 1 [15, 12, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 6] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 30] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 46] (by decide))), ⟨(sz.lift (by decide) (m.sepC 15 (by decide))), (sz.lift (by decide) (m.upC 15 1 [14, 7, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 15 1 [13, 7, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [11, 7, 31] (by decide))), (sz.lift (by decide) (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 17 (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [22, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 26, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [19, 26, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [22, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 18 1 [22, 26, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 1 [26, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 19 0 [18, 17, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 19 0 [18, 17, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 0 [20, 17, 53] (by decide))), (sz.lift (by decide) (m.upC 21 1 [20, 29, 53] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))), ⟨(sz.lift (by decide) (m.sepC 22 (by decide))), (sz.lift (by decide) (m.upC 22 0 [20, 18, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 22 0 [20, 30, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 0 [24, 17, 9] (by decide))), (sz.lift (by decide) (m.upC 25 0 [24, 17, 57] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 26 0 [24, 30, 18] (by decide))), (sz.lift (by decide) (m.upC 26 0 [24, 30, 10] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 26 0 [24, 18, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [24, 18, 58] (by decide))), (sz.lift (by decide) (m.upC 26 0 [30, 18, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.upC 26 1 [30, 18, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 26 1 [30, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 1 [18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [31, 19, 59] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 27 1 [31, 11, 59] (by decide))), ⟨(sz.lift (by decide) (m.sepC 28 (by decide))), (sz.lift (by decide) (m.upC 28 0 [24, 12, 60] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 28 0 [20, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 28 1 [24, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 1 [20, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide))), ⟨(sz.lift (by decide) (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [15, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [29, 15] (by decide))), (sz.lift (by decide) (m.upC 33 0 [41, 49, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [37, 41, 49] (by decide))), (sz.lift (by decide) (m.upC 33 1 [41, 49, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 38, 42] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [42, 50, 2] (by decide))), (sz.lift (by decide) (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 35 0 [34, 33, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 0 [33, 43, 51] (by decide))), (sz.lift (by decide) (m.upC 35 1 [34, 33, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 35 1 [34, 33, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.upC 37 0 [36, 33, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.upC 37 1 [36, 45, 53] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 37 1 [39, 33, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 1 [39, 45, 53] (by decide))), (sz.lift (by decide) (m.upC 37 1 [39, 45, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 37 1 [39, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 1 [45, 53, 5] (by decide))), (sz.lift (by decide) (m.upC 38 0 [36, 34, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 38 0 [36, 46, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 0 [36, 46, 6] (by decide))), (sz.lift (by decide) (m.upC 38 0 [34, 54, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 1 [39, 46, 6] (by decide))), (sz.lift (by decide) (m.upC 38 1 [36, 46, 6] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 38 1 [36, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))), (sz.lift (by decide) (m.upC 39 0 [38, 37, 47] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 39 1 [38, 37, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [37, 55, 7] (by decide))), (sz.lift (by decide) (m.upC 39 1 [35, 55, 7] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 41 0 [40, 45, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 0 [40, 33, 57] (by decide))), (sz.lift (by decide) (m.upC 41 0 [40, 33, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 41 0 [43, 33, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 0 [43, 57, 9] (by decide))), (sz.lift (by decide) (m.upC 41 1 [45, 33, 57] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 41 1 [45, 33, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 1 [45, 57, 9] (by decide))), (sz.lift (by decide) (m.upC 41 1 [33, 57, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.upC 42 0 [43, 46, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 42 0 [43, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 0 [40, 46, 34] (by decide))), (sz.lift (by decide) (m.upC 42 0 [40, 46, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 42 0 [40, 34, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [42, 47, 35] (by decide))), (sz.lift (by decide) (m.upC 43 0 [41, 47, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 43 0 [41, 47, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [41, 35, 59] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 59, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [35, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [41, 61, 13] (by decide))), (sz.lift (by decide) (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 47 0 [46, 45, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 47 0 [46, 45, 63] (by decide))), (sz.lift (by decide) (m.upC 47 0 [46, 39, 63] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 47 0 [45, 39, 63] (by decide))), (sz.lift (by decide) (m.upC 47 0 [43, 39, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 52] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [50, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [52, 56] (by decide))), (sz.lift (by decide) (m.upC 48 1 [52, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [52, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [56, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [56, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 17] (by decide))), (sz.lift (by decide) (m.sepC 50 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 34] (by decide))), ⟨(sz.lift (by decide) (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [50, 55, 59] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 59, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 1 [49, 55, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [49, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 1 [55, 59, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 53 1 [55, 49, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [55, 61, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [49, 37, 21] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.sepC 54 (by decide))), (sz.lift (by decide) (m.upC 54 0 [62, 38, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 54 1 [55, 50, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 1 [55, 62, 22] (by decide))), (sz.lift (by decide) (m.upC 55 1 [54, 53, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 40] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [61, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 0 [49, 41, 25] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 41] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 58 0 [62, 50, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 0 [62, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [50, 42, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 50, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [62, 50, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 59 1 [58, 57, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 59 1 [58, 57, 27] (by decide))), (sz.lift (by decide) (m.upC 59 1 [58, 51, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 59 1 [58, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 59 1 [57, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [62, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [62, 44] (by decide))), (sz.lift (by decide) (m.upC 60 0 [62, 28] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 60 0 [56, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [52, 28] (by decide))), (sz.lift (by decide) (m.upC 60 0 [44, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [61, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [61, 52] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 1 [62, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [62, 44] (by decide))), (sz.lift (by decide) (m.upC 60 1 [62, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [52, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 45] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 57, 53] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 61 1 [60, 53, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 53, 29] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 58, 30] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [60, 54, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [62, 59, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [61, 59, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 63 1 [59, 55, 31] (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 3 (by decide))), (sz.lift (by decide) (m.bitC 1 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 2 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 2 0 2 (by decide))), (sz.lift (by decide) (m.bitC 13 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 13 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 0 0 (by decide))), (sz.lift (by decide) (m.bitC 20 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 20 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 0 3 (by decide))), (sz.lift (by decide) (m.bitC 21 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 26 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 0 2 (by decide))), (sz.lift (by decide) (m.bitC 36 0 2 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 36 0 3 (by decide))), (sz.lift (by decide) (m.bitC 37 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 38 0 0 (by decide))), (sz.lift (by decide) (m.bitC 40 0 2 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 50 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 51 0 0 (by decide))), (sz.lift (by decide) (m.bitC 51 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 51 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 51 0 3 (by decide))), (sz.lift (by decide) (m.bitC 57 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 58 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 58 0 1 (by decide))), (sz.lift (by decide) (m.bitC 60 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 61 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 1 1 0 (by decide))), (sz.lift (by decide) (m.bitC 5 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 7 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 1 3 (by decide))), (sz.lift (by decide) (m.bitC 7 1 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 10 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 1 1 (by decide))), (sz.lift (by decide) (m.bitC 15 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 15 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 15 1 3 (by decide))), (sz.lift (by decide) (m.bitC 19 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 24 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 1 3 (by decide))), (sz.lift (by decide) (m.bitC 29 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 29 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 2 (by decide))), (sz.lift (by decide) (m.bitC 33 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 34 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 1 0 (by decide))), (sz.lift (by decide) (m.bitC 38 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 46 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 1 0 (by decide))), (sz.lift (by decide) (m.bitC 53 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 55 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 1 (by decide))), (sz.lift (by decide) (m.bitC 59 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 26 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 28 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 55 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 22 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 59 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 28 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 41 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 25 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 26 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 28 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 41 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 41 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 52 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 55 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 41 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 59 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 37 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 41 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 44 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 44 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 52 0 59 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 52 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 55 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 56 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 56 1 59 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
end Packed32Bank.Shared0


namespace Packed32Bank.L0Data
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def s0 : Replay.Store :=
  C5SharedInput.rootMap (Replay.get Packed32Bank.Shared0.bank) (C5SharedInput.unpackIndex 32 0x18f408f5007a87dd03dd607741b7505ba01bae1d740d7502ba865d025d601741e75073a033af0d3a053a809d438e818eb023a0c3a821d001d70fda07da85ed40f68376b05da01da876d036d7c0b68336a09b500da0f5ac1d680d6a1ab40ab5c0568396a0cb5025a0c5ac1168016a1f340f35e07341b35059a80cd074d60d3405350c9a049ae01341e35071a818d068d60a3402350e1a061afc0868306a0835001a0feac1fa82faa07d41bd5c17a807aa1dd506ea02eac33a813aa01d41ed5e0ed406d50d6a82b500b561cd40cd5026a0c6ae08d400d50faa83d501d561b540b5501aa0eaaf83550155432aa095401558795039540ca834ab82950095438aa0c54045586150215400a83f2bc1f282f2a07950dca05cac07283b2a0d940595c3328132a01950f4a074ac0d28352a0a940295fc3928192a04950c4a044ac01283e2a0f140715c3628162a03150e8a068ac0a28322a09140115e1e140e15030a86850285602141c15060a020ae18140815000a87f903f9617e407e50df205f2f80f9077941bca05e419e58279007943dc81dcb81b906b9415ca02e41ce583390139431c811cbc01c83eca0f6503b20db2c16c806ca1d640d65c0ac832ca096500b20f32c1cc80cca1a640a65f80990719418ca046418658219001943f481f4b85e901e94374a0ba403a58769036940b48334bc1348034a1ea507520352c3548154a02a41ca5c1948094a18a504520052c3e481e4a07241b25f05920192874941a480a4b0c92049280490789707120312868941448044b0e1206128109060978209000943f8a0fc417c581f106f141788078b8771037140b8a19c409c5807107b141d880d8bfc3588158a02c50e620662c0988318a08c400c5c3e881e8a07450da205a2c06883a8a0d440545e1944094500a287910391606441a4505220122e1c440c45022286110211600441f8507c203c2f86e102e14070a1d840d858161066141308030b87a103a140d0a1a840a8580a1072141908090bc3108110a00850f820782c0e08360a0b040305c3a081a0a05050c820482c02083c0a0e040605f868102814040a1c040c058101060141008000b87fe03fe42ff207f81bf982fe00fe43bf01bf3c0bf033f209f900fc0f7cc1df00df21af80af9c05f039f20cf9027c0c7cc11f001f21f780f79f03bc0dbc82de406f03af306bc02bc865e025e700bc0f3c839e40cf034f3053c013c871e031e7811e061e410f200781fb983ee05ee40f70377382ee00ee43b720db805b9866e026e403703d73f83ae01ae435720ab802b9872e032e409703173822e002e43e720f38073986ce02ce406703a73c1a700a721939049c009cc3c701c7206381a39c147004721c39061c021cc3070107200381fd9f07ec0bec81f6437b017b301ec0eec8376017670cec04ec807643db01db3036c0d6c82b600b6787360336409b218d808d9803607d641eb00eb386d602d6406b21d580d5981560656412b002b3f0f2c072c8196434b014b3012c0e2c8316011670c2c042c801643f301f330bcc03cc86e602e6780e6076641b32059819998266006643d301d3381a606a64153202981c9983260126431301133e00981f19078c81c606c660b1803190e8c068ce05181919048c8046078660e1806190d0c050cf010c0e0c8306408303033040c000c87fa03fa70bf403f486fa02fa603e81de906f402f4ff867a027a403d21ee80ee981ba06ba415d005d3873a033a409d218e808e9803a07da41ed00ed3c36d016d203690eb406b4c0ad032d209680169c3cd01cd206690d340534c04d038d20c680469f0c340434801a43f501f530bd403d486ea02ea701d40ed4836a40b50335304d400d487aa03aa781aa06aa4155202a81ca9832a012a431501153802a07ca41e5207281b2982ca00ca43a501a53f02940c94824a402503c5307140314868a028a701140e14830a4085030530414001487f203f2785f201f2437920bc803c98772037240b9033938272007243d920ec806c986b202b2405903993e0cc804c90c648232003261f480f4903a40da4e0b4803490ea48352015261948094900a40f24f0724032486924149004930e2406248112061270424002487e241f100f130dc405c480e207627f06c402c486624131003130f44074481a206a270544014487224191009130c440444802207c2783c201c2436120b0803098742034240a1032138242004243c120e08060986820282404103813e0c0804090c048202000261ff00ff10bf803f8e1bf00bf101f8877c037c605f019f104f800f8f0f78077881bc435e015e301780e78833c013c70c780478803c43ee01ee303b80db882dc00dc7e1d700d7102b8865c025c601701e7107380338e1a700a710138871c031c60470187104380038f0fd807d885ec40f60376305d801d8876c036c702d80cd8826c403603d630758035886ac02ac7c056039620cb102580c58c116001621f300f31c0e6036620b3101980e98c1a600a6219300931e01301e310718818c068c60a3002310e180618e043018310418800c07f460fd017d103e80de8ff05e801e8877441ba00ba30ce804e8807407b470768036886b4415a005a30e6806688134063478234003443ea20f50075186d402d4406a03aa383540154432a2095001518794039440ca034a3e0a5002510e288314011461850085100280fc8e0f9007910dc882e400e461d900d9102c80cc8f04c800c887a441d200d230d48054880a4072470648024886244112001230f88078881c406c47e0b1003110e888344014461910091100880f08e0e1006110d088284008461c100c1102080c08f0408000887f841fc02fc303f00df082f800f870ef006f08178433c013c300f00f7083b801b87c35c015c202e10e700670c09c031c208e000e1c3ec01ec207610db005b0c06c03ac20d600561e1960096100b087980398606601a6105300130e1c600c61023086180218600601fa107d00bd0fe07a01ba105d080e8076860da005a10cd004d0e01a01ea1075081a806a860aa002a10e500650f02500c508228401403e430790039086c802c8701900e90834840a40324304900090878803887c0c4034420a2101100e10c1840084218200821c00403f820fc10be003e0c3780178203c01dc1e0dc005c10ce08270007061ec00ec103600d60e0ac002c10e6083300130618c008c100600fa0fc1e800e821b4105a001a0c3a801a8205401941c128002821e4107200320c3480148202401c41e0c4004410c208210001061f800f8103c00dc0e0b8003810ec08360016061980098100c00f40f83a001a0435020a800281872003204090031038220002043e020f00070186c002c0406003a03c1a000a02190104800080c3c001c0206001a01c140004021c000c0181000600410000003ff).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x175b059d82b241012172f06c28238c179a086b0635832cc1d660b6b058d83a6c193a089d0ff1837b412a609929f8cc3004164a0a5b052082dc41b120a3b046d87fec16f231e919a8823ba72333769072d824ec61d20a3b046d87fec6bd208ef150cc2b8417aa0d2b0b9587cac19660db305d982a6c3ed6089b064e822746fd30b25048985e1459a217fd04098f7a612a62de986e98264a6bd30e9d045a832d41daa235098f4c244c15c22cd105ea82cac2e560eb306d9825ac1ae61f6b0518832741722099104a985db261d3178904c4836243fe22c509bb4c30043fb60dfb04c4823c413420c09045a85cbc11de0ae1047182f54179a0d2b0659821aa6cd30c010bc485e1c108e0a47072d85d6c15b61fdb059d8336c13120d8906b882dc415921ff1052049ea6151a3c311ad4823bc15c20bd49ed4c5c9411f217589ad4cb824164a08691f5485c347da20aee9f54c30041d7e2429185485e1c108e32a9872d85d6c3fb60dfb059d822d44ca209a104c44c2a62e4a0e9d1494833944ca2093b072d837ec2e8e08b5065a8208c1846097d059e82772525317891a9885d6c16760ad5045a87fec11b60a3b04c4836243fe20ab1120882b2248530c010b928344c689221491ec48cd241786082306728c74441620aef06218290c18a6379115648396c17b61fdb06fd83624196a0ab10fe08d04255930c01052d8341c1482088d0fca826fc196a0bfb0ffd8356c11b60ec7051d8218c1b1217c11dd84cd261802174704638396c2eb60a5b049d830ec2ff62b8890a4c30042f0e084705238396c2eb60adb0fed837ec16760cdb15c44d1261802082705138249c1cb6175b056d87f6c1bf60b5b0f9d8ae26196a0a4113288b4c27b13398905c18ce0475a20aee9cc4c5c944d120ce513288308c12763689872d85d1a4d130c01074e8344c11861f4306298277462120e5b052d8290479020a55065a82fec3ff60d5b046d8301c1c8e0a3b06c48c7442f820aef0f9e8234c3ee9310986fd832d42f2a29d09704c30042f120b250b9283a741a260da105ea823bc1dc2081106f08290410d20a5b04ad82d6c3eb60cdb072d8356c2eb608db056d826ec1bf608070ba382b1c178e0d270bdd823ec1b8e0b3b051382c1c148e088d04df8e9c442621785046187d0c19860b0d1b408820418a60ae304ee8266418ca0d6518e88294c47220aef0b9785e542e0a0b35040482bd415920ced06ba4e9c664e2170d14e84c9c62e4a0d13075f82f0c10461f7918e882bbc18860a43060c8314c6f2208631dd8c373c13460ae905df822fc2ffe17bf05ff87efc1bfe087f04ff831fc1dfe0a7f057f825fc19fe08ff0fbf85dfc16fe0d7f055f839fc1cea0cbe9858c2ccc164920b1860082f1c2f8e1fc7072d8236c15b60a5b0ffd838ec55012d318fe0836226a630c01061d85fec131209a1045a484c614b60b5b066d8396c2eb60adb05e38289c148e22509e18c2e2412260d2b0b95832cc1b6617f3054d87dac7ba20c9d044e8ef461cda0a6d19e8c7d24103a09929ee8c2e24164a0ba90bd487d2273a317ed04c94a74615de31d18592821a47da30c6d05c88327445a217b49d68c31b4193a0bb51168cde042ed53cd1865982a6a59a30b250bc285ff41baa0c131868c7cac41a30bb3044d4fd462f1a0c9d1ba8c5eac1d66176a9da8c3acc2f552b51872d8209a66a30c55065a48d4610aa09dc9ea8c36cc1ae52d518770837841481255186f08289c6ca20a4098a8c396c127626509f28c5e94178a1f489b28c5d6c16b526518bc485c9418d20a6905644894668a20d129e28c310c13b92c5186b882b2268a30a131428820cc18a52851874e8384c142617a3073e827726f230e9d07098284c1a7a0ce304ee48e4611c63e91065982dac16360c9d0ff1821b42e460ad29f48c244c10d60a9b07668ea461bda09929548c3a741a26090d0706823bc15de0ad51f708944411861f4306298290c1846174704638396c2eb617870bfd827742f2a1f349288c2c9410461f4704638356c2eb617db061d8262415121fcd0b9682ac413de0b331a08c7dc448230b8905928244c1d920dcf06c28268c189a0bab0bd5832cc1d6617f3054d85dac2e361f490ff182fb41ac621e199a085c727dc30c01074e8344c19420c090ff883a847ac208230ba38231c1cb6175b07038361c2f0e09470bfd85fd446821f35061985e543efa09dc9eb0c5e242e4a0d1304618330c18a60a43061185d1c198e0e5b046d824ec19f609fb056483494198a09e49a30c5c941d3a082706138289c124e0e5b06ad85d6c15b61fdb06fd85d1c1d76090705c38211c3e762521061185f0c1c660e651a50824341c1a08ef057782b543e6a1f430bca8277269430b2506618313c6a4208f1060485cbc150a08e30762830b4179a0d190535824143f660cca9a90cbf042f1125218b9282e0c52820823071985ccc1cca20210bc483874121a0e0d047782bbc15aa1f35073a827d41bea09a9050e480862f12234117e0c262415121fcd055889b0415920d290468836a41dda089d05b5832cc19e6086b04e683b3411c617f09360c2e2412260ec906b88373c13de09a3062682eac2f560cb3075985fcc1536176b0fa482274193a081d19a0c29b41325234186008387419421ff104d0828742fe92941952083a743e8609dd059e82b8411de0ad50f9a4a906164a0e9d066187d0c189e09dd073c8310c15de0e0d05c8828c44f021fb49bc0c3acc1d552781875583acc12e52b818fa18277267030e9d06898310c148621009ac0c2e242f1208f1040482b241d9209cd1740c2fb43e91368186118820410453a81840482b2255030a4106c487f0419693c8186008270417820d89065a828ec11b61ffa9040c7d0c1d3a0d1304ee8210c11860c529580c230c14860c529180c2c94128a0ae9071c4d406164a0a7917004e4061d3a08030ffe82772420309dd0ba18314a5c030b2507628346415713a01856d8291a540308410fa4826cc1b66080a9600c5c941a2617330f998314a50030a41052382b6c19b5) (ReplayFast.packedGroup 6 0x9b30659836cc1b96099b1bfa4a636127a1fb498c6c200415d2230105c585e2c19660eb304598322c108217a10f8c83162691b0b2504a282ba418b2308d84458322c19660eb3072585d2c761b0ef905fc4ac362f4a330d86598372a461b08411e86c32cc11652d0d84c982d142f49250d86b98e4361b660a8a9486c2a7413560aeb0f868337416aa3e909306c264c79a20b6a9506c2c941a320ec505928251415d20c591c06c222c15160cb306d982a6c2f9637f59fca85e924feb178904c4836241812080906b88b364159135f58bad8211a4beb0801043082d84108131f586d98292a43eb0dfb18a88e2d25deb0841058c82ae24deb089d0ff68b3d255eb0dfd13ba4cbd619ba0afd04ac4f3d62eb608c6967ac327454f2089c927ac30041b12098904b88302414813f7585868208a5eeb082306218ae024eeb0afd066e4edd617120b25048985d143e8a3d5896bac396c2e4d35758ba285e924aeb0eb30bc54e5d6164a0a9d048982c0c1e060c8305c8820c41ce60973065983acc1096178b04dc891d63e4a0a389c3ac200416d608eb065982ecc11660b730418830c41d2217a1042048ed617120b25048983114148a17a49cdac27a419b929b58596838b43f6d21b58596838342f6d2eb58ba282644147126b585868ead6796a0e9c955ac5c345ca932b585b982ecc11d53cb5865a822d410aa24b5866a82772716b0c0106fd87fec1cb608db052d824ec147630e91fac4acd6100217f30405832cc1b660e7304d9830c4526b17a104b082102426b0e7306b9832cc1b6617f304f98b192546b2d5106004c8d663aa1746911ac2e2412260a6d07368af543e9239d50bf98374c19660af3058d83424171a1fe295eac2e2412261f29040e8242413263cd105794e75617123ad504894c7561cb60e0690eac2c9417220d7905184db561b220a30936ac7e5414813ad58536839b47ab132d586fd85fec1cb6175b04138231c66a938d5865a8d7a418aa0a40906ac37ec2ff60e5b0bad8209c118e368095aac3bc41081335586118ce0410453d55874e8f6a43eb236551a2a835f43e6a173d04ee4f95652720b24972ac2e541969365586008f6a43eb234550f9a85fd410420aa105204d15618020e9d066a82b5413ba1fe905204fe56164a09130499834cc13253b95860082f8413c20a4091cac200414620c3104a08388410813995854e8244c10ba0c5d04c94fa5610020b25054e87ffc1bca0be50ff28205411ba0d670bb38255c16ae17f70bd782fbc103e0c1f048f82c7c2e3e0b0105408f494136e1fa91ad28e4524a2b0b8505924e456542a089d05b587dac11d60cb306d982ecc2fe630e4950acf3942fe6080b0505832cc1b661fb30bb982bcc16960b6b04a58366c193a0b89059282e141a12090906e4837b4122609930ba98254c14da09f107388bb961df236e5857482fe24dcb0c0105208304414b60e5b04ed4f39656ca2ce5864e87dac11d60db305d98c39613e60b731fb2c2c94170a0d09048482de44e492b65859282e1416f22c651c1c8d5967aa209f292b2c2c941a56172b0f95832cc1b660bb30bf9835cc3ed60df3064e8b194154a38389632c2e241a12090906e487ca43e9130658fa482db413253fa5852d82d6c19b60e5b0bad82b6c2e8e0a2705238b004577135a585928244c12660d3304d282e9413260a9b06cd832cc3f660e7305798282c1a12272504844d29614b60b5b066d8396c2eb60adb0ba38289c148e36809392c2e2418620a310594827243e913d2585928282472b20b33101c88094704a08ef05ea834ac2e560cb306d985fcc1ae61f6b064e82274164a0b791c1c4e0961802390106f08a002404b0c0105c48fa1462720a41052d8256c16b60cdb072d8356c2eb60adb045d85d1c1d760b3b05138291c4ca22c0118a28d514113a0b6b0fb5823ac19660db305d9833cc10d6172b05b982f5411de2bb9063c83b34139a0c31047182ca42fe13545859283bb4570a0b7910a24c516720a0dbe90a2c5e242e4a172d069a85c24111209ef06f682fb46d020c6506b28bc14708b0b89048985fcc15361f4904c9839b411463f509dc2cdd442f192b858592823bc17aa0d2b0b95832cc1b6617f306b987dac52720c9c9f42c5c942eca08e506008c4e454320a4104778296c16b60cdb072d85d6c15b6174705138291c57712f058659839cc16d60c3105188327412a208910436836a412520ac89c82c3004740a09ef1e1889ea417aa2c0112a8823ba740b0c0105c482c942e4a313905208296c12b60b5b0fad8336c1cb60d5b0bad8236c15b61fdb0b8385d1c1d760b3b051382c1c148e265116008dce411de0b790bc28dde4113a0b6b0475832cc17660b0d1b4085fcc16e617790618828c4189e3f798ba88bde613221f489bbcc3bb464f208f105848e5e4196617f304358d60479b2172e9cbcc39cc16d60a31064e821b417220aef05ca8323412992a798bf68ed6264f317890b9283a241ae20ac906e7834a4677217f30659839cc1862095106d48319457730b0d1b404cee617120b250fa48351465720c9d0475833ac17661fb305b9820ac186217a504a882b141b5132b985928244c70720b6d073982dcc19660bb3054d87f2c132617d30bd24dce6164a0bd5069585cac19660db30bf9835cc3ed60c9d044e8a4e61af23838989cc2c941bc208ef05ea82de44c730d2b0b958a8e619660db30bf98f0e61ae61f6b1a1cc32744873089d1c1cc2e2418623ed90518480e617120b250770823bc17aa0b79069585cac19660db30bf9835cc3ed60c31051883274113a3ed9865482f243e9136d984238d9a42eb60b3b13284cb661966086b04e64f36611c60bcc966cc300412760b3b072d85d6c3fb60b5b1facc362416e20a409bacc2fb41bda3b5985c48244c1ada096d1eacc7d2413260a0b0fd98366a72b3086905924a5662e4a345906728994412760b3b0f9d8396c2eb60adb0ba38211c124e36809a2cc30042f120b250489821a46cd239191f8c8396c3fb6098906c4823c41ae20b7105208373c16b6)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1f15064a88c8c1ce6097306b982dcc40ba0cb30759836cc17660985045987dcc13e608eb0420832742e420e0906e4839c24ac708010592834542e2a2463169182a94408627430420827cc1a420db30fe887dac68c70db5064e4918e10020b250739825cc1ae60b73102e832cc1d660db305d98261411661f7304f9823ac10820c9d0b90835b41ce20e089f51c2004164a25231191839cc1ae60b73102e832cc1b660bb30552822cc13e608eb044e8ec8c108227c30b9083822764708010fa0823341c1123238592835e45a470801181e8a88a4a470801059285fcc10160cb306d9839cc7b0609b305528a88e18622f4305184888e10020b25054e87c3c1b1e0d010fce8db0c3f0a35c29fe1c327414da24cd04c949f0e193a089d06c68e0e447870d9504b983acc145535c3902e8342412120b2510ea835e47b0633ad13924db0e17120af30779827cc19660eb306d985fcc14561f6b064e82274637a0d951fa1c39b45d012f4386908a10a6e87314304ee49d0e66863b438fea8f10c10693343869585cac19660db30bf987dac6d053943866883a6410f131438bc38211c1cb6175b0ba38289c58021fc29521c21041d620af10fa44f10e10020d09048487d042e4208409421c2d041081304385e483272408708b304d9832cc1b66080b1f414ee0e2e56256506d987dac11393d838579830ac1a560b6b0684820d4193a0d8d19814fa0e15e60b6b1b41c880c19392683866c87ee2750708010506894f265070e9d048182774639a0b469a41c330c10f1248384968b97271070cb305754a20e16360c9b065987ecc116617f305f98ec0e1a12329d04844cc0e10021f4106ca4f40e101a0d550fea4d40e1b2a17d49281c262c3f6608aa9481c328c1325310386598222a42070d13160089d325c072a0305924d80e164a0a9b06598a80e1116097904ac4880e58ca089c9e01c2c6c5ffa1f1a9a01c204c1826380384b18228c1325300384c4893d475013ffd96008da025ffb0cb306d987dac193a089d19fec35b412da3efc9efec2004153a0b6b0fb5832cc1b6608b30b958f4f27dfb0b89048985fcc153633d09d7ec2e2414620c3106c8832a43e912cfd99be82004153a0e8104c08360468fa267d109e833745c7a0cfd068a820d266fb2d7d054b8e93463792d7d840082a74777a17811a3e884f44cfa0cdd067e82d543fa9267d848982bac13d60cb306d982dac13362fbc9a3ec244c1a56172b143ec32cc1b660a9b0fb58bef6193a089d04b68ea42777b36dd1f5e82004153a0be50bf282f542e560db30fb58c6f6193a3759044e4faf6164a0a9d1d9e82a945bba0cdd067e892f43faa08350b8a8e2f2497b3b5d04894e2f610020a9d0faa82ef410822f3d8409822cc4e7b0cb3058d4ecf610020a9d181e898e47a7b213d066e833f44a7b1fd5041a87d542e2a0840909ec2c5413fa0834971ec2a7419ba0cfd05aa85d8c3faa0d2b0b95832cc1b66290d0fb5825b41939303d8459826cc7fbb0cb306d9839cc16d6080b1a1c4af7610020a9d05f285f9454312ddd858a883726bbb17250bc38211c1cb6175b057d82cec5dbb265104f24db76171209130575827ac19660db305b58202c133624dd864e822741ada096d19e848376164a09130599827f4106a3b5d869585cac3e560cb306d982ecc15361f6b044d83274113a081304b68b7a25cbb0b2d05db4d9761b661f4a932ecda7416493a5d87068317a54bb326d0ba34c97616b6225d93268b00278bb080105c48342412120db10bd88d27260bb3f6d151a4817616e6334d05d98ae326f3b080105c482bac13d60beb0659836cc3f660e73040585ecc18621f4906a8821027d3b0ef3075985d2a6d3b0945041c49a76127a0d589d4ecceb411152a9d85f483562653b080105c482ec41362349d8420833c43e91389d854e8d8b41ab1309d862b836bc1d6e23b506e585f2c3f960cb306d982ecc116609f305b9894761a12239504844a476165a0aa6988ec5e141649211d840082a741ad2381c9b0ec39c41a11261d874e839341a7a0c62990ec2c9419460b450fa94b07616f20b249a0ec21041bd20c589c0ec2004153a0969062c480761aea17750476839426fdb0e9d068983a0c173e170d151a883b42f852ded8661834342f8525ed860085e241a2617110f888385c3e2e08e7062985c34172a08270bba8396c100d2ced8bbd8356c184d24ed8629827746bea0a269876ce3342ee920ed8ba38fdb61cb60a5a97b6c5d6c110d376d868687dd24edb0e5b0bc38cb5256db0e9d068982a0c1d060adf04af8aad42e1a17fb1e7a85f0a42db0cd905dc4f9b61bf60e5b0bc38209c580232d49536c2d8c1325326d872d82dea44db0b0d1e36c87d46db23ab49a36c200417120a9d0490835443e9217f30405832cc1b66088b04f58cbd2675b0cb30bf948eb610020a9d0518839cc12e60d73065983acc1b6608b3065582bac1d560d1b054587c6c156a3e2d1f968337415fa0959064c821041bd2372c9f96c2a74187a298c9b96c2004153a09130bf48230419ba0afd04ac85ef42fc60ba30729825b418e9212d864c825627c5b0a9d1d168d8b66b9a222c9316cf43470593a2d8518894341ab1322d9c8682562445b0dfd066e4f0b6629a27cc9616c2cb43e6d342d8596821da485b0b2d04db4e0b6526a08009416c2ba41b9d302d854e8244c16060a2f18c682aba4f9b0ccf152683464135d33cd840085e8418b2092106184d736153a0d59055e83162539b099b1fca4c7361cb6178690e6c200417120b6b0475832cc176608b30bf982dcc10821f490648828c2499b0ded044e4e33618460c0706ad87d1a419b0b7305d9823ac6e9b0bed044e49d3618a608c30fe14ad3619863f7499a6c2dcc426a0bb30475822726a9b0ea90fe28264a729b0ae90be74a53615d20a2e98a6c2ba41a5d214d8bc485c9410520e2904f2499362eb60a269d26ccad443a92a4d859282a7412260e23049182c8c199e09af069783b14110a0945050282fe411960cb305a54ae3611d60c9c99c6c2c941166) (ReplayFast.packedGroup 6 0xb6b19c587daa47f70801054e8244c7e360be5040a8359c16020a81052e8a16c114609a31ded89aec58f62f7b0b8e82dac3ed60cb306d982a6c3e3609931fbdc2f4c10252f7b85c48244c2fa60993054d83a6c1b360cb3075987ecc1ce6088b05d582c6c3e160a0b04ac87e3410261f4906028272415320cb90be84b1ee164a09131add85c744f76081306e98264c76ea2b0d054d49eee164a0b1b0f8d832cc1b663efd0be58d5d26b770b89059282dac19d60cb30fd985fcc105635750fa449aee17120b25048987e2460763c3b065985c2c10960a9b1f7e8264c2e3a176b0fb5833ac1d660db30fd987dcc2f5609f3054587c6c10561f8d06ac82564102617a506388274c16c609d9048482a64165209b89e1dc5dcc17560b6b0fc685c7457aa0c70981dc2e24164a0913055487f144c1a171c9dedc2c9412260e6d1c6d8264c73aa0a9b074d832cc1d660e7304458372c16361f0b06ac8256410262cdb060282f1415312cdb859285e942fb235aa9c6dcc36c1ac60812986dc2e24164a0b1b0f8d8226c19660db305d985fcc2e160e4b0465835cc2f960e8b0fa482be41ab209590fe285e9413b217d9162d82d8c1c0a0b290be84b16e12260a9916b98274c45e5285b85c482c9412260c13058d85c6c3e36089b064d832cc1d660db305d987ecc2fe60a9b0fb985eac1ae617cb074582fcc2f1a0d590736829b415d21f4904c98e32c3f8a09090bd282ca42fb217d09f8dc200417120a9d1f0d8b3ac12b230eb0bde83844122226eb04094946e164a091304c9820943e8a17a49f0dc200417120a9d04898832c19ba0959057583bac13d60cb30759836cc16361f0b06258266c10260c1304518264c17a609d305b18b4ac12220d110780826e4153129eb854e85d743eba0d17049b831745a5526eb8f8d836cc64152aeb849e85fa445d717d50f908210259d70e8b1bb582ecc1146089b06094c3ae153a095912a585ef45e79376b84898222c1d160cb305d982a6c1136099304b18204a4ad71725058c87c643e9e0c2505574f9ae3e42322c9735c3ba415220d59061c8a9ae4aea0c8a9935c243479a5226b849d8da2416761f3b0bad82b6c108e09271e55481ae6bba390114d58994412761f3b072d82b6c2e8e3dab84938cd525b570e0d10ea4d6ae2fa21751047182a62535717251aee8279472020afb04fd8396c11b6082706638cd524557090d181e4f2ae720233549655c3acc18d609cc9255c31ec16f6216c9455c2e242e3a0bed0fa4826442fa1372b852d8336c1cb60adb0ba38291c72020c229695c200417120b25054e8244c41960d5904ac83ba47d960cb306e582dac163623e304098304c19ba08a30775827ac17d60eb306d987ecc1a16080b04cd85ecc1326084105e98374c164209210bd285c741d5217c90fa44fb2e10020a9d0489822cc10d60aeb0420833743e420b2104918348c179938cb8bc6831341cda0c709065c2a7411160e8b065982ecc15d6089b11f18337246970aa304f48b52e18263f3306ac4952e489608009ca5c2004153a0af304458b80c5116090906848356419ba0b210ba08f12e17d608410fd985eca48970d5904ac83ba460970c9904204812e177a17d49fc5c2a741ade176f11da8372c2f96338b8659836cc15d60a8b0f8d833747e16095894c5c2e2412260cad055687d7c2e3a0aa3135987daa55170aa3060988a2e16360c9b065987ecc116617f318794a22e153a0b1b17018fc2e2f7a08129785c2e24153a0913065682ab413be083f1e85c5c7419ba350b9c4182daa4a170a9d1df9832cc15e60b1b11f18337413d60beb06d987ecc6fe5320b86b985f4244170b89059282acc13660eb306d98312c10161f490ba882f141b7137f3840585ecc78b93bf3854e822cc2fe60aeb1e2e8337417e623e30fd98326a53e70d0d046182f0a43e73743074e4fbce1bde081f058f8bb4a4de717c31d79c2bd44ee52af3865982c6c3fc522f385c482c942fe6084b0fa482f142ea209b89879c2fcc78b920f3848982a6c3f361fd304c949dce2f120e1d06ba85dd414520aec9eb9c36cc13652d73840082a742fca081506d7837bc7d21217386388265414992e738bc4835d42eea0a291e394a9ce583a211c9939c2c9416f2389c9e39c344c1c3a08d30576491ce19aa1f349c39c2bcc1be60cb305d982bac1d16389c9bd9c3004556a08a1059a4aece15be37ed0b968adb27b672f6d05034b6ce144e175b05ad8a8d46a62344898d9c3a741a2608c30fa1893b26d672f33059249ace1b661f1b06094aace164a0af705bc82b8461392cb385928369c1d2e09f705878cccc101d20b38fb0821027e6720d107454bcce19ce0c5f046b8327c18de33338bc2824b42ffa2d338592821a4526525338bfe82c9452670b79048682b8410020a9d131c87f54106a17e51219825a41182093d11e18b48a48670801054e8fb4c1ab22bd305a08322c3f3a0eb305158365257a70b2505bc8243415c20d59131c82a2c3faa083506d9835cc5a453ed384868db4a5da7090d15ee4db4e15c20b250bfe82de4745932d3868687d0c2f853cd3931c87f545a4608349269c2ce458022b5104bd4c34e5aea17469069c3384121a3b8313a94dd4e19221f4893a9ca78c50a60bd51aa98b3944a2a205d1b294d54e164a17f3065982bcc16d6089d05c282334121136539f2a88c4c11393a5386b987dac487132538659836cc2fe61f6b064e822741ada2e809429c2a742fba25e3144985c544626080105c482c94193a089d06da835b414621fd10552839e4195220430fa485fcc3fe60cb3075982bcc14e609090710821043ea21f0f06c789bd251270b251309835e446260c9d044e8e0e42fe60cb305c28a44a46270b6b0fb5832cc1b6617f304f98fd9252270af3061582dac1a120d9506c6832724c27080105c482c9414021f4105a0828c43fa20aa5073c8342415e609f30659836cc18e61f6b044e832a411ea1f5091f1c2a7412260e23049187f8a4bc70b2505c28817253c7080105c482c943faa083511118958c7d46))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x211d044582a2c19660db30bf982a6c3ed624b69e77c2c94166617850bfe88d1c423a088b064582a2c13160cb30759836cc3f6617f3054d828ac3ed608ab19bb8e5be1b2a083494b7c2a7412263a4f07118248c1a460b23054982e7418ba1713185882c9470de0e8506974e1be10020b891a178c4bc735e303d042083a4414620e7305b9832cc176617f304758dd343e9139af840088aac10820b89125787d24439a17f3064e832cc1ce60bab0735828c4429e176c9257c20041712374d05b587dac11d60cb306d982ecc2e1608cb054582dcc14620c3106a0822a42ea20b2910db4c4be5c5e0d511066830c25c5f080105c487d243fe62b350759834841c422c2f863582f32685f0b890fc48c33c4f9e0d6d064e823ac17660b731b6a49f3e10020b891155821044c722ecf064e839b417920a3104b983acc14560d951ca74bb3e11d60bb305b98264414612acf840085ff4182620cb04ac8226c3e420bb30f9587f52619f0801050082e24192221cd05188327412e60dc90be483acc2e96254e9aa7c26c4529d254f8bfc834ba729f175505ea4a53e68ce0d0898a7ced441de5214f84008225412820c4c9b27c200459ce0b889d27c803c421d2a4f84d28893a649f310305754893e164a08a506528fe54768e0a9b04cd832cc1b660d2b04f58923a6f1f099b064e8e5dc11392b8f854d87dac531d238f8575827ac19660db305b58e63e1336298f864e822741712091306f682fb460c9268f854e82cac11560eb30fd9828ac1316269d06ca4923e153a27e7160b825643faa1fbd066e4bc3e10020b6b0fb5832cc1b6608b3057582a2c2e5627e7041a89bdc1ab208c104204843e10022eb718078835c5cee0b6b0fb5823ac19660db305d9822cc2e560b731bcb82102601f3cf704004803e12260e93059282ccc45562a769dfbc2ba44cb92bf78b92834e42e720ad90fd28d20a6bef0b890459826cc19660db307398202c14623f79061849bde10020a8b0b95825643e421fd49e7bce75c108209b312bb88aaa71ef0a9d05b587dac19660db3045985cac4eef3a83041a82c5419b9337785c48244c7f2a24dc96bbc27ac6dba257786d98a73272ef0b891de88244a62ef081d0fa4485de19ba0c9504204b9de17120913065682ab416392a77840082c9412260e93059985e142ffa326b131c8dedc1ae61fd51f35821026f6f08011adb828c4745a0d730460836cc2e5608349adbc20041a820b4106ac8940c106921b7862c8381415312eb7945b8835c4fce0aeb04f5832cc1b660b6b04058266c496f3f951d2983272516f080105c48244c726e0cad055682c743ed608eb06d982ecc2e560b73041a82d0414613937840082c94153a203704d28c9ac4c720e7306b988f9c3faa0cb306d98325411820aeb0545833743f7a0e58901bc200477ae23e705a08230474593bd7840082c941462326b06a082294194a3b4706ac4e75e4dae2057065982bac15363356976bc36441ada0874936bc2e244fce0aeb04f58de7419660db3073982dac13360a311fca8c10a41af0b890489832b4155a09df058e8d42c4fcd3357840082a747f2a326b131c835cc47ce1fd506d987c843eaa0a8b066e824f41cb13a5785c482c9412260c4505228315c15ee0daf06b785dbc77ce2b96902bc20041ce60d2b1bcbc30c41a421fd49dcbc2d5419b92b9798cb8ce5e164a0b33100b85e94661a0aea92cbc5cb4546a0cb494cbc9db41bf53197859289c5c752e349704594da5e19b63a011c734ea5e164a371706ac82564712e0aeb1a4bc32cc1b962ee69c4bc2004153a0cdd064c821041bd20ece9b8bccc5c1649271785928b45c1ab233178545836cc2f962ee6968bc2fa41d9d3517859282ccc2f4a0dcb0be5832cc1b660aeb054587c6c7fce389c950bc24241a120b210ba082102582f0a9d0445834ac702f0d59049e820d2602f0b5104204805e55ea0a9c9ff3c2a747f160e3d060949f9e43ce0a9c9df3c3a141d9d2be784ac8940c3fa923e7854e839cc1ae60cb306d982bac2e56083510f3c2ff41dfa0cdc9773c2ccc2f4936e7877482a443fb13ae7858c8210255cf0d09048482bc41b621f489673c342412120ef115214e39e14b60b5b072d85d6c2e8e0a2719aa4dd9e2f0e0e5b0ba38ad9e10462ca7061148d9e18020e9d0ba38231c1cb6175b052d85e1c2ff60cb5045a85e543f2a09dd076a8290264cf082315808308a78cf375304204b19e13e209089a33cfa742ff12467860085e1c108e32a910a44819e1002095906ac87c641bd208409dd3c2e2c2f160cb30759822cc2fe60ef31d814969e10020ba110d34a69e2e8e3f6d1f534869e1cc208409f53c5d1c118e0e5b0bad85e1c2ff63ca69953c2fc4120922a7857882422794f38d506004b29e14860c4318d94929e197a0cdc9c53c2c9412260bcb0b8d8fdec2f492f27854e82a6c13360cb306d98222c13d632c704ac835643f4e39278b8c8e6d2524f09e906ac4c49e153a091304a987c8c7a153627840082e2416360c9b065987ecc116617f305f987d241a1209091813c3ac456a92027854e8244c11160e8b065982ecc15d60a9b044d8264c182608130f918e71e2ec60cdc94e3c356413d20801054e8356412b20ee90b8c82c644e8d32c784d982a2c13d60d5904f48ad1a498f0801054e8356412b20ee904f4822643e3227479e2583372768f380d05924ad1e153a254b066e48d1e1226234b14f58a91c423a088b0745832cc17660a9b044d8d91e10260c1304518d41a548f080105c482c94153a23fb0bc0834c4166209490440829244a0e24870659831cc15960aeb054d87e6c19ba2ceb06ac825642f7a089906de85c6410261f1b06d9835cc2f9617a5128d85f643fa617ed0fa885f42490f0b25054e8244c11160dcb058d825642f4a08130fa285ef4660f0cdd04f5836cc1336350786b18264a4a0f0a9d04898901c1966088b058d8256410260c130bde82f4c11460cdd04c9827ac1b66099a9203c2a7410d60aeb066e8b3ac12b21fbd0bde82f324ff70ee11c124efee153a) (ReplayFast.packedGroup 6 0x5c110bfe93042b823080f3c08975829823641111a397584596564118592821a4f02359e1367082e24164a0a9d048994784705a08b30559826cc2f660cb30759836cc3f660dcb05b582c6c1d96099b05f58304c10260cdd04b187d8c1326251b06a98254c2f4a0aa90b8e56786402e0beb0fd985ecc705951e1b6709fb8411c208b6bf70c2a741412382d04b0822cc136617b30659836cc3f661773070582c6c13360beb06098204cb9c37761066e5b386705a4ce18489822cc13660cb306d98372c1cd60b6b058d8266c182608130f9182a8c1326400106e985c72eec30a9d048985c6412c60ebd1cca8882c1aa608a306518254c13220a710fe45758610020b89059285c9484c20c790bbc85ddc10d256a1266094b041b662017057e835cc10161f8b05f58832c3f6666618bd9900842e8a1f490ba885f442fb20a911d738316284c30b2504bc95a841b66080b06c587e2c2f963dd126609f484116e5061296095282a0c31725047e8805c15fa0beb106587ecc2f6643a12f5083b944ca2093b0f9d8396c15b617470493993028743080105c482c942e4a0845047b833dc128a0ae9150685e9418b208d904e287c643fb21f490bc882102bd435a210bbb8330cb94246a0ab50c27ac402e32c6a350c5c94998254a1047e8ad342e8e0e5b05bd9bb043f4a0bb8ae50c5c941cca2c01167682ee2a9430b89059282a74122632c7135f8931c7e360db318758272c2f960d6b04cd83374c1820aeb077585e9419660eb3058d8e29c18260993128d82aa4624d7d21854e914844d7e30eb066e9548615d60cb31ca551486402e0afd0575827ac17d6250b0659836cc3f660af307358202c133617b3068482424c1826a8119cb56886a58208fd100b82bac13d60deb05f5832cc1b660bb30fd9839cc17160b4b07358202c13360d4b0bd98f74480420e4523e050086100233972e80826442fa20b51045c8db9c108147c1859285c94a3820e650b998b004184e0d5b047d8371c8b8260c119cb83b1419ee0ae3058251706164a08f704a282ba413462a0d1d8654706164a172537608396c15f65ac0b760c2c942e4a082732608331c11b609fb2d60c2794158a339704a2823daa58332c706d98202c7ba24cc1135f8a71a99830dfd11a595202a9830aa31ce35930664ce0d12a260c5e242e4a1fa5051282b4c19da0ac8a860c328cf68160c185928244c3e8a174504c985db4b6017741864d91d043f660bf2a3a0c8a9c6c4d7b41875196d0613260963066e52d06153a09fd067e83372c6830821070c50d06180208510676824a43f82376cbaa0c5d8c102555418bc4830a41ca145419600979041c4e0ad9046d839eae2830e9d0fe18308c10fa0c0304ee579062e4a0b651269539061226088b0745832cc17660a9b044d8304c10260b630fb18264c3e4620cabe20c2004153a0e6906d383a5c13ee17f705878323c2f1e7f80b420c2a7412260b03064190602c08317bd066e5010610120da8bfc0cf7442fe6080b0605832cc1b660bb30445834ac136609eb13f38356412b24e81066e9080460955d8199d682daadb030b8934c08244aeb030afb04fd8396c11b6082706638840ad3030ded05f68f562e3033ba71dfb5460614660c1d056450606145e294d1dfb8a9ac1ab14e8184008abac1539568185c485ca411520aa93c0085c72d503080105c485ca4604e1f48b140c2bcc11160b1b2c40834241ab20df906095520679fe2926b240c3a7413ba32831bb3562062ee60af31b0e522061d3a0d1306218290c49d9408195a885d1afe0329f31869828cade030b25044582e2c1b960c591dfb87ce42f495b0185c482bac13d60cb306d982dac101631770b8e5740617120b250575827ac19660db306e58202c7ca159018bc48344c1c3a0e29066982bb2c2030c51040c83082fc0326510544578061a260abb0413836a4183a0c52b300c2bac13d60beb0659836cc3f660af3040585ecc76054201840082a741d161f2b04ac835643f7a08c10bea5100612a6171cbc00c2e24164a0913048e839b414da354d0fa45000617120b2504898264c2eda0bd30be485e9267ff0801054e85ff4468e3a7f173f8f3fc1ab20959071e85fa418260b1b044d832cc176608b30f9588baa79ff0b8905928244c11160c8b054583a2c19660eb306d982ecc1536096b0be587dac11360c13040987c8c13260dd305e985c742f4a17c90bb64b9fe153a093d051e8b52a74ff0a9d135f825644b7e287f064c8c4fc19ba388306154a1fe10020a9d115f82104116617b3065987ecc18560b1b05f5836541026204b066e496fe153a0d2b0f95832cc17660aeb044d8fc2c19b926bf84898832c6ed60b13101348afe153a20bf06ac83a2c41960bb30bde8226c102520bf840082a741bd208c10bea87ef419ba0aeb06598246c16360c13040982e8c3e9a3126989fc200414021f211a814b8fe542e08009b1fc200417120b251c0f82e042f020d490feb824dc12020881042482924549e335f1c8f8af7c162a23e716d54af7e47be267d13f348f7e153a28df069585cac11560cb306d987ecc18e60acb057582a6c1ae61f6b04c583374193a089d04ac8c47c2e321f5106184a37e153a08350fea89d7c19660aeb1dcb49d7e1ce60b6b1a31828c266bf0b25054e85e142ffa234716cf8efec193a089d142f834ac3e5608ab1347832cc17661fb3057582a6c1136098b066e8f67c6fd1285f854e820d43faa0d950615828ac19660eb305758322c19ba3d9f8fde825625b3f0a9d194f836cc3ed60c9d1a4f8304c11360bb3074587cac702d3a9f8445834ac491d329f854e82a2c2e563816964fcea441225349f854e8244c147a0953041a85db416560eb304b54dc7e16d6176b0fb5832cc1d660db30575828ac2e5627e71cb74e47e164a0e850bcb4c47e164a09131e81835542fda172b15f38264c1b661719044c85d4c2f9608250bd24e07e10020a9d16f782f942fca0def040f82c7c77df0bd50695832cc15363f95131c4b7be164a296f048787c3c1b1e3eef074287dda7ddf)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x17b30659836cc3f660b1b04cd82fac402e0c13040982a8c11465b40bc64c2a8c19b958c986d8839b41a12314f0fc65432618b20ab906ec82764972217d0b7a4c200417120b25342487edc196e7eb111a393304ad420beb057e836cc3f6620cb06b98202c3f166660baa4c200417120b2504c0836041c220911040b8345c154e0b33047085f441ce60d730659836cc15d661b0b324d49241c1a5c4904708e0b414ee09772b685492616be17b7072f9f12611c26848ae24c200417120e0d38689e1241262795106845e126607a405120785a12699827d20a424c2cb4192d7049861b82e5c3f2e2a0d042b5fe2618021725074e934243e0a1765047282194185a408914cb8ad9caa2217470fa38396c1ab60bbb063d82dec2f0e0edb244482114c9122a3511b383224cd121f350fca85e54148209dd0fa18e50c9de24c89059259a2618020b25074e8335415aa0c3506cc8277414826101066c9ae449de24c899e1682cccc96269b0b244c2c94186e0b33325898dc4e6e148899858992c480a26d313bd8502262f121725068982eb43f5a0bdf051f99dc4ec120e7306b9831dc19660db3042282bac15160caf06178805cef214d09bd0482f7c147e0b25061682cccb21364b1369898dc4c1e20db33fb85842617f60d5b060387c1c1d8e4e09930e835d2ec130b25059982cb480a272b0bd04c30b4e0115a0985ca94ac4f5e20de1151a8296c3eb60e5b046d8376c2e0e0b07072895504191a08ed04a656026546a2366b404c5cc43e620e88b804cc2c4c9624051369898dc4c1e20db333f899ec4db627f70b3f8c5c94bde2737125f885de49de14bf1aa888a8d4a5620cdf32f89b7c4532e5d70b6f8c5c941cca2c012040917c2cbe36e7105c4517c618620a3104a882244c3e20e4316f691502c3e34ef106619fd42fde35771059257bc6186e0b373fb853bc6153a0913058183c0c190678b0bd78c3a741a260b950b9694ac45b662a35052d8336c1cb60adb06fd8201c2e8e0a47059a92d4419aa0c5304ee8310c53e550f18b968aad2c1e3080b1e1c503c6dee20b24bfb8c2c942f0a7850b7b8c7e14e5614f7186fd94f442ff557718bc288f8acee30c3139c8825442e9e0cc32b588ad32e6e30b250bc29f5c2c6e30b1b151c87c6afae323e334d8575c617120b25054e8244c16060f030641830dcf9620cdf0bc2823d456ce1747072d831ecd4e26e71873982dcc19660bb30bf9823acf4e30c9d1fa182272d4e30c31051882544bd620b89059283274113a0ca91c1c85fcc3fe60cb307598372c14e60ed92b98833643e9e1f5133588cf34158a17d90bd253ec691621f48bbd8db6c4f76267b1859293ac414ed7bb184008c474b4a220171939830c4146209593ed8c350412420840b6d8c2c949d620976bad8c3a742e5a0b95059a8c3b419aa3c50b4d8c2c942f0a4c3106d9986c615161f1b3c285fac6402e2346af58c2dac19665cb0a758c2e14e56176b1a7209de42ad63323505fa59ac619861fb9152e8208ab5630b1f25585aac697a20d9ea558d8cc411dd72b1902e89472a563172d10fa8919c4d697cb185ca8965ab96317f328585b2c62e960eb30b8d5d2c61b0a0d2eaa58d2d04ec6164b185758ff7413d578b1ab9887d3ab163089d3858922c65d6a0b24b858cba04171150b185c4828c45ef208010618828c41aa20a91042055cc6164a35f739c8839cc12e60cb3075988bcc2f162eb4b198c2004153a0be50bf28efbada63088b151c82a2aea630a090592940c4121e0def173b82dac3ed60cb306d9822cc13e6172b106b8ed0c130a082ebb18c2004153a54312618820d43faa0db305aa85d54136609eb10bb508c6193a089d0536839b4db014c31840587dac731d5431869597e442e5544318575827ac19660db305b58266cd1215031859292f44bfa20ba51d2b57f46164a2ab304c293742efa317f30505832cc3f660b6b06cd8fe5411394bd1859282de46c7d53d1872d85d6c104e08c73260577462ec20c61042053746aba20ecf10695574610020a9d05f285f941b5e3b8305ea52746164a0979062c5474611160a8b0659836cc2fe60a9b0fb58cddaeda33a83066e55b46116609b30659836cc16d6080b04cd8cddae5a3080105c48222c15160e8b0659836cc176617f30fb5837cc5cee40d130688342412622c64b868c225c10ee5950b068cc2c4113940d1985883272fea30c2707138356c11b6177b073d89a0acea30a9d040987f8c47c60bdd05d152d463eda0a431bb654d462f121725068987e9414ca0e2505128314c15920a4321a0515461b0a0ecebca8cd59443a95951853b825dc154e17b710ea985461ce60b73065982ecc2fe60a9b2d885d94610020a9d0bf2837bc7d297a5185058d93ab4a30e7305b9832cc176617f3054d823ac531d7c5185928321458cd6c5184c887f2298a30d610fd082102a8a31f19058c8209288a30db32b505e146153a20171c4e9ac44102609593028c38f4c081405185798a8e413e55f918659836cc2fe62b8ebbc8c2a741ab20959103382fa483215b9184a285f3ad7230cc305dc52e46b3220b24b9c8c200414620c3105488c05afb23082704938396c15b60afb0f9d8bb72cb230801068c82d4468395991873982dcc19660bb3054d87f2c6fe941918bd9822643f660beb066e53a4613220c31045487d22cd23080119c68ed1c1ab2095906f48eb9ae5230b2504a28ed1c498d42919c868a9caf923080105c4822cc2fe63c66ba48c39cc16e60cb305d982a6c11d62fbcb448c244c193a089d05368e742c1230a9b04cd832cc1b6609eb1d4f53c46196a0c55308855c4612961f4b1d8651c46121a210ebd88c2ef411a95b1184758cddad62309eb0f8d96442e623093b059d87cec1cb6175b056d85d1c108e09271ffe5544616b6225d1a5251446780636dd2c88c805c18256911859287ffc15726611075c58446180208b5135a82b5450016e11860083a74182a0a150f9a598462f8a0d42a308c2c943e8a17830fa95a846164a0a0f160e821a4842162118530882ca8423) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb890592824c4126e0d0905bc9efe2a40b0b2506b38255c485a08e105bc94562980b0b25047082de418b16405840b87f5c165a7004ac02c345c126e4df8a402c2de4ea917005847082c9416f27848a002c244c193a3de9044e5bfe610060dc307618270c3ffa21f2a3fcc2cb4112d7bf98579837cc17e63873065982ecc3f660aeb07458326c402e58d8a6fcc2cb4f09175f9951a83b84704a5510a2fcc24ec16761f3b072d85d6c15b6174704238f6aa83f30b89059282514658e0ae906d983564745a0d73040593a44768d6af9867787d5c3f3e099f207c8327c164a0b33247c8805c15d60cb30739838346daa0a3107488de7291f363d9287c5c3e6185a76b0a87cc3834172223aca07cc3ad41a1a4a7907198b004104e0e5b0ba395a841b660d7304058362c3f160a4b203c823f4402e0aeb05f5832cc3f66088b0bd9925e41c9e08d936ec8b7b292f30b890592900843e4a17450fa485d442fa20a9137645d9e679fe26beab3cda364ee820aeb0609832cc111646d8a53cc2c941bc60b333dec92ee41c8a0ed92b50836cc1ae61f8b3c3c823f480f1787995b385d1c1cb60c7b05bd83364df72407986169fee6a5824cc12a505bee6402e0aeb05f5832cc3f66088b0bd990f6480420e4ea5dcc5c941db256a106d9835cc10160d8b0fc585f2c133667d93d5c9cc4456ce26510ba38331c1cb608db063d82dec13f609e50422978e42f9e1f2f100b8c93cbdb17ab98b9283a7411fa63d9054f978e4fa720ac306218290cc9020a7d3ec882c942e4a091306898314c1da609930fa285e948e72265104f282bec13f60e5b046d892ac198e7e38a39cc34ec2e760d5b046d85dec1cf60c2d066c94b04f1b17d39859285c94b07209e51328824ec3e760e5b056d85f3c2e8e092704a287f0c2f4a0cc33f1cdd7641c9d5e3985c482c942e4a0913042285f3c3e5e094505748a834e52224c7046c827141b8a0c8b132e87f643e92099307598394c1392174b0ffc560e61d3a0efb04fd9d6041ab608db0fb682c9c198e0ad30fe187e8c10fa6480b3ecc2edc49066848bdecc2b14164a56a106d985f2cb72217a4b1ecc38b4468d43d9b5c882464729a49d0b6ecc2e0c77ee17cebaecc2e24164a09130be282f1413261f490529917a417062102b0ecc28b46c9d41d9b3008805ce5b15ed9866c82ba4541a49d1072782464d72146d9854e8356412b20e3d2a9096562e5b30a9d04898a20ccc020813060983a8c19460cdd0bde8258c6c060992bc6cdae441c9d58d9acac82562d1b30a9d04899dd04182608130bb18358c19ba1f2304c982a6c13360d9b0659836cc3f660af304d99e942e6b30801054e835a4da62381cbeacc2a745aee56d11c7b83274113a33fd0659834ac4eed5959854e8304cc0a20812b8acd92c4a9615159840082a741bca0be50bf287f94102a08dd0bb382d5c2fee17af06f782fbc103e0c1f058f85c7c16020a810bce96aa4136e30b13c2c87fd4161a5ab0bc2cc30042e4a7aa905689a664fe3208e5057283b942e661f3316008209c144e2db3072d85d6c2e5a0dfb040383a1c2e8e0b5b04f78a8d4f352346107068290415de1f950f9a83354910226f2b4ccc5c9411fa0a0304018e4042f0e0c47052388d1c1cb608db056d827bc1bf61707056382c1c19b6172d151a8db64108a172f384c9b266172a4c998b9a8300415aa0c8d052082dc41a9a094d0fb68318ae1330aef07068f00c813308e304095fc662e4a5ee90672831942eca17790fbc8313ce3d209ef3cd482e24164a0d13070682bbc9fd22a35380c8294cad9208a3053687d141dda0bed0bc682eac2f561fab065983acc1b6617f3043582f2c2e36090b0bcd87d242f4a1fe30fa9826441d8a0e6305c187f242e5e0ab12a0c8314c11867f00aa0cc209c124e0e5b056d87f6c3e7635813f005c0663ffe72a9065985fac3f060dcf2af482c929fd3095b05ad8356c2eb61f27059d8289c164a1fff29349caa41966177305d585fac3f067e691c65957a6128a0ae93780517a6164a174504c8922c4855217a4b8f4c5cb4a562765120f4c3834b4120aeeaf74c5c9491d208450b978373cc5d209ef0b968d294546a29a715a68a834189d62e984d19e6a4f9d30e0d05779cc4456ce1747072d8209c2e4e526904718abcce55148e9848998ea41c1a0aef1a529cc4456ce2997151a9f2c44ca217470463827bc1cb6175b041385c9c1876234733d4949a4e5520cb305d582c6cbcd2091d3f34831343fc60ab106b182a24132608f1165583a6afcd309a306e7579a61226178d0b8e87e3417c60ded05588264c15120e9b047883acc585d526985c485e242e4a0d13052995b2411460a6d062983bb417da178d046182eac2f560cb3075985fcc2e361f490ff183b241cc60ac90492828cacf530b6b0bb5832cc1d6672a90bd58228ca7530a6d0bc658ea67d2a60f106d9823cc3f567ea905778a65ca1e245a984f79e6a61226423105b5832cce55251a9858995b2417da3844bf54d85446daa52b104f7831b43f1a178d04d1831c2f55373c9047756aa6164a0b3325e49f2a2e5530913054d8d41c5ae542a9845c85f42f9530b2504899a0a41c1a61c9309495ca412120af306598392c10d60a9b1e6c82f341df20d6304c9823141b9e772986518d53aae535129068482bcc1de609f305f9832cc1d660db30fd9821ac1536096b0be587dac1936692906668b5cc3fc60ca306e75a4a62e3a0ecd05b690002a25309b106e7584a617121f490bf987fcc10160cb30759836cc15e60b4b073582dac1636588106358252c12120b253e2883be4c5027bc90b8e83b342eda0be305a28a0b417f1682985c48817480a260f131b8828c41a12090906d9827244e4a08f307389df44f7936d8106668328c3fc54bc9ac6494f22e793090d319854f26171261c90fa485fcc3fe60cb3075982eac16d60c6b24e4888d473aa0d630766527262f1a171d04519b602c3930af1115382fb465b20af2b764c200410820b19286455b2614da08a31dc285c72f5930a9d0489822cc1366) (ReplayFast.packedGroup 6 0xcb306d982dac1636099b0b8e82fb41bda1f4904c982314114659550ff15af56471e2017338a5cf5610160a0b06d987ecc13d66b1122ca8366ca10975d58506967547ba27d591b6e92d02b3ab0a9d0bf98202c19660db30695826cc13d6213d25a09db429dab0b2504349ba52adab0b8905928244c195a0aad06f38275c121e0def04ef820fc583a082f045782ccc3e3a0b6b0fb5832cc1b6608b33dca5a356164a47550f9293a54daaa0b2523aa93a543e4a5a54a7aac24b4ba4977558b968db6472023c6ca3aac2c9412260c2d274a8358cd6220db30be58266c5a197d5585a28264abaab382d3fb85b556402e0aeb06f5832cc17660b4b06a58bb92b2ab0a6d040082a7418560bab05b582e6c8462171d0fa985d342f1a084d0fa0820f4136a0994ad2ac304c1636089b065982ecc1c960aeb074583be4b0aa0a9d066e82fa4185a0bf936588304ab0ab0a9d0bde82ba414b17055860083a743ffe08e9067485e9c1b2e0a8f04c787e3c15ba0c2d26ca5ee56705a7d94adcac2c6c11360cb305d9822cc1d16382d10335f656151609eb100b8819a9b2b30b130ca9da94161a080ea2cac27ac8a297995854d8266c19660db3058d827acf229619585928378c2f0a6a11374ac3834de294e9587518328cad2b0a9d048985d8c660d7a9586368228ce6296a95859282ccc1c1a6294a94ac37b41b996295bf8a82b8459f97c95854e899f4a12a0c13040985d8ca10a0cdd054d82c543fba0cb3055587ed2a12b0913058d8a1f43e357f158fb385d5cde2b56d1278ac2c9416f2382d2c8459c567806451118de8204c16d63cd128425cc561226591504c98358c1bda171d368ac2dac3ed60cb306d982bac8a2b1f1b3c8ac805c10255915854d8266c19660db3058d827acb9ca20173aa05785610020b89059283a0413020d810708824441a220e010780831241c925fa506f182cccc0ca17852832827541c1a0b2504898339c920a0c0d05bc82824e84a172d07738ad9c2e8e0e5b0bc38251c138e6865217292f9416260ded207252f96122676e52af28264c1536099b0659836cc98ca17632e7255796164a08a30fa29ac441b661f8b0fec87e6415d20c130b8d83acc3ee60a2b0bd5885caedcb0a9d04898267413d25ce506d987e2c13360c390fec82d4c132542e5848e829b4e9c95ce5854e827acf1926b10ba72c2a74122640e504c982a6c13360cb306d99319413d654c1358850396153a0e9d0fff83b4c1ac64c650659833cc10960e4b0465838ac10d60aeb100b8204c2e36089b075982ecc2f161feb0745959943f06099d06ee827a411aa09dd052c85f343e860cd5048c85fc43efa0805077155996164a17251180828e418720af9072287c942f320a0514d582ae414ce0c250fd3531963ffe0b8b0bf582c6c10260dfd0fcc91492d0cb17d13f588e20c1ce55065848687d9ac0cb0b252032c5e14ff4b47a5059257e96164a0b330bc29ee943ece090d23d2c2de4fb497ba585929241416f27da507068339c6d2e580915b35f69610625da58739835cc16e60cb306d982ecc15d60a9b0f8d9ac4411d6201728d2d0014102561a592fa98762834b0d1d05b58bc3c196608b324925da96ba4a0b2507528f744954a080b1eb992492954b0b2506d29f102a54b5525271258a96153a1fff045e82d0ab94b084d0fc68368c132974a5854e83734f62209cca252c383411ad78a59e868969ab14b718105175a29610020cd91735922c4108222f312b59ae443e9d6f25908e894345b557725857487f62ae4b0e5b06ad85d1c184e3ffcad92c371413256b25859283a14d789732584cd99492a64b0e550fc882dd2864b6d2506cf5f496133e5d25857097892da4b090d05709aac2ea4b2f7538a055496bba20800b292cfe54986145258fc1830e2f24b2c1d2c92c2b846c7d6925a62882002924b621104005c49618da36d5074883274bb027284af12c2c9416f24710a712c34b4ea617625844583a2c19660bb3045985fcc1be661d8a512c22d4196a0ad5136a588962f121725049d82aec15920a2520205d0962e4a0ce522fc89942884b0e6d0b8e5e0962e4a0ee5113589942904b170d1b4b5c09610020b890bf98212c3e9217510be882a4417b22ef4abe2c37c41d5167c58b92823941dca2db316005af16164a09451b725cf166cba1f8aa9e2c2c94629a094505fc85d2c1d66171b06169fbc2ab8b1725074e8344ca48a0a8307418260c1b060b3f073b98f6415be5d45058699314546a09350bf08378414b60e5b06ed826ec12f608070ba3828643f860b65049c907e41c1a201d04af593162e4a4545132897d1414b60e5b0fed85d1cfe8a08e50fe15fd164fea7244afa2c2c34e48a172504229ee1443ea1fdb041d8396c1ab60d070f8383b1c83f20e0d364c8257aba8b0b250b928244c2ef208cf179394e128a8b1725049d8396c3fb617472722833942eca177913fa8233c541a0eaea722c5c94f48a0ee50fe187fd483f17a458b929c3e41d5e084513fa5c916e1f20eaea922c2a74122639010bc38211c148e0e5b0bad82b6c3fb60b3b066d92e141c46092304bb85f8c4ca22a353dc282c6c113609af065982ecc11660e8b10335ee162f12172504228c00a970b407907069d612a70b094505748a834538e66910be28a40c61197585861698dc4da6236dd2c6c8e272b30b1fff048f830b4a2b171858476829443ee9618586008aad46f6626e5076082b04129a3db305ba59a161d3a0cb5045a85e5449696a8585198c34c10457285840082e2475fa1f490f8e83544461a0b6aa642d96446a01748586e287f4aa90b7491048959216494e0c12a242c25b41ca60bb4ac42d2414960a47f93842c2384cc095085854e8244c1ac6176304c987c8c19b94f05b46c82bac13d60beb0659836cc3f660af32c8252c16164a0b79047094414436a0e0d05af9efe4acf2201704f582fac1b661fb32c82c202c2f6661d8a482c2c94523a4804a882c30b4fc096105854e9430412257e05859282de4b00a75492c845d8161bf631cd106a598161002))))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x441db80e8295c1dee17af04b7942b2e03b6fed04568375c1a1e0bef285657fb63ed6378eb7f6d79b4d7da082f23f699fb67de608eea3f6d6fb4f24a1ff6adf6d96b4a1596bed84ea82e2412260dcf3976832b4135a090f173b82dac2ed61f6b368a832cc1d660db3057583aac15161f1b35888805cedda087704708b074f0a176ed854e85d8c5e16298b0fee828f482da0bb5062f5cbb610020b890489955b41702093106988240411025e2d075a9c214112e416d056b96454c1da48ad0f8d583b6e6ea201706fe82bf415d60eeb2218832cc1d660c2b05d596db612560c6b04ca82354d2da656cb1b6c2004153a7c751e0194744c2a21769357a555b63eee50acb2b6c244c3fc60a4d2cb6c358c6681696d84898228c17c6099306f685f3282db170d1f36943c2bcdb0801054e954b4975a0be50bf287f94102a08dd04ab8fbcc11de6fad05778f00c637a0b6b0bb587dac19660eb306d982a6c1d560b2505bc94564d99a68cd05a28304c3fc61f9927a65beb6164a170d1f3682de4a2b208e104db943c4e59a09eea5d6c2004153a4b2d2cd6996b4a15a0d010fce87fdc583a0ae11e77596b6164a175705bc96492b35b170d1f3695ab4c35a58752856586b610020a9d04b4835a43e6e08e1396893012ad5b0801054e943c4a95a09690bb482a5c1c1e73252118836cc16d61f4b0f8d832cc15366774aa56c244ca15a0ad72c8a8268cd62248ad86d987dac7f8550ad859282de48f1a4f150459826cc2f660cb306d987ecc16d6099b05f58805ca2994b2db196978b4fc9a4f14b196c2004153a096906b482da42ed20a972da6554b6153a090f06f78b9dcda2a0b6b0fb5832cc1b660aeb358883a8c738d5e2dbe3a8235adc5b080105c4826041b020e11048885d24ff495a2d872d85d6c104e08c7160083434c981422db71a8257af85b7e4d3616570b6a69a6c2d8592835e4e85b692538ac550b6164a1f853da6510b618020e9d052d8336c6e560e5b056d8390c188609bb0fdd837ec2e8e0a4704ee8208c1afa097d05ac98d043e694bcd8721835d2e79b080706038396c1ab60e070bc3821ec17f63d54bae6c318c169955cd874e8387414b60cdb072d82b6c3f760dfb04038321c148e1f590bac9eb3413ba177d0f9a822d4172a1f2cbd66c3a741886173d06ba52b363e8609f4b966c244c84620b6b065982a6ca3526ccd84898264c1ac63e90aa66c5cb4899964cdbe3a8297a899b170d155a82e54c21168cda2428244a919b0da11f4a5c336164a0d8506e75833664ba4824a066c2c94134609450ff193d3611c65710bba6c244c1826081306518a9b2f69b534d295256d36181e6b4d9e0198544a3a268f4a9a6c22cc136617b30659836cc3f660b6b058d8266c17d64b4128a65e53612261fff061c87f6416a61f82a8a6d46941825614d840993a5418257e4d8459826cc19660db305b58202c731d664d859282a7412260b5d05818320c1b3e0b330496835e4d56269250459826cc19660db305c582dac101658b0ac26c2c942e1a0b790b929901414ee0c2d21c682394108a0aaf2dc6823f48132478d858d898b4c6e15b8d9f368da5cf9620cdf39468e0b4ff11438dbcc68f9b4aa22668d3e588337ccbe2728d1c169b7c2f31b08fd1c8089feca31a6235066f54636100265f139468e0b4da620c31051882564fb620d58b346cf9b46d2e7cb1066f9ca34705a7a08b946c2e24116609b30659836cc16d6080b3d3853236164a1725388687c142eca08e50706821a4d21a0b793202829dc108a0aaf061682c349a1a0cdf06368327416d6176b04758e1d419660eb305d9822cc1d560b731c169c49410e94d0d8b969d2d411c60813047e924d4b21b760527885a4361b3e092d36925c436164a0869061697832821b2a3513fd8fe92bc1b0b89059285c942f0a740d063c85de43e9e0e0d1cba95cc42ea2382d0459826cc19660db305c58202c9f61740da19298fd411fa39010bc38211c148e0e5b0bad82b6c3fb60b3b066d8b0741c1a57f5151a99fd2afeb47f533fad901414ed47f593289d2d4102608e305579ee142e5a65f4b1fac3834c80a0a77249a82c9416f20b0d2958997d619be0c6d1d6883274152a65f105b585dac70ea0cb30759822cc2fe60eab1c168bb5ce50966f586098268c145d7af587069f1d2b5eb0d8504175abd610020a9d0fff839a412d20d6905b48269c174e0997077b82fdc1a1e088f074782e3cd1eb31bd2e1a9cc942ed60db3075987d2c2f16637529ba9ddd6ceea1f76abbacab9c1711677585928244c13461fe305fc8358cfaa973759b238244aa6eb4d75059258dd6164a0e0f313a87cdceaea4d7586c287ddaeaeb4175059285c9418f2177905bb82e443fb208310f9285d446b754175a93a823f42ffa1ff70b968b07454e60da1058699f14534e0c2305c182e4418715275960e82962c4eb0b250fc293012f8eb6875284a899f4623a4635100b8304c10264e950bcb561d6e10a0896b43ac200417120b2507088244480c94075840082e2413aa43b507088244416220b490ba48345c164a267d2a4292d04f92a0aa5041850ed617120b25048985e142ffa49b50622829142ede0ae1059282de46a2d49b5840082c94153a09133e5a8388c126e0b9d062e88f8c1636089b065982ecc11661f2b2492820d42e2a084104bc8ab3af96b629504eb912d45ced4cb5a2a882c92e96b0b89058d8c94c3e3544b585b5832cc11660aeb24928f7f2e16b09150f9a542d668060912b05ad07644bea08b304d985ecc19660db30fd982c6c13360beb100b994d2d66b091304058282c1b661fb322ca9ac44b9ca0d9b1c01534d6148e3900ba9ac2834f26a75d4b29ac204cc20a0c12bc9ac2c943f5256d12a92524d67f4a2a34b89ac31b4f52a73153588836cc2f364610b71ac2c942f0a76358616918d2ac6b081328428304a8c6b0e0d39ea8f744d7a96a35848993a541946799504c9588d62e5a36d8a11adcf54f06a2016ae1ac2a6c1b360cb30fd982dac14163dd118de5e0d617120b25048982bac13d6) (ReplayFast.packedGroup 6 0xcbb06038261c1c8e0ec70593827ec984617950fca830d413ba0a410fa18aa44a606086504b2832243e120e7505319140a98470c01074e98f0c19aa0ad504ee8290418865c03067a83bd4df8650830b979f9a4f9d16fc38b928219412ca08450f849840a8f8748cd35e18c47497856bc38486823ba97874a43151a94f0ea40a09b6b1e1dc334cfda6dc31f3687cd2db870b25047e8e404dff217870fc38211c44d60b79072d8356c2eb6515906fd87c9c144e08e10b9a826dc2e5a09ef29349caa419660b1b3f348304ae5870c01074e9f90c182a0a15070a87fbcc9854cc38489827b4b22a21e0b261c2c9411ea614304ea9830c1b6e1f85305a82f3ac1870b2532a19bd0c2f0a6342b7a1c5c943e662c0104138396c1bf60807074387cd42e6a09c30b9689dcac6870b252aa1823f4c8860b7935ce8e0b4a2855543a7b89b842ca870b2506d082de4f13a178535ce9a10ca2876ebd05e75850e19de090d3e165f90e623a4e42af21d290c546a5fdca721d890cc8057643bd649acd49e05664385c48244cad0217d3221287d2294870cdb306682b6c9a696243bc4e9eb24d66a4b5d048683034e0857443858d9e294ee816443bd649110e164a0b791c1698f62d0876b3525ae9c10eb22a0b2505bc8e0b4c7b27eb1057e837f4846a0aeb07759b60c123a0a6d065983accad2a0b1b0495831ac3fc608d528ae5b60e17120b2505bc8e0b4c7b27eb1211a83bac123a0e6d075987d2468da0d0b2b4095f12bd070c010b9285ccc3e662c0104138309c1cb60d5b040383a1c2e8e090705c38351cf1060cd50fa18cb4c3e6a0e750fca94c0c14817883874e827749102179538ae85f0aa107535131128853410a21f74af81c33441d3217b8a781c97d445163c5d0579832cc15d60a9b100b942d45516250aa981c30042f120d13070e9ebf41bea0aa104d487df418660a1ca281c5e2414ea09750569824a4159208d12f005840e18021789074e8344c3e6a0ad5066a8290413c609dd06219700c1dea0af5067a836a4d50a0ac921a08314ab8070c010bba8b9cc1b821f3caa01c25d448e564038bc485c941a26527d06d682eb42f5a1fad0ff385f5c11920d93046f9f494172a677d07019c3f4a99a65fd29fe9573411ca442ca9fed0ff41cb649fca1fec2f6c100e17070563835d4a64a0c432a6e597f699fa49fd072d8201c979a5afca4fec5c941d3a0e070bc39ebf413ba0c4306ba8301ce79a0d5b047287d1cd6b97afd866a92b32b5fb0c0106ed8201c2e0e0ac706ba82dd418860e5104e09d73299fb1725052d8336cab9a0e5b056d823942e8e0a4735ae5c3f6772a1fe105f08296c1cb60ddb0403835d416ea0e43072859df68cfa7e7d06d092df42fc25a7ca5bec3004164a0b7920be9e5f41aea0b75072182b041ca2684906ed8c17418ed797d84038301c1cb60d5b052d82fec546a6184a0bec23f4ff717e7dbd3e8e4042f0e0e5b3b3ec201c2e0e0ac72704519f62e5a5a7cbd3ed5334b4fb64dd063b5a9f6121a5c2ca53ec381cae4a0906a93ec2e64e07a7c7ca13edae74b1397c7d85928f9b4b0fa787d2e9282de4877a49bd357c5e1f6ba4a08e6ac3ec2754c19a64dd060085e242e4a0e9d3ede85c443e2209e7075382e542e5a0b353e0e83354eb6209dd0b9987ccc188625eca1dec3034f1397dbd8592823d4f83a69bd076b94b741b420b7935ce9baf43f2d69bdb8de926f6d73a382cb8dec2c94ae7a7cb105bc9ae74156e6ebda41e99af4ecf22a9d2c5e59af610022017057e82bac1dd60deb309e832cc1d660bb3058d824ac18d60dab0ff1823543e1a6a350b9094a52b17b0801054e9d9e412b2614d06ac82c6c1bd20cb3042082bac19320cdcab9ec200418020b25054e83a743f6e0b79151a9ae74947a1f3504aa82b5419aa0a4104ee839041bba08410fe7920f4c27a2017066e9d9e44259613d857583bac1bd60cb3075982ecc16360c6b06d587f8c3e1a6a3506f683b32947b0801060087e5414820a21042093304e53a0ee92b5082a441b660d8b0fc58206c11b2794ca41ec238cd1a9703d847e82c9416f26b9d1c169fee2bfbb416d1c808200c2f0e0c4705238396c11b60adb06fd85c1c158e0b07066d97c7287bb0b253c4e98774a3ba4ed505bc9ae74705a71dd326e85edc2e5a67c52c865c77611fa4b84a8eec38346d6561dd87068217a83bb0b89048983114148a0e67057b95b76996a66dd859282de4476a33971a8b898b41b9572dd8506901d2a5bb50f1326e8325a85bb08e31a808c7d48b296cdd9b8f8a17c61a2514caa6ec5dc4eb9964ddb9ea90374402e0aeb05f5832cc3f660af30bd99869281bb5f5d12fa93c12bebb08b304d985ecc19660db30fd982c6c13360beb2b1a5ad76ea4a0e9ca5aec2dac3ed60cb306d982bac15361f1b2e728805ca169755d859283834121a0c0d30ae85d3c2f0a495db5ce9ca72e2bb3af30f9a54576131a0eccb0aec2c942f0a6b9d1c169ee74acba729d0567559761712091337ce96e74d66a7eb131ec82bac1dd609eb06fe832cc1d660db305b58342c1436085b04cd9ca74c54a7835048e839b414da1f492b4a8264cad021fd2b7cedfee4e53a6849047e832dc172e52b0bdcedca741c9d5b9db94e8353ad73b08b304d985ecc19660db30fd982c6c13360beb100b958d2eb3b0b25054e8213c2f0a0e0d394e822cc136617b30659836cc3f661773070582c6c13360beb100b9fee499c20c1304098238412c25ce0b94ece0b4ff724cc12b508805c15fa20cb06d9835cc10161f8b0525925e2f13b311d285656276924a33feb44edcc9484620db305b587c6c19660a9b39ba57c76172a172d264c53c7618020e9d3716934741cd21f690474833a42f4e0e9706cb837dc2fee0b0f0b8782b749b294d1d860083a74cc3a0de5060a828541aae0bf70fd785fbc3fde7e1d3e3a83bbafc3b0d0d2b0e87cd41bf65a2d0bfd55876b85a0ceeb30ed2874194e0ba70bb385f9ca1594a1da20e838c4132e0b5705eb942b2f83b178704238396c2eb6174705138b00456cd)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb790706830341ba20bd106079fb8c2ef20b773e25832cc171617eb3ca65f12e10960c1b34885b12e17120b250b929a274c6da4231047e8216416d6176b220e832cc1d6617790bf98212c2f161feb05bb9e53413220ed10fa482f1415716b8b854e8244c3ffe0de327d9835741a060b0307818220c19060817050b830dc191e0b6f050f82f7c127e4c8d072f82e64d5160c7905178a53477ee178b0fc583acc1b66171b20665aa2e164a4f7332458368490e60a7705bc96292b917172506898389418a60a4322605922e864a0b252c269290c2e1a0b792d85829dc11c2228b37d98f9b4f83a7be3070e87cb4bd060a871e7a8ad9ab61778252685823f4145e09a3060982c6c196608b31c169a1029a173e6d3e0e9cc44bd064a7d15b385d1c3e8e08c706638396c1ab6175b046d831ec16f60d8704a38209c2fb60cbb06dd835ec180e09870723830ec13f60a2f060083a7413465bf3103596404f7e60cb304598e0b495e60a41072087e543e6a0cd504ee8310cb8061f75077a833d41122508318165efce17163bf6adf9c30041d3a0ac520f98290415aa4af30f9a8e0b41ba2179505598277414320eb30fa194c0ca8060c4b073a9b98c13721f4ea0f9c20041c82535105578238c3fc60b1b0659822cc1196084112b58ca9a95e70c010bc482c941d3a0c41056a87cd47dc2179505448277414321f710fa194c0c1d920c29073a9b98c3e9e094514a69bc04dee70cb3117953dce18020b250b9283a743eca08e50432901cc14ee08450557828bc1346487321929290c2e1a226b05bc9a1cc11fa299715b39f074f7c617470fa38238c1cb60d5b0ff182aec16f609c70413832ec180e0987072382c6c11366fc3065982ecc2f2a1f9504598212c1d1609dd05208e0b4990a1f431ca187d3ad0e75b950609521cec0e6664d04868367ac0e74a43151a501ce164a0b79047096292df6708fd337a53eceb7660a090fff9eecca40a091ebdd9d2414ec855bb3840082e243ffe4a9306c0828441c22091106888229c1b4e096705b382f9c182e0917070083c0418920e4905539fe942e4a1ff53d499c8cc2eca08e504328211414ce0c6725ae8268ca7266b1106d9835cc3f160a4b0be58206c1c36099b0bcd8316c6a021fa704898238c3fc60b1b044d832cc176608cb057583a2c402e4b33398a8264c123a0b25060682de4f0a54b33859283a7412260d1305898294c14da321d266185c7417060eed066187f0c2e8e08c7072d85d6c138e08270b9385fec18a60a3304f1824341c1a0b79063e82df43ece17d1385a9254ae467172504899419413aa53d3063c85de43f4e0e0d06069a194b22a42dd281982c4c14da76e52af2540ce164a0913398a8264c123a0d630be29319419660cf30715821ac41e617f104a1823542f9953d385928244c1c1a0c0d3a698339c154608a3252195a548b2a799505bc9cc541b66099304c682474149617cb070d8316c95a60cb3058d9cdd411fa7c1d2f0a8f9b4bd054ad386798232c1c56086b05759d294402e17f1135f9e14ae9a70b25048983834181a4b5d2c8a9ac4416f20db3343287e2c149617cb040d8386c18b6539324a995e4c12260993398a8358c1bda0e8d0ff182c6c11360cb305d9833cc11960e2b043582bac1d1674a5100b9e14c2fe14953859282a7412261fff35c991e4c3fc60b1b044d832cc17660cf30465838ac10d60aeb07458805cef26099306f69e14c2fe217cd046a826f4133a1fd30fc1891d2f0a70b25054e87ffc6a020dc50bd287f4c16860dbd052c9f04c13f20a04bbc9c244caf270b13053692f928f27091306b185d3443c16b9384899364cb2da178ca9c9c2eac2f560cb3075982bac2e365910a6c9c2c94153a09130ff182c6c2e360cb30759833cc1c56086b0bd585e3414da091d04c99b334e94a08d504de9d2142fe17a9386d082c9416f26864a549c2004153a1fff312182f94102a17f70bd78307c123e0b010bce9344c8b521ff504719f9a43ffe551306098383415de7ee3063c9456417a21f993e89832cc2ee60b8b05d585fac2f1a38cb053687e0c46017d138bf982a6c88260dcea689df9a43fc65513858d85c6c19660eb3395485eaca7514913854e82dac3ed60cb306d982bac3e366484b709c7ebc1dde0d0d3f715584ee53a0a4eb309dd574f1394613851182c5c171e171f069f9884ce26a175eb109c3ad484276a7d25f15f04e164a091307258232c15360af92d928281288270b890592825141af2571106d98242c161617cb0fb597fb42f4a66432b408e7543e92087136285ef8e944a0c00adf1d43c42e5a38b4a5f1c2c94f13a43bd05bc9e78cd73a20171c1682bac196673d505b59c10c83c579e3859297494877a0b7935ce9110c705a41e3b75e82cbafdc70801059282a748b461f8104b4835a416d2176905d38265c17ee0d0f0640839742f0a7ce385929368c13aa4a432a319b58c11fa0b79052c8222c15160e8b0659836cc17660e2b04d582a6c3ed60df3044d9453418260813060682354a6c65e4339ba8383aa6c709130f9b82384121223473ed15b58e9e3a0c0d160e9098c3e6e5e4307079998c54e60bd1059287ddc1346094535929cf14ee496e63866897c0c1d322bf7066c5998e11160c8b0745832cc1d660bb3054d85d2c11367774a131c2e24164a4c0504708222c80c60e8aaa31c2e24164a0da1151a8a9cc3e6e61ad044583a2c181a4063865982ecc2fe60e2b04d582a6c1be608d521d182a343e1a22a7366687d24118a77290fbb50e8eaeea0e0ebed1c7c34d99a0ccd22005368e3fee090d160e82b84e6b145a3840082a74e5860de505f285f94102a176705ab82fbc8f8670cd33f69290ca78678252b91823f472026ff90bc387e1c108e226b072d8356c2eb61fdb0f938289ce14663c3051a9ee142e5e5fdd2f91827bae1470b95071a827bcf70a172f2f91c238ca4d20813139e8fa42ae470c010b9283a749e3a3e6d20b6827bce6227c1d253e97a0ccd0a2b670ba387d1c198e0e5b06ad8236c15760d8704a38271c104e) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1f8b05259b5ec185a52c0a6fdc2c94153a091305998357416ba0b0307818220c19060e93040b87f5c991a0e5f377dc5c34b4114efb854e9ebec16ba08170feb9e2eaf5f73959397d8379c107e691ab97dc20041bc6637b327d826041b020d17308d9d3ee19ce54fb8616943aac9f70801054e9e66c3f02096906b482da42ed20d8f064083974164a1785058682c941bc60b332dbd830b4f9c55b7b860783834164a0b3306169ad32c6f7080105c085e04126e4cbab6bdc2c9416662017057582fac19661fb3044585ecc92f1497b859282ccc2f4a17453812505ee10020b890b9287ffca3560e31065383a5c14ae0d5706eb820dc1c6e0d3704808212415ae7ebb063c8339415ca1765067c87de4185a57babc3dc383417220a9d16d5839cc1ae60cb306d982bac151620171f168e49c12b157bb859282ccce10a089728758235cbb761ff5048685d5c2e5a51bb2d04576ee164a0b3320dd85d5c2e1a172d28dd96f8c1b425da5051882244f5e151bb9c8089fec6db141bb8bfe99aeafd777cbb295d9aa542eae76bb8bfe82434cd770b2528d582ccc16f20ae116cf98244d9b952bb859282ccce10a4cbabe5dc24b4165a1757265dc225c185a44bb28758235a89770de3308d5e2ee164a0a9d04898378c1666799b04ae8357416060f0304418320c1d260b6f06ce821743e26089326468397c172a170d2521821a4bc860b25053b82cb43f0a46db060696b6c1b420b79040082c94a3560b333a219d894c7b65fdb261d832cc116617f307159876411aa0ef304f9834841d660db304b5835cc3ed648b10bb68a2aa98770b2528d582ccc15e60e6b05b58246c12120d09056682334cea2171d04d885db2bfb751ab2bed832cc185673daabedd46ac116617f330ec83bcc1d660a2b39edc3a54abb60a2eb1edc2e2c2f160cb30759822cc2fe60ef330ec5576e100251ab2b6d8280417620de9068482bcc1de60cb30759826ac10e61f0d066098724f92156db84009e36c171146db859282cccc8095adb84008300417120b2538ad8f9b43e6a0955056a8290416f208e107209d894145e78dbbfad832cc15e60909068488a9c1de209b115005fd6e10020b890592946ac166608b30bf98392c159609ab043582104c3b21f0d0778827ccc3920bcd1e6c836cc3e920ef90be5835146a9e17a505f19514412b1715b860082c94166608fd1c808200cdff217870fc38211c188e2c1d1135823841cb60d5b0bad8236c17b608070b838349c2ef61f27053d8289c160e0c8d3a219d8941826081304ac85c8c1cc608e3048c82abcb9166d9b05a682ac41a120af30779832cc1d6608b30bc59a2941c8671850bb8827046ed96d9b8bc48344c3eda08ed06298c6cca301799b859293c6c2f5e0def058f9426c72b26e9b04db87e14a4096e9b85928378c1666172d354d83ad42e1a0c2d22d15aa6e164a0b3305778c4741c1a5c9b06169bfb2b9370b250b9282ccc11fa39011b6c821141b9e172f06168f00cb86a774ca84dc2c941b420869188e82c9416f25984a78dc2e24164a091305999286c195a0aad04b7820fc72b2691b059685c7416d61f6b0659836cc11660aeb054587c6c164a0b3325955a46e1bc608770b969046cc237170d2f215046e623a410d330d82c9416663a5d061691072cc3717251c808db64108a3a5d2b6a5286e164a0a9d04899bbac1c4609230fb79206c16be0869188e83834185a0b2505999d2d447c5481b85928378c16660b950b869290c10d269eb047e8380c1006178505bc85f8c1636089b064d832cc17661fb3045983a2c17e6382d06ac82564b3d609770b96957141a5d59eb85968b8fad3d70b2505998f9b44b2e0c2d04bb87e14e88623e2b775de3ac1d6a170d059285e1472b20b25267582de4185a0b2528d582ccc877a6b9d1c169baf4139d4ceb8592946ac1bc60b3306169900af1d70b0d2475563ae164a0b333c4e523ae72b20c2d2075543ae164a0b333d7a503ae164a0b330bc291dac9daa0b250599962142f6d476b859282ccc9daa0b2528d582ccc14de75f921ee50dae2f120b250689946ac115a0dad0bd687eb410a60be70ff38375c2fae0d0f0b87839bc17de1fef05ef85f7c147e0e3f06c98237c10d27fab063b82c941666406b0b969b1ac3fea170d061699332d8d70de3383582e5490d60e5b052d85e1c546a39012266521ae1bc6767cb835c2c9416666e35052f501ae9eaa099ebfd5c2c941bc60b33059687e14e7567dab04cf950b4ea6a1ff539618297ae7570b250599831e487574ed53e245f6ae164a0b332ad58297c1c1a64ccaad5c2c94a3560de3059983ad42e1a6402a4d5c3004d0121788a8d5c2a34105a0b25059982e24164a0913315583114148a0e67062b82bdc1b5e0d6f0bb7821a4adb962ab85c48244ce6560cad055683ab4121e0def04ef820fc164a08690b8e85dac3ed60eb306d985eac3e36082f059282a741b0a09a30ff185e34182617dd24895acae121a41a4a595cb074baa9732b988e90caaa6570d85049758cae1d6a7ee2a195c2c9410d2080105c4900ac170217810498834c416621fd7049b824041102682b225283ad4121a0c0d2c8a9f0ace6ea0b1b0b8d832cc1d660e2b0435828ac2f5674a5048e97294e6297c2b857e8805c1bfa0aeb0775832cc1d660c2b05d582c6cb6d9682ba5ae83274113a0a6d2c8a8b27a80570a9d04899184cd996175d0fae8388c12460d2305918324c1a2e0b9d062e88f8c1636171b0f8d832cc1d660db3045985fcc1c56086b0fb9828ac2f5641cb1c1682c9416f260f0a0e5ce0b477e60e0d040082434181a5acb050082654a78a38caad65c200417120841046a83b34123a0bed042687ec43e916ccb840082a743ffe6b8b0fc0839a412d20d6905b48269c174e0997077b82fdc3e1e088f074787e741cba0de33da559d2e3fea5e4b25a55ed2ec296514b0ffa92d2e164a172505bc83834181a2a7306079fb8c11160c8b0bbc832cc1d660b773e2585e2c3fd609d13ca65452e85227324b0a5c3684d8961ff52f25c2c942e4a) (ReplayFast.packedGroup 5 0xc2d354a8327a92cf0b2528d582cccce4e7227042f830b4c3ba7c74a733c2c942e4a51ab059999c9c1d6a6c6704ea9c89c2f0a0b790616956acd73a17792dce5b19e2e4a7fa7063c85de4164a178528338393cd0cf0c2d2433c2c941666495ca833c2c941666092d213e5fe9e164a1785059282ccc8f4e1ff50616942b28f4f0b2506f182ccc185a632aa5d3c30042f1251ab0b9887cc411620cb1051b85cdc1dae0b250b9299c9c2f0a0b7927aa87d5c2e5a7f27075a85c34172a48a70672831942eca177924d587f6c10760a3b072d8356c11b61f7b0bc387c1c3ff6390106a6943c42e460da1382487e5c100a0d05048c8d232914f0b2528d582cccce4e0c2d293e5fc9e164a0b33371a8335a9e4f6727045b9651c176d6727874e87ffc1bca0edd05b38355c17ee0baf0bf78287c1c3e0d1f0f8f8227c72b20b250b929189c18f217790bc29789c1d6a0c2d059282cccd73a5612af13c2c9416666e3507775d89e164a0b33059690eaa8c4f0b2506f182ccc185a4ed537095c89e17120b2504899009c188a0a4507338315c15ee0daf06b785dbc996a086906169409a904f0b25059990772a04f0b25059999b72804f0b250b9282a7412260b3324c393b1c12ba0d5d05ae82c0c1e060883064183a4c102e1fd706ce87c4c11260a7726469e2ec3f520b2d0fc2831e42ef21f4f04709dd04c7b676252fed930ec91626f72a763c2e24164a091305999e31c195a0aad06f38275c121e0def041f821dc685a799b0fd487e1418f2171d0fb58238488a178c7859285c94153a0b332ca385d743eba0d17049b825dcf3361fa9059687e1418f2177911f18333c16361f1b064d8238419660db30fd9822cc2fe60d730be582fcc92f60909354083422b28f0801059296e1cdc8e66470bc08225c3f521f8520bd5b91e164a0aa70fd487e14920966478b929e66c18f217650bbc8c47472b253c3061682c94166666493dc39984c1d6a0da133c38805c15d60eeb04f5832cc1d660db3073982e2c1896080b3bc39b5ec196d7787859282cccc9b96787859282cccff717b878ffa963aab70f0801059282a7412d20d6905b48269c152e1f9d072e87cdc585a1fa90fc282c941bc60b3333a5986b2930f0b250b92828242e5a4efb063c8339415ca1765067c87de42ef251bb26fd9f21c10d21785377d8303cde4a0da111365f21e17120b25048982cccb60e0cad05568379c13ae0def041f82d3c10d217852b8396f8c1b4256a106d987dac185a171cab83c317cf0f60da105869dd52b60f080105c482c94bc0e0d810708824441a2e08690bc29d3ec164a0b332df1836842fa20e7306b9832cc1b660aeb054587c6c185a7850af03c2c94153a42070bae824dc10d2178535039bbec16bd6a07859282ccc1c1a0c2d23c688f8a840f0801054e9c01c17ca17e5040a82c3483d20b2528d582ccc185a48cd14ac5c01e164a7ffb043485e1482f57ffb91368368472b20b0d059285e14164a0b332d049d8d4129e56a106d9835cc1016)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0xb33075a82de4877a6b9d1c1682c943ffe51ab05999baf4125d6697868990dac952e1f93070b90c5a952f5d25059285c9416666727284b9e25c1cae086f377582de4a15a17793ace5e25ea35641e73bc387edc192e4f26a84bc5e242e4a672706648239cf62e0eb52ad5831e42ef2486704335ec5e164a0b33276a82b9a962f0b2505999cb72a62f0b2505999a9f2862f41e70592835e4ea2d6d178fff85e9caa2d7517a40b9f85aaa2f0df70b879d79c131d7917868987ffc172617930f8b87cfc83ce778706bb5f85ec82e6617049682cb490924f2714da5985e164a51ab059999c9c9dce50eb2e0b949f4ab561ff5380282edab82f51ab33938327c19ae7227042f5905e1cee0b2d059282cccc16a0e2ea40bc5c9418f217650bbc8c4749fce77e73b13839da9fcf762706bb5df9ecfce54fb23f359f9eec4e0c96a3f3c30b4164a0b33339393b9ca15a1ff53aae83684dbce78c733ec5b79e164a0b3337a45d79e18020e9d0fb4823a419d20d97054787e3c15ba08b705969365283cf0c01074e91b9c3ed27054a773c2c941666090d29a69d0b28dcf4ba73e7390b9c1d6a0b25059985e14185a4212a173d53ec2ebd7ce7874e8344ccace0a8339b39139ca9f6095ea273c3ad4c1ce0b9f049682c941666090d3c4e5839e164a51ab059999c9c13aa2bb3047e85e14185a5f5d05bc90ef4705a6ebd07175cd9e164a1725063c85de4119e17853ab383ad4d0cd7567859282ccc84596567a73393d5492ce) (ReplayFast.packedGroup 3 0x6456b16bc244ca356436b2fab8340c1d260817050b87f5c186e0c8f05b7834fc19be4b9706cf82c9410d2090d332657d5e122651ab28ab8288c15260d170b8b824dc166e178f0fb782cfc1dbe4b970bcf82c941666715711f182c6c196617f31ee892c5c164a51ab0599894cae2af74b105925455e17120b250489946ace8ae0cad05568379c2fce09d705eb82c3c12de0ddf061f87d7c972e0e9f2d7a93d54164a0b3306d29acaae8af0b250bc29915e72b2080105c487ffca356417b29cb82844114e0da704b382f9c182e0917058b8380418920ee725cb87d9c962e76baa5cbd9c9c13aa4026a9cbc7ffcf22e55970bd3837dc2e1e098f20f39b45aab2f6697298b87ffcd32e50eb06af5a65e164a)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xda51ee88ea7414b14437840082a743ffe51ab2f6b82f942fca0d670bb38255c16ae17f706d785ebc1bde0bef040f8307c123e0b1f0b8f827bc972e08ef059285e142ffa090d059282ccc1baa0d2b0b9587cac19660db305d985fcc15361f6b044d8f744a2995ed7a36b8315c1ade176f0592821a4904d46d7859287ffcc5ae173f0fef824fca656) (ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x96906b48269c174e0a9704cb82bdc1dee090f068787c3c111e0e8f06c782e3c1c1e4b970ffb935d42ffa090d261b9f0dca3a25274be1bc2c94a3560b331699530de164a) (ReplayFast.packedGroup 0 0xc2d040082c94153a1fff28d5910dc1cd2))))))

private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check : (ReplayFast.runProg 8 (ReplayFast.evenMask 8) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = neg 8 ||| neg 20 ||| neg 22 ||| neg 43 ||| neg 48 ||| neg 60 ||| pos 90 ||| neg 103 ||| pos 107 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 8 ||| neg 20 ||| neg 22 ||| neg 43 ||| neg 48 ||| neg 60 ||| pos 90 ||| neg 103 ||| pos 107) :=
  ReplayFast.finish_target 8 8 (ReplayFast.good4_fromStore2 (Replay.init h0)) pr check

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (neg 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  C5SharedInput.rootMap_claims (Replay.init (Packed32Bank.Shared0.bankLink m sz extraU0 extraU1)) _

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 8 ||| neg 20 ||| neg 22 ||| neg 43 ||| neg 48 ||| neg 60 ||| pos 90 ||| neg 103 ||| pos 107)) (b8 : f 8 = true) (b20 : f 20 = true) (b22 : f 22 = true) (b43 : f 43 = true) (b48 : f 48 = true) (b60 : f 60 = true) (b90 : f 90 = false) (b103 : f 103 = true) (b107 : f 107 = false) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [17, 41, 45, 87, 97, 121, 180, 207, 214] := by
    by_contra hno
    have : (neg 8 ||| neg 20 ||| neg 22 ||| neg 43 ||| neg 48 ||| neg 60 ||| pos 90 ||| neg 103 ||| pos 107).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 17 : Nat) ||| 2 ^ 41 ||| 2 ^ 45 ||| 2 ^ 87 ||| 2 ^ 97 ||| 2 ^ 121 ||| 2 ^ 180 ||| 2 ^ 207 ||| 2 ^ 214).testBit k = false
      have h17 : (2 ^ 17 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h41 : (2 ^ 41 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h45 : (2 ^ 45 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h87 : (2 ^ 87 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h97 : (2 ^ 97 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h121 : (2 ^ 121 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h180 : (2 ^ 180 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h207 : (2 ^ 207 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h214 : (2 ^ 214 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h17, h41, h45, h87, h97, h121, h180, h207, h214]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 17/2=8 by decide, show 17%2=1 by decide] at ek; simp [b8] at ek
  · rw [show 41/2=20 by decide, show 41%2=1 by decide] at ek; simp [b20] at ek
  · rw [show 45/2=22 by decide, show 45%2=1 by decide] at ek; simp [b22] at ek
  · rw [show 87/2=43 by decide, show 87%2=1 by decide] at ek; simp [b43] at ek
  · rw [show 97/2=48 by decide, show 97%2=1 by decide] at ek; simp [b48] at ek
  · rw [show 121/2=60 by decide, show 121%2=1 by decide] at ek; simp [b60] at ek
  · rw [show 180/2=90 by decide, show 180%2=0 by decide] at ek; simp [b90] at ek
  · rw [show 207/2=103 by decide, show 207%2=1 by decide] at ek; simp [b103] at ek
  · rw [show 214/2=107 by decide, show 214%2=0 by decide] at ek; simp [b107] at ek

end Packed32Bank.L0Data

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
theorem Packed32Bank.L0Proof : Packed32Bank.R0.H1 := by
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
  have extraU0 : Valid (CertH5.Sinz.extAssign p w) (neg 56) := by
    apply CertH5.negOk
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (56 : Nat) = CertH5.slot 55 0 by decide]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    exact u0.mp ⟨i, (coord (q i) 55 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
  have extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48) := by
    apply CertH5.posOk
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (48 : Nat) = CertH5.slot 47 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := u1.mpr trivial
    exact ⟨i, (coord (q i) 47 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p, hs]⟩
  have result := Packed32Bank.L0Data.last (CertH5.Sinz.extAssign p w) (Packed32Bank.L0Data.link m sz extraU0 extraU1)
  have b8 : CertH5.Sinz.extAssign p w 8 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (8 : Nat) = CertH5.slot 7 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (7, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 7 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b20 : CertH5.Sinz.extAssign p w 20 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (20 : Nat) = CertH5.slot 19 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (19, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 19 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b22 : CertH5.Sinz.extAssign p w 22 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (22 : Nat) = CertH5.slot 21 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (21, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 21 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b43 : CertH5.Sinz.extAssign p w 43 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (43 : Nat) = CertH5.slot 42 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (42, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 42 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b48 : CertH5.Sinz.extAssign p w 48 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (48 : Nat) = CertH5.slot 47 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (47, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 47 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b60 : CertH5.Sinz.extAssign p w 60 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (60 : Nat) = CertH5.slot 59 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (59, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 59 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b90 : CertH5.Sinz.extAssign p w 90 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (90 : Nat) = CertH5.slot 25 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (25, false, false) (by decide)).mp ⟨i, (coord (q i) 25 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b103 : CertH5.Sinz.extAssign p w 103 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (103 : Nat) = CertH5.slot 38 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (38, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 38 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b107 : CertH5.Sinz.extAssign p w 107 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (107 : Nat) = CertH5.slot 42 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (42, false, false) (by decide)).mp ⟨i, (coord (q i) 42 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  exact Packed32Bank.L0Data.block (CertH5.Sinz.extAssign p w) result b8 b20 b22 b43 b48 b60 b90 b103 b107


namespace Packed32Bank.L1Data
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def s0 : Replay.Store :=
  C5SharedInput.rootMap (Replay.get Packed32Bank.Shared0.bank) (C5SharedInput.unpackIndex 32 0x18f41ffd07fe85ff07ed41f6b03fe0dfe85ed40f6817fb86ed00ff43bfa0bb403b50edac1b681bfa05b50cda04daf00da0f5a817f433f81d6a09fd81ad06ad4156a02b401fdc3968196a04b50c5a045a802d61f340f350f7e81cd06cd7c1df8166a03350e9a069a814d6193406fd0d7e824d004d70f1a071a818d43468146a0235870d030d4086a18340835e00340afd0fea83f505f540fab0dea017e873f419f817ab813f00f5431fa08fc00fd0eeac3ef81baa05d50cea07befc0ef813aa01d50f6a0dbe83b5606d41ad5056a82df00b5701be0e6a8335409a831aa1d7d8235035f401aa057c197de097c1f5507aa81d506d5416ab01aa0eaa8355402f80aab86550255402aa1e541e7d073ec1ca80caa1a55052a012af87150115430aa08541f95033ec34f814fa027d07ca0bcae07941b9505ca80e5076541b2b02ca0cca8265403283d2bc1d2838fa06950d4a054a80a561c940c95024a862502257004a0f8a83c540e28362b058a063e874541a2808fbf814506454122a01141e15070ac0c28342a0a150c3e010ae087c1c15060a81050605400fb0fde040a800543fc81fcbc1f782fca07e50df205f280f961de40de502f286790279700f20f7283b940dc835ca0ae580b90739419ca17bc04e5f0c72047281ef401c83eca0f6586ef01d9436ca0b640365c3ac81aca0bbd01de02b286596096401650ede87990399781990699414ca02641c650632c08c830ca086500320fd2e0fa417a506de81e906e960ba405bd0cde80e907697e09bc0da500de816906694134b00d20f5283a940d48354b82a900a94394a0ca404a50c52c1148014a1f2507920392f0d92059280c943d781d7a1d25834901494324a092406bdc02483c4a0e2503120d5e82af602241c250612810906097c1048004a02bd07e20be281f161dc40dc502e28671072f700e2076281b141978358a0ac580b107314097a18bc0cc5e08bc18c5005e87cf003143e8b079e039e83d140e88368b82d100d143a8a0d441b3d865102514028a1e440e45fe0b3c033d0e9e869102914048b0e2202228211400883f0b83e101e14370a0d3c053d05c2c3278127a013d0f1e0ec2f06c202c2838f43308130a018587a103a140d0a1a840285c3908090a1885031e004287c161a3c0f05038286c1028f7c0478387a190504820f02838161a040a05061e810f060f7041e001e808143808180a0405860102014000a1ff80ff9e17f807f90dfc82fe077e41bf302fc0cfc827e403f03fbb87be03f742fba0ef806f981f706f7435f20af802f9f873e033e409f218f808f905eec01f03ef20f7903bc0dbce0b78037902bc80f7025e402f30f3c073c819e434f014f3c04f038f20c790eee06ee811e61878087902ee801e067770fdc07dc85ee40f7037720bb980ee076e41b7209dc01ddf0f6e0cdc826e403703d720eb981ae02ae405721cb80cb9c0970317208b9005c0f9c83ce607381b39059c80ce03b7781b706b743a720d3805390c9cc15b8127201390f1c071ce06381a39016e828e0737602380cdd061c810e060e7f041c026e8637400703fb20fd985f601f6437b20bd803d9c3bb01bb208dd006e02ec87d7619d809d907ae83b601b6786b602b6439b2075c0cd90daec16b806ba1d5d0c6c06aee055c08d90cae82570036402bb0fac07ac879741cb80eb3e065c1a5d05ac80d6075641ab302ac0cac8297404b838bb83170117430ba085c005d0fcec1f382f3a079d062c0dcef05ce01ce876742f301b3a059d866707664133a019c1e9dc1d380b321a99034e0d4ec1538153202990e4c064cfc093031320899004c0f8c80a760f1807190d8c82c6072770e8c064e8346409380a321919824600464313a1e18089de009c1f1d070c83c7018640e3b0d0c050c808643830183386060206400321fe80fe90bf4c0fd037d203e90d8e0ef4f82c7017a4063a1d1c19e9068ec0a3803d206e901740e74e0ce8191d0274863a023a401d3048e0db480da43ad01ad3c32d0023a096900b40f0e879a60e680e1d030e8687019a70d340534871a418d008d30c34050e821a400d0043bfe1fa80fa90e0e830701074303b040e000e87fb41fd8375382ea00ea43b520da805a904d4c3d501d5206a90d540554f01540e54832a40950315208a9802a07ca41e5217ec07edc37d817da1b2901f6059480ca61d280d290294864a024a7c02503c520e290ef60314868a60dec0a290114870a030a702140c14820a400503f920fc985f201f2437920bc81dc9e0dc805c90ce4817b067b4039304f60764807b43dd8159383bb07324199204c818c90464c01903e921b4903760d76fc15d805da1ced067606a4813b6054819490c76823b003b70fb604a4805243c901c920649829203db40eda1b6c0b6de036c1c4906248112021243adb06b6002487e241f100adb81e206e24171203881d890cb6c1b100b12198904c404b6f8062005b43cda1e880e890344c1cd80cda1a6d05360136e1c6c1a89054480a207224191306360236861b410d800dbc3f58091218890444004483eb61f080f09038486c202c270bd60e8481eb41a10375b02840c8482eb412103c13f80eb008243b5a1c080c090204c30101b5a05ad00040cd6e1ff00ff10bf881fc026b437e305f801f8806b43be03d5bc1be01d5a06ad0d5602f882ab619f009f100f887bc03bc703780d7880ab415e0395a0cf1813c063c411e200f01f71f07b803b886dc416e006e21d71835c015c432e209700171c3ce01ce206710d380538809c60cac1c710638811c061c7821c001c43f620fb004ad0bd8c0f6037620bb101d80ed8e18ac0db10456816c066c609b01eb1005687cb03ac7e06b01ab1055880ac072c4196302580c58822c401601e5b87cc01cb4365a0f3007310d98c166006621d3106980596f01960e96834b40a58325a0531864c024b4025a1e2c0e2dc12601c621a3105180e18818b60c3004310d16820c000c7c1458045a1c2d0fe8061683f4617d0042d03e8860b020b700160fe683f3437a017a217cd80f4077440f9a1bcc0bcde03cc19d104e8807407b441da303680d6882b4405a039a381340634411a200d01f51877303d440ea21b500dcdfe0b50035102e68754067341aa304e602a88654402a0039b87b3079441ca206501a510528c04a01d9a0c5102280c28f0428002887e441f200f220b9180e4076441b22059006cdc0320359a1e910748034882b3602cc1a910e66833301337c3198152208cd01480e4883246049018910448802407c470788006687d3436201e9a03118744034440a2219100911e074c01110f08838401844342305080108870443698169b80d3030443a9a041018118204000443fc20d4c0fe1f815306534129a014c1e4d03f0c37c017c203e10ef006f0e05e019e104f0807807b841c9b0770037086b8415c005c3c39c00c9a0ce102700c708693608e00a4d012687130313702260070861341098009a1f6187e303d840ec21b600f8df05b003c68758437181ac2056186580258402c21e600e61c17180cc2038d0d300530876361860086106c6801801637866302634031a1fa01e8d0746c0d181f4217a103d00dd0e0ba01a8d01d08768036860a8c05a10146866802687f0e46064687a8409181d4206a186a802a840542188c088dc3940011a0ca102500f868628608a000a10f9083c801c8786c800c843a420d200f0d0290c32401242070d0d860090e1e200e210586818806884061b051001108708408403a1be182008210686814306434004304860086878341c183f83818303f042f8207c01a0d0de0c178007821dc1050606e0f01060e068303408180b8219c18270007043d820ec006c1c35801582180d04060160c3980198204c10c600460fc01800e820b4100060ffa875060ff417f506a081500650704a00f20839040c8034820a41871003104088218400841e07f400410fc083e001e0437030dfa05fa80fd43be81beb82e000e043b020d8005810cc0c0be833ea098100c00f40f83a001a0435020a80028104fac03e839020c8102400f7ae18800881004087c003c040e03077a037a86c04160035ebc15e805ea1cf5067a027a80c061d0005010c8082400040703000d008280404003803060002008600410000003ff).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2969855689e0262d31ef30eca485a6150a3fa89f34c785417c21e9f0f7a85a1454d30beb0ff5889a63e16168b0f658d1a612960c5b1c34c56f450d33fa904de4c1a62b763a0113d44fea615921f311a54822c24f531f3b055d822ec2d7609a706338cf825b530ac90f0a827843d3e1ef50b4282fac3fd61f0b0b4587b2c12960c5b0f98822c42b7a09bd1a54c5ba410d209289c54c209c759216bb0b7d881827e531f0b04cd878726e530c01057d85bec117616bb05bd82aec5a530cc91a94c57c418812529845d82bea7253083d0fee8c4a6159209d30fae85d746c5309290b9982f2c3b16093a9914c7e442b512229848c8785278533fc904648872419120afb1710822ec134e33e09fe4c2dec19f608bb0edd87e9c2f4e33e099e4c5ab42d6a1dad16e4c574c2a7a316092e4c2ef42c1a1e0d0fba8d042439316c904648332419123c209364ccf8415bd3ac9860085b242f8e08270513822ec2d761dbb05bd85bec2b7608c90664827c42be215a9064483102569320d114a487a7c15c21ef496a4c2dcc11c93549848a856142b71394986568d9225293307118a4c7854123226490b568d92664a2159e9324c30047a123f890be38209c789308bb0b5d82dec2c8e16fb0b06881842f4208c89fc4c2454177a21890baa8818415f608bb0b238749c5b13160d0f0682f8c2fc61543044185ff2431335d10b5d85c9c18ce34890bba858342a8e09bb05d38928415bd348985de8574c3dc63a510acf87a8c2b4617fd0bd987dd42c1a154704dd82e9c59613d09848a8574c47e238091578898243dc60be30baa8e944406232b09304c30043a4e1727045d85aec3e760afb0fbd8251c6de13809860085f1c104e0a27045d85aec3b760b7b0b2385bec2b7636f091f8c30043f4e0c670b33822ec2d761dbb05bd8591c15761efb1b78c78341882206116e84abc659e208a318208d1442b3d2cf1848a8fdc42eaa20610bf182bec41e308bb0e934fdc618020bbd0ae982d8c2ac617b30bfe891c411761f3b06208d6043d6a1e0d0f238551c197609bb0ba38589c11f60cc91d2885f042b3e09830ab982d3248e316470f06822d44ca130718600821843dea1e9f04f082f8418821f3b055d856ec117616bb0edd8749c134e0c6705138bac465a20ade9758c9ac42d5a26509358c574c3dc63a511958c567c2b4617b31658c970415bd34b186008785413a60c0b050585ccc15be0c3b051d87c2c19160beb054d8566c586209a70bd3822ec3b761f3b067d898c410c21ef5167087a7a4c6308c906648202410e21e1d0b9e855b258631ed30b6982c4c3b26096d0b9e8587240630c0104d382e9c2f4e08bb04dd876ec3e761547067d88e025ba31fc106644d74618021f7b04a38a746119217a10b06487463a4e1727045d85aec2f8e1fa70ed38928265a31f3b055d856ec117616bb0edd8269c18ce0a27125048346159209d305f587fac3e16168b0f65830ec18b621510ade826f44aa30b5d0eae8a5461252163d0b994854615921e15050c85864125126518acf8e9463c2a09191928c5574132215bd142882a3268a3155d0ade8323450a32c41042d4c14617d617331fc8c7c2c18752f918bf58de461916169a93c8c2c7479c23b111b088b64460c13d91845d87e9a5b231f1d056f87a7c155a36910bd38b9843b763ec117404da4659223ec1046482dec117617c70fd38cf8259233b6114488fd844f421ee29448c30042f8e0a27045d876ec16f615bb1e304ec46122a1755103082bec2df61efb045d85aec3b761d2704138599c4f020aad11704d846542209e111704e8463d261f729508cf04460c132118bd985a4c2ff93c1194088904415bd3411855a85ff2482329e117708cf8250230c0104d3822ec3e762ae097f0c32e413220b2b04588af862d16094a99f0c2ef42ba61ed30b6987a4c132621c10bd94a78618020c670b5d82aec55c12ee186008289c3b7615bb1570c310417c222e18f8e87a7a79c33e41048a4b38613c20be106204938617c20c6712308310261c308bb057d881827ec30bbd0f6985b4c132623c09db0c30043a4e1727045d85aec3e760afb0fbd8310440c2386098b0c7bb42bda15730eee4b986180209a70bd3822ec3b761f3b067d8f18670c20c409630c765468c309e50494491862d760aba9c30c33242be230618b8e82e7a40c316c9048a834642e3215a893d0c3004177a15d30f6985b4c4b8209730f8185ecc2ffa1fa7063382d0c117616bb0b2382aec3e3a171d062087a7c173e0be10b5a8283249433fc10ae94e2862ba617c70413822ec2d761d2704d38319c13c61ed30b6987a4c6f813d218ae98749c2e4e08bb0b5d85f1c3f4e1da71ee04f8863d4617fc9710c5b243f4e1667045d876ec16f61efb10604f08613e215a89610c5b243a4e1727045d85aec15f61f7b10604ff062da627c11be0c57cc2f6527c185de87b4c2da6169311e0c250c2ff93dc18f698b7064b8209730bd949706177a1ed30b6987c0c43830c530bfe4fb06180216c9064485e843e3a171d0f4f82e7c2c1a16470aa3822ec13760afb047d883062b5209f106644bd0615f616fb045d85aec3a4e08271b4085f8a7a8309d304cd830ec2c3a39418fee85cca528317fd045a8303242831d9d056f4f90616160ade9720c322c2d36156c9320c30042a7a15a1064485e84127a162c9620c322c1a3534418f858592a488308b1068d8a10619161e4a9820c2ef42ba61ea30ad18e4026f03083d049449e062fc6368105f14ae063a9233818544856a247030c41066487f043c19358186008570417820cc90f068860611f63e8184dd8551a5d030cfb04644da062ac60bbd0ae985ff42d460b630bd94f20616c615a30bd94d206177a15d30eb185d8c2ffa16a30bd94fc063c2a0a65042c85de24e030bbd0be18570c2ff9330185de8574c2fc60be304d18768c720317fd04b185eca62030801056487ffc3a3e1d5f053f8a80274031dbb05134a8063d02092905458f0062d1615ca9600c24542ba61e0b068585eca50030c410513876ec2b75) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3b75844e82fda56eb171d055f85dfc74ea1d3d15aa875447cca16470aa3822ec13761f4705d38fd8414593a758564876f413a634a51e6289f942e621ebd0b2587d742eba25150f85824a42e660c2b0f2d82cec13d208090bf68232413e6177b0fbd8218c18c60cbb0b5d823f42a4e17270ffe87e8c3dc532b58b64878542ba62b650b528305c106e0a370f8787bbc143e091f044f822a4136615cf048c8d4d42fde172d1dea4d4d62d5a089d067b884d4626b171d040f484d61802153d17328591c2a8e08bb04dd87cec3e8e1dc7047d82e9c199208c90af8831042b4217a1049e85a7c7ec2162c9deac78541322362513828d15445aa34a513f285cc43d7a154b128a8262c19d62ad50eca82994165d2ad58f0a87494165d22d584e9874f43fba1733065182cbc7e0216ab0ed587c2c3b160a1b058d834343d192b558ede8274c2e62164b0f2587c2c19160bab050d8796c1a360d0d054687a3412060ca3047e85ccc3db20c630f798581268ab0ac90ede8274c15a227e50b988f3142c961e4b0f858322c18560b3b0fe587aac3dd60d1b0e9d8d2543a7a0c3d051e8ac542e66092905348328c3ce617790ac6859b4160620e49a4ac2b2413a61ebd0fae85d744a2a09290b99827a414c617ed04f94ac5615921e1504e9825942aca36289a8ac22ec2acd25158f0a827942bca3128988ac25943b2921159422825e45c2b1e4b1b0ac322c3d5526158f0a876f413a61e2304918748c132217310b258792c3e160c8b05d587aac140a0d1505bc49f9610021f9b052d87c2c1316170b0aa585cc43e620a91053087a0263cb0ac90f0a8274c3d4a09a50eca49b963b2a1565066e4ab961002170b06158286c2e361e8104f4824342e4216cc9872c296411f920e5862c82cd27ecb172d045f4bd9615ba1f729bb2c31643d01276584b285a4416f12b65860085b2458ca0bb10b8e82274116e1f5704bb8ff241991216585568f9965f8a0bbc9732c5ab46e0936658400858ec6c4a168b064882a2c3d013c6590328574a58cb15d30b8e82274704a15f705df88196155a23a5130488fc440621ed312508b7043dc523a58bba8d7442c1a16bb0aa38231c178e17270633826ec11f60ba70464892844c8232a592e087b8a454b09d30b39829cc2ef134a5840082b2411a217511a9287c2c2e161ecb0f40824a43ac21f5d142287af47a4b154b04c58296a6a4b080105648592c3f3608b10f5e875843eba2a009b12c20041876163b0f8585a2c2c960a8b0b98822c42ea22f449c12c2ef4678a160f05568af145f8b1e0d0b0682ad4778b0b750bfe4af166b8a0c0099e2c30044f520aad1b62886126b8b16470aa3822ec13761f3b057d823ec5d8b21c916944db162c8e1547045d826ec3f4e0ba719f04f31610021ecb0ae587c2c2d16164b054587cc47e8b0a6117a2c75843d013745853682cd24e8b27a91fe488d14180133459f4082e9a468b3c2916944f516180215e10f70831024a8b164b04a587c2c2d161ecb05658ed625c8b2ce106004d91617c6162d1d22ce1143a4d2a459fc88232a648b1ec70ae38b722788b1db90aac85ff2688b0ac911c28274a708b08bb0fa34a1163c2a09910542822c27f0b08010f0a87a043ea224849dc2c7a4411612b858eb2879ca670b0cb5062048e163aba0b5d1b144b6162c8e0947045d85aec3f4e17271c42486163c1a25c90b5a831026d0b1f0b046549a162c8e0947045d85aec3f4e172713c04b21612121e809a42c5aec128d2485854287cc2710b17e3182082f8a610b21690f0a48216122a1f19062882ac26e0b1f350f0649c163c2a09d306058282c2e6523058b64824542ba6153d05d285e94165208a9064c833527c0b1e9d18344b816100208b10f988250412421e809902c592c11962c589e02c76f413a6167d0f3e85cca700b08010f0a876f42e4a168513bc8bde43e16170b1b7c82b2c2d96168b04c58252c2e561f31045887ae4137215210aa08a9e26df308010564876f43c92164912ec833a4129609290b45831c416561eb90f4c82c843d012f798b258232c4bb127798400876f43d9615cb0f8585a2c2c9608cb0a9582a2c3e6208b10f24859243d7209b904508230454f31e990f404c9e610021e150ede87ffc15aa16d504ea857543efa1e17068b858dc126e168f0f778217c2cbe1e5f0eaf85d7c3ebe0d0116cc82bdc3c322559115c4fae617d6081b0f858262c3d9616cb1dac4cae62e4a1e14915ccfce4137a1f9b062d8296c3e16168b04c587b2c5bb13f3993ec87b2c2b960bcb0f8585a2c3b161d4b0465859ac3f360c6b049d856f415921e150b92879242c921fa91d1cc7f7413a617330b39831cc3aba0d090b7885e14507308590b224c0e618020c410ff087cec11761fba93eccfb6477b315bd062d8296c2d16098b16ecc2b2c2a9625d98f0a85c943c9216490b428ee627db31e150b9285a1476b23fa9156ccaf84159532d98f0a82fac3fd6081b0f8585a2c13161ecb04a58316c2d9615bd1dac832547f513b598564879242c921fa90674824a25ab30929046e85cca4ab31e1504e98302c1416169504ca85ccc6cb30c3b049d87c2c3b16164b046582f2c58b31e491dcc8592248b31f3b055d856ec117616bb0edd8749c18ce0a2713c04ee6615921f31045887da41752092896ccc30043c2a091504e9888a47a32080b06058282c2e660adf061d828ec154a1f0b064582fac1536159b0f7a87a7c13c20be1041187674188230690f9d82e7c117609a716184f4665b5228191a0c87a7c3dea0beb0ff587c2c2d161ecb04a58316c2b7a3c1904de4c866178609c30bfe4f0663c2a16851fd44d0661802270105f08a002503336e915748cfa4137a0c5b0b4587fac3dea21410f4f4cfa642821e150f4f87bd417d61feb0f8585a2c3d96094b062d885a42b7936e9848a82a9415bd3ae985138a5a255d30c01147482e7c41a22b490f7a8b00449c21e9e9474c30047cd20c410f9d82aec2b7608bb0b5d876ec134e0c6705138b0044d9135698468895a62d2209289cb4c30f46251) (ReplayFast.packedGroup 6 0x8010f0a82b9454ba0a610eb08d9943d0227050b85876543e16176a9df1c30042d92356d0408824441a220b110b8885d9c2dce0a17068b8565c3f2e09570ac085e043a521f2916b18dd8c7f9208c915268cf84134e08bb0abd856227ec71e8117b1c7c2c2e1537638be387f1c11760cbb05bd875ec2b1208c896b1c574c640626630be3822ec134e21638f6985b4c3d263663852985eca4cc71e15048a82ef47f92348d11e682324199209a70ad38769c174e0871045d832ec2d7609bb05f38281c190e168704c387d1c198e1e270ab38301c110e0b87062387b1c2b8e162704b387e1c120e1f850ed68f70c3e0a1e8504c2856143f2a165505ac8749410b2091912118e88c184a0cd90a9c87d0c185a1e2d0556832b43e2e0c9705708bf825c470cb91b11c252c4c47168b05954e88e177a15d305298594c2f6617fd0b518c08a48470bbd04718e00c60470bbd0ae985ff42a72099306128260c14a608ed11e1c7dcc2f653dc38f0a82454177a15d3048c884f4192e172d1dc185ecc3f661e93195682994548620c30edc8d52411b21e8305e285bb42ee60cd49061c78543b7a0bbd04e982d643a4a08590ab185ff43ffa16a3147e8260c3e160ab50f2d830ec3e2e08fd0b9987c74172622fc9521c2454177a15d304f182f8c16e61d730b51833542dda17fd0be282f14176a0bf504614ee0e3c2a091504e98574c2a7a08f30f998205414a61ddd066a8309418ca08e519808e80c2d0a360304f182c143fe608a304d18579c17ba0aad0f8b82ed43e3a0ae10b7682c4c720627050b99826f42eba1e73042d8322c3a753903861d8d8943e160a910b258ccb43e6136038bb18258c2a713a0385de820e4788932038fd38319c117616bb04d38209c479938038ea18250c18493003860085b24122a0c19042a879542eaa0d190b8c8907410220911068882c442ece16e7050b8345c2b2e1f97042b8255c2aae15810bc08f5f245fb1dbd0f8d8796c2b5a08fd0b3a8f50251fb166b0eed8324c2a893f7d8f0a855142cd61e6b0f858322c18761f6b114e4f5f63c2a15d3059c85a146b7a17c70fe38209c714208bb065d85aec100e1f070b238249c134e1e6705438319c3da616d304c987a4c17ce2d9d0bd987e8c3a4a0a531732829943fce295d0f8b4d6f62ba6153d1b628ff24691a389d04d38569c11760cbb064385a1c130e0cc70fd38301c110e0c470f638571c2a4e09671fae87f9c4c7a1f3305298f8f412921dad109e87774648a09ed04c98b67466ba0bb4909ec32b471093e3d8fc2828925c7b09490ed6857b24c7b15d30bd987ecc3d26285d04e98325c2e5a099114b487c5c15c228450b258792c2a961f0b06458262c2e160a1b0f2d85d6c18761eab068d8296c4e0a1733186e8278c3ee6086304ae85d343ec615bd0f5e834342bce0af3054682bd45b5930dd84518fc0417cd3f5d8f0a8249417ce0a6514ae8a5a43e2d335d85de8574c3e662ccd0bfe87e8c12c609e294aec574c3e5a0ae11e2e85ecc54ba15e70bb182c1254bb1e15056c82b9453393c5d8fd987a4c60ba2845064b8a1762b462f64982ec785413a6164b0aa587c2c13160c3b067589c142e661ee50eca4b676177a08f9057c8320c3eb1299d8f0a8299410b20cb9174ec54ac16561f0b0b45830ec11d6229d938287652793b0bbd0a9e87a8c11062b4c9c4ec7854177a1ed30b6988f3467c20b1304c987f9c10ce2d4d152682f9c2ffa0925065d87c5c3e921743054382b8410e21e050af38299410b20ad90aa2832e4583b1e6b0645874aa483b0bbd0ae98a9b45f1a2061057d85bec3df608bb0b5d876ec3a4e08270b338cf841646172304f14e7b63ffe15ff052b82c7c11fe2f8d15768d5b456da20609576c3004122a15d3046a8582c121617b30fd38319c2cce08bb0b5d876ec16f60abb0f7d8bb1256db16fb0f7d85aec3b7608271d864d5b67592274492b6c5b2411920cc90b4482a2413e237290ad44d9b6154a1fae9336c5aec104d3a6d93968769a54db0bbd0ae98784c141e2f8d0f694d1b6124a0ae50eca4e1b610020c590bbc856ac3b56098b0ec5820ac16360a690ba085632475b0c8b06654f6b6191608da96d6c20043b7a16f5061a828d411fa1e8105ec8790a5d5b0a3d04f44dab614821e809356c20043cc217610f404cab6715a09149156c785415b20ae50b624d2b62c8e30e115e24e2b63b461765057c4c2b611c21649156c87cc25e5b09bd051e8ecb24e5b16bb0b934ecb62b7a396904de4ccb610020ac9046885d443d02170b054587c2c2d16164b0ae58cf341161362d8400876f42c961e4b04a587c2c1916168b0b858286c3cb60d1b059587a041a1a08fd0548825642d1a080304dc4cf363d22092891e6c2ef42da6204d0f694d7362e3a0bbe92e6c5c743fdd39cd8b8e82e3a539b0c8b0fe5829a2439b0c010664823243de2168906204eb36155a29690b0685dd44c113ccd9fb082f8a599b153d055a8264c3da609a70ad3822ec19760cc70f638571c3b5a2b4d8eee85bb2669b0ac918c6878527a9b0aad05f14b536177a1fa71526822ec3e9209a70b6987b4c13260aed0bfe82d0c14192a4d85de87e9c10ce08bb065d8269c3af616d30f6985624409b09930b2985ff25f1b0c0104d385e9c11761dbb0f9d82bec19f6206117624d636180216c905d885ec43e91318d84948da343eba0c0b0f5e4da3615920929189487a443d7a362513824f2362e1209e89646c314c3fe5348d8e9385c9c117616bb0fd38769c67c13f0d844e8583a5e1b089d0fab4dc362e3a16969386c5c742c7d3b0d8b338cf82561b15f119e44cc362d9209150f8287a14130a1d850baa87d542aaa3c0d0f54826a42e3a2a0d0b4b4e836127208c29506c2ab47cca36c505ab4f0362d921e150ae98cad4173a0c5d052e859743cba0997055b8213c183e085f043f855fc2e520cb304178246471ea093f0b568bbd47deb171d055f4bbd618021f3517328791c19760c7b0ba387b1c2a9a1eed0ae08254271eb170d0b96826446c4a27051a2a82ab456ea))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2607860085b24176217b10b9b822dc3eae1d371ffd886045cc9280785d185ee2600f08bb0be38b6127ff709150fa487554169127fb8bdc8241277f71647045d85f1c3f4e2c0116c24b7ee3b4617b29afdc5a1c130e1f8504124a7ee104a2efb05bd487ee16a209289f7dc22ec190d2efb845d8261a6df71f0b0f6549bee3b7a0d0315a54abee15921e150532821644f7628450b988298472f6088b1a0d8322c15d20a4b04e849dee697609289dbdc22c46c4609b899bdc2004159209b10aeb8216442f5257b95ad8d1ea72f73f4504004a5ee10b216ae98bdc21642e5d217b840082b243c2a1eb10ad887b5c2bae0bd711568299471360a449a3dc58bc63360ad904774a1ee10020a61065c8feee2a421f3097ddc5d8c2f6537bb9cdd876f24f77164b0f2587c2c191608ab0f55896ea5b770c3b0b994d6ee1322211492ddc2ee412f139bb84dc87e0c197131bb8b1d89c12437708010564822c43e620a910f4883344540132bb860082a843d421704965dc5c742bed34bb8ede87d743d221ebd0b988acec1a1a0a8d0f468240c2e3a0b34959dc78543b7a09d3061e833342e660a8d0f46875941206374505344f8ee117617c6971dc7da41891363b8f0a85a546cb22704951dc200415921f9b052d87c2c1316170b0f658552c3d0209290448822c25fb71fdd04de4df6e2fc61747065d82c9a57b7154b04c58296c7bb7083d04de4b76e2f660b630ef14976e11623d2504de4a76e1002170b061d87a044e0a0a910ade8f49411612adb844a8d06a65b73d9104d348b6e11621f3105488ccb269b71f0b061d89c1271b71f631ea64a36e2a96254504c58296c13792f5b84f4877942e65275b842c822ba76b7085904d74ad6e10b20bae99adc5b24122a15e90bf4833526ab7344105d54956e10021dbd05be85df42cae0877041f85cfc15c2351b142287a045ec6164a9e2dc2ef42ba609930f498e40270b716c9048a859a43ad20cd49fcdc324c2c892f9b8ae987b4c2da63f610f49857cc104e3d9b8bd98b66e2d760c669acdc2a143c29259b866087924475a0b8a98cdc78543b7a09d304098304c2c26162f047782ebc15ca1e25053287b142c8a389b8ab587c2c2cd5309b852d856f241370ac90f0a8274c1516168b0ae5858ec125217330b3287b946835351b8548828d416c208b106608792c19160b8a970dc2b243d960c2b1756824a25437154b182e8262c14160ceb0eca4d06e3c2a170b054587c2c2d16176b0b1d88a725fd708010f0a824543b7a09d30e928dc2c18de39cb187587a14609615cf043882b9454ba0a65042c8fdf414c21d611e0987a043c62170b19a587c2c3c060873147e4c3ae3c2a2fab1d358299418023d6b062087cec11761d271fa54f5ae7e961d270b93822ec2d760c8704a38b72c5cca15cf0ef787cb478253a6b8bf785cb410f20c010f0a82994782615cf1be5822ec3e760c8716e5831025f57318b171582ef45a563f610ad382e9c197609bb06038589c2a8e2e650ef787cb415c23cab05ac8558c2ffa099304da87a8c13053cab8ede8b67417461f11067c822c43f321f590b258252c3ffa1f0b0b458796c165608fd0aec832e25a5717c7045d8591c5cca1def05708f8aa42570ba3067c4f8ae54ba2f0a9715c5fbc2e5a1e1505328fc2a54570bbd0be387f1c11760cbb04d387a9c2da6094304a94c0ae132609a30f698e9b413c537cb84938749c134e09e30f698264c3f453dcb9a4285c9a5b970c01058287684120939cb860082ef413020a410af88ca2c60963a8b04518d92c7696087919a5826442fde2f4b045d85f1c2ffa15631fa5c32b417c52f4b85dd8201c124e3b729da5c7c4466952b4b8b8185a3266970801042c8fc042d561eab0f858322c2e161d2b0f408298413b20cb89b25c2ef413261db50f518320c13461ed30ad3832ec2f760c7b0aa88308260971e15048a87a142eaa15cf06648299454ba08fb1e0982b841376172d0ef78551c5cca17ee98c5c7c1c110e08bb065d85f1c2b4e3f609d45c785414ca288a9945c749c2e4e08bb0b5d855ec3ef615890fa44a22e13c617e30f168fc2e78262f0b8fb18573a6e17091505de8751477a6175519d9857c473e623cd04d38569c3b4e17a7045d832ec2d761dbb04c38331c2f760c07044387b1c2b8e15270b93833ec3e921dad1fd98f7cc13c633f30bfe8594c3a860c2499f9c264c3b6a2e3c9ef9c97cc76e609931e4e497ce5ee60c009cf9c30042f8e0c27045d826ec177608070f8385b1c138e09270e938269c158e1ed305898264c3b5a3fb311b98edcc5ee708f905d1820845b913b738bac87e8c2b6a0c2091b9c78543b7a09e30bf182be43c5a2b0d0bac877bc14ca0859061082b845c261fd50ada882cc137217ef0fc185d343ec628450ae785b646c593fb3860082f043dda2dc90526879342fc533b3860089ccc2f8e1fc70513822ec19761dbb05bd8591c134e15870add87b4c18820b130b4487d24104a0aed066c87e84141a1def0570882ce3c2a0a65042c8b84c19712733860082ef4479a09a70ad38769c11760cbb0b5d87cec130e0cc70f638571c2e4e0c410b4482894104a1743066c85ff43b5a09931e4e85f8c3c5a0aad0656877bc2fde0ae1042c8bf8277a70c0114e988f34134e17a7045d876ec3e760cfb1d694a74e180217c70513822ec3b760b7b0add8eb4e11920cc90b448d4a245a730031a698555c54d934d38f0a82454177a15d31df18588c164617230bcb8215c2b6e1e4f0f0f8797c3f7e0aff057e85bf42d662f8d0f6985b4c12320b130ad78fe4c13c61ee30f8287a14130a15850fca85954145e0a65042c8749447253f938e9385c9c117616bb0b5387dec4ada095291c9c30042d921e2d1e0985dbc4ada0b7b0bbd822ec19761f3b057d8281c2d0e0987066385eec2bf60c070f6387e143b5a175917098944c188215390af882094151215a9168982f042ad21eec9689c30843eda0b689289c5a24104a0cd90556832e415c217de9709c54ac3a561f0b0645821ac3cd622138bc2859127827) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x9db0f7585a6c17b6154b0b9a87cc43ed2092905ae821d4183a09d10eb68201415261dd30b314a1be1592083512bb87e6c10b60a5b0f858322c13161ecb05a58552c3e6208b10f48824a42de22e3a98d7cf69c3c9216490f0a8a114150a2b8f1b7d8ee62655f0ac904658332c15961f0b064585a2c3d961eeb062d856f4137a25770b9a8ecbe16ba37809597c264c1305332f8f968a4bc7a5f170b054587c2c2d1615cb19024a4be1002342f056585b2c2d16098b04a58206c3e6208b10afa877d4585f1d2119a74d0be3c92164917028252c2d161feb14e74ff3e186a1df497e7c7ea4125137cf8b64824542ba60b95060a828542b5217b30b6e8e8424b9f22cf0bfe4e73e439e29cf8afa8bd3c3be921cf85f587fac3e16168b0f658316c431d2acf8fe8858e42e0922cf8be38209c117616bb0e938319c58021de29867c7a0418e23f4f8b04824a25e9f08010f24859242e8217210f404cd3e3a821e8091a7c21a42b793d4f860085b242ca21e510620856a43fa21de90b1687e842e09364f8b64824542ba60cd51843830542f6615a904ee85a4c3ee5384f8b8582a2c3e16168b0ae58a63a5f1f1feb196c85a2c18b609bc95c7c232c2dd60beb0fcd879243bea15bd0f3689fda531f08cb0fcd8863e73ee15bc9f47c30043e760d070643831042f722dca9947c22ec451f0d0706438b23e2f720b049a47c5b24122a0b190f8c856a2611f080105968a5da7e1f0915053d859ec117609bb0fd38211c501d230f96fb830027a1f1fe90ff94b43e3c121e809a87c7c2c4a1f08cb0f244e43e2d0e09870fc283092421f366306124f83e3c2a0c85042c8deea4c1f15a90fb285eca541f152b0b9587c2c1316170b1a07c7b2c2d962ff69c07c7c342d99280f960083352601f1f0b0f2d4803e19ba16bc9ffbc5e1414892ff78f248e31c2c9127f7840085d042e692bf78a96831d42be923f78f958762c18352df78f50854e26bef15d316008b76a73ef3b5904de4a7de119221cd19c0487de580227809f7bc2b2413a61ecb061d8a54275ef0ac9045887cc43d2216e904944b3de2cea15f49a7bc274c3cb6155b0f8585a2c3f36163b1ebb4bdde13a60beb0ff587c2c2d160c3b062d8f5de2b7a09bd0bae8e5024aef15bd1c94826f252ef15f50efa825d4146a1e80973bc5c2c15161f0b0b458592c3f3615cb1c344f1de122a17c70413822ec2d7617870b7d881de40c20cd49fdbc30042ba617631a4085ecc2f8e0a270eb9825cc11761dbb0b63856ec7a6e0c4098dbc2b2413a61e5b0aad87c2c2d161f9b0ae5858ec456f15bd04de87d742eba2950925bc7c74716f089d0f7b4a2de684e1e14985bc5964416f3fbb0f404fcde3ffe152b0fad832e43d721e590f614ccde2b960928919bcf81c18013d37860085b0413821dec929bc785412323e370f9685cb43dbd3e378f8e8e15a5c6f0c01048a82ef42ba63d2105f188d5c134e15a70ed385e9c11760cbb0b5d876ec3e760afb05038341c190e15670afd8549c3f0e0cfb10308c19c188228970ef085b04158217b90ba48c35c172a0b73048282c142f661fa30f66833f471af1ff30fe2874e261af16c9048a8574c19aa335b050a856a42f661d7305b448d5e177a15d313cb8d15c2f8e1fc7041387c0c12e608bb065d85aec2f0e0927054385bec3f462061144b4b15e2d8633c69a2bc2454154a1ed29c2bc7b7c3d3e1e8f05ef857bc2e2e15df19cb49e5e122a15d305528f702672f08010f0a85d34508a0a8504c88592c3c961f0b0645822ac14361eab0f758346c17720d0d0ebc89bec3d1a168d0aae87d04166928978b64824542ba61da30bd98285419aa0b650fbc856a4462f083105824f45e13222afa968bc5cb43c7d35179f7d8749a4a2f1e1504ca8583c153e0bff0b7f8d8ea5c2f08011ed3822c415221e810b8582a2c3e16168b0ae58bde2482f2d9b16004e05e2e2a089504ca8805e4e0a341b061d824ec4fcf1f0b0ec58232c179631e691f3c7e6c18b61f0b0b4585c2c3d960acb18f3c200415921e490b24859c412e23f469d73c785466ce0c0b050585c54112a16951382830ec12761f0b0ec58592c11960bcb04588de1c3d2221c699b3c56f43f36316713f287c2c16a229da9cb3c7c0c2ff92967956c8792262cf0ac90f0a87e6c14b6165b0f858262c3b161ecb0aa582bac11621e910494823dc2e4a31e49833c3004122a15d30f5082a8465760d05050a8b7ec2f7123a79213876f27b4f154b146d8262c613525a7840082b243cb6155b05ad87c2c2d161d8b0b258572c2b161f31049482d443d012ca7860082ef4155a080d04d08c0e42d820b750ed685ff43e0615ec9d93c2b243d962f47170d48c9e117609a69e93c54ac3eb637bb0f61826e2724f0b210f5c4a49e11fa1ec30f2d87c2c3eb52e278f0a8599414e21d950424829142e8a17849e13c332c584f0c8b0f354d09e14ca15789213cc91c1669382785648592c3c961f0b064587b2c1a3609290b46821a4191933c78f2c826e2478f1e5912e3832e4168a178492e3c76f43cb216450601826e2438f080105648274c2e66341b061d824ec3d021f0b0ec58592c179621fb0f984e31e10020ac90f38829c47e8f1e8117a3c302412513747856485bc42f522b4785d482de2668f1fd70577823dc63ca176b0475833ac3e16168b04c585c2c1596154b1323c79245c0a16489523c2ee42af132478b818280c13713c4799c387852588f1e150e9285c942eed3847845d85f1c3f4e29689023c20043b7a1e991f434de1e10021e0105488976413ed33878b928583a470f16f10f244f61e2d820c4096c3c5a143c2935878f4085964197139878b2d8762c15d531878f9887d4443753e878400876f42d320cb89343c7d8c195a15e29543c5ecc2ffa228793368319a790f37db0ea64b21e11761f3a9a43c7d8c65752487856085d242d420c409843c24542ec60a1504f1833543e4e09bb04234ac1e195a0b4c9983c3004122a15d30f5082a8465761e050bb185ee42eca17b29f03c7a8415421e049b03c568c7b35) (ReplayFast.packedGroup 6 0x384704d356d862ba6169f05679a9842fc608a332b08209c2d760c670bd98568cf48208beb2b0ca5a4dcc208bf2cb0cc4a43b7a4f21356085e441a1a177904c68580c41c96e618ede99f042b0608fd052c85a442ef17a618ad187a8cb4016a618e9385c9c117616bb0f9d82becbd4220610b07931865fee1faeba30c574c13661f33060082ef42a7a20473350966843d3a592105f185f8c12c62f9b04d38569c174e08bb065d826ec15f617c70fd3825ec3d8e15c70aa38818478b664410bfe8777411061ded0f0685b0417e159a1840082b2488421d27045d82bec40c240210b0757a863f5e2ff70b07826745c8a7600b350c5b242ba608793d909d2843d3a3e052c9082f8c2fe62f9b25908269c4a5215a8ba50c5b24122a60a122108749c11760afb0ad485854f0427120b050c7cec2b7608bb0edd8749c75d14f21989485e44125a158d1c3688e9af6431fa7045d8749c88414b21848a9e084e2421e9d2c9082f8c5f3615a70ed3832ec2d760b870fc38239419a959219e908d23443a222ceb890c2004125e5a2104ce987042c1d5e218ede82b6454ba0cb905c28580c3d8a0b83047e5688610020c013d20822fc3e6a44210b9385aec128e16912680854c4188217511b565108616c60be2bc10c5d8c17c61d27045d8341c190e17b9118b500862c921e49063882ea43d0209210a9855f063d3a3202b3e0c2ef43f4e0c67045d85aec3a4e08271f1085f8ac78308010564830442c220b78b6e0c76f41876163b0f8585a2c2a56155b356087ae4137209e70f6c8c392c3831e490b24831c459095ec184dc8296410021dbd04dc87ae418b21ed90b6c9e302d5830a8b05958556c13720a59246050b063d3a33e0be60c20043b7a09b90f5c8316414b215d904ec9e3068f0208fcac60cba743c2968c1841e85af291831dbd33c0823f2a18308fd0b998556c2d16163aafa0c278468316f418bfc854c29e83311504945dd062b461f72aba0c28142fb167418b2c90e0411f97b418b818256413ea4b418f9087a02e683080105a087d0416d943418656854fafa8308510ae883102da830b630ff95350616561eb8baa0cd8543a5555418f9691002ca830afb107885bec3df616bb0edd8209c2cce6440b0a0cf1dc4e025a41103082bec3df608bb0edd8749c8c8316671c425e9062e5a2844ad20c245478ee0cd5138085e1c108e08bb04dd87e9c3e4e3884a620c5574165a15bcaa20c7cb45ced644193808e21288830d07064389feab0830ac90b5e820f4125216910a98581063e7615bb045d876ec3a4e0a27138085f8aaf0315650b9959e06e7020800a3c0c2d6c3d021d8b0ac55ae063d9616cb18f35ce0613721eb9062c90e063bb21e80bec0cc03c3f355d818ede87ffc524d4d818bd583012eb030ac90f0a8222c15160c8b0b4585eac2b9609290468827942c09418184b88966afd031dbd378087c2c2e161ecb0f2d8c79c11fa16cb32008deead5030cad05b187b8ae50325cf05de54a0654d223feb140c2b243c2a1ecb05d5824a413ca08d105025520613a60c3b059d827cc2e6558818b64854f4129a1d4d0ab485772c10316cf04bb8b912fe03168b054557c06539a0ccab780c7ffc7a4d4f01b58085b22ee031f63068255c062ac61653046151c062eea0c40bd80c56a413ba17b2b580c5fc43cd20969158354c062ba6153d0ab985772fa030b750406574062ffa154304065340618022e6504d082032ca031d590b7c514063ca20b68bc80c2dec3ef608bb0b5d87e9c2e4e2c0117ff5040618ce16bb055d8b9146ba223f0bb00cd7444c115601973288604199146019e008556af40336850ab556806177a15d305b18558c550d52018f0a85c3c2d0a0ae119a3570063ec21e80b600c3004177a1dd50bea87532c803098b0b955100654d215f51ccf877d2d0030af916008f6443e0d50019a8a8749ac0030ce10f968fffe5f1e23fe97ffc2e8c2d5a17e293ffc76f413a61e230a9185a3247ff3e3f1fbf887fc3de935ff8564879242c920c710fb4824a243ff26ff1dec8cae47b4e24fe937fc78543d961f0b046587e6c137a1725050e8592249ff30851adf826f251ff094b062d8a1a241ff1d210f404fdfe3b7a0a031c9f8fefc146a35bf040082b243c2a15bd04de822343eba08b10e9883254110a16e91c27824a43d9609cb0f858322c11960a4b0b24824843d0209d10b2785d3c5e593fbf8f0a8f2fc150a35bf0ade826f47f521ecb0f8585c946d7d35bf8fcd8316c3e16168b0f6582b2c4bb13ebf8ade8c4fc137936bf846585bac3f361e490b9a879b42b793cbf840082b243c2a0a010ba08750411621d31064a822143c9208cb056587c2c2d160c4b062d826f42dd2174d04e84e4fe3c2a17251ed34c4fe16ba1d5d1f7b4f8fe10020ac90f0a857d43bea349f18ef8997c2c6a09351acf8592c3c96094b0aa58f69c3e160c8b0b458262c164a170b05a582b2c14b61e810ade85c8418921fa90b784c77e10021e15041a828d461be399f064a8e13c739e1e810565874842d161d31062d8a37e111a15bc986fc20043c2a164b0f258252c2a963da70f858322c2d16098b059285c2c16960acb052d87a042b7a17210fae85bc41891265f840087854633e359f0b258252c2a963da70f8585a2c13160c950b8582b2c14b609bd11cf87a0445de1721062448e7e10021741050e831226b3f1e1505428e67e10022e771e4f4c67e10021e150f658572c3e16168b0b258ae3c15160c951e4fc7cc4585e08b09a4fc20043c2a1dbd04e985a643d3209990b2785d3c12021f01053e825f4655e31af064a82c543e2a152505928a1bc483e1ecb05e587c2c3b1616eb0fcd824ec2e6a3c1f8ade8b07e3aba341f97ed85cca483f0ac904e987ffc61de1789117787e6c10b60a5b0f858322c1316099b0fed87aac3dd61edb0aa589fdc3e6216710636824a42af216e905518774c10a6091c9177c56f4137a1e6d1fd485cd43c960c8b0f754c3be18922f6f1fb7c287413792f6f85648274c3ffe1f9b042d8296c3e160c8b04c58312c1756)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6029856482454cf920aa5045282bdc14de4f890b9759f26b2e25921193c82f8c2fc6172d3d308567aa7930ac904e99c5242d4a15a50ed28205c3fae170f060f8587c2e3e0a9f0f4e91524959251c9ac9082f8c2fc62f9b04518269c117617c70fd38e21417de09913d208b85416f14ac9848a876f4154a08a5047b821bc3a5e474927a48232c199616cb0f858322c1316156b0f2d879ac2e5625c725c4823f4be930b830fc187b129e9308010f24859243ce22d0ea3a4c76f42e16088b0ac587c2c19161d8b0a95859ac3ad60b5b12e3823f42bb21eb905c187b128a9309150430965c4154a08e1047b5c526122a1dbd04e9986243afa1e230e9182e5c136e091f043f87ef42cfa16ff0f4e9b124b2e20aa50bfb826bc11c22a0f22c45b12615920915043098ac4154a08a50bfb82dbc135e2a0f3bc485c2c15161f0b0b458232c2b964f89b93887922ef131fff25c487b0c3eb60adb0f858262c681d4b89840087ae4137209d90b2c87a02fb1316ab0f5587c2c1916170b0f658332c5fed45898fff8ed6c137215790f618f6b43d5551898f8582eaac3130801056482454991216b10f58826c42ece0837055b821dc3cee27050f4e830ec3e1608cb052485d5cb9130aa5263888b4a991358090430922243aae0acf05ff9f422b113080106309102291131e9d3b848265c109e157f3e845fc263e7617c71fb08cd1497217709a9848204416ce16572a0489c1418761f0b0b55982c2a6135d090f878227cfa13341b1cbd57426c56209150ede8274c154a08a53d0485df410260c130b098303c175e08ef135685c2c11161f0b0645859ac3ad616450f9c87b12f41308010ede89c1468360c3b0f85859ac3bb6397b0b4c8566414fa3f9b0487550263a4e2c873f98510262ac21e80bc04c20f413d15809860085b24122a56f105d887ec4155216a905b382b5c14ee152904bb89c1468361e9d061d824ec3e161d8b046582f2c9be20aa50fab8bfdc3bad4df18ae9854f4b2420be30bf18be6c134e15a7045d832ec2f8e1fa70f638571c710a3c5b04f6875cc3bb956f18ede8274cb762177d04098304c2c26165704ab8227c2afe087d0f3e82ffc3d3a6d7104658332c15961f0b064585a2c2e161ecb0ab5879ac12966b712c9082f8c5f3609a7045d85f1c3f4e38853d2085cfad6e30915055282294181e08ef05d782714718e1e44b6b8d09c4dce216490f24965c4175e48713338565c6b2420be317cd8269c174e08bb04dd85f1c2a8e3e64b738c2454181e0aa518018d5b2cce30ac9048a82a94114a0c0f04779c9c62c920a710504824a284e309153a388303c154a4c719f028b912e8e316490f24921c4f762170b0f858ad6cde014871840087ffc3d9615cb0f8585a2c2a561f5b378082a2c3d860b411c9387a02f7632ff705d756ec62d9227052c608d06c18760a3b0b1d878ec12761f0b064585a2c13161d8b0b258752c119616ab0b758246c3ad6159b06358226c2ab60aab0f0d82f2c2b5a58b1040887aa4135216e705ab87a74b96262b1ac9090ac617c654b117cd572c6122a0aa504738bfdc17cd54b184d3822ec2f8e1fa713c0562c610020ac933988304414221530b058c5f8c114663c0bf98c749c2e4e08bb0b5d85f1c128e4b90b398c2454a1a26331042785dfc154a0bf717fb87abac66309152e1885a7c159e4c610b0787c94133a1faf0677948c45c8a5e31045d85f1c97224e312098c251c4e5a17e2af18c30042c8e78d0a718d2e442c8e0947045d85aec3f4e172705f18d204e4632a5d0497548c6c08208a3042c8a974548d5c31848a82a94114a1e9d10239234448b27dd1040083004c7a21f3516c29340418820a410f4099f445fee16490f04854bacfa31dbd0bbb87ddc13b21eb91f9b82e0c3e121dc4b1e8d0744eda27cd0bee8c2b242f8e0827045d85aec2c8e1d27063382f8c2fc644d13368824a4f4c276d120e8cbfdc2c921e49065785cb4773176d184fb85cb4770966d1856487b24e9a21f773e6887cd49a023fb705bb97884d5817cd184fb85cb4438e378704585d3465fee16490504854ba89a30c013c68c78342c1a16b523805234619ee2ff705975434618020ac90b64824542ba643110bb487b24a92242510be38289c11761dbb0f0385e1c2c8e1d2704d3856ec17c617e3352887a745f360ba50bd287e9410ca1f0f059482acc13660cd505978bfdc19ee2e45044c878342d6a2feb06208a8ac3fb215b8b528c5a7caf2262511c5499e42c4a37a6139c850946180255910b4f82b3c8722579127c885c9c2d76094725c88b914e722160f0f9a934045fee1e490620829042de14f9185f19ee442fc5579184ce99e462c1e47918b0485922f723639139c889a149723218506005ce465c8a3f65128b58e465b0a6f60a1c8c7cec157608bb0b5d8749c18ce2780aac8c7a7493220be32b488fd84464e1f3aa4c8c5c9cb24216bb0ed385b4c479a1d93063785c24ed23083d048e55a4617c63f6104d38769c174e08bb0b5d826ec3f4e17fb0fc38551c7cca3d45172288c144f0154918ae98213c3d66177f0f4e9404417c617e331888fd84134e0ba7045d826ec3e76154737b0824fc7cca2e45240882fdc117a21c71aff87cc2c6235111060050c4618020ac90ae9824a43b5243e1042787acc2efe1e9d280882f8c2fc67c112888c5f1c144e08bb0edd82dec2c8e09a70add87b4c3d5e2ff705fb8b9143c1a160d0b5a82bb4188217a10fa45f0467ec209a705d3822ec13761f3b0aa39bd84127e31291f32920465c8a172d1d7354046177a1d270b93822ec2d761f3b0be385a9c128e1da711e685b4c12a60b430f57858345fee2e4505fb50f86177a74612db087a74aec21f0f23708749c2e4e08bb0b5d87cec2f8e16a704a38769c479a16d304a982d0c165e160d17fb8b91419ed46e185f185f8c114670e10be38289c11761dbb0b23856ec165e2ff7067b8b9145cca1e0d0bf787f542e5a1e91189485632e1c33f6105d3826ec2a8e6f612cb085fbadec30bbd0f9a87a8cba015761ac9082f8c5f36) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1eab0b9587ae4a20a09b8aa82c200413b20b210a9087c8410a61f310f9e87472a20b0801056482de418b216910f40824a4164215213c045981619a20928a302c5b643d017a05b40282efc159e0bff2c608d06c4e0a0c3b051d858ec3e160c8b0b45859ac3ad60c6b0aad935e43f5d68058ede8274c3b3a49f90bbe8204c2c2615bf060792fe4eff30ac90b8582a2c3e16168b04658572cf9f14bf9befc9cfe610021e490b24825c459097df986658322c3cd60baf0ab887912abf31f5b056d87c2c13166b80acfcc300491f216c8a4fcc2b24b182341b1382830ec1476163b049d87c2c1916168b0ec58232c2cd61d6b06358556c179674f905c7855dcf9f31e490b24858242ce20928ba7cc2004159268f9227cc79242c92090918675a3e6baf215f6a47ccd23c15620cb10ee882f4464520c40afbcc296419716f798ea8854c29ef30c910bbc5dde6180216c91a478821415620cb13ea0856a296f31f3b055d822ec2d761d2706338e212baf34d790bbb5b5e63a4e7738a6bcc76f4f2f2178512e38f83c11f97979840092e24c2f25d81378087e4cad5161798ede8300cb5517e79840082b243d6209b7043b879dc4e0a1d9d2a3c5e9e610020ac9048a9f0e488f257b90f58820a4136e08770f3b89c14154a5479861d8d43c2ead447985648245414520b970b2b82a5c3aae27050552830ec3ece1de70f85855c44a1d57b985648274ca77215a50b878587c2e3e4ac9054f54ee6a53209150ede914e4d3721fbd0b3e85bfc2d7e17f7045282dbcad7209aeb4dcc24543b7a53390452987a4d572087d0f3e856fc181e0baf2b5cc55c4541e1e493bc48bd8c11956ab9ac608d06c4e0a0c3b0f1d824ec3e16098b0ec58232c2d560aab05e59a2e42eee5ca925c45a2e69e9231e705575c2e6177a15d30f518568c2ffa15930bd98314c11a5773985f19e9842fc56739860082ef43a4e1727045d85aec3e767a38a99cc2ffc2c1e341b1382830ec12761f0b0ec58232c17964c60a29cc2454154a1f2505ff85bfc3f5e0cef2c608d06c4e0a4b89061d878ec3e16098b0b5582aacb9517a398be38251c3c1a160d045a832d42ffa1f7506205f0e6f3b20b5705df82a7c3aae169f04bb879dc159e0bff0b7f8d06c4e0a0c3b049d87c2c3b16164b046587e6c179631e70b078574caf3208bf32a08818482027dd931ecc2f8c790217e2beecc749c2e4e08bb0b5d87cec2f8e094730408eb32f3b35f692a7499ba4bcb276d93dcc85ac416ce0ad7061b876dc14ee56d8bb6cdc5a42ba556d98ae99630468362705061d828ec2c76093b0f858322c2d161d8b0b258232c2cd61f9b0eb58556c1796735935ac87d5c2bee7b992bcc85f1c104e09f7045d85aec3a4e09a7063382f8c2fc616d32dacc568c6f816b5998f38bfdc155d73599722822dcaf3217370eeb911642fc61d270b9388744117616bb116787e9c3b4e1ed30b6982c4c3b2649a920d485f5abcb30c010b648204412220d110b8885d9c142e1f9704ab85a5c4e0a0c3b049d87c2c3b16164b0fcd82f2caf325459864b9916690b244599e9087a8cb0b315a32d0082f8a90b317e31e438749c43a21ff5045d87d1c18596f998458832442d2221c6abccc55742e5a3af7055e5ee665c8a5d9904d38769c117616bb0fd385c9c52d17d99851e82af2bb331ed30b6982c4c3b2656e90e9385c9c43a23d21045d85aec3f4e094724d49f2649d3208170b87962629d33080105649e464a5325899060882844172e1657182e854c2a533164f0ba796304408d7c99840082b243d6209b10ad882f5c2bae09c51c4d87912b1330ac904e99ac642e161f0b046595c642b4a161f0b8f874bc8e92086eab8cde464b6320c0f0bfb8d06ab6330d090b245ac6610020c0105de95064e5020b4304068270418820a210f4092864b23241193c8cc2dbcc3d159198afb8303c2fee17770bb8859647ef94119ab0c82ebc135e0aaf1382825c4edd156198f3893d2419960c8b0f35859642a894a1985648274c2b4a1fef047b874bc10de097127a49d066784e1e44aa0cc200418020bbd0ffe82a0c101a09a10620829043d0247e9047b874bc10de09d90f0493d24f4021dc4a3f4c76f4a7d2167d0bfb82dbcebd209aea9f4c76f4c3d209d92af4879f4181e0baf3af4ca83cef1155e993829630418760a3b0f858322c3ad61dc50f0499f42c3d3152f0477825bc3eee157113829dba6548a1e48ab74d8da4177966e98b528305c2c2e0837051b87c3c123e089f040f89c1468362e45061d824ec4fce0cf6aa74c2ef43e7615bb3020822ec3b761d2704d38289c17c61ed33eb485b4abed30bbd0ae99a5a415665d69293491da6177a1ed30b6993ea4128e16bb0b9398da617c617e33eb4c250c72cd5d6985de85f1c1176164706538269c3c1a1ed305418564ad2d315d33d349c5a62f8e0827045d85aec3a4e09a70633939a617c617e30f6985b4c8cd309731be05e9a6177a6da9045d87e9c98d252698ed382e9c2d7609bb0b938551c5b114c698f6985b4c49424fa91ee582f8af0d347a936d4822ec15f61fa7103099ea43da616d313cb904c49f530bbd0f06966a42c1967a9a5d4830028f530c010be38209c78923808a5d4c2e9c2f4e203104dd876ec2a8e0cfb14e85b6a6177a164704d3878342c1a1ed30b69966a615060b430bfe526a6177a15d305298594c642141a98400876f497125aa9047e9bc04ad5315d90b2c877143e121e80ad54c20043b7a17bd0b018fcdcc553154504ec85dc43d015ca98ede8216454ba6f0105dc8200c516d44a9848a87ffc175a762904ff8315c14ae17b70fdb8753c3a3e0b1f0eaf859fc3efe1dff13828d06c3d3a0c3b049d87c2c3b1608cb05e5924a49a520aa52c94534a63ffe3e0522948b914b25145298fff8e7b4b253080f17fb876ba92531fff04309f8a473da588904075f8a6122a1fff055289ab4101d76298400824543b7a53c90f6a8785c2c6e0aef0f778217c2cbe175f056f89c143d3a0c3b049d87c2c3b1608cb05e5980a410c2597105528238415ed) (ReplayFast.packedGroup 6 0xb5105649e2d42b7a09bd0446833a4194208b90ebc5e2d63c2a0895041e82af4111a0b78a85ac7a443eba1e8ca05ac32b4f482153eaf9ac2b24d78a1e5b0aad8969c3e16168b0b2587e6c2c7608b1138288d3aa66b0ac904e985e743f3a17bf055e9f604d7897535840082b2413a661d50f858796c18760cad231a950d42f3a1f9d0f1f82af418b627e50b45874843fd615f4a31ac274c2a664a350f3a857d2946b08010f0a87fac18362a690b458762c2d2a094b0f9594712a86b08010ede89c14aa822a6904a59e3142bea168b0f90825d416565fd5847e85c0c2d714fd585648785413a61e290b5287a94134a15a50ed28285c3fae0c370b8782bbc183e161f0f0f85c7c3e3e1dc90be485f4c146647c50b8695714c9a951d58ace95852c3ab08010b2582facbdab1f310e90857d29dab09150f4293a54139d66d58ede85c2c2b161f0b0ec582fac3b361f9b05ad856f4d78a0cdd0efa857d42c6a54d58b3a823f2c9ab09150ede91794153e0b0b344a855543d0a09cf314a857bce6aa170b044587c2c1916152b0b5585eacab0a5d810fc191112e6ab08010f0a876f43ffe4e950e96936543b2a0cbd0f9e822f4c8aa0a01254283164192216ab0f55826ac3e160c8b0b4587d2c2bd61f1b04cd87f6c3a5608db0bc5832e46f760ad90f61875d410a60a0306609d15411121d1cba2ac25c42b5a161cb22ac20043b7a1e810b6c85d443ff20bab0fd587c2c2d161d4b0b7582a6c3bb6466537808212cbb021d35042c85e0c15260ca121ca8242411ed43958ec487674f38a1f710bb65365610021dbd0bb587dac11d61f0b064585a2c17561eab059592a14ab0a1e812ec085b6488894e9584009aa543d024a85064887aac508208b0b54ac5b642ea21f311aad87fe2c52b080135e287cb43cb60b5b0f858762c2c9616ab0ac587cc4950a5024b44ac7ffcb42a6bc50b618796c12b60b5b0f858322c3b16164b0b55859ac2db61d6b0ac582a8c195a08010f9693454116209410aa0829143a5d4d15840087a042af208b904008245410f21f310ba887544124209cf0b6287d8c10de0be30bf28ca3c3a4d5615ac909db6417c644c51c4256856122a15ef0b5693394d82a5c1505528227411ed5c15ac0a89732d82b77e52564960543fde5015047b9e0563b3a65c4ac0ac7a74a391681584ce8b9143c19701598038591aa02b1e152dc29cfe41596168b047590e143b2977e58f0a824543b7a170b044587c2c1916164b0bb585eac3b2a080b054f92b248cca5d810fc18760c100a42e4a2f2c7854122a1dbd3b1282a7c16164ac92ad2857bc2d5a6d652a7285c2c2b161f0b0ec58592c2a56176b05ad87ae43b2a08fd0f6c90b96139e1e85225496994f3b14ce58add8e80496f154e58f0a99d94aeca09b90f5c903943cb61f0b046585dacb0c940e58400876f411fa1dd90f40859643a5d5765a63287852cecb0801048a87a14139e6ac10b45826ac3f564a850f4085b642ea21ff8b6b2c24543b7a1fff0bde9a9948cca1f0b0b8582eac13b67c650f428273c3a5a6ac1052c8598c2d160a0504d5828c412f146658a95859aca5095a65a3c287fbad4cb42253e3285c2c3e16152b0b5595612f8cb1e152032826e498cb0b2b0b9585a2c131608eb0b65961963b2a44a90ff79e7643b3a73f9047b501963cb21d2ebfd2c20043b7a09b90f5c90e9417d61feb0f8585a2c3cb6094b047e877643d021541045850e96100215f50efa87c843c6a1e80bad2d61642fc555a58f969fa92cb4b16490f2482c8416821e80b4d2c5cac3e56098b0ec585b2c183629cebf52c2004e14a44a50f8585c2cf94a0b2b0f9585a2c3b16094b060d87cc43bea15f5049a883faf94b08010ede826e43d72170304ac9e314416d44a58ede854ac17d668a584dc85c0c3be970a58ede9cc942e16088b0ac587c2c19161d8b0b25854ac17d669c5052582d6cd64b1f313f62823f2e64b08012a9287c2c2c96152b34e2822c4137215410f405549610021dbd0f2d823f4bc4a09b90f5c877643d0215410fa09e31411615e258f958762c18367cc4bb12c2454163a089d047b94894193a0a9f058582a94c4495225b012857bac44b79c522e250896100209150f428273cd5825ec10b45854ac129609ab0f8587cc4950a170b2812c5d443d016025848a823dc153e0b0b05529e714175a25ccabe2da5a48f52330ca3e2d371417dd7bc5b5e2877d2b78b2bf7047e5af16fe8a1dbca5e2d7d243b7973c58fcd92e1418b563c58f0a87654730e15bcaee2da5a4a9d23d44a6e2c7854ed8a55c58e92874bacb8b2e4534b4517163e3a15eebce2c7fbc60d24044b4e2c20042c96152b28e2c7cc42a421eb8a0e2c557412d97ec585618afdc3d721ed904e85db16868a5f450af759b163b7a170b0ac587c2c3b160beb05ad94b16f98a08fd0b618ff3af98b0ac3167b573163d7223f70afa53316edb2592105f18cc04898b32db17cd5e3163b7a164b04a587c2c2d161e5b0ff5877d4fe8b16c331a257d163b7a7a410b258792c12961f0b064585a2c3cb61eab05959ab04ab0a63458561823f2868b1e15048a876f419ea7a410b258792c1296154b0f858322c2d16098b0b8582eac3cb61eab056582cac19d61d95040582a7cff0a4ac905569e114175a5b85047b87674f4f21e8504e782644ab0a5ec104bc823f4117244458ec182012f08b08010ff787a747c0a40450b2492a1459094045b3c2823daff0b0915058e89734113a171d2e44823dacf0b2e45116951e163b3a4385047b56e162c96094b25c2c7c2c2d16170b05659cfe2870b59850b8587c2c11961e490ab8874baab0b1dbd052c826e410061578acc2dcfe411960ccb0b6587c2c1916098b04cd87f6c3d56172b040092a143d026a851bdd9541419716a85842c874ba950b0c590648825e2a50b25c70e9758a16ca827779053d879ec11761dbb0be387e9c114e3884a242c76f413a61fff3f3c9e8143afa1e230e9187ef42cfa16ff0b5f876742fee77f92afc9cfe43d8608cb066585b2c3e160c8b04c587b2c1856))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x168b04c585c2c3d96156b04cd879ac2d36094b0b659adc4cf3a0c0f28ea856fc3e6208b127ce87a0412421d210a8e53e7610021e3504a082db2cf3b0801227c82b22f73b404d25f692072d73b1695234e52e763c2a1725290e93c748d3a15bd04de8fae4b33a7d1d0f85854acd63a460114c7566761002410d0f408a63c76b21f0b066585b2c3cb60c8b04c59af143dd6172b358651a763c2a1715044a89c14b1820c3b0b1d87c2c2d160beb0aad9ac72d93b170b054587c2c2d161f9b0b1d856f4f61a09bcb44ec30ec913b0c5b284e5c2762c76509d8ade826f4813b0ac904e987f74107a2d58a78ec5c2c2b161f0b0ec5854ac17d60b5b358ec76f4d78a44a50f5c857d4863b1643047e5f47610020ac90f0a8274c3d961e5b061d9af144e0a15bd04de97874125208dd063485ccc3de65a1caf0ec200415921e1504e987b243dd23ef70b39968763b2a58c104759e3d41371521d840087e6c18b61f0b0b4585c2c3cb60b2b0ff59af143bea72ad04dc9a0763e821e80a40ec200496ea6bed299a94bd43f360c5b052d87c2c2d16098b0b8587fac2a965ed50f405afb6b31a0800a5f6c24543b7a09d30b118788c124615230e91854cc3f2e1db7048f821fc3f7a167d04199ceb483da1e8525c6830ba83db080135d69abb43f361f0b0b8587b2c3d020ac913f29edb443f56aed840082b243c2a626d0b7f8ccb4185e796d3db6824a43d9609cb0f858322c2c9608cb05f58292c630e08b104e88748412421ef52b5a82234d6da15bd0bfb85a542c917b6da85a87a4448816b6d840087b2c2b961f0b0b4582fac15161e810e9087d8c3dea0be3041a949b42d7d796d840082b242dd21f6905a882af43d02155d0fb185c2c151616bf05f187c2c2d16164b04658572c4bb256b50bfb949b62b3a5920b136c200415923cc50f988592c3c961f0b064585c2c3f160c2b04cd87f6c1a361e81285a824a43cea083d05848747413d20ca105628214acf5b0c09185651eb6106a41c4bdd6c2164516d5bad8586828b2d75b0a9112209edd2e75b153f36d6996b2c75b1f631b2250eb617ba0abcbed6c324411615dad855294752db5b0c590648822c45c2a1d78b2d6c2004122a6aad0f42830bcbd5a1e810b6c85d44180a355b0f9857ab61592170b054587c2c2d16164b0ae5822c46ad21f30b556d3394b95a16feb956c200416561feb0f5c87c842be95cad84009c4b43d9615cb0f8585a2c2c960beb054587a04100216c9048a8574c11621f310ba887c443aa21d21061787bd43ec61fd505f18749c164e08bb065d821e415f60d07064387e9c2e8e17b9058282854182a17b30ad48568c13ba0b4cb896c20043c2a662d0f4085c2c3e1616ab173b8225476b61578b316c300414420c410f0a9c8b4945b1d2504d75c8b6bc9a1f0b04cd879d41592542d052d8262c2a964e4caa16c2b24a39a1f310f258252c1916168b0f7587fac3dea173533e6824a4107a0b09055e85eb43c3967cd8b6487854122a0bbd0ed482d74157a15bd05ee85c54d52a0c2f0fb182f8c3a4e08bb057d8321c148e1f470ad4820c4182a664ca8e6c2004159216c9048a854f43aa2092105a885d4412520c2f0ed487d8c17c61d27059387c9c11760cbb04dd82bec1a0e0c87052387d1c3f4e08870ba38571c108e15a9060a85c14160a17b905d185944f29a17f70b248332c159616cb064585a2c13161eeb04a585cac1036287b0f7a87e643faa17350b7c82d34175a17650aee5e536122a0bbd0ae982a9440c20cd50bb285ecc3c7a464caf26c2b242c964e4d845887cc416a22568b326c5c148c9b162d0fa1823d2b49b08010f658572c3e16168b0a9582fac15161eb925a0857d2989b0ac90f0a85c943c920c7104b8824a419ba7d98a426c2b2411621f31044899812809b09150ede8274ca31a4c0d0f429f6343c4615230a99830bc86824b8d916d89854665a08d1051a8e09afb1b458d297a8296c195a098b0f1f8552cf481458d840092dd4b31b7bb50f4082a2c8e1a5440a8c6c588c3f7e5e8d0656874fabd1b570d35e294a348d1a1ecb3546904328d1b6f0d2246830ecd51b0a350f8582fac3be9528d8ede87e6c18b61f0b0b4585c2c3fd6308f0efa99236186a08fca246c2004de1a0c3b0b1d87c2c2d16152b0b7582fac15166b0d0f405bc36159209d3138288adaae1b155b18db91c362d1631babd86c2b244aa209d2b586c200415921e150ede8274c3bea15f504ba87c843d7216b90b4a85c0c137a15bd047e8556c636e168b0b9a858ec4aa1410d8400876f43d9615cb0f8585a2c2a560beb05458556c3d026bc50efa857d412ea1f212fea508363b7a6bc52de25703611fa09350f4053036122a1dbd04e9973d42e16088b054587a2c3e160c8b0b458262c2c96091b0fcd8566c2b96163b064d87cc4a5ea544117bc89c143c4615230fcb876dc123e087f0b7f85fdc154a0ac90656854fca16a3af72bcc88b6c125215ad0b5f830bc3ed2159d116987d8c123a1d930b698269c3b4e08bb0b5d87e9c2e4e72f5971b8278aa5eb0ac904e985e743f3a0abcae7ad9ed4feea4b74a67ac200491ea08b11dbd8252cf1eb1f410b4587fac3be948f58400855043a8209b911fb877d2feeb6f7535ba822c2deeb1e4b06458346cf6ea4340b3bac32e4138a17d8bdbac2a44146a27feb5bac2a4486814b75a2ba94cd4d78a1e5b0aad87c2c2d161f9b0ae5858ecaaeb2705147f856f28aeb080105648274cccea179d0fce82af418b60a5b0b458262c3fd6154b0efa87504116166758400878543b7a58750b4a9550454d2164b04a59e3142bea1f0b0b45824d43e821e5b0595823f42c8616b8ac3ac2004c0ea78c50ea087d0476f56075840087854116255410aa085c54112a58c104dc59ed6100253b50f405eed6be6a61d50f858796c18765434a9dac76f413a67535299a97cd43c4615230e91902d42c961e4b04a58552c3e160c8b0b458262c3f161ecb0f558346c3fd60a5b0f3a96ad2ad6b09150b1282a942c9217f6ad5ac7bd4195a0ac90a9f942d41252) (ReplayFast.packedGroup 6 0x1f0b06458762c11561eab0b4d87cac16da0a590f01855e42d7215f905dc5c38eb6c650e38ade826f43aba47630f8582fac9ec71dbd04e99f3143fba50c0a3b1c274c18763940adb1c76f43f360c5b052d87c2c2d16098b062582eac3cb60b2b0ff58552cd78a08fd2106822c43e6215f504e88590c10860805053c85ae2bcc71dbd20d19f18c2b7a1f9b062d8296c3e16168b04c58312c3cb60b2b0ff58552cd6497c6384e987574d0c66bc50f2d8556c3e16168b0fcd858ec683d68638ede8274c874608fd29d187c2c18960c3b0b9987f74137a0c5b052d85a2c13160b2b0ff58552cfd8a1f30a9d1c54ac17d66b1ca1d1c785413a61e5b0aad87c2c2d16164b0a9585dac3f36163b0458826e4137a17330f3c8c5a2834716c30b1a877d418361d8b052c87cac137166a38f9b9848c814616c3225287c2c18766ca30b458316c2b7a54a304de5b28e3b7a0b2b0ff59a292a94709d33051859cc14b209b90e958575ce1470c8b0f3582912c147394104e95028e13a67b230ade9b48c18e60c93066e85f6c2d16179abd91c7e6c10b60c5b0f858322c2d161e5b0f7587facd78a6ec2b691c76f4aa465123047e5548e13a61e5b0f85859ac3b360cdd0b39879142bad512385619f88ac2471e150e928575afc470915065697f743d0a1ed70f6c859d4b98946238f0a8274c57ee0c75061e87facb98a17330b4587b642bb21673047582f943b2954238f0a876f42e4a1e49046585b2c3e16098b0f2d85cac10366bc504dc87ae43bea15f50b8190c72cf8708010ede9370c2daa1ed50fcf8597c2ebe63c38f7a82fac3e160c3b13828a9a29b871e15276187e3c2c9e174f3ce1da70cb3871d2504875a70e408e152b059587c2c2d161ecb061d8316caae96ec38b9a877d29d875ac30ff1825fc19fe458ca361c2454154a0cd2ad61c76f413a67b9d04098304c142616130b19878cc113e157f057f821f43cfa0bd30fe993a0cd1871e1528619c30e3a4a0baea861c200415924843212194d0c5cee1e810548822c42c96154b0f858262c3d960a5b1eed824a2a68708012a2087a041592714304948a8ec3d9615bd0f858592c15361d9b045893e7419b97143840082b247bb61f9b062d8296c3e16168b04c5878ac2ad60b2b0aa5822c43e6215410574823443ed26774a121db10c16a22bdb0f985b10e10020ac904948272c798a0c8b0e90824842b36151ca421c2b243d9265833bc187d742b7a0a5b37c1c262c2a963b84bbc1c2004159254410f408a9a4db0615bd05ae821a411621e4b064587bac2e6a69bcb6c1c296c1316154b0b48822c2cb070801050082b2411222a3b0458856f43c961fa906348322c3cd6647cb741ca8ec2b794e838f0a824543ffe1715044a85a5417fe72fd0f42858bcbd5a4e9528019d40c2d2208b10b258792c1296154b0f858322c2d16098b05d58286c13b61eab068d87b6c3fd60a5b2981831642ef20aa3051a87d743dea0abd054687d341a195303840087ffc3d0261bd0ba885b642cc61604ba81c200415921fff390187a042ea216d90f988f3142c96094b0aa5824a43e16168b04c582eac2e3609db0ff58296c2c0a16633fde906f2e40708010fff8280418b20c9104588792c19160b4b0f55879ac2d361edb0bbc82a8c2e1a47ad3f3e5400e10020ac939fe87a04e07a0c910f85822c43d96099b04a585a2c15961e490638924f2e7fb0ac90fff85d442db276dd33d687cc4798a1f0b0f258252c2a96092905d58276c1916168b04c585a442c0a0d1b056582cac14b616630f24832e4d97a1fa90b3c87a34119a0abcb97edc6f42e1a7b7d247e913f4159276dd0f8587b2c12520b5133d6513f61002477d3c9e87c2ce07948fd8fae97df4cefa1d91063897c043c915f7d840082804eef94f7d85389c4f2eefb76dd0f85928f2cefb080123becf4bc3d017b7d8400989f414020a352cbe87d743b2249bd0f858286c13363b850f259f2f419160d0d068d82a32b2fb4e7d0548822c43c960c8b05a5879acfcfb0c5912ad8591419e14e7d8564855748f5a0a9b0b4d87c2c19161ecb042d824a4107a0abcb13eddef488fa1f0b0ea5859ac153647ad0478991f63c8a0baea23ec20041592170b0f658266c3d0209290f3a82c242a397fbd853a828f43dea380f055e5def610021f5d24de87c2c2e161e812ade87a44770a1e4b064582d2c3f961e6b053482bc456b61644aadec20d412da169b064585facd37b1e750f7a526f62c963b84b8dec5cfc195a6d3cb0dec266cf97941bd840082b24b57a1f0b0b8587b2c3d0209290fa8828f455c95abd85648592c7f0a1f310545833442d163336be5ec21d42fba161cb65ecf4bcbe7a703d0f8587b2c909a1e4b04a58552c1916168b04c582e6c15960a5b262657cf610021e813b6e87d4414ea1f0b0f988ec9c3c96094b064585a2c3dd6169b0ff59bb742e6a1ef4b69ed1974dfba15bf2fee8303cb87a513cbc9ec2b243d96099b249ed20f41251713dba0c87922a27b0ac9251e87c2c119616eb0ecd87e6c3c9216490b9a87bd4143a0abd351ec7ea419b94a3d840085c2c13361e810484879d42a395c3d85649c0f43e161ecb04cd920f41252089106388a59c1161483d8b049da42e07b08010b258232c116209410f2457f76bb5a0914b7eed6b743c6a73dd35ee87c2c2c960a9b27ce822c2d7bb1ecb04cd9b772e7bb089105ae875c41162156d1bc88792adbbb0ac90fff824a4107a091d0fb487cc43c960c8b0f5585a6c3db64f9d39a082a8c2ef15edd9bc88332addbb0b5d0b38875b2edbb08010b258232c3e6209210b2456b7610020ac92dae87c2c2c960a9b0f98822c4ceba50dd04948272c2b960c8b0b458566c15161e810f3a824842a3950dd840082b242dd20b510fb4824743d02159b06458222acebb0ac9043482ea43ad95b5d840082b243ffe170b0f65822ac1756099b04ed87a043cea151d0b0e8248416420b090b9e85f743e6209290b318792c2c0a0c8b05dc87aac2d361edb0eb682a8c568d465d840082fac2fd61feb040d87c2c1916)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb2ea9a5c265c156e084f060f8217c10fe157f3ca58777cca971f2d0f8e92072f297540905f19fc241176164728a5c78342d6a54f2a0a5c300410c20ae104709d12c3bbe0bf72a0482f8cfe1208bb05bd8591c134e1e0d0b0687b4c2d6a0aed062085e847ff5744ba2259a5a445a61ef6a225c5b242ba617a50fd2826cc9715704b840082b243d6209b1041b854dc2eae56150b4e82cdc18922ad93d205ee2e4ab23ffeadc5c5a746c765280a5c5c3004177a1def3b4595a4417c617c70fe3822ec1976164704d38561c3d4e1e0d0b0685b4c2d6a1543062087e842f42528aaf45c31ac12d62212a745c77bcc561768bac909fcc43bdd668b8f9d856ec11761dbb0e938269c144e3ccca945c209412a5628b8400876f4d78a2c5704dc99d043d71748b8bc89fd4aa9174f0b048a5922e5a9215d2a245c78542e2a089513828d06c1876093b0f858762c11960bcb17fb5bc2e3ce21e80a785c7614bb89770b8f9692072ae17091504c2933128e171fff040787bdc2dee1f2d2e895cc2e1592420b370587c2c3d960c2b0af587c6c133609290ad69642cf2171f2d25ce5642e3b7a16093c9e820f43c3a09e9052187b442da21d74b705c20041196152b25e982d04137247910564824a42b96168b0aad9af14115d420b840082b243c2a09e5049487b2c3e16164b0a9592f4c168209412405dbd041971700bb5b987852a0171e150ede82994533a67f32c6087b64bd820c03047e59fce3c2a2a5d042c829942f0a1d950b228b09c3ed563f39ea2907ca87e7091505529e052bbe755f3052d8262c2a9671f2aaf9d67cc2e5a390337865e7ce14861d74acf9c7b2c3e16164b38f9c5cb445b551f3852d9bc32c3e72efb0612507ce95e66ef32979967e2dde70afb0b7d87bec117616bb0edd8749c104e166710fb52bce15762417122c54bce14f61e7b045d876ec3e761fa704538b004c8a554f386008583442ca17751400563ce12c25c00b479c5a442a6217510efc92a143d0140f3860083094144a0ba10a9c53dce13e20b68bbb9c32ec2e8e094cb3b9c2b243c9231e7351e56dcec7b215d2b5b9c76546836176b047587c2c2d161ecb05658bfdadae708472b29826ec13861f273b9c515ce18020a5104ee82da43f822b06b8b9c5b243cd20950b0b9cb0049ce60a670fdc826ec2e0d4e73848a82554d00156738ef4824f2cce70c010b64824542ba60b650bb2856a42f6649530f1e9954c174238d6b639c3004177a0c39051c831042ffa17a33280561ce122a7a330ae9521ce10021dbd054c82b9c19ae088f0b478313c129e08cf36d955ece10020ac90f58856c42bae085904dc8b074148953b38ede8274c3c461d232b99576ce3db208fcb6d9c85443d9615cb0ee587c2c2d16098b0a9582fac1516155b35e2826e43d725d33047e9e64c87014eb38ff985ecaed6716c90ae982bec3f4e6ab320a9856a2d56715d30fd38559c2f660a5336a050ace6df61f9abe59c2b24f16609d2b659d52cc15914cb38be682f343fe554b38f65830ac13d20928bc59c7f74107a3628b459da304125148b3857d9814c117609c336bc502cefb127bacbf99c20042e160bab0f4085b641809573384d78ed6cf75a754104dc56cce3e0e0887045d832ec2f8e0b273f498558c3bc55d3384009ed043b794d338f0a8274ccfa6163d2bc087652f267155b35e29ab02d26757d3065c524ce14ca1d94b899c2b242d7a083d0fee824a4562a1d710ac8829a2ec6708cb0a9587ae4f62609b8bd19c242c2c1617b2b519c57643f2615c4b919c2b243c2a1dbd05329ab0410b2168b04dc8572c2c5608eb062d858ec2a561d2b2c6099f4c3e160c8b04948796c3cd60b5d047e96a4c2d7957d38fcc85be2cfa70ac9047482ba43dd264930b5e52f4e3a9608cb11c354f4e7b221d26b1e9c2d8c14a66a81280087fcadba70ac90f0a8274c3ffe085905328a974fea61ec93d6985b0cd78a1e5b0ead87c2c1316166b0b6d9634c14d60aa304398884af5a70ac904e99ab04bd8277930b45854ac3a562e1304d587c2c191608730bbc821ac3cd60ba91ffb5634e3c2a152b0b5585dac19727bad04fc87652fea70ac90f0a91d4cd78a6ac12f6085a2ce0a547538564878543cb6155b0f8585a2c2ed615cb163050d4e3ca20af8bea9c5a2c2ab66bc4b6a9c574c2f66159306298334acaa71e3d16465154eb4027280bca9c77cc2c5959538b2887564184149538ae9877ec3f4e081920a9c78f42f657e5385de8574c2ffa72811b038209aaca717870423822ec137617c70f939fa4a94a71e5b0aad82d6c3e16168b0ec58232c2b96158b17fb5d14e12ca545385ae829a2c8a7278105f185f1c5e8208bb053d967e2e0a715cb1a3096302c0a70afb0b7d822ec2d761d2704139fa4aef270ac90f0a8274cd5826dc10b4585ccc2b9608eb0af293d02c7270bbd0f9d856ec11761dbb0e938289c2ffa0bc30f5185f8af32708010ede85cac10361eb904dc8590c3e8209f4bf49c2ef4ee720bc30bfe53a4e159216bd0674824a42f520ba904bc56a4e3c2a09d30b3282dc43b2a15450f7987c4c78095c938fb1822ec88814c93856487ea410d20cc0b249c2b243c2a09d3059e82d743aba2f5b04945424e570a1e14b049c2b242dd20ce9065057c4e15921e1504e985ccc19ba16f3063487652f62765a5040056c4e122a5d13058582ffc2dfe0adf0f3b82b3c90395d13840082b243c2a67c3054085a043d6215b10ed8830a4106e0ab704db856dc10ee0c770f0085c0413920bc92a1185d5cd73a6de330919704c186a78c53d205484e9882155d041a8b90410b55c13a6098d3dcd7894c138ede96f8c17d61feb060d87c2c2d161d8b062582dac3cb60c3b04a58316c3e5608fd0ade826f43d7246230f6c827443e615be38ede877d42bea43e30f858796ca9a943e38b2587e6c51be08b0b6f1c2cdcfdc61e76baf1c76f43bea15f50b9a85bac3dd61f0b06458796c3a5608fd20f1c590c3d717ee38f0a876f4cd465e63058a87c54e1c616c30b1a9e3143bea1f3105f585fac1836) (ReplayFast.packedGroup 6 0x1e710fc487a0413b20cb9042285b12c7f708010424878243d021659065c87d14148955fb8400876f43d9609cb0ae587c2c1916168b0465854ac2cd61d6b0545831acc5f623c72ec09bc043f060b830b2c87a043c120849042285712c5f71dbd04dc87ae497121e5927cd533ee2d9209150ae983054142a364f0ad485ecc13ba4573228085ed49e0140fba7bd96304bef71e150532822ba9ef709153bbddf304bd821e6f0bf282f3af6f717250f7b56dee40c2437ab5bdc7d8c12094b7b8f0a85c54402d537b8b969dce43dbd437b847087bdafaf7705b0f0a575ee100208b10f9883244a049557b8f0a824542ba61d890b8e8277cfb760cc306118270cdf3617c70fe38209c184e0a271c5485a1411760cbb0b5d826ec3b760b7b04fd8761c2f0e16c70b0382a1c2b0e1d670b7d82c1c18ce1e870563856ec40c21dad3acd82f3c461e4bbb1e3b83194115e1f850e929ae6cd3b60ae50bb28843c3cdd4bbb8f0a83394115e1d2505329ae6afb771e15048a88b4c60d252ab0b4290cecc1760ce5042a9d2ec134e15a70ed3822ec197616bb057d87e9c2bf609670fc385c9cbe361edf04579f46c3a4a0bcf1c819c7cc4e0a164b0f85821ac3cb6500aba5dc78542ba61ed30b6987a4c17e608af0bd9874946406683ab05dc245478ee7b3b19f087e9c2cce08bb0edd85e1c3df62076bd9dc2454134e1da7045d85aec15f61f87103b50cee122a0b9527ad8d234dfb66c3b349d88f343cde5d9b2e2d822bad2770c010f0a8269c2b4e1da7045d832ec2d76168704c38331c170e1ec70fc3876b4adb608af0fc2831043a4a1ea10b509716c104a1e6eb61dc7854122a0b650bb2822bc3a4a483b11e69a0eeb8b61e6ea41dc5b242ba609a7045d82bec3f4e15672c4d5bf6e2d9209150ae99cb6c134e15a70ed3822ec197616bb057d8341c190e168704c38331c3f4e156705c387b1c3f0e1dad0fc29126cd3b70c010f0a85ee4adb60c41119b87a842d420bcf041282b943cdd56db860085b04138215ed0f7687a4c70b608e4b96dc7854177a33e10f6985b4c7ec223cd04338299c132609e30f37832ec137617fd045182b94150e17070ba182f3c4a6e2807048253d6e18021e150ae985f1c3f8e082706138e28411760cbb0b5d826ec11460b730ec385b1c134e0a8705838319c158e17b30b69876b414a608af0f379766cb8b60ae505e7894dc660e0ba30626821341882648b0ef887bb2d4b71f6305e75296e18021ec1056085be2c4b70801056c85d446b0d5c5b84008785414ca08592c608d06cfb36287b3ed687a02d0b758c11a0d92e22e0b7164b0aa587c2c13160c3b067588a72df37321905de53e6e2b1615d90ec582d6c11f9479b8b4887cc415d20928b5cdc2004683658c104dc87ae42cb24604becdca86c3c295d9b8f0a824943a4a152ebacdc5b24122a15d320cd83354142a0c150bd9856a43dba619b84f89b26a83370c010b64824542ba60b951983831042d8209c10ba4876b42bda1eed0aa9855cc70b617b30ad485d8c7a1d6c9b86008921c16d1749b8f0a82994b1827cc0a24dc5d9416ca589b8bd9856a4177a0b6318159954c2ff9409b860087b0416b15f1b8b64824542ba60cd5298d85ecc2fe6161504f1856a4189a164d27b954c6e15ba1e933ba050c6e3ffa08fcbe8dc7d8ce5e95d1b840082b2418220a110b1482e5c2b9217170f8e8274c6b365c1b0e988592c3c96154b0f858322c13160c3b0f5582e6c14b627050ade826f4a4361d5d1ca05486e13a60cdd0b39829ccc7815c1b84e9874c42c96154b0f858262c18760a5b13828f5dad037164b0aa587c2c13160c3b052d8f5daffd71e152975832749fd757eb0b4298faaafd7155d041a82a3412360d1b0f858322c3cb617eb3de258faea8d627050e98977ae3c2a1dbd0fff8592c3c96094b0aa59e3143e160c8b0b458262c2c6a1e5b0f5587b6c16561feb052d823f4d78a15f50ade8590c3aba1eb9055187c54c78152eb8f0a82a5cced60b1d0ace87d9c2e4a2d87234e93dac2e62164b0f258252cf18a1f0b064585a2c3cb61eeb35e29b28c2e694f6b8ede8bddc69ee52c4b3b5c2ef4cf560cc305e18270c2ffa17c7045d8749cead61f1d0f0a9a6ac3a4a1de6bab5c225c195a2d870f8e8785413a6546b1382919ac3bc67e530451823cc2e66156531e087aac19161e4b0e98519ae3c2a09d30431968043ec6786b0fd98279c2b7a1733066e857943b3651890502551ae18761f0b0b25874c2f0d71e150ede87e6c18b67b230f8585a2c2f7a1e2b05d582cac3fd66ca33dd5877d2cf5752ab06569ceaaf7571703058a82494ae8216b8b9d5c78543b7a08970b4285cc42c96094b0f8585a2c3cb61feb0f8e9f314c91a78c4b4d5c78543b7a16850b988592c129678c50f8585a2c186a1e5b059587fac11fa6bc520f1857d2d55708f70b70857bae5571d251a0d54aaecd160c312155c5b243c2a15d3048c85a14829665cb37e582e7418ba165d0f2e8265c156e084f060f8217c10fe157f329595cacbf961ddeab95c78545c8a0bf70b9290cac127e0ba317ff87cd4eee60b26a195c5cb4113a255912bb8b85c62ce0b5113f2594aeff961ddf172282fdccc56093f0b969e9042c96154b0f858262c3d960c3b052d82274de19662b860087cd4f05608bb0be39d0ac164e0cbb063d85d1c3d8e154d0f7682b04e2e5742b8bf182f8cdec233451fb05e0ae1802164705a385b1c9a02154d0f768570418817fcb867a97f2e3e5a70cab7e5def2c19ea1f2d315885a94182e70cabde5daf2c5c8a4e8ab5e5d8ac43bde75cb045d85f1cad221f2704dd87fec108e2304bae5c2fec2f0e2304b2e5d4d2cd396768b222590ac2d3970cf50f969fb2c106e704b20e5c762445a57ecb840082b249196088106408304414220c1705cb8595c2c0215c90598964843c9617e305f18322c11462f9b05a587aac5f1a3f010fb385bc42d3a5422a465d3f54e1971f1d2d895432e2d9215d3116982e942f4a1fa5043287c3c3dde0a1f048f8227c165208a905599cd2e5fd6))))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1d7d0f118248c3a4615330e9987dfc3d0a0c2f2f569b6b4baf61e810b2585d443e167f32bbebdef5c1532088f0b4792072f7af4cd731eb8274c16661f8f0fcf92072c7af0ac90f0a8274ca3ae1ea504d2876942e1e0aef0ee485f4c9daa4f1d0b4a99b14cda951d7b76b9875e10021dbd0b6a87b54c7856ed78f0a9225cb5ae1715044a85a54a532469cad6bc20043b7a481d0b4c87a649b860cc33e6bc5ae4b9af152b113482caa99af1fff0ea78747c3abe481ca26bd75ec87ce5f66ac6bdae743c2968d78fff876249eae1d1f0eaf829fc3efe7b8aafabc7ab4eef16f578592856ba9eaf5357054c8223c2d1e0c4f04a79b39c3c2a67e705928343aa6af1e15212b87e3c3f3e52f50fcd8316c3e16168b0b8582b2c3fd6533514e79255e164a16aeb8abc20043b7a5257252b877d42bea168b0b3a879d41516155b2e065195e2b7a09bd0eae82d74f9654a578ae58316ce139525785f59fc1c3fd542578400876f4a0ae16d50f6a82bbc2cbe1ef505f587c2c187627053a8b5215e15163c01364e5415e3c2a69970b8785bbc2c3e7b970b4a826549e3a4fd5066195c5af72f1e15290082c94da2d4b9784009b65c3bea1e5b0f1a87c2cc3aa1e80b6cbc20043b7a1df50afa878d42c6a1e8104ba823f2d32f0915314b82c2c8fcd519790789dacac32f08cb056587c2c2d160c3b062d89c147d7d56978f6582f2c3e161d8b0fcd824ec4e0a09bcb94bdb54c2ff952979c0b87852c52f6c970f0a9225c2d0a5d12b64bc7854198617253c4b8593c5b0e69c2bc4bc78542e4a2d8719975225e3c2a0a8f04af85a149039409784d38769cbe2f08bb0b5d87e9c2e4e5b72ab8bc2004d34a09b90f5c9ec4c2d96098b040d857d43bea1f21340e5f45e15920a292e8d5b45eea2e1d2f30005d45e10021dbd0b6a87b5415de2f8f0f7a5a45e3c2a0c85065c5c45e2a565e1705955845e2e5a3da714225f85edf3621f6af0bc7c2c2d161ecb061d8316cde1966178f0a8328c2aca1578ad0bc5c2c15161f0b0b4587e6c2b96163b37865f05e2eae1df72af35b05e10ce0a67065d826ec150e170716475e05e2d92153d2b395a05e15ba15a315835c05e2d9209150ae982e5410aa08150ff285ecc2b5215a322b959f9ec10e56e6a3f3c945c7ffd7be78b64824542ba635fb1c8782a243ca6260ea1f3c785418160a0b0b8a822542d2a73a6aaf3c5fdc181e1f6704fb9679e508a69e78b258552c3e16098b0f65830eca3e57ee78400876f43daa1f9f193c5db9e1706161cab73c2004709e21cf0b2487924cf3a09090f6587a043e1617410fcd8fdbc3de96ce78f0a85c54112a169504ca89c1468360c3b049d87c2c3b1608cb05e599e7281cf16410f405fd9e3d462b2eafb3c592c2a961f0b04c587b2c18760a5b284e5ed9e3c2a15252d8c5ad9e2c96154b0f858262c3d960c3b052d832b4de1a1edea6b3c5a4414d17567864e82a743ded656785b0859843d017967858e9d69ab2cf09410f405a59e15921e15048a8574cef4e1f950aaa87a14179e5ead2ebd8592c2a961f0b04c587b2c18760a5b1382828fc80ce1fb30ab285eccfaf609e50572824a43cde1da9046e8294c2b7a0b1d0b698269c117676b2a033c785413a617330af297decfaf577a78f0a9061c3dee7da706058282c2e2a089539d3df5ecdf3153a784588ee14152221c6bed3d969c163a75a7051f5369e13f20bb8bad3c2454154a557ab2d3dda9c3d961f0b0fcd856f4137a0a3f12bb820f43fba1edf1a22832b4bfba09debb53dea9c3e16164b0fcd8e1a2f54f08010b8587e2c1856086b0ab582dac3e36099b0f2d8276c187634690b4585e2c2e960b2b04b5827ac3d3679273dc39561c14026b270ade8296c1316154b1702876f4804e08fd052c8a1ead64f08010564902743f5209bd0494823c414b60b090fd68262c3c3a154b0e9087cc2f24f08013ce385e14fb8e1e810ede9371c10021dbd2e1390274137a0a5b04c58552cf84e4a27047e8580ca3894a278ede877642aea1eb905c187472f84f682704005709e10021dbd0ade8296c1316154b3013823f4804e6827849087cc2904f1e150bc88259414d160278f2c822ba804f0ac90f0a876f413a61dd90aba87ae419420b830e8e820f43fba09290b9987594c78a175105f25f71edb8e165904575b71e3b7a4dc784dc8deec11fa0c0304a2822baf38f0801212387a04ed8e15bd04de9bc34627e1edf04ef832b49d8f5fdd051f5db1e10b6165b06458762c3a760aeb051f94b1c2e122a3aa963c24543b7a0aa53ca382e14455a0bcf226382564d46608fca263c2b243c2a1dbd04e9826e46f7608fd04018300c14067b47068a87b942dca173304949324c3ce57b478f0a8245413a615d30eca8271418ca17930b9987ecc2ce617b30bb68285413be159d305d5e51e15921e150ede87ffc2cb262fb065c8deec15b208fd060185514128a0d150b3287994118a09291f7b952043a3a3c8d05668798a848f08010564876f4140209d9065c87ae42c0608fd0bc182e0c3e12151d0e8e857142b5a409d304982e14188a15bd049485db414b66f830e9a5ee1eab0e1f0904ec94e1cf20e0b2aa9c3c76f419721eb90b01823f4170615c5042282e12ab0f08010f4082504d30e083d12ed5a61e159209290fd49ba0aa30f08cb113482b2a830f0801056487854b20e089d25839f21c2e2a089513828d06c1876093b0f858762c11960bcb227c5f21e10020ac91c279821c2c921e4939fc91e4412121e81063882d041252730b27835821e11960acb3f83c7c2c2d161ecb344e53c1e3d9609cb0f858322c2a56092b065c8deec2fb14b0784009122c709e75070f858232c2c921e4904849bc2aea0f1ecb061d8bfdc159679078b4592272b20f089d06848592411960acb3083c7c2c2d161ecb061d8316c4e0a509cbb03c20043c2a685b2c608d06cd00e1f0b0465859ac2ed663fb0eca879c44e0a1e81051d8276419160cb91f9b875ac108a4bc4b403c20043c2a156b061d89c14e0161d950fb5823ac1916168b0f3582b2cc7f6) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6c1f860085b24a03e60af05d885ec42e92581f85bd822ecb1de17c71fe45407e5e1a5fef044e8303c87cd5fefa27787cd47c0a47ef2bf7c591c7c7636c4a3f7c20041802080d268087ed418820a410f408227415921e1504e9998bc16ee0c0f0b6c8592c2a9617510f858262c798a1f8b061d833ac14b60ca105f682c243d7a09290634823742e6615e516238765295df4af33b9c9025c3a4e08bb0be387e9cd1de4c692c90963bc5c8a44ef8b8e822742bed58ef8b8e822dad1df3f0d04bb9c3be5c8a6738a877c30042d920915046a82c2c58021fa7045d82dec7e1a410105d885ec42e916b6f848a876dc9cde4af33eb782c2c2dfd7d6fbb9c99ce45c8a17f7054e85bfc855616bea2b7c7854cf5e080b06058282c2e2a08950b4a9d9bc9cde44a922429e9e29cdf55af048a5d9be122a1dbd0fff9debc2eaa1e8527d790f9c14ee087d0f3e858bc8c5e5d7b06078592c3c96094b0aa587c2c1916168b04c587b2c17360acb066d8296ccee61ec31c0282af29f5f0bff21f35debe89527a053d3c59ebe122a51872e6b90ebcf21e510f2487932bc161655cea1d7c2454c95e097705ff9aabccb5e55af8f4293cbacb5f4af317229fadc2d7e7eaf38478245418aa2c0129e997abafd5f608f056457abe3e6208b10ea887c44f55e0ba31343985caf55f4f2f0fb19b05ad55f09152fb387cc411621d510f88932bc8b1e08d53c17532be122a17550faa942bac95f09150585982bc3b6e0a77258785d54a15f1e853d97582be122a462f042a879542eaa6140a797c76f413a61e2304918748cae6d7b2fb5979433c13ad6b2fb71797d9cbaf6092ea997c2ef42ba61f3504ce9fadc82022e450f9d856ec11761dbb0b2382d1c3a4e0a2704069a05c16ea17b30bfe87a8cd5016e2fa31797d9cec5f1e15283b998bebaf60b76a317c76748202642f172287cec2b763e051968822ec3b761d2706538269c144e70b90f71590be8f523c64a217c572c68d1782fa07b830042d9215d335e7822ec3e761f470fd38b91458020a5d0f2e82afc105a099d2b0085dd46a516bcf8b648574c2c8e0b4726e7831743cba0abf0f9a855329b9f4af3275b82efaab9f16c90ae99873c2f4a0865044f9473c2d5a73b6a8e7d20743bdd61cf86569073e177a15d33067877f417fa1fe30f098244c2aae1677386797d9cd19e1d270b93822ec2d761f3b04a38769cf19e0a0f30db8589419a617febc67d3adc81ee1dbeb467ce36cbaf61e2eb867d2074187d50cfafb3975eac19f0c0105de94d3c3b320b99046799d3c903a098eb3a7d7d9c8e9f1f310ea8975ecd69f1e0f1c6d8d45cee01534f860082ef4e29e0bd5046f9d53ada9f16472f8b8251aea9f5f670f98875448e6e5d7b2b4b8773c17ba63acb8a7c7854f89e6e4f2f27941dc17ed5e4fb4079cc3adc9f6c4f3b9c8749c11761fa739279a93ca21e524eb527c7c5c7ffe08e6b927dbddc3ead524f8f0a92074f6f677a6be27d163ce89e6c4f8abf920743bbd744f8ede8274cee721d27045d87e9c9b1e7f8f23c79d6dc903a4ec704ef5fe3eef1e0a7704bb97f74c1ed778f8ede8274c871e478f84098304c14261613043e879f417a668c3041f50e3e3c2a481d3bd39b63e3a4a08aea6c7c255c16ae5fdd300785a5a8b1f16c925879ba3c13520957380a93394ee721d27045d85f1c801d6e8f8b648574cf11e0a5d0f2e855fcbece5a8f8f98975ec3aa2082f0fb19dedc71b5428f8bbf95edc3b3a6bb7172299ce4eb6e38db2ebd820baf11f7015267290fcc17fe6bf6b847c76dc87e616feb047c592c2a961f0b04c587b2c14b615bd1d97826f2ce1f1e790eca51c3e10021f31045887d44c66d4b0f853b98fdae61f510f3c879dce4812e1d270593822ec19760c870be387e9c110e690ebc87c7854a0ee17f6b487d043c921f3c4730db8583aa21f1e15283b8303a821f560f216097d9c3c2a40f7283b857daac1f09150b1285e5414aa08a530db87ddc2eee5f670f98822c43e221d51312d82ddc3ec6170511478336417466932ac07c29043eb1680f8f0a8239cc36e0b2505f35803ebece40f6a007c30042d926bf70488834442e220b57048a82a943b3a64593d345afde9d6e43f339fbd7d9c81ee0bbeb1fbc30042d920bb10bd885aa42a527739204b8749c164e1727045d832ec2d761f470ee385f1c3f4e17470ae387decdeee1f572fb387cc411621d510f889cbdcbfba0976b97bc245412ee0aa50ece9e9a42e920bbd1e90892843da616d3298082d34116a1ff50bfe858b418a67816b07bc22dc81ef46570fcd87c2c856d6f778f0a986dc164a1dd6abbbc2004159216c920bb911dc2d52173734f387cc4116222db1dc287544152209d70f4087d8c71b60b510e93824a4117656970ea387d1c17ba5baca0bbc200418020ac90b64834442e220c9734f387cc4116222db1dc282a442bce1e810fb18e36c16a21d270494822ecad2e1f4705ee828b288ef1e15203b824fc48b260773e0b941de2e4a61b6b03bd0fcc117d407784009dadc15915fb7a1f987674a9d14fb78f4e94aaaef6f3a45051655ede3e766393045d8558c3a4e0be2b5dbc2afc2b3a52aab9dbd7d9c3e621d512edb975ec2b9d5db78fb182c146a2e0be2badbc592c2a961f0b04c58296c7d7d59b78baf946dad36f1dbd0abe902dc17bd51b7b0eb87a7ac36f3da71323506deb3ce158ebf5bc2674695a47a910b253ade3e6a6814bb5bda79c770a1f31045882a443d020b51049487b2c3e161f9b12bb50ade3d964736be5bc274c2a3a1d1d043687f74a1261732b25bc785419de1faf0567824bc15ca0a650f129f66cbaf540b78ede87ffc3afa094f04af9e4dc3efd5737a19b830bace6f27650f0a51cde159208b112b4820043e6208b105a898cde19221e80a19bc7854bd5a5d7b0b258792c3e160c8b314087aac4ec979378f0a85a14b6260cc32b1b95104aa82094b0b45928b4dc6f0801267a9cab43d0156378f0a85a54a7654637b95682d442d16094b0f98528de100209150ede8274c3ffe1f050faa9df5c2afa) (ReplayFast.packedGroup 6 0xaf90fcc859446f76431b0fac759063ec622cf0ef18749c164e08bb065d87cec2af60afb064387d1c110e3d4f363985c146bf61fd1041887a2344830801048a876f4c5f60cc3377992bccee720a3f0e9382c9cdae65b33045d832ec140e0c870fa387e9c2ace097b0afd8301c188e174704b39ed9c11961f0b0b858a974179e1f636bc0821543caa3d4f0b7c87e646f760cb9047e827643ffa580f0f4075e06122ac78105ca8df3c99f5c7818b648245419aa0b650ad4820c4cce61704d5c0c5ee410b22a5d348b82f3c19b26b7ac9c0c2454114a08af0f378a83cc5f5fd818b4897ffb7b031dbd0b01956149b4e0cb8d6c0c78b51b01cd8186568767b1b030aad0656a5604836e458ccac0dad9c508a1eded2c0c20043b7a0ad50b6a87b5413aa15d5068b824dc2d1e1eef0fcf8217c2cbe1e5f0baf87d7c18fae701057ba32055d021e2d0556966db5d0309156640830c5ad023e414b4075a0610460adecb40c2455390217550aaa8261585020b9f056f876748c5e159f0b968ad23150317b30ad187b8b65031e1504b285a44ce6e92010eca70a06133a7eb73f7385cb4dc3e159ece40c2b7dd9030915055297edb99038c010f4f632063c2a0915040585c54112a2705056f9f5ec1876093b055287c2c3b160beb0fcd82f2dbe0290810f4f87cb43de99081841187675010260af0acf602062e5a5799193ca5c03be031e2d193cb88043dea159f0f4f8208c3b3a57994b80d072c173de701c58089c141876093b0f858762c11960bcb0f2482b257802a200c580c78553802d501067abb4043aca08dd0b97829c43c920ccb064587f2c9acded018564bd00412521ecb0f858c5ecde01d501c080b4405b2020b9ed280c78542c96176b378099c3c2a61d9018564bd00412521ecb0f85b0003120309150ec2b700362031d85500074406175aa101308b8567b4203170d7a00ba80302034fff4f0085cb47b4e3b84cf00c274c2e5e0a710f248232c19960acb0f858322c2d16099b061d82e6c11d60c5b0b9987f758401ea018564824a4f9661ecb0f858766c3f36200ec900c77e42a61e2018b56966db4403f4010494708062d7a161d046e97c4b78030a710b977700748020914ce00f30043d3dec018b969a79c3e61cc018f969a35b18031f2d30eb7d0062c124791041e8fca41195e4018a9a9fa0348039001062a8255416aa08d516008fc3c18ce16670b5d876ec15761efb1ea297d5b20034ce530ff98a1340034af331f97000611961e490ab885cbabfff1e150b389d14a9fff167105ae87924bdba156ca3ffc32e43ff20a79063c9f5ec2a6173ff864890602a7ff3d2f268f58ffe11c2397b0bfb8303cb42d6dff848a9c0542aaa57eeaaffc5c2c3d16341b0f858262c2a56166b3780829ac478d61ff848a8761499ca3d44af7fc200415921e150f58826c42b6215d704248299410b270a306655cbfe7e1a2f0d3e7f8227411cd7cff848a963fc95de7739257982954194a67391ea29417ab1ff09150f82859542aaa1e8530bf888a4defe57ef22775bdfe82fe17c70413822ec2d7609a70f338319c2da6517f22778574c5cca531b043085ecc588e0a5312bd9e5fcb2fe457f840b93f52f2ff089d0bfb565fe113a0b770bbb8a9743eed517f844e877dac2ff3e052277505fe661a6e7f0f9a913badcff0c0105de8203489de0b750bba85ff418821ea304c987b043da609830ad39f1fe19761626ae3fd7ab42c5d6c7f848a82c7495de68ef052a9417a88ff0c01048a82ef4e33e16250aaa8755416aa1795052a9e17cc57e177f380a9dce495e61d270593822ec19760a0706838321c2f8e17bb255f87c9412ee2e45339c85524c37e0c0d065a822d4188217fd0ab18ab3cb57d61bf860082ef416ea17750bfa874e42ffa0c412ca985ee4d6f65abfa797895ecc96d4abf928b9461cb9ae730eb15fc2454af6e0aa504529517ce02a773937799025c3a4e0b27045d832ec2af61dfb05038341c190e1f47066385f1c3c4e1fa70ab3825ec2bf60c07044385d1c3d8e162705538259c9a7e1db7053b9347c3ead4d3f860085b24177a15d321af87a743ea61753391f82dd42eea17f50bfe8310413121ea304c187704560e3c8704e6857343b9a1ff3040c9ec02e47f0c010b648574ce1be0c0d2bef85ecc16c61ff30f1e9077c17ba15a906169b37c3aa230390f9882b042d82154b05b48262c12ba0a5b055e55f7e180216c90ad187dcc12ba09dd0ad485da49bbe0a21055085a84547643ad040c5377e18020bbd181c87b0494b609830bdc85ff42ac608c3049c820c4bb6d41df860085b24177a0b63265987fcc3c7a15a9366f8c0e415821ec10b6082da43f1a4a5b04c188a3c741a17fcb66fc3004177a34870f5087ee4118617fd0f518260c86a6409ab86fc30042d920bbd065a822d43fe20c410bfe8558c11860ba10ed0830b42f1a0b8d0ec687dcc16d249530ad450d7e18020bbd0ae999ce498be70b9272f82034196a08b5062085ff415421ea10ab1830b411861d8d0ea98314c47854e5f860082ef42ba60b750ffa85dd42ffa3039056087b04790e098304e6857342d261d5327595317e1802639f0ae95517e10fe157f268f82fdaf0bf0915058e9667c154a3b75282fdc054ee721d270593822ec19760cc70be387e9c3d8e162704b38bc34180215d3339c913bcc73f1f35298d820349a022ca70bd982dd460720b63394087b04fecd599f8bbf9dce495e668eeb8cfc5b24122a15d32a8f8317414ba1e5d0f5b821fc2afe17292d4f82c2c2efd5a9fbe8f82fdcc93e4c9f0f0a90a3cb51e1715044a85a54faf54c9f848a87a1489ae082eb24fc2454163a3ef50b8e87cd42efe52ab238f826145cca4eb72f8fc2f843e7608bb043d82d1c12a2154ca38fc591c2a8e08bb04dd87cec2f8e0ba717228cc348ed17d1f8f0a85c94113a4d1f92ac9461cc36d551f848a915bc163a6b6f287792bbc2eaa1e8504c29b07c7e1a09771ae69b87e3e6a7eb7299782f845c8a1f3b0f5d822ec1376087b0b6382b1c12a271730ed685b743dd9))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x95118585bb203ca231e1504e98a9752222152b0e95963043e160c8b0f72822ac18761eab05dc9985c2e6591118400878543b7a62fb065c8f83c13b25d810f408200c172217790b5587aac13561f0b064585a2c10d61f6b04b588f1c3b29ba118618b5785a7c2dbe17bf0a304394231e15053282165d14255ff23878592c3c96094b3ebd87c2c1916168b0435879ac16563e0f5ff063046122ad8110b9b825dc88fe0b0b05528b9dc95de1e852f568275bb02309154770b7f84117e0aa5764085d543d0a642f0be78b914bd5a30692ebd89c34becdbfe191e397603bfc31e15053282164abfe447ee7f0c24551fc30aa530577df86122a0bbd0ae982c8c2e460bb70f7f82c2c154ac5e10f7176f863eae1ff704fb824542c1e0b0b223f9f3fc5cedd3e1848a82c74b9ae5187173bbd7843fee09f70b07a5784161675b720e787a14ec5df5e18ece82674e7edd5e1e930a97832bc3160f0f4e857db4bc3174d64f0717863a4e1727045d85aec3e760afb172288184ec01c9e1f7708785414ca08593d208f45c132235bb3ebd877e413ca3cc513f28ad546699eee184e985d7594c21732c770c245416aa08d520808b0032dc30b45065c79b8640c2c36104a985b4b0dc309297d70c2dc50741bae1848a82c2cb9119ae18f0a829945071aae18f0a87ffc3d8608db06458ad6c3cd60a650b2268b86198615c30411a7d84163a0bff0b0785ffc3dfe099d138082efc3f8e0827065d85aec2c0e0a87058387854122a9561487087a14125e0a65042c9c8cc54badf612f60643863c2abd610ea28299410b2723304dcb7d8611262e12cfb0c5ffddec309770f7f89c042f8e1fc704138289c11760cbb0b5d876ec16f61607054385bec160e15bb05ff824542c1e20611722b0d8419debd610f429c8c386c316c9048a87c9453edbd618677821e42f722a5d3a4d824bc19ca1f6335bd8b72c3a719561840085c74b9ae5f67173b826e4616e1eb8ecb0c24543b7a09d30fffbc1843fc6081306098284c2c2608cf046f821f413feba6105ff82c2dccc20cf5044eb39863c2a2b5b05329bc049efa1f0b3c9e79986107e169d0f9696b0b0cc3b101048a7e9862aaa8aa0dd30c330dd4c2082305ff7a986107e169d1997729863c2a0a651e8bb3684f481d261840082b241876163b049d87c2c2d161d8b0b2582a2c17961f311dc2822c516420928da30c858c2ba5d4618b4e9e42b28c332037230ee185634217fd0ad39f1fcfecdb8618ae985f1c11760b4704d39a05c6cc616d2f830fba84113ad06195079f6243c2a1dbd0532821647c1e700b57d0826e55b425d80d7d0c2b243c2a76072afd85b9412520a7169d0832e42a561d2b059585cac3e160c8b0b458262c10d61e6b047585b2c5c4dd3a185a283314148a3c27042470e862d5a72fec1d0c78542cca5452ded0c2ef43c1a160d045a8ef135b430c0346d0736862bca7d7ac6d0d7a2d7b02168b06557568618021f631c6d8749c11760a0706438fa3c8882348704e09f4043a71c9a185de87a8c2b467296d8d0c2454114a16d324d487b4b43430c010ede82ef43f3237bb5750823f33d43384f268f7ba862d3a770ad750c7ff42ffa1f5905ba832d43d820c0ccb50c7cb4b715e6a1855694aab4d43080105648ebdc12521ebd05a88fd8c3f35eaa18eb2829a35543681b04e972a862e5a5a16c550c591c7c762684d950c2b2d5981d2a18f0a823842d0a0cb8d150c205c11c2eca0c150c5f0c2dc60ce305718570ce501eca18f0a85a149fa9cca186008301c110e0af9067c877043eb1e4a1857d85bec3df608bb0b5d876ec3a4e082723207a28615921e1505329ab0410b2168b04dc8edec129615cb23cd96303014327050b1d85a2cf265df21848a82a942eedef2184cf874dc187e1ddf7e9087b7c3c2a0915051f82c2d56420c0b050585c54112a7d7b0b9694e9b5643c321599087bdb16430b51054887a036643089d0b968b9dca30e69e7132370c862e5a79672cf37f486122a0cad6a9082c2c147ded218b6e9866b5a430ae504f29eb4c1251f5218ba1874e36a431e830fac75486122a0a3f24599b5cc10f2e7c17610b288419ca179564908330ceef5c921a5799dce43a4e0b27045d832ec3f4e15fb0ba3a0084bfba09df04578200418021e150ede8216414ca3e0f14ce826e468365d8106018fdf42ee21e81051082764188270170f3772886122aefc13b9c8749c11760d070643af084114a1e6f55c0822bb78430915066a881850041ec21848a82954172aefc13b9c8749c11760d07064385f1c3f4e17b95fe082f3cbd820bbd4010822bd570208591f07879bc19725d81066c87ff4f7ce17fcc010c7bdd518208aedfe0dadec19b2275b348b7bf0619866f9b0f5c97b043f8e0827066cbc304179de7c18a95874ac1656172b666087c2c1916168b04c585c2c3d960c2b0455830ec3f961eab04a5823ac18b616cb1382bbb0419866f9b0be38209c117616bb0e938319d59821ef71030afb0418ca58c144e082f3c17721f6311678228cf75a08aec4e0c2b243c2a09d30af2827942e6609290fd9aca04114635f6df60c245419aa0ce5207d7bb06122a77390e93822ec1a0e1fa70bdc9a59d59821ef7103097f7413be171d656083354bef60ce52c6072b0610020ac9048a83194172a58c133e9824a416ba58413899875443d025db70ba882f3b5983089d33ce73306122a0aa5045787bdc113a2a0eca60c7ee5c2820af910958796c2ca21f990f8587d643ffa6f00d460c7624113a6ce750607c306197616bb054382c1c2f726b7ad060c78543b7a2a0f3ec49294c147e6d7355a08f83c10b20a65047e826e4d22e700b0ffe9561419860cd906729d69413f21d272e4982f3b5683091505d1a89043cdebd4162a087d8c2fca0cd50ef182d942eca5196dea0c2454179ef14106619dce4147e1d272d99822edc2820b9505b285d94ed65c541848a821543caad64105e7bc50419867739051f96ccdc281f1418ede826e43d721e592ed9785063b7a1d270593822ec19760d07060387ee44256) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xc0b050585c54112a77aeda78c2454154a0b0b0f57a13c349e354e9387782f8b09e30be748787e3c610020ac96878854ac3a561f0b064587b2c3d5668f30494743c78ee25ec0c878c2cbd7ae1e0f193829630468360c3b051d9b7043e160c8b0b5585eadbae1cf718f0a87654b182341b0bb597b043e160bab4ab871dc610020ac90edea0dc43d0217510b6c854c419721691052c829e412525d8104e58760c19164d80c1b8c31641922480adeb8eb1c4115ddd718400876f552e21ed90b6c822e4bb021e81040193de32ae308010f0a8765552e27d7b26ca85b642bf21e810648854c352e3080123ff832e42ea23764d8b8c785415b20ae5673885d443e129e710f85854acbef2a500cf38c21ac2ad60b850b62739c61002aa710f8585c2c10d6156b0f4082e1418b21ec51156832e42f261709158a9630354e308010f0a876f42a56176b2f60832e43b2a0a59062c82594bb021e810ec19d60338e35f67173b975eb58e308230eceb51c42f5e1dd74a38751c6155af7e0ca38c245570e280710baa82ab55721f87185d6aeb8370e3e071483885c7490ae7eaf30cbab604f482ab912657832bb20e3bae10557781c63c5a172d3057832bb00e31e150b8a82254faf60aad3d20918bc195dcfb18fff876bb1f631dbb0add8b9136f634c711cf675ec6f48209911add8252cfaf627bb0b45827e416560cb8cdd8c2ef43b861fc30bfe72ec63c2a091505de8274c3ffe1d25053282165b9620cc33560826e42d161d2b2c608572c2c760c8b0b8a879ad0d6215ff052b87edc169e0b1f05af859fc11fe1dff0552bf1443fbe1d9d0ee187f0c2ffa17c704138289c117616bb0edd82dec2df615bb10308b91471520cc961b0826fc10e21f6f0aa287b943e261732c358ff145356216cf6d58c208c131d9ab1848aa8ac42fbe1def0f8bb4ac43d0aef20e958c2b243c2aad2105e768ac6104616df0bbf82d5c2d3ea2e0ee58c5b24122a15d30fffadcc418ba0a5d0b2e879743b2e1eb705278297c18fe167f0ebf85ca42efe0b0b0552bf144abfef0910eef87674155a0c31679885cb4127e649f434882afc5dea1f352f8f8b9139e63ca116a2896a7c127db7318b64824542ba61fff671885e943f4a1617051b8323c13de151f058f8327c1366169f058582a95f8a255ff7848877bc3b3a0aad7298953a45c8a4b8b040fbf2441656168b04a59e905926217eef298c24542eaa1e850ae78a97593a20b131a2b8269c590eb950e498d53a45c8a4b8b339c8207c71b615cf152eb864382630915044c85f843b0a67a9066a91da47c761786e718c24543ffedfd10aff8295c3f6e0b4f05af823fc3bfe0aa57e2887f7cabfef0910ecea60c588621fff611885cb4167e943175c8826fb84631fff6508b5144167e943104dfbf2442a560b2b0f8585a2c3d96094b239b650c63e6a57ef1f029a05388631fff0f16b2845a8a2d831845682cfb306309150fff82354b0e60c67208085aec3c5a0abb17228e7b4137e171d7e488988c94addfd185deb9f4413fa15fd042b87bfdf8a217df0556a5f463b3af7e0f3e8c3004122a0bbd7268acd443b320b990bcc8333c2d9e0b0b0552bf144abfef09104c787674155a0801456885cb43b1ed1d1204b87b4c1626c9d1152e8783c71b61d27045d8321cd6f67701067287544533a7d7b1fbe854c413b25966e4e8d7a2c5c26168b1f07aab43a3a309150ae987e542caa1e850f078a975c3220b0f0bc7beb441626345704d38569c11760cbb04c387e9c12ce0c25298d8d98bf5a35e8b10598b84c2d161ed95568c26e5a9225d80c568c2455d142ca116a288763d05a21e854d888783b05a3409723a787b4c3c96094b3ebd82c4c1916168b0f3582cacbd1696e14d70793461802091505de8775417aa0cdf0b6f82c2c154a8b517e28b834311a37bad1f8082ee43df2748b36e978346122a15d32affbc244133e1d9d04068591c128e1547045d85aec13761fa70b9382e9c3da69b510ee787a142fc60be304b98beeb36a32a5d70c8859bd68c2179ec5a8ff144155a099ed9a8f0d443c5afc51055687c5dce21c351848a82ef42ba699510f098244c2aae16770bff82c2c154a46c304d3822ec3e760afb1030ae545f8a20c3edca8c76745c8a67a8cca8c30042d920915552882ec42f621fb10654854a412ee0b0b0552bf144abfef0910e9b876757422172d0b9bb69442eaa1e850ba48275c16f62a5d045db86442f8e3fc9045b7694695de4df14348822db54a30c010b64824559f220911068885c4416ae0b0b0552af145f8a31f2d44486f146abfef0910f8b8767518a21d2d65086314728a20c970b96b5147a4c2c9e0ca28c2454177aaf910baa87a142bce2a5d70c887f9c2d2e34d336ff8c80c3e6ab46104068269c2b4e0b75045d832ec2f8e0c070b1385ff481367f66d7c8d9164d2d1cf91cb8887cb4abfef091061885cb59722ef2155c88fd9477f64af3275b82efdd723171d43486ae472a220914e5c8c24542eaa1f550fca859542aaa1e8554c8828fc3dbe0bcf152eb86443cde09df0ace8d34c60d232035a308269c2b4e17a7045d832ec3b7615fb04b3833edda42531b3b596a64743223f6504978a975c3220bbf04ce9b87bc32384917e48686463b3aa6917e48a1a442a561d2b0f858322c10d61e6b4b4885e145c26166d052265a4654ba60af0be769a4775c260af0b1f61a461592fc910a95874ac165658c10f858322c2d161ecb0615830ec3f960c5b33e9824a42d22fae0fe48c200419723e0f04dc976041126d4910b45825acc5525e8aea48c7854195609ab0475af6043b2984918f0a8274c2a5658c1170987c2c2bca1f1316dd62247fa22e8a0f848c78542e2a27052c60830ec2c761e3b1f07826e43e16168b04c5976042d56166b063582aac4b8e5ca90bc265c476a22e711848aba285ea221e857e88957fc179e9b11aebd8592c3c96094b3ebd87c2c1916168b045587aac1656bd811f0797603fa23793335e285a2c16b6094b0ae58762c2b164736fa88d952dde41b511867a90f9d7421) (ReplayFast.packedGroup 6 0xeca904408320418220a110f08828a4172e17170b7093fabd95394a90ede8274c2afa1d3305ef85b84c52d94a9dc5493d5c3d3e1def0af79865db451b8a9b555b74a42dc21e9f0f4789ab39153155d041a9484c2ada27051fc882a6bc1530ac9779487f24105215375f94c3275be532d8705709744bde5309157d9482a9415ee75670abb87d9c2fee08f70f7bb74a58652ac28fd94c2ce5d651bb29854d8566cf6762c30f594fb4a42e3ab329699482b843d3db329857085c5ba653e3290570857bbc6530ae1419468ca6cace0800e194d63cc100183298f4782f7c72f6dd29854591c3490aded29fc9483274eace1e9f0ef7874dc3e2e1ddf0f4782f7c2bde171762047e4a71252099704278307c10be087f56148777b12531dbd04e9ad0a502521d7d0e9982e5cf26e0bdec094fb8a42d4a0c170f87ab0a43bddee29840082b250c520881040883044142216110f08828a416ceb028c314fb284c32eec296d14c78543e2e1e8f0b42bc8a42d2aef20f914d215ceb6e5cd70f98822c5045261cf0f6f608a62aba3b850548856f48566a6a0f614cb61cb625ac298f0a85a14ee158c29a52b9f54ce2adb4298400878543b7a16d50f6a827543c2e0d17049b82bbc3dde165f057b87a7c569209952d896c0a62c020b010ae49ffac2e2da0298b4e9a35b80531e150b4abb3c3ff9357ef1b826ff269f5216d2efe4c574c101a164704a38551c117616bb04dd87e9c2e4e0ba7273469f2640c2b950e3e4c2ef43a4e1727045d85aec3e761e2704a38a50418020b752b80830343c723384f1e4d3edc157da3c9a2258207b87931e15059cab0259b920cf70b92b51853f120b2ee6e4c78543ffef9c90405b1724101e172552e4f65843b5dc5c9848a82c2d7391f9c9d4e4ae7262c1e3c476a30a7e243f5da9c9848ab29242c4a15550bca82295549292c955a4a7b252292c0c9058e9b39d7a119ec98f0a87ffc101e1d770fab8239c2dee0a0f0ffbb7c843eee0823053282165e71255ff0556b944413eeb2f144809dce4d8fef309606464b2615921e1504e9b5185014279336f9087ddc2d160a65042c8a9742b960cab04d5823ac2c7688d105dc8765412f21ee50b7285ccc1252087305d4855142cd61e6b0f858322c2e161e5b0e9598a2b81931fff7da48330cd582168b04a58572c11d6179b062d858ec4e0a8749067a8208c101e91490ed761d275de2ab48fda4e2d256712ab496a3087c748e15ab498457a7e243ded8b49867aa4d243aee9149068764d263c2a1fff54a48203c3eae08e70b7b8283c3feedf210fbb8299410b255ff79c48a975ca220aad05bb827dce5fe8901380aada250d22ea490afb6a5263ffe91490ed7856bc3e5e17af60a4645263c2a0a6579c4b658382939f8905f38775c2a5e089d36739ed9c1a12ad8104659821c3e16086b0ab582e14455a1ecf308bb3424195e0aaf380aba927ab42514ad524f492417edca498f0ab892417ee17256924f51853f121eaef124c7855b8921f570b92b51853f121dd6ee24c7ffd8e12c389462482274101d8c498f0ab112508921ff70b92b51853f1215aee224c2274141d8449d0248330c10469389356085a2c129615cb047585e6c18b6163b1382abbc4716da049c024822743aed8049925b833d4588e089d47c467e263c2a0a6579c4bc1839f130c591bdd63e2611ce16f7165d82eb4155a0915397f94aac13ee1e850b96b498413220b7721f38d15593c21776f9c4c2165e121b3898ebbb5184131d93898f0a85c943e3a1ef6e1c4c7ffd4d12080f0ebb8239c2dee0a0f0ffbbd6241046ad08fac4cb11c8e160cf57344ab6052d12b6890b96827dc2eee0801060087854122a0a65042c957fd0d2215f72bf78c1a4a5561f35268087a1418820b770520b3dc43d0209e50b6c8b88df1e1b689edf085c34f82d9689d90482453cd1309ad2a4569a263c2a17256a30b2a242e2a089522459f5ecf482a108e544f418417ce15af4f509845c3c5a0d0f045782ef42ba6cfb10411ba2243bfa1e1304898344c3e7e0ad304d38569c174e08bb065d826ec3e761ec70aa3bb425ae122e64f444c3004122a0bbd4e8482eb43e5e3e052bf794aac3d0a0caf0f679452c3e6a4d0158b8820341882152f05ba82b043d829460eb84c30043e6a4d011ec3857b38e130b1d0f0a8b11d46121777053282165161280a1784862c26ee16f3098f7b957fd2bc2fc9143489735b4613d4613673b6584115ebd098f4ea7a853a13cd0905577b4279a121dbed684ddc2c3dedcd0991f3a442410020ac93bfc9cfe43d0208cb0665824243e160c8b0f65830ac18761fcb7ec0824a4cfa6083d05a89b2cb22130c5972009cffb42131e150fff8282c2e2a0895294b89c14683658c1061d828ec3c761f0b06458262c3a9608cb0b5585b6cec6617ab055587925bae20bb925429561415463746d904fb3c43d0ad2f105bb788263b7a1fff0ec18598b041309870ac3822ec19761d27043396dcb58131d8965d8bfbc41a1e1faf0bd7b3ec4122a0b0b5c0471026163a1f1d3ad37e0263e3a1f16dc04f20243c5a0aad045787c748b19c809ddf8aa7c43c2a0cf504118767535e209250f9787abc165e9ff1042bbdf833fe30c010b64824543baec7f1068882c442bce1fe70f4285f94bb6dc7f1848abb2043d0a1eceddf8c7be4165e0bbd0ae9b8fc413fa1db3042ba4fc4104697d0c9f8d952c2fbde3f1e1f88208d53e1c3f1eef88775c17ce1f2f56f8777c63c2a16954050b4bc35be31eaf7cf8737c62ac617e30f5185ff42f8e08bb0b23858343c1a177519c27e7c753e21d9d7038a41c42e3a9c70d4f8d952c115dc9f1848a85d55c9422060d8f8c574c3e760abb045d85aec3a4e0c6745407fbc66cda0914df78c24543ffe0b4f058585b3b5de30ac90f0a9dc2c3e5a7a41064e822c43e621691049485ba415d226e50f5e76bc6193a770acd78f3ec41a1e8af0d578c2a2453f608c8c578c7cbd69e21faed978c5ab499c9d2f18f0a85c54112ae0f0d178c5b243f4e1667045d876ec16f61efb15c07b3c63c2a)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xcc337cd85f1c3f8e082706138289c11760cbb0b5d826ec3b760b7b04fd85e1c2d8e0a870eb385bec160e0c670563856ed43b20c0f05528567440c23ac93acd858bc175e1d250400933d5e3b21f310ba8971fc3d01f1d98b258252c3e16168b0b859b8db43b31e150b928f4bcae2dfed9be8ba5b637db308110bb38345c12ae96d8d76cc32158791ced98b5882d9c126e0a770e9ba5b6615c2ac28f36cc78b555b2bad96d6c87cb43a6dbad98f9687c5bb5b31f2d0b8b854dd95b1aad98f96877bb95b31f2d0f4f830fc13be15df041fb93643c2a172d0b4287b7d59b21ef70b9282385aa41acd9848a82a942b3a5fdd37cdb65a410c238a8f26cc24543e0a155504c287615879208e1043087bdc2b3a50cb446cce2a4df35f0d9857d85bec3df608bb0b5d876ec3a4e08270b339f85b7eb397590ff18795c18ee1f4f0f8f87d7c12fe0cff6c2c830fb2eb31e157d0c8330c184609c305e19be6c2f8e1fc704138309c144e08bb065d85aec13761dbb05bd85e1c3a4e160705438561c2df60b07063387a1c2b76b159040b87f5c2e1e0aef0b0f85c7c2bde0c9d057085a143e5a1e152ae293c7483464b9711fb9fe9362b31dbd04e9b516416fa177d04098304c142616330f198595c10ee087d0f3e82f4c3fa6083f064e82b843e5a1e15462c85a15b4b27eaf2aa07696610020ac90f0a85c54112a1695267a96935b8b20929231b87a042e161f0b0b25943743e61dc59f62c87c2cb6b9ec598b2582a6cceba08b0c62cc20d48f5a2f910efa7516790b20b9d04cb82adc109e085f043f8777db0b30c9d5614b0ca43e5add28e42cc20041592d699054085a043d621db10fe4830a42ece083704db85c0417921537064eb22a4166ee399057087cb43c2a16852c6b832b5033209150ea8a9665a7321ed70fb18778cfca60ba3050a8b23ba733163558cc9438bc733091504e987c143d0a1ed70f9682b84b1ae819952cc858d5633215bd04de875749ec61fdd18286966613a61df505f585fac3fd61f0b064585a2c1876169b062d8b07c2ad9b1998f0a8316cb6c6168b058a85fe49a8181998ede87cc42c96094b3c6287c2c2d1616350f2d87facf98a08fceb4cc20041592f29904408320418220a110f08858a4172e1717064e878542d0ad9e8f94cc274d0532153305ef8327545331f2d05709a6db0533359b0b8eab2643f1e1f9f4f8c8577b593309156c4c85894154ac4990f4f87a3c3dee08e149c071267be320ae16d78a5a842aedd899f78c820043b7adf194f8c85a643d320ae10b5c854ac16561f0b0b45830ec4e0a1f2d221777c6615c28c00cf8cc2b85b5e1ef198f4f877bc3a6e1f170f47bc4654e32dd291cbdb65a34e3309d30ae9878b42e5a1edf6a8cb65a472f6170b054587c2c2d16153b0b1d89c150a320c65768c85ccc11e617b33f29a0da4d4b5ed198fd9875748aa608a30f3987c4c115dd5198f0a88184b6f61ef70b92bbc830a330915066a8339552321f0b0bb5adfa352331e150b858e5ed32d1f119848a85d543f2a09850f4282f3d879208611cbd823842e160a8b0f7b87c2c2d16176b0b1d97dec4e0a93e90f37b0d8416a61f8520797e8663c2a091504e9beba43e0a17550fca85554130a1e8561f487a7c3bde1d370f8b8777c3d1e0bdf0af78577c2e2e1537041f82f3d879208611cbd823842e16088b05458562c3dee1f0b064585a2c3b1617cb0b5585dac3f360a2b0b9d8572c2c760b5b138285c7494aecaa10f16878c43dbed7e90fd985ccc2bcab7e9f8f4822bbafd30ac90ae9b8fa5a3d20bdd059e87f74107a0929158a876a414d2087149f4879bcc7a6a2f10bd964fa668da1e14f1f4c228c7e0208aee1f4c2b24193aade966f487f243e5a0ae12d896b7a615c2457ee6f4fd7a42cae89e8faf4c2004159289e904408320418220a110f08858a4172ed9e98f9682b842e62aa692c6b977ab13d31f2d43747c7a63c2a1d252499747a615921dbd04e98574c2d7a0b5d0eae824a42e6667d3047985ecc3f4e08bb0e9387b8c10c65a0104f987ff4172608fcc374c2b84cf85fae9c23482c75f9d20b9d04cb82adc109e0c1f042f821fc2afe1ddf0f96b74a46b36a32936277f3a7d2d21e9f0ef7874dc3e2e1e8f05ef857bc2bbe17170a9b820fd0ad209157c7482a9486f5f8e98f0a82454150a08e10f7b8e5ec2e160a8b6e94b2a843e16168b0f169bbcca6f61e310f6f85aac3f360cab0b1d881843a4e270536b9822ec3f4ead69063282e5576d20bb913ad825e376d31e1504e98574d06d217b3047985ccc3aba16bd05ee9aacc3cde0ae504928d06b06d31e1504e987ecc2e6608af0af29caab5ad31e15048a83354bef60ce536c78d06b2ad30ac93e59824a411a23c8cc2b4c78541672b9698b42b65a63c2a9969b6c7bbc83d2d31f2d04e9b45a5c2d21d3304dba59a3a2d3165759949f45bc2d386694f34858dc15de175f763482b85b8d19e698564b39a41052df28e734f59a54cd20ae17650ab0a3acd3170f4b34c2b845b0e67c2d334c274c1266df28c334c32dc3f1e1f9f0f3fb01a4a5e9ea69d1949e90354d3155d041a82a3412360d1b0f858322c1876085b13829310304d31f5b30838336b78d32705252b771a61002cc690ede7b1a617d634db1068731a62daa1ed50f7a7d1a611960acb0f8585a2c18760c5b13828f07b08d30ac904e9a3ea42f3a1f9d0f4b832dc3f1e1f9f0bdf879fc2bbe0c9d0f9682af580d31f9b062d87c2c2d16170b0f2d87faca66ac32936cb63ea73d521e2d0b8e82b243c2a09156f5487cb43d3e1def0e9b87c5c3bbe1e8f05ef857bc2e2e1537059c9bbcd43521ef70552881842d0a537b0b9385aec115e1f7b0e92bbc8410c2397b0b18878c4199208c90b858222c15160871040487c2c1916168b0be587e6c145615cb0b1da0e84c92627053459686a63c2a17250470878542d0aef20ef54c7cb4107d9ea984e9bdaa4126616575f94820fbed5308010564b82a43b120a9d655482a042d021eb104db854dc3c2a16e10b429508b95530b39040082b243c2a) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1fb30f8987c442bba176d0fea8ac1b848b6ce70b5e87e6c18b61f0b0b4585c2c3d96b2a0e622c21852bf21e2d0470a0113a88b167105246511610021e2105c4820743d021e410ab66e11615921e1504e989c15c08a16bd041e87f74125217330b38baa83c08b0ac905ae8fd3cc9258045848ab4e14163aa7850b96824c56ef2f2850552a41e4d2d2370d0baa87a154cf1a7858b64824542ba60ba50bd28585c146e0cf70b8e82a958262172d0498b2a13a70b0ac90b6487854122a09d30ae9a9a14174a17a50b0b828dc3dde091f044f833dc154a1d9d609885cb412621e3165428e5ec2e160a8b0f8585a2c2f96176b0fcd8572c2c762705774285af4107a1fdd049485ccc3aca0a6905b882cbbdd0b0ac90f0a8274c3aba0b5d0b99824a43bcaf1e9059769a161862172d0498858c43c62f285654282eb5d90aef04e542ec9e416729778f942c24542e6e1f57055287675a0f2c28585bd823ec117609bb0be38551d7b41ec8585648785413a60d170fcb8255c72f6170b054587c2c2d1617cb0bb587e6c2b96163b1382b82143aba0b5d0b99824a43bcaf1e905f378216159216bd041e87f7412522b15053482dc417cdef05848abdc1415ee8fe10acf7dc16159209155002aae45e1b217f70607827dc95e67739204ba08243a4e0b27045d832ec2d0e17c70fd3857ec2e8e0aa704b3a24142c4a08a56f9087ddc72f6170b044582a2c3e160c8b0b4585f2c3f360a2b0ae5858ec4e0ae9050b5e820f50dc1e905b249875742e12209ac482c2b24122a09d30ae98e5ec2e16088b054587c2c1916168b0be587e6c145615cb0b1d89c15840a08550f2aa481412ba64930eae82d74101217330494823cc2e1217b30fbb87e1593421f7324d482893240b0ac90f0ab701413a5c20585648785413a6f4056e02c5af4107a1fdd049485ccc3acae7f8fa02c3004159216c9048a8274c2ba664930eae82d742e660929047985da42e1217b30ad487ddd93421f6522b991c058f91a005848a85d542aaad7f97e7c85fdc181e397b0b8587c2c2f96176b0fcdb1fe3aff309f70ece990bbcff30a6905b885ddb8ff30ac90f0a8274c72f60a8b0b458572c2c7627055efc85af4107a1fdd049485ccc3aca0a6905b8b81c42eedbdf985648785413a61d5d05ae85ccc12521de567f0bc7a42eed95f98400824543b7aa6f90b6a87b5413aa15d5068b824dc3dde165f0baf8238415ee0aa50ecea41e44f220b9f18a489c1469620c3b051d821543caa17550f858322d7651b6f9848a82ab4a296fa612bf769be7d9f20957053b8227c11c20915060782a943b3acaf985569e1a42eaa642ed97cc2004157a34450b04827a41492162120737f3e63b3a67a9339c9040541f1ecf98f0a830c4150a091579bcabde4175aff791cbdb63e4154a98f9048f8c4d5ba51d8f98b8eb7de331f3f0f913868dc34b1de16ad2be27c3e7ba521f970edb854fc2d5a60aed07cd1ea44f2e24a10f717fde6163a1d9d6fbcc238472f617f76e946bde6167208e1593c8981d2ef1b77984fb833dd874197798556aede413ee15f7067b9b7fc5cc9bb79848a82a9554f2175540bc8585ca196081ef9bcc2454167208e11cbdad5e5baf21625045282a942feeb478eebcc5b252af20aa90edb87d5c6b1a581f2d0b6d5e6163a1d9d31ff655e62d9209150ae9be9e42eaa1f950b2a87a155cf20aad40bc87e9410ca1617048f82ca411520ab3067b9cd2c103d8179cf3c990bc2bee57ef28a5679e611ce3be30b4b6b9e6175a9a796b3c87e5c6e1a5a16eb3ce99e4c7fe0aad3217699e689de32b5055691ea3f4f3aa7905d6b49e534f3091f189a9685b54f30aad2a749a5a42c2ea3c8d93cc76752bc1d27985569a5a324f3673917ff789e798f2f060d13cc5b9c1a2e15970fcb8255d5811dc79857b855dc181e17f753dc731e62e2a08953b037d1e610b20978da3cc78542d0a08e11cbd8303dbe421f770b8582a2c14ca1f0b0b458264410b23c130b55832ac4b75d0799ac687d5b20f30bad1169781e63c2a0c0b050585c54112a09953ebd94e9b3f73bf597b5c82c757372e9b96bdc87c743a6dd7b9848aa4ee4154a24b6d3dcebb643c29c7b98f0a83215f7731e1504e982995e3d2085949f4855143dca0bb90b99821ccf75993b9d1dc87c743bdda3b9c1dc87c74187d83b9dedc87c743bbdbdb9859cbe024496ec9b90f0a87c743d3e09df0f4782f7c2bde15df0b8b85a15027208614cb46e6e6122a158554dcba6e63e3a1536d4dce26e593731f1d041f626e763721f1d0aef6c6e63e3a1e9f0ef7830fc3a6e1f170eef8277c3d1e0bdf0af785c5dc9b1aeb98b1daf1a39d731e1504429c7cbed7309d3059cbeae42a661d3305cb826dd45320bdefd5cc2b2413a6a7390b52826943b4a0817050b87f5c186e170f05778307c2e3e1f1f0af787fbc15c208010f0a824543e5a16857650a80a419866f9b047b928dc2f8e1fc704138309c144e0aa50ace822ec197616bb04dd876ec71520b7b04fd85e1c2d8e0a870eb385bec160e0c670563856ec40c2759b04e7874bcd52a1d25267a93c743d01a739f59c8265c156e084f042f855fd2db21ddef59cc20043b7acd390b4c87a6419ce08d70fc785d3c3d1e0ae10f0a87cb42d0a86e934e18330c2d2a7cd6e69cf9b654a720c17041b87bbc113e96d90ef7694e6122aced95f1c87a7c187e1f1704ef8577c2e2e1537041fb9365fc720861047087bdc154a159d409ce23648395fe39dcb4878537c730ac90f0a82455b0721f050f4282b85bfb296390f0ba80e32c731e1504e9b28e43c6616570b17971fcba265d7b06619c30de3b1ca39840082b243c2a96d90608828442c22160104f3874c42c961e4b04a587c2c1916168b05d58796c3d561feb35e2be0e4162a1f150ffc85ce412f1f839b4d59b28cebc5d8398f0a85a1415c2bed9481ca00e43fc61e57063ba5b6320731e170b1ba80e63f3e175f4600600e615921e155becb7f663f925d1306618575c3a4a1e15053295ecb6fb31e15048a8274dfdb21e330b2b856fc9d86) (ReplayFast.packedGroup 6 0x829061485d9c106e09b7043b878042e028095058e822742e3a17575d7087cdb012b09d30556a68553a2abd150bab85cb50c2a08cb0665874b43e160c8b0af58266c18761eeb0b4db0c543fba0b3d0b99a4c543e6e1e9d5b7c82184588e5efec98ac75b42ada17130e9a70c563b7a091d3cf9878737a2bc5250b9682cdb3a2b1e15048aab854166ef1150bab87675d9021f050baa87a142bae41010e928299410b2337b6bd8821848f5267a958d07c4563c2a91156d0abe853222b1e150f9b87a74a5561f0504c885c9411c208b1156c829235c2b1e15629285d5d0c2ada150f9b87a75ff9208610b9297bfb0c2b1e157d0ac2924164a15d6ed0afd1a413a59a15848a85894114a0aa505eb85d5c2bae0a4904658332c15961f0b064585a2c11560c3b0f55879ac11d6270563dc6305610020ac95a7282204190208110608828442c220a290b1482d9c182e0b970b2b85804160215c96972822743c2a09150b92a3f958fca08a50bf38785411c216850a988ab64f6cd8fe58f0a878b42d5a08e1044b85a1519ca1530e3f2c23843c2a091504e985a142a62164b0f258252c2a961f0b064585a2c13160bab0435857ac13360c3b05a587aac3cd61eeb0b4d82e6c15960b2b052d89c142c921e49797285cb43a5a0897437287a1413cebee50fee82074167a17330ab282de412f255850439821643a6a096d0b786fb962d7acee50b788337410b222a4e772c785413a61fad0eae85ccc2bca0a050631833cd8f4986e5bb9c9025c3a4e08bb0be387e9c85820a970ab88779be5cb15bd1d1c826f3a5cb1e15048a87d9c154a1d9d6292be1c4112e0a970b9685c742d0a17314672c592c69b6aaa0da72c2b24122a09d37e5285e743f3a085d05998565c2d6e1f8f050f87e7c2f7e1e7f0619a5d943bee0aa50eceb1495f0e21e3f168b832fc2e3a52f50fcd8296c3e16098b0b858552c72f67a40cbb2c7624113a08e1048a876f5cd4a1e2d43308b45c3a5a8e650b12855542f2a0a55065282294e02a4ce53b9c9025c5b0e156f0b578749c164e0d093db3822ec197608cb066585b2c3e8e0cc70be38789c3f4e15670f638589c154e09670f858322c1316435f04cd8796c2d36172b0f4e87874123a62fb065f8290c2ae208fd0601875b31ccb0c010f0a82455054ab3a57e3287a14197e1fcf0f4e95fbc7c0affc90f9a820349a020b75062087b041582c2650ab782b950f49c26585de95f05c8c1fc65840087854122a73c50b5e85c54132ab3a50f4287f3d0f4ac06539fc8232c2d961f0b04c582eac2bd6099b04ed87f6c2e565ec17104b81943d02cf8953d2781962db217510b02701963b7a170b044587c2c191608cb0a95877ac2b36083b0b2497b041212a7a50bc19db9b4f4b085363d2c75d42c3987a586849ed9c15b208cb0b6587c2c13169e710b9582165a541b3a58f0a874b42d0a2d173b9c9025c3a4e08bb0be387e9c85820cbf39e285af4112ab6a50f8585c2c10d6156b0af58266c3cb673f9066585b2c1916098b0f3585a6c2e56eea50ab783424123a1e1d0ec987e4c19a61d75058982764a70e1d6cf752c75142f0a16af14bd855c41489b6a58465879242ae216aef352c20043c2a52f50fcd8316c14b61f0b0b458262c2e160acb0aa585c942c921e49048487a0412822d87045860a9692ae1e14fe52e52942d4a0a17061ba8a84122a08f7055287675d9420861657c65296100209150edeae4942d321e9904cc85b9c15ae1f0f0b2785d3c14fa097d6b928218411c2157705528767520f22d871ce6adc954a4a1fff0b969c45c157282690f616dc96b3861e14eb92c78555a4a15770b928227415921e15695085a142a561d2b059585cac3e160c8b0b458262c3d960c3b0f558316c2d9627050b2491e443c922fcf27496b496122a1d89055287675f0e22d871ce6a14954a4b158f6292c5ab53c4985258f0a85cb4f385b9258f0a824543b7acc457ca2ab8942afa1f970edb8247c2fee0aa50b4282ab53c4aab910a9f85cb49cdd9e258eceb27c51789ae258f0a82454167216857e128585c146e1eef044f833dd87920aa50ece82615044a171d691285fbc2d5a92792a748b913a44b172d6930bb004d3ce2705472260897cd42081efe12e209564f28c2504ab829dc2b7ef871060763096122a0aad7c12a10943eae08b779e282a94ae158425d412b3913f04b0915047385a5c154a570b513c6a09615eef87105cf62096122a0bad4ee285d542aaa09856e3c8767544f20aad0f0a876f413a6dbc504098584c14ee087d0f3ea2f14175e2b5b0b9f874942e5a099155708edebb78b1e1567228c1854b021d250b9762f17a78ab3c4f9e2c24dd8791b3c59722bf3e3a78b1f3b0add8cb4411761dbb58f88749c134e0a27195267716180216c9048aba71412220d110b888345c12ae08e71b8682a943b3a0aad6014a1514a8b26968f4e2fbb15138a9ec506076271610021e150edeb39142daa09d5057b8c1854b02ec810b4a878b472919ec58556bb203dd8b0c01056485b243c2a091505d885ec4126e0a770ec087e042a521f572c77b0f24154a1d9d0556b00a4edb285450b9b9c0545ffe0ba33c808749c164e172710e885d2411760cbb0b5d8775c10aa1e5505038341c190e1fa706038221c2e8e15c70ed387495634234570b6985f5ca602c5457ea2a8d143e22fb450fdc85c143aa215310b258792c3e160c8b0f65830ec3f96169b53a2b1914107a0b71049469d162d7a0b5d0eaea6d13f68b0bbd665085a0c19f19b458564878542a62164b182e87c2c1a2a1ecb06158f2341251a34585de85be56a420b4cfea2c7e6c18b60a5b0f8585a2c13161e5b05958552d434294c10b7c85c143e226f78e2a2fd484177985458b86a5913f28b089d7b228d66c3b7a09d348a28788c3a461e150b92902cc135d91458f0a876f413a6172567228204c18260a130b09821f59cc20baee722c21e587918e45c114822c3ec8b1e150b4285c954b0196458b96b2a84c32e5776e322c2b2413a6153d204e820f43fba09290b99876a50742))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xcd7044785a3c189e094f04678263c3e3a96d90f0a82a5442a2c6f50ae5a9bd6fe02c328e37ac78543d2a4872fd7ac785411c21685294bb65841a1daaf5848cbb4d395eb2229769a62bd66836c328f97ac2b85dee9b2f5848a85894114a0aa50587875dc1a1e9cf55e7ac263db9eb169d4b6c673d619eae4f4f67ac7ffdda6a0c570bdb8753c3abe0b5f7c7ab03d3c9eb88f5527ac78542d0a08e178307e3d6122a1fff044e87c74101e1fdf0552abdd311eb1e150b8a82254132a341b13569d81b41ebbd350f0a703d6122a1fff5bba8203c154aaf75633a7bdd7d7aa1e14d7baedec537620a2747d88e2a36eeb08e10f0a85c942d0a1fff794a876bb0eeb1e150b9285a14a7fddb758fff826fd8aea080f054eab5d316eb58890b18878c42e16088b054587c2c1916168b0be587e6c145615cb0b1dae1135aeb1e150b92a5b643c2a08e10b4294a5d4ae9e57586218798b4aebcd0929ff715d6122a1fff0552abed5acea08550f2a8818478ee0afb0b7d822ec2d760abb673a85c75fcea2e45633a7f9d63c2a1fff0b42a7c643fbed87536d4739d63ffe9bb10fef832752db1d6758f0a85c7574ea0a85433a719d72db21fdec33af11d419869a74dd3ac785410c2ebd4cd3ac78543ffe9f190fefa6ec42f8e08270513822ec2d761dbb0ed782dec2df615bb0e928232586c21f6f5a3a878b5fb6ace44da3af74a55d72168b05958e5ecc5f5c4758b8eaa1d5d0eab5b56c3ac78b5ba52f074f43ac7ffd10e9a8758464b41d5af698875cf8c87f7be0eb397b583ac7ffd2f69d075860087ffc3c5a1f2d0fef91ea5996a08bb605a856842f42fbb4d7dac24543e0a17550b8eb1ed5af6bdd2973da65ed7a44ad830f3dace5ed9c89a7b58430b39138f6b1e2d69dab3913f76b15d30fa38771c2f8e1fa74dd899ea42da624a13ca989903a76b1fff043087cb43fbeb5b50464bf6d63c2a1fff475a85a243ede09251cbdba6d42e2a2adadadac2dec11f60cfb045d826ec3b7617c70aa385e9d3762bfc9414a7a6d63ffe397b0b9682a2c167e168b0b1da7ad416f608fb045d826ec2f8e15474dd8af6833d6b0cc90464821c410128cb4c75ac30043ffec0b5045d82dec199208c90438b32d43f8e08270513832ec2d761dbb0ed7875ec2df615bb0620b0d84148215890bb48e5ec14c21e310b858c4043e1617cb41d0732d737626da8c65ac785413a6397b0530875842c621e310b858222c15161f0b064585a2c2f961f9b05158572cc92616bd041e87f746202eaa10b99702d6180216c90f9d855ec15f61d470fa385f1c3f4e0c414dd8a0a554f92358113cb89285634216d327d48791c2a8e0cbb04dd85d1c2b8e08fb0664823243f821ef10ac494c043fd20be905a696eb37a6bfbb90532821647feded35860082454177a0b0b70ea82b543baa0bd50bea8245c162e1e37054785bbc13de0c5f052f8257c2abe08df066f82e0557aacc350f8285d542aaa1e850ee7a4a559c8a16f7043082b8472f60a6167ea8267c2e160a8b1b328208c141a1f0b0b4589c142c8e15470b55859ac2ed60cab045d826ec3f4e08fb05d38332410e2dc350bcf85c75ba51dc35da30859bcbb36c7b90f97730d7406acd8105568267c3e3a69e72d0bba9a3486b09150ae9821543caa20613d9d82bec3df616d30f69822ec3b761d270b3385f8c8cd20be2d01ac2455b7aadfd50552aca542deddfd5dbea85bdd37aa1d9d6fe473f56163a1d9d4b6c8267b6fabfbd56fe487a74163a179f6e949865dc529fbd584cf85b854051dbd58411a6f5706aa099ef5eac32159c89abd58f1687cb4133e08230b64824542ba6153d594a85bdc154a1d9d0406b7f243c8e15470f8285d54130a1d85065d826ec18f617470ae3823ec174ece450b968d15c10c21d9f06649c5ccd802154d04b9825a419da15dcf0eac2454177a15d37eaa87bf42c460b230b9187c8c3b660bb30bcb8215c2b6e0bb70f278787c3cbe1fbf057f85bf4116616b3556a82a95bea9aad5c56a8208d86a98ad5dfaa82c7545aa1ff70ecea5b642fbda2d58600854f511aa1e2d0f9685cb43dc617df0e9f8749c164e1e9d045d832ec3e761f470ee385d1c2b8e58810bfa832d4185a1fcd062085f44127988d5e86a85f7c19c29f54e86ac78543d3a1ebf6d0ab74a4b1126f5739fc6fd57deaadf55d94a87fdb3eaba0290bef7bd563b12cb55483c87afd36aa09e30e9385c9c117616bb0f9d82bec2d4e1f7b0ed3b9b8336ab1f054f8cb51c42fbdcb558430acd543e0ace44d9aac278c3a4e08bb0f9d8b91586ab17df41aac7c752db1fd558b6487854122a15d34fdc833d41046ce9505ce831742cba1e5d04cb8765c156e1eb704278307c10be087f0abf875fc2e52d99505fb82a943b3ab7955d2abb95410c22e452a7485ab42d0ad655049f7b9563c2a9655049fb2a842d0a397b6b2af489573299655860082ef42d5a67395278953a59be1ba55848a87c142eaa09850ec2b0f2472f61d61043085c2c11160a8b655087c2c1916168b049f85dac2dd60a9b0fcd854ec1456159b0ae5858ec2d5a2705177a99ea4157e34570b69b74a416261d930b18a3e55850a0ac90ede833241192087104049924c2d7a176d0eb6934cc3a6a1fed04948240cf96d8f958f0a874943d5db795848aa16543e0a175504c287a143b0a082f61e48e5ec10c2170b05458f0343e16168b0be38592c2f9615cb0b1d822ec4e0a0b7b0b238332410e28d95049f8b9947de98d958564826442e5a17311a52823443a7a4827049461657732a0bad1f7a6e656155a6bb6eccaf0655532a0aad64ca6a6563e0a9294e4caf8f24153a08e13673878542e4a16856cb087abb832b1e15048a85894114a1d6f0f5785a1411c2e278e74ac2ef42ba68c950ff18784c2b661e570aab831dc2cee1f4f0f8f87d7c12fe0cff0556a0a55652a0a0ef94ad122db2c1b2958f0a82a15252b08e1672278a563c2a172513569cfe3052b091505528767468ae09a7045d87cec15f6a7c8c64ac200415928c15054085a042d621eb104d8876c43f92) (ReplayFast.packedGroup 6 0x8e10b42a9723cf5bdcf56f8669eb6122adfcd73c6b76b419ae0c8f0b478313c129e154f046785b3c2f1ebef15e7a87a757b5a1f050aaa823859491bdadcb46bea33bb5b1e1579c6ad635ab1a938d4ac6bb4d411c216851f8687ebc8916f060e2d6c7855df9a1fff6fe6a1ab413fe15ff052b85edc3f6e1d4f05a78747c163e1d5f05af829fc2cfe1f7f047f826fc3bfe080f0ace888a59d1af58d2c398319c2d760abb1722a0d543fbd86adce56acab4153e0bff0f3b85bfc15be0acf0f0a8246506a9b2ad8f0ab2bd415320cd7044785a3c189e094f046782465e5e99cad8f0ab58b5cb1a1e15048ab7f3595ea0a9f05df85ffc16fe0bff0f3b85bfc3dfe0adf0b4f85b7c12ee0a3f05ab82b3c2c1e099d048ca7cb416aa1f55046a8b00505420aad208067cb74e5a09154b9685d542aaaef7504308e2a47049972d8556ae9d50f19a72d8f0a8245419860a2313808570cbe8216851c54858943e4afef10677ac4b43c2a1dbd04e987ffc112a0d150f3285995dec2397b044582a2c41360c8b0b45828ac3ad615db0b9d8572c2c7617334ab49f2cc2e123c8d0bc98334413e6e5750ee26c4b615921e1577ba8216472f6f98d0b8582a2c68361f0b0b4585b942d5615cb0655824a41772b68ceb16c30043c2a091505de8274c2ba6dfcd054c876642f321ee7066b85b5c111e0c8f0b478313c149e094f0aa78233c199e16cf0bc7afbc4131e1d7704ce8208c154af70d068787c142eaa1f950f42824643c1eb38d0e92bbdd414ca0a8b04308d06c2d160ae50af2858ec161e173350c6aabc43f660a53171085ecbbf9b0bad0b8eb3f33df9b0ae7048cbbc339f9b1e156a668202c18160a0b0b8a822542d2a09950acabb635c71afd8d69c6b4f3419ae168f06278253c119eb4cce9e6c7ffd259ac3cd4ac687dfb879be6cd46e6bce35da6ab58d6ac6a4e35ba52397b27d7637363ffe09ff0aff85edc3f6e0b1f0eaf82d7c14fe167f0effb74a4faf6270530cbb3a3418760a3b049d87c2c19161d8b054d87e6c14560bcb7766b7c354652fd4cf766c7ffc3b3a080f3673acbe42e7a94456a229f2cbcd9b1fff0f9e822f5e59a09ff0aff85edc3f6e0b1f0eaf82d7c2cfea2ccf966fce35ab1a938d7a6664b363ffe918d047f68b363ffef4cd053f877fd9d1a1fff0f9687f7c3b3a080f45bab0913e99bb58d5a66cd06d6719d4cdd266878541232d38cd266c7ffd319a0c4f053f878541232b58ccc66c7855919a0a957dc6723363c2a09190fffb2e343ffe8f8d40668233dab1a09fec066f8e343ffeed8d7ec6bb9343f6e0b4f058f8757c16be167f0fbf823fc3bfeab4d0f16b74a472f61e154106b7c342d0ab074d5a6c7ffdba9a1fdf0f96b74a4eb6ea329232b87e6c3e161ecb7ea6c7854150a4736eea6c33d43c2a09150fff85a152a9a0aa50407a93d43b5d954d8fffb65352f1a080f0ecea0535dd1adb74eca6c7ffd229a9bb1041385aec18ce58736dba876754299914d8fffa0535429b080f0470b3423029b09150ecebda3411aa41012c397b937ec9a0c8f0527ab135ec9b958d7786bb4d5271a1e150b42878543f5eef75053282b2472f6170b044582a2c90ae341b0f858322c2d161e310be587e6c145615cb0b1d99f4c12520b712a296b13615ce168f04a78553c122ac78d16c387a143c1eef751cbd85c2c15161e8b242b87c2c2d16098b0f1885aac2cd6176b0655858ec14d60d0f0f0a82995e8f2f1e9507a82fe413f20b713ac063e36177a1fff05fea3a342bfd978d8470a1dd3cf1b0bbd05fea3a338f1b0ccf7d4661e371542514afdc6f6e343a4a0d0eedc6c7855571a1d2567d86ae37da6ae98ce5c6c335c2f6ef38df69a879db671b397b77ba74e363ffebd8cc9c6fb4d415bde38d8fff82a643a9eed3505677f63615ceef0cdec6c223c3a3eed35054f7b63618021fff0420b863414adf58d8aceb26336b1bed3505bf75637da6a0bfecac6fb4d42dfde58dd57a85dfb4b1b0a4f0b3fbb4d42efdf98d8f0a82b6415ca58c1055c7a6363c2a1d250fd772636122a1fff0eff82a9455daecf4c8c6fb4d43dfde18df69a82d5b431b09150411876742da6f70d04d387e54c3e5ee8dac3988a1d3761ce8df67ab6dd31d1bed350bff7da375eeadb74db46c21642d220978cb46c5b3d7de2b2f57b8687c75b561fa8dda4687854122a080b0b8a822542d2a09950b678d06d811a098f0411bb235ee1a0aa50452875dc161e88f506877b2363b3a1e9d0ebb85e3c4d5a4b7ada46efbc52db2098f0f0a85b3c1046e88d0b1285c95ee1a1d9d0ebb7a237a11af70d0ece87a743aeefaf50bc774236122a0aa50ebba93d41a1dc08d8f0a85c54112a8af5405077c363ffecf0d0fef7bc363ffe8f0d062b73c37da6a0a3ec786fb4d43aadf70d8f0ab47d5c81ae30d7d8682b9c3ece1e19769a7ec363c2aaaf50f0a82a6419ae088f0b478313c129e08cf0ebb878656529e30d860087854177abc0d657a82a643b320b99057387b9c19ae16d7044785a3c189e094f0467a90d41232da0d0b42ae9d5d21a6d4f17327a4362f1ece45204b9b53c72f61ed30b69878342e16088b0545b74a41626d20d0fea87c2c1916168b0b1885aec15360a2b0ae5858ec3ef608c906648202410e264930bb6768363b1e172d2d0b878542d0a397b2ef9ae7d5d801d20d8ae985c9c18ce0be32dac85f8b041b8c29537aabae3781b1e15657a82a6415ce0cd7044785a3c129e08cf04c7824652db1e40d860087854177a0919769a82a643b320b99057387b9c19ae16d7044785a3c189e094f0467822743aeea4350f8e87854131ed7f50b8e85cb42f1e1d8f36a785a15b7e9d7f58f0a85c742f1e0d0f0b428749537ea6d4f6dfae9ed45cc99bf58f0a8763d67ea1715044a9f425c0f1b3f58f0ab37d42ed2ce4504308e5ec5842170b1c6d87c2c3c1e176b04f2bc7a39bebb5f50f8585c2dcf69b5f58b2585f2c2dd6091b0fcdb67d43e62ceb95cfac7544d69dd9f585648e5ec3ac20a8b0b458572c2c36163b13bd747d6155a1e15557a82a6415ce)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x1fff62d6876243c32d38d76c6b8e35fb1aa58d0f0a87ffdbf9a0b390b92a9eb413fe15ff0bdb87edc169e0b1f0eaf82d7c14fe1f7f047f826fc3bfee7ad0f4eb3a341016) (ReplayFast.packedGroup 0 0x3c2a))))))

private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check : (ReplayFast.runProg 8 (ReplayFast.evenMask 8) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = neg 8 ||| neg 20 ||| neg 22 ||| neg 43 ||| neg 48 ||| pos 60 ||| pos 90 ||| neg 103 ||| pos 107 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 8 ||| neg 20 ||| neg 22 ||| neg 43 ||| neg 48 ||| pos 60 ||| pos 90 ||| neg 103 ||| pos 107) :=
  ReplayFast.finish_target 8 8 (ReplayFast.good4_fromStore2 (Replay.init h0)) pr check

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (neg 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  C5SharedInput.rootMap_claims (Replay.init (Packed32Bank.Shared0.bankLink m sz extraU0 extraU1)) _

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 8 ||| neg 20 ||| neg 22 ||| neg 43 ||| neg 48 ||| pos 60 ||| pos 90 ||| neg 103 ||| pos 107)) (b8 : f 8 = true) (b20 : f 20 = true) (b22 : f 22 = true) (b43 : f 43 = true) (b48 : f 48 = true) (b60 : f 60 = false) (b90 : f 90 = false) (b103 : f 103 = true) (b107 : f 107 = false) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [17, 41, 45, 87, 97, 120, 180, 207, 214] := by
    by_contra hno
    have : (neg 8 ||| neg 20 ||| neg 22 ||| neg 43 ||| neg 48 ||| pos 60 ||| pos 90 ||| neg 103 ||| pos 107).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 17 : Nat) ||| 2 ^ 41 ||| 2 ^ 45 ||| 2 ^ 87 ||| 2 ^ 97 ||| 2 ^ 120 ||| 2 ^ 180 ||| 2 ^ 207 ||| 2 ^ 214).testBit k = false
      have h17 : (2 ^ 17 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h41 : (2 ^ 41 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h45 : (2 ^ 45 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h87 : (2 ^ 87 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h97 : (2 ^ 97 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h120 : (2 ^ 120 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h180 : (2 ^ 180 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h207 : (2 ^ 207 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h214 : (2 ^ 214 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h17, h41, h45, h87, h97, h120, h180, h207, h214]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 17/2=8 by decide, show 17%2=1 by decide] at ek; simp [b8] at ek
  · rw [show 41/2=20 by decide, show 41%2=1 by decide] at ek; simp [b20] at ek
  · rw [show 45/2=22 by decide, show 45%2=1 by decide] at ek; simp [b22] at ek
  · rw [show 87/2=43 by decide, show 87%2=1 by decide] at ek; simp [b43] at ek
  · rw [show 97/2=48 by decide, show 97%2=1 by decide] at ek; simp [b48] at ek
  · rw [show 120/2=60 by decide, show 120%2=0 by decide] at ek; simp [b60] at ek
  · rw [show 180/2=90 by decide, show 180%2=0 by decide] at ek; simp [b90] at ek
  · rw [show 207/2=103 by decide, show 207%2=1 by decide] at ek; simp [b103] at ek
  · rw [show 214/2=107 by decide, show 214%2=0 by decide] at ek; simp [b107] at ek

end Packed32Bank.L1Data

set_option maxHeartbeats 1500000 in
open Wedge Q7.OrbitH5 CertH5 in
theorem Packed32Bank.L1Proof : Packed32Bank.R0.H2 := by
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
  have extraU0 : Valid (CertH5.Sinz.extAssign p w) (neg 56) := by
    apply CertH5.negOk
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (56 : Nat) = CertH5.slot 55 0 by decide]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    exact u0.mp ⟨i, (coord (q i) 55 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
  have extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48) := by
    apply CertH5.posOk
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (48 : Nat) = CertH5.slot 47 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := u1.mpr trivial
    exact ⟨i, (coord (q i) 47 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p, hs]⟩
  have result := Packed32Bank.L1Data.last (CertH5.Sinz.extAssign p w) (Packed32Bank.L1Data.link m sz extraU0 extraU1)
  have b8 : CertH5.Sinz.extAssign p w 8 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (8 : Nat) = CertH5.slot 7 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (7, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 7 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b20 : CertH5.Sinz.extAssign p w 20 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (20 : Nat) = CertH5.slot 19 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (19, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 19 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b22 : CertH5.Sinz.extAssign p w 22 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (22 : Nat) = CertH5.slot 21 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (21, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 21 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b43 : CertH5.Sinz.extAssign p w 43 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (43 : Nat) = CertH5.slot 42 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (42, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 42 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b48 : CertH5.Sinz.extAssign p w 48 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (48 : Nat) = CertH5.slot 47 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (47, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 47 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b60 : CertH5.Sinz.extAssign p w 60 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (60 : Nat) = CertH5.slot 59 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (59, true, false) (by decide)).mp ⟨i, (coord (q i) 59 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b90 : CertH5.Sinz.extAssign p w 90 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (90 : Nat) = CertH5.slot 25 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (25, false, false) (by decide)).mp ⟨i, (coord (q i) 25 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b103 : CertH5.Sinz.extAssign p w 103 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (103 : Nat) = CertH5.slot 38 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (38, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 38 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b107 : CertH5.Sinz.extAssign p w 107 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (107 : Nat) = CertH5.slot 42 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (42, false, false) (by decide)).mp ⟨i, (coord (q i) 42 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  exact Packed32Bank.L1Data.block (CertH5.Sinz.extAssign p w) result b8 b20 b22 b43 b48 b60 b90 b103 b107


theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.H1 :=
  (Packed32Bank.R0.main Packed32Bank.L0Proof Packed32Bank.L1Proof)
