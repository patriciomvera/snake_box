import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
  (∀ z ∈ ([(44,true,true),(53,true,false),(60,true,true),(45,false,true),(31,false,true),(31,true,true),(55,true,true),(19,true,false),(42,true,true),(19,false,false),(38,false,true)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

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
  (∀ z ∈ ([(44,true,false),(53,true,false),(60,true,true),(45,false,true),(31,false,true),(31,true,true),(55,true,true),(19,true,false),(42,true,true),(19,false,false),(38,false,true)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

theorem main : H1 → H2 → OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
  intro A B s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 jall
  by_cases en : ∃ i, q i = (fun h : Fin 6 => (44 : Nat).testBit h.val) ∧ (s i == s 0) = true
  · exact A s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 (fun z hz => by
      rcases List.mem_cons.mp hz with rfl | hmem
      · exact ⟨fun _ => rfl, fun _ => en⟩
      · exact jall z hmem)
  · exact B s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 (fun z hz => by
      rcases List.mem_cons.mp hz with rfl | hmem
      · exact ⟨fun h => False.elim (en h), fun h => by cases h⟩
      · exact jall z hmem)

end Packed33Bank.R0


namespace Packed33Bank.R1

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
  (∀ z ∈ ([(12,false,true),(44,true,false),(53,true,false),(60,true,true),(45,false,true),(31,false,true),(31,true,true),(55,true,true),(19,true,false),(42,true,true),(19,false,false),(38,false,true)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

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
  (∀ z ∈ ([(12,false,false),(44,true,false),(53,true,false),(60,true,true),(45,false,true),(31,false,true),(31,true,true),(55,true,true),(19,true,false),(42,true,true),(19,false,false),(38,false,true)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

theorem main : H1 → H2 → Packed33Bank.R0.H2 := by
  intro A B s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 jall
  by_cases en : ∃ i, q i = (fun h : Fin 6 => (12 : Nat).testBit h.val) ∧ (s i == s 0) = false
  · exact A s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 (fun z hz => by
      rcases List.mem_cons.mp hz with rfl | hmem
      · exact ⟨fun _ => rfl, fun _ => en⟩
      · exact jall z hmem)
  · exact B s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 (fun z hz => by
      rcases List.mem_cons.mp hz with rfl | hmem
      · exact ⟨fun h => False.elim (en h), fun h => by cases h⟩
      · exact jall z hmem)

end Packed33Bank.R1


namespace Packed33Bank.R2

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
  (∀ z ∈ ([(35,true,true),(12,false,true),(44,true,false),(53,true,false),(60,true,true),(45,false,true),(31,false,true),(31,true,true),(55,true,true),(19,true,false),(42,true,true),(19,false,false),(38,false,true)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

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
  (∀ z ∈ ([(35,true,false),(12,false,true),(44,true,false),(53,true,false),(60,true,true),(45,false,true),(31,false,true),(31,true,true),(55,true,true),(19,true,false),(42,true,true),(19,false,false),(38,false,true)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

theorem main : H1 → H2 → Packed33Bank.R1.H1 := by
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

end Packed33Bank.R2

namespace Packed33Bank.Shared0
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def bank : Replay.Store :=
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 11275034664) (leaf 2)) (.fork (leaf 130) (.fork (leaf 469803011) (leaf 738238467)))) (.fork (.fork (leaf 738254851) (.fork (leaf 1275158531) (leaf 2348965891))) (.fork (leaf 4496449539) (.fork (leaf 638797008801739530532833755139) (leaf 9060786307))))) (.fork (.fork (.fork (leaf 10939834499) (leaf 13087318147)) (.fork (leaf 9329238147) (.fork (leaf 10939850883) (leaf 955748349207967563039883952259)))) (.fork (.fork (leaf 1089541) (.fork (leaf 7147429601283) (leaf 11545476112387))) (.fork (leaf 20341569134595) (.fork (leaf 37933755179011) (leaf 11545744547843)))))) (.fork (.fork (.fork (.fork (leaf 37934023614467) (leaf 37934560485379)) (.fork (leaf 78582687194285503361908741) (.fork (leaf 81922811273347) (leaf 90718904295555)))) (.fork (.fork (leaf 108311090339971) (.fork (leaf 81923079708803) (leaf 90719709601923))) (.fork (leaf 108311895646339) (.fork (leaf 117273036364967636236304517) (leaf 1105927))))) (.fork (.fork (.fork (leaf 8246941245443) (leaf 12644987756547)) (.fork (leaf 21441080778755) (.fork (leaf 39033266823171) (leaf 12645390409731)))) (.fork (.fork (leaf 21441483431939) (.fork (leaf 39033669476355) (leaf 39034206347267))) (.fork (leaf 39035280089091) (.fork (leaf 79187223900077411688054791) (leaf 78624276406403))))))) (.fork (.fork (.fork (.fork (.fork (leaf 83022322917507) (leaf 91818415939715)) (.fork (leaf 109410601984131) (.fork (leaf 83022725570691) (leaf 91818818592899)))) (.fork (.fork (leaf 91819355463811) (.fork (leaf 109411541508227) (leaf 109412615250051))) (.fork (leaf 1122313) (.fork (leaf 13745036271623) (leaf 40133315338247))))) (.fork (.fork (.fork (leaf 40133852209159) (leaf 13745036271621)) (.fork (leaf 40133315338245) (.fork (leaf 40133852209157) (leaf 40133852274697)))) (.fork (.fork (leaf 79790579942186610048679940) (.fork (leaf 84122371432583) (leaf 110510650499207))) (.fork (leaf 84122371432581) (.fork (leaf 110510650499205) (leaf 118482109776547054372307076)))))) (.fork (.fork (.fork (.fork (leaf 118482109776551452418818180) (leaf 14844279480323)) (.fork (leaf 14844413698051) (.fork (leaf 85221614641283) (leaf 85221748859011)))) (.fork (.fork (leaf 111610833232003) (.fork (leaf 1155085) (leaf 15944059559941))) (.fork (leaf 24740152582149) (.fork (leaf 42332338626565) (leaf 24740957921293))))) (.fork (.fork (.fork (leaf 42333143965709) (leaf 42334217707533)) (.fork (leaf 24740957888517) (.fork (leaf 80999653353768227677749252) (leaf 81000833945388945089052676)))) (.fork (.fork (leaf 81000834017446539126980612) (.fork (leaf 81000834017453136398098442) (leaf 81000834017453136196747268))) (.fork (leaf 86321394720901) (.fork (leaf 95117487743109) (leaf 112709673787525)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 95118293082253) (leaf 112710479126669)) (.fork (leaf 112711552868493) (.fork (leaf 112711552835717) (leaf 119691183116071077963448452)))) (.fork (.fork (leaf 119691183188135269071143044) (.fork (leaf 1171471) (leaf 17043571204103))) (.fork (leaf 25839664226311) (.fork (leaf 43431850270727) (leaf 25840603766799))))) (.fork (.fork (.fork (leaf 43432789811215) (leaf 43433863553039)) (.fork (leaf 25840603750407) (.fork (leaf 81605370651179753903570950) (leaf 81605370723237347941498886)))) (.fork (.fork (leaf 81605370723245044522893318) (.fork (leaf 87420906365063) (leaf 96216999387271))) (.fork (leaf 113809185431687) (.fork (leaf 96217938927759) (leaf 113810124972175)))))) (.fork (.fork (.fork (.fork (leaf 113811198713999) (leaf 113810124955783)) (.fork (leaf 113811198828687) (.fork (leaf 120294539230241169366663302) (leaf 1187857)))) (.fork (.fork (leaf 82208726765350394861289480) (.fork (leaf 82209907429028706310520840) (leaf 82209907429036952849072140))) (.fork (leaf 82209907429036952849072136) (.fork (leaf 82209907429036952849055752) (leaf 79724190736521))))) (.fork (.fork (.fork (leaf 97316511015053) (leaf 97316511015049)) (.fork (leaf 114908697059465) (.fork (leaf 114910844559497) (leaf 120899075936032527735685256)))) (.fork (.fork (leaf 120900256527653245146988680) (.fork (leaf 120900256599719085723467916) (leaf 120900256599719085723467912))) (.fork (leaf 120900256599719085723451528) (.fork (leaf 1204243) (leaf 14844816416771))))))) (.fork (.fork (.fork (.fork (.fork (leaf 14844950634499) (leaf 28039358603267)) (.fork (leaf 45631544647683) (.fork (leaf 85222151577731) (leaf 85222285795459)))) (.fork (.fork (leaf 1220629) (.fork (leaf 15944596496389) (leaf 29139004497941))) (.fork (leaf 46731190542357) (.fork (leaf 29138736029701) (leaf 46730922074117))))) (.fork (.fork (.fork (leaf 46732801155093) (leaf 46732801187861)) (.fork (leaf 46732801122309) (.fork (leaf 83418980840614172431630340) (leaf 83418980840616371454885892)))) (.fork (.fork (leaf 86321931657349) (.fork (leaf 99516339658901) (leaf 117108525703317))) (.fork (leaf 99516071190661) (.fork (leaf 117108257235077) (leaf 117110136316053)))))) (.fork (.fork (.fork (.fork (leaf 99516339626117) (leaf 117110136283269)) (.fork (leaf 122109329903209914249134212) (.fork (leaf 122109330011298504329281668) (leaf 1237015)))) (.fork (.fork (leaf 17044108140551) (.fork (leaf 30238650343447) (leaf 47830836387863))) (.fork (leaf 30238247673863) (.fork (leaf 47830433718279) (leaf 47832447000599))))) (.fork (.fork (.fork (leaf 47832446984199) (leaf 87421443301511)) (.fork (leaf 100615985504407) (.fork (leaf 118208171548823) (leaf 100615582834823)))) (.fork (.fork (leaf 118207768879239) (.fork (leaf 100615985488007) (leaf 122713866609000723063652486))) (.fork (leaf 122713866717087114120544390) (.fork (leaf 122713866717090412655427718) (leaf 1253401))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 18143619768341) (leaf 31337759301653)) (.fork (leaf 84626873552489231146975240) (.fork (leaf 84628054144109948558278664) (leaf 84628054252200188107210772)))) (.fork (.fork (leaf 84628054252196339615170568) (.fork (leaf 84628054252200188107210760) (leaf 84628054252200188107194376))) (.fork (leaf 84122774184073) (.fork (leaf 119307280507029) (leaf 119307280507017))))) (.fork (.fork (.fork (leaf 119309428007063) (leaf 123317222723171364021371016)) (.fork (leaf 123318403314792081432674440) (.fork (leaf 123318403422882320981606548) (leaf 123318403422882320981606536)))) (.fork (.fork (leaf 123318403422882320981590152) (.fork (leaf 26) (leaf 2080612379))) (.fork (leaf 1946378259) (.fork (leaf 3959660571) (leaf 2080595987)))))) (.fork (.fork (.fork (.fork (leaf 3959676955) (leaf 3959644179)) (.fork (leaf 3959644171) (.fork (leaf 698225385127853240133640929290) (leaf 10671595675)))) (.fork (.fork (leaf 12550627475) (.fork (leaf 14698111123) (leaf 12550627467))) (.fork (leaf 14698111115) (.fork (leaf 1015176725534081272640691126410) (leaf 1286173))))) (.fork (.fork (.fork (leaf 15944730714125) (leaf 33537051025429)) (.fork (leaf 33537051025421) (.fork (leaf 51129237069837) (leaf 51131384569883)))) (.fork (.fork (leaf 85837127663781805736230924) (.fork (leaf 86322065875085) (leaf 103914386186389))) (.fork (leaf 121506572230805) (.fork (leaf 121506572230797) (leaf 121508719730843))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1302559) (leaf 52229017165851)) (.fork (leaf 17044242358287) (.fork (leaf 34636696870935) (leaf 34636696870927)))) (.fork (.fork (leaf 52228882915343) (.fork (leaf 52231030431771) (leaf 86441664369572614550765582))) (.fork (leaf 87421577519247) (.fork (leaf 105014032031895) (leaf 122606218076311))))) (.fork (.fork (.fork (leaf 105014032031887) (leaf 122606218076303)) (.fork (leaf 122608365592731) (.fork (leaf 125132013540254747425161358) (leaf 1318945)))) (.fork (.fork (leaf 35736342749209) (.fork (leaf 35736342749201) (leaf 35736342732825))) (.fork (leaf 35736342732817) (.fork (leaf 35736342700049) (leaf 87046200935750735069642768)))))) (.fork (.fork (.fork (.fork (leaf 123708011454623) (leaf 123708011454621)) (.fork (leaf 123708011454617) (.fork (leaf 123708011454609) (leaf 54428308889603)))) (.fork (.fork (leaf 54429248413699) (.fork (leaf 124805644050563) (leaf 124805778268291))) (.fork (leaf 124806046703747) (.fork (leaf 124806583574659) (leaf 1351717))))) (.fork (.fork (.fork (leaf 55528894341157) (leaf 55528357404677)) (.fork (leaf 55528894275589) (.fork (leaf 88253503491431971867082756) (leaf 88255274414894044227608610)))) (.fork (.fork (leaf 88255274378863047984037892) (.fork (leaf 88255274414891845003001860) (leaf 99517413499013))) (.fork (leaf 125905692565637) (.fork (leaf 125906229436549) (leaf 126945623549545180858433668)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 30239724199943) (leaf 56628540203047)) (.fork (leaf 56628003266567) (.fork (leaf 88859811120685952419553314) (leaf 88859811084653856798556166)))) (.fork (.fork (leaf 88859811120682653817520134) (.fork (leaf 100617059360903) (leaf 127550160255335989672951942))) (.fork (leaf 127550160291364786691915910) (.fork (leaf 90068884532266470469812234) (leaf 90068884532267569981440010))))) (.fork (.fork (.fork (leaf 128759233702948603344208010) (leaf 128759233702949702855835786)) (.fork (leaf 90673421238059478307651620) (.fork (leaf 90673421184014633310388236) (leaf 90673421238059478307651596)))) (.fork (.fork (leaf 90673421238059478307602444) (.fork (leaf 129361999467265690067828876) (leaf 129363770408741611182047396))) (.fork (leaf 129363770354696766184784012) (.fork (leaf 129363770408741611182047372) (leaf 129363770408739961713229964)))))) (.fork (.fork (.fork (.fork (leaf 129363770408741611181998220) (leaf 1433647)) (.fork (leaf 91277957943850287122169894) (.fork (leaf 91277957880799342247591950) (leaf 91277957943850287122169870)))) (.fork (.fork (leaf 91277957943850287122137102) (.fork (leaf 131403519221927) (leaf 129966536164050399005032590))) (.fork (leaf 129968307114532419996565670) (.fork (leaf 129968307051481475121987726) (leaf 129968307114532419996565646))))) (.fork (.fork (.fork (leaf 129968307114532419996532878) (leaf 129968307114531869905174670)) (.fork (leaf 1450033) (.fork (leaf 62126769446959) (leaf 62126769446957)))) (.fork (.fork (leaf 62126769446929) (.fork (leaf 106114751783085) (leaf 106114751783057))) (.fork (leaf 106114751766673) (.fork (leaf 130572843752768134553338000) (leaf 92487031319405306755432466))))))) (.fork (.fork (.fork (.fork (.fork (leaf 92487031319406406267060242) (leaf 131177380490087439629828242)) (.fork (leaf 131177380490088539141456018) (.fork (leaf 64325524299797) (leaf 64324987297813)))) (.fork (.fork (leaf 93089501971846011145191444) (.fork (leaf 93091568025198314593337380) (leaf 93091568025198314593337364))) (.fork (leaf 93091568025198314593222676) (.fork (leaf 103915996995733) (leaf 134702322573477))))) (.fork (.fork (.fork (leaf 134702859460757) (leaf 131779851142528144019587220)) (.fork (leaf 131781917195880447467733156) (.fork (leaf 131781917195880447467733140) (leaf 131781917195880447467618452)))) (.fork (.fork (leaf 1499191) (.fork (leaf 93694038668630720082395158) (leaf 93696104730989123407855638))) (.fork (leaf 93696104730989123407757334) (.fork (leaf 135802505322647) (leaf 135801968320663)))))) (.fork (.fork (.fork (.fork (leaf 132384387839312852956790934) (leaf 132386453901671256282251430)) (.fork (leaf 132386453901671256282251414) (.fork (leaf 132386453901671256282153110) (leaf 1515577)))) (.fork (.fork (leaf 35737953558581) (.fork (leaf 35737953558553) (leaf 66524816023607))) (.fork (leaf 35737953542169) (.fork (leaf 66524816023605) (leaf 66524816023577))))) (.fork (.fork (.fork (leaf 106115288719541) (.fork (leaf 106115288719513) (leaf 136902151184567))) (.fork (leaf 106115288703129) (.fork (leaf 136902151184565) (leaf 136902151184537)))) (.fork (.fork (leaf 67624059232283) (.fork (leaf 67624193450011) (leaf 67623924949019))) (.fork (leaf 67623924883483) (.fork (leaf 1548349) (leaf 35738221977645)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 35738221977629) (leaf 68723839311925)) (.fork (leaf 35738221912093) (.fork (leaf 68723839311917) (leaf 68723839311901)))) (.fork (.fork (leaf 95509714816837451367415836) (.fork (leaf 106115557138605) (leaf 106115557138589))) (.fork (leaf 139101174472885) (.fork (leaf 106115557073053) (leaf 139101174472877))))) (.fork (.fork (.fork (leaf 134200063987519584241811612) (leaf 1564735)) (.fork (leaf 35738356211759) (.fork (leaf 35738356211743) (leaf 69823350956087)))) (.fork (.fork (leaf 35738356146207) (.fork (leaf 69823350956079) (leaf 69823350956063))) (.fork (leaf 106115691372719) (.fork (leaf 106115691372703) (leaf 140200686117047)))))) (.fork (.fork (.fork (.fork (leaf 106115691307167) (leaf 140200686117039)) (.fork (leaf 140200686117023) (.fork (leaf 134804600693310393056346270) (leaf 4362592317)))) (.fork (.fork (leaf 4362592313) (.fork (leaf 4362592305) (leaf 4362592289))) (.fork (leaf 8657575999) (.fork (leaf 4362575929) (leaf 4362575921))))) (.fork (.fork (.fork (leaf 4362575905) (leaf 8657575997)) (.fork (leaf 4362543153) (.fork (leaf 4362543137) (leaf 8657575993)))) (.fork (.fork (leaf 4362477601) (.fork (leaf 8657575985) (leaf 8657575969))) (.fork (leaf 792320313167227029817276104736) (.fork (leaf 12953575613) (leaf 12953575609))))))) (.fork (.fork (.fork (.fork (.fork (leaf 12953575601) (leaf 17248559295)) (.fork (leaf 12953559225) (.fork (leaf 12953559217) (leaf 17248559293)))) (.fork (.fork (leaf 12953526449) (.fork (leaf 12953526433) (leaf 17248559289))) (.fork (leaf 17248559281) (.fork (leaf 1109271653573455062324326301856) (leaf 54430456635395))))) (.fork (.fork (.fork (leaf 54430590853123) (leaf 54431396159491)) (.fork (leaf 124807926014083) (.fork (leaf 124808194449539) (leaf 46734412161093)))) (.fork (.fork (leaf 55530505183301) (.fork (leaf 42336097181701) (leaf 55531042054213))) (.fork (leaf 46734143692805) (.fork (leaf 55530236715013) (leaf 97926681115943859833552900)))))) (.fork (.fork (.fork (.fork (leaf 125907840311429) (leaf 125908377182341)) (.fork (leaf 136617030286625992909299906) (.fork (leaf 136617030286623793684693124) (leaf 1630279)))) (.fork (.fork (leaf 47834058006599) (.fork (leaf 56630151028807) (leaf 43435608825863))) (.fork (leaf 56630687899719) (.fork (leaf 47833655336967) (leaf 56629748359175))))) (.fork (.fork (.fork (leaf 127007486173319) (leaf 137221566992414602499211398)) (.fork (leaf 1646665) (.fork (leaf 57729259987013) (leaf 40136939708425)))) (.fork (.fork (leaf 44535120437257) (.fork (leaf 57730333810761) (leaf 48933703852041))) (.fork (leaf 57729796874249) (.fork (leaf 99135754527527676485877828) (leaf 99135164195684672269221896)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 99135754527523827993837576) (leaf 99135754527527676485877768)) (.fork (leaf 99135754527527676485861384) (.fork (leaf 99740291233316286277107722) (leaf 99740291233317385788735498)))) (.fork (.fork (leaf 138430640403998419151503498) (.fork (leaf 1679437) (leaf 51132458688581))) (.fork (leaf 42336231399437) (.fork (leaf 100344827939109294114947140) (leaf 100344827885064449117683724))))) (.fork (.fork (.fork (leaf 100344827939109294114947084) (leaf 100344827939109294114897932)) (.fork (leaf 121509793849485) (.fork (leaf 139035177055746581992079500) (leaf 1695823)))) (.fork (.fork (leaf 52232104534087) (.fork (leaf 61028197556295) (leaf 61028197523471))) (.fork (leaf 100949364581849158054887438) (.fork (leaf 114912858267791) (leaf 131405666967695)))))) (.fork (.fork (.fork (.fork (leaf 139639713815582235803861190) (leaf 139639123456720932223631502)) (.fork (leaf 139639713815582235803861134) (.fork (leaf 139639713815582235803828366) (leaf 139639713815581685712470158)))) (.fork (.fork (leaf 1712209) (.fork (leaf 62127843434569) (leaf 62127843434513))) (.fork (leaf 62127843418185) (.fork (leaf 62127843418129) (leaf 62127843385361))))) (.fork (.fork (.fork (leaf 123709085573325) (leaf 123709085573321)) (.fork (leaf 123709085573265) (.fork (leaf 123709085556881) (leaf 123709085524113)))) (.fork (.fork (leaf 102158438020455122562727954) (.fork (leaf 140848787191137255437123730) (leaf 140848787191138354948751506))) (.fork (leaf 1744981) (.fork (leaf 51132995624981) (leaf 46734814781461))))))) (.fork (.fork (.fork (.fork (.fork (leaf 64327135158293) (leaf 51132995510293)) (.fork (leaf 102762089264516544363790356) (.fork (leaf 102762974708232082422267924) (leaf 102762974726248130400518164)))) (.fork (.fork (leaf 134705007206549) (.fork (leaf 141453323878914215296663700) (leaf 1761367))) (.fork (leaf 65427317923927) (.fork (leaf 47834326425623) (leaf 65426780905495))))) (.fork (.fork (.fork (leaf 103366625961301253300994070) (leaf 103367511432038939215151126)) (.fork (leaf 103367511405016791359471638) (.fork (leaf 103367511432038939215052822) (leaf 135804250415303)))) (.fork (.fork (leaf 135804653068439) (.fork (leaf 135804116066455) (leaf 142057860602721072089546950))) (.fork (leaf 142057860602721072089546902) (.fork (leaf 142057860602721072089448598) (leaf 1777753)))))) (.fork (.fork (.fork (.fork (leaf 48934106603593) (leaf 48934106603545)) (.fork (leaf 66526426882121) (.fork (leaf 48934106505241) (leaf 66526426865737)))) (.fork (.fork (leaf 48933972287513) (.fork (leaf 66526426767385) (leaf 136904298930391))) (.fork (leaf 123709622509721) (.fork (leaf 136904298930389) (leaf 123709622493337))))) (.fork (.fork (.fork (leaf 136904298930377) (leaf 136904298930329)) (.fork (leaf 142662397276985583665217688) (.fork (leaf 138003542139035) (leaf 1810525)))) (.fork (.fork (leaf 68725718556749) (.fork (leaf 68725718556701) (leaf 105181121531399715726983244))) (.fork (leaf 105180088500219139439820828) (.fork (leaf 105181121531399715726983196) (leaf 105181121531399715726917660))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 123709890928845) (leaf 139103322218709)) (.fork (leaf 123709890928797) (.fork (leaf 139103322218701) (leaf 123709890863261)))) (.fork (.fork (leaf 139103322218653) (.fork (leaf 143871470688569400049107100) (leaf 1826911))) (.fork (leaf 52232641437727) (.fork (leaf 69825364418591) (leaf 105785658228184424664121374))))) (.fork (.fork (.fork (leaf 123710025162959) (leaf 140202833862871)) (.fork (leaf 123710025162911) (.fork (leaf 140202833862863) (leaf 123710025097375)))) (.fork (.fork (leaf 140202833862815) (.fork (leaf 140202699514015) (leaf 123710025212121))) (.fork (leaf 123710025212113) (.fork (leaf 123710025179297) (leaf 141302345474265)))))) (.fork (.fork (.fork (.fork (leaf 141302345474257) (leaf 141302345441489)) (.fork (leaf 145080544100153216701431968) (.fork (leaf 98) (leaf 226)))) (.fork (.fork (leaf 6913040483) (.fork (leaf 7181475939) (leaf 7181492323))) (.fork (leaf 7718363235) (.fork (leaf 7181459523) (leaf 7181459491))))) (.fork (.fork (.fork (leaf 7718330435) (leaf 7718330403)) (.fork (leaf 876496006111077417330701516834) (.fork (leaf 15504023779) (leaf 15369789635)))) (.fork (.fork (leaf 15369789603) (.fork (leaf 15772475619) (leaf 15504007363))) (.fork (leaf 15504007331) (.fork (leaf 15772442819) (leaf 15772442787))))))) (.fork (.fork (.fork (.fork (.fork (leaf 16309313699) (leaf 1193447346517305449837751713954)) (.fork (leaf 1876069) (.fork (leaf 64328477483107) (leaf 64328209031237)))) (.fork (.fork (leaf 64328209031205) (.fork (leaf 55531981545509) (leaf 107598678076773038304034852))) (.fork (leaf 130307766132963) (.fork (leaf 134705812644067) (leaf 128108474425541))))) (.fork (.fork (.fork (leaf 128108474425509) (leaf 134706081079523)) (.fork (leaf 130307497681061) (.fork (leaf 134705544192197) (leaf 134705544192165)))) (.fork (.fork (leaf 146289027247455171178430628) (.fork (leaf 1892455) (leaf 57731273482279))) (.fork (leaf 65428391780451) (.fork (leaf 61029808365639) (leaf 61029808365607)))))) (.fork (.fork (.fork (.fork (leaf 65427854876743) (leaf 56631493189671)) (.fork (leaf 108203214782563847118569510) (.fork (leaf 131407277777123) (leaf 135805324288227)))) (.fork (.fork (leaf 128108608643271) (.fork (leaf 128108608643239) (leaf 135805726941411))) (.fork (leaf 131407143526599) (.fork (leaf 131407143526567) (leaf 135805190037703))))) (.fork (.fork (.fork (leaf 135805190037671) (leaf 127008828350631)) (.fork (leaf 1908841) (.fork (leaf 66528037642343) (leaf 62129454243913)))) (.fork (.fork (leaf 66528037642341) (.fork (leaf 62129454227529) (leaf 66528037642313))) (.fork (leaf 136904835915977) (.fork (leaf 147497805479605312215908520) (leaf 1925227)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 67627415068771) (leaf 67627146567755)) (.fork (leaf 67627146567723) (.fork (leaf 138004750229731) (leaf 138004481728715)))) (.fork (.fork (leaf 138004481728683) (.fork (leaf 130307497500845) (leaf 148707174052606756505026764))) (.fork (leaf 148707174052606756505026732) (.fork (leaf 1957999) (leaf 69826572574823))))) (.fork (.fork (.fork (leaf 62129856897103) (leaf 62129856897071)) (.fork (leaf 69826572574799) (.fork (leaf 69826572574767) (leaf 62129856700463)))) (.fork (.fork (leaf 110621361574202983892762670) (.fork (leaf 140203773452495) (leaf 131407143362735))) (.fork (leaf 140203773255855) (.fork (leaf 149311710749391465442230446) (leaf 1974385)))))) (.fork (.fork (.fork (.fork (leaf 62129856913489) (leaf 70926084153425)) (.fork (leaf 111225898279995991999184976) (.fork (leaf 111225898279995991999184944) (leaf 111225344864161882050265136)))) (.fork (.fork (leaf 111225898279995991998988336) (.fork (leaf 111225898279995991730552880) (leaf 111225898279994892218925104))) (.fork (leaf 1990771) (.fork (leaf 67627817787491) (leaf 67627952005219))))) (.fork (.fork (.fork (leaf 67627683438675) (leaf 138005152948451)) (.fork (leaf 138005287166179) (.fork (leaf 2007157) (leaf 68727597867109)))) (.fork (.fork (leaf 68727597867093) (.fork (leaf 68727597867061) (leaf 66528306045013))) (.fork (leaf 66528306044981) (.fork (leaf 66528305913909) (leaf 68727329300565))))))) (.fork (.fork (.fork (.fork (.fork (leaf 112434676557187077582389300) (leaf 112434676543674628493180980)) (.fork (leaf 139104933028069) (.fork (leaf 139104933028053) (leaf 139104933028021)))) (.fork (.fork (leaf 136905641205973) (.fork (leaf 136905641205941) (leaf 136905641074869))) (.fork (leaf 151125025714356761367576756) (.fork (leaf 2023543) (leaf 69827109511271))))) (.fork (.fork (.fork (leaf 69827109511255) (leaf 69827109511223)) (.fork (leaf 66528440279127) (.fork (leaf 66528440279095) (leaf 66528440148023)))) (.fork (.fork (leaf 69826975162455) (.fork (leaf 69826975162423) (leaf 65427854778423))) (.fork (leaf 113039213253971786519593014) (.fork (leaf 140204444672231) (leaf 140204444672215)))))) (.fork (.fork (.fork (.fork (leaf 140204444672183) (leaf 136905775440087)) (.fork (leaf 136905775440055) (.fork (leaf 136905775308983) (leaf 140204310323383)))) (.fork (.fork (leaf 140204310192311) (.fork (leaf 151729562424653919393988822) (leaf 151729341059218685667492022))) (.fork (leaf 151729562420147570182111414) (.fork (leaf 2039929) (leaf 66528440393785))))) (.fork (.fork (.fork (leaf 113643749955258445950943320) (.fork (leaf 113643749955258445950943288) (leaf 113643491687329514818043960))) (.fork (leaf 113643749955258445145505848) (.fork (leaf 113643749955257345633878072) (leaf 136905775554777)))) (.fork (.fork (leaf 136905775456473) (.fork (leaf 152334099125940578825339064) (leaf 152334099125940578825207992))) (.fork (leaf 152334099125940578019901624) (.fork (leaf 152334099125939478508273848) (leaf 250))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 8523849851) (leaf 8389615731)) (.fork (leaf 8389615723) (.fork (leaf 8389615675) (leaf 8523833459)))) (.fork (.fork (leaf 8523833403) (.fork (leaf 8255332459) (leaf 8255332411))) (.fork (leaf 8255266875) (.fork (leaf 935920755438411884356153589818) (leaf 17114833147))))) (.fork (.fork (.fork (leaf 1252872095844639916863203786938) (leaf 2072701)) (.fork (leaf 68727732084829) (.fork (leaf 68727732084797) (leaf 68727731888189)))) (.fork (.fork (leaf 114852675792886373586534460) (.fork (leaf 139105067245805) (leaf 139105067245789))) (.fork (leaf 139105067245757) (.fork (leaf 139105067180253) (leaf 139105067049149)))))) (.fork (.fork (.fork (.fork (leaf 2089087) (leaf 69827243729007)) (.fork (leaf 69827243728991) (.fork (leaf 69827243663455) (leaf 69827243663423)))) (.fork (.fork (leaf 115457138711701987074490430) (.fork (leaf 140204578889967) (leaf 140204578889951))) (.fork (leaf 140204578889919) (.fork (leaf 140204578824415) (leaf 140204578824383))))) (.fork (.fork (.fork (leaf 140204578693311) (leaf 154147487882384119948886206)) (.fork (leaf 2105473) (.fork (leaf 70927023743041) (leaf 70926889525313)))) (.fork (.fork (leaf 70926621089857) (.fork (leaf 141304358969537) (leaf 141304358772929))) (.fork (leaf 141304224751809) (.fork (leaf 141304224555201) (leaf 141303956119745))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4210947) (leaf 4235779)) (.fork (leaf 4243715) (.fork (leaf 4268551) (leaf 4276483)))) (.fork (.fork (leaf 4301323) (.fork (leaf 4309251) (leaf 4334095))) (.fork (leaf 4342019) (.fork (leaf 4366867) (leaf 4227333))))) (.fork (.fork (.fork (leaf 4243717) (leaf 4210951)) (.fork (leaf 4260103) (.fork (leaf 4276487) (leaf 4227337)))) (.fork (.fork (leaf 4309257) (.fork (leaf 4227341) (leaf 4243725))) (.fork (leaf 4210959) (.fork (leaf 4260111) (leaf 4292879)))))) (.fork (.fork (.fork (.fork (leaf 4227345) (leaf 4260113)) (.fork (leaf 4292881) (.fork (leaf 4309265) (leaf 4342033)))) (.fork (.fork (leaf 4227349) (.fork (leaf 4243733) (leaf 4227353))) (.fork (leaf 4260121) (.fork (leaf 4276505) (leaf 4325657))))) (.fork (.fork (.fork (leaf 4342041) (leaf 4210971)) (.fork (leaf 4243739) (.fork (leaf 4292891) (leaf 4342043)))) (.fork (.fork (leaf 4227357) (.fork (leaf 4243741) (leaf 4210975))) (.fork (leaf 4260127) (.fork (leaf 4227361) (leaf 4292897)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4227365) (leaf 4243749)) (.fork (leaf 4210983) (.fork (leaf 4260135) (leaf 4210987)))) (.fork (.fork (leaf 4292907) (.fork (leaf 4227373) (leaf 4243757))) (.fork (leaf 4210991) (.fork (leaf 4260143) (leaf 4210995))))) (.fork (.fork (.fork (leaf 4276531) (leaf 4325683)) (.fork (leaf 4227381) (.fork (leaf 4243765) (leaf 4210999)))) (.fork (.fork (leaf 4260151) (.fork (leaf 4243773) (leaf 4227393))) (.fork (leaf 4292929) (.fork (leaf 4325697) (leaf 4227397)))))) (.fork (.fork (.fork (.fork (leaf 4227401) (leaf 4260169)) (.fork (leaf 4276553) (.fork (leaf 4309321) (leaf 4211019)))) (.fork (.fork (leaf 4292939) (.fork (leaf 4227405) (leaf 4243789))) (.fork (leaf 4211023) (.fork (leaf 4211027) (leaf 4276563))))) (.fork (.fork (.fork (leaf 4227413) (leaf 4243797)) (.fork (leaf 4211031) (.fork (leaf 4260183) (leaf 4276567)))) (.fork (.fork (leaf 4227421) (.fork (leaf 4243805) (leaf 4211039))) (.fork (leaf 4260191) (.fork (leaf 4211043) (leaf 4243811))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4276579) (leaf 4358499)) (.fork (leaf 4243813) (.fork (leaf 4211047) (leaf 4211055)))) (.fork (.fork (leaf 4292975) (.fork (leaf 4227441) (leaf 4260209))) (.fork (leaf 4292977) (.fork (leaf 4309361) (leaf 4358513))))) (.fork (.fork (.fork (leaf 4227445) (leaf 4243829)) (.fork (leaf 4211063) (.fork (leaf 4260215) (leaf 4227449)))) (.fork (.fork (leaf 4260217) (.fork (leaf 4276601) (leaf 4325753))) (.fork (leaf 4358521) (.fork (leaf 4211067) (leaf 4243835)))))) (.fork (.fork (.fork (.fork (leaf 4292987) (leaf 4358523)) (.fork (leaf 4227453) (.fork (leaf 4243837) (leaf 4260223)))) (.fork (.fork (leaf 4407683) (.fork (leaf 4432411) (leaf 4440451))) (.fork (leaf 4465183) (.fork (leaf 4473219) (leaf 4497955))))) (.fork (.fork (.fork (leaf 4505987) (leaf 4530727)) (.fork (leaf 4538755) (.fork (leaf 4563499) (leaf 4424069)))) (.fork (.fork (leaf 4440453) (.fork (leaf 4473221) (leaf 4505989))) (.fork (leaf 4424073) (.fork (leaf 4473225) (leaf 4424077))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4407695) (leaf 4424081)) (.fork (leaf 4456849) (.fork (leaf 4489617) (leaf 4506001)))) (.fork (.fork (leaf 4424085) (.fork (leaf 4440469) (leaf 4473237))) (.fork (leaf 4407703) (.fork (leaf 4456855) (leaf 4473239))))) (.fork (.fork (.fork (leaf 4424089) (leaf 4456857)) (.fork (leaf 4473241) (.fork (leaf 4522393) (leaf 4538777)))) (.fork (.fork (leaf 4407707) (.fork (leaf 4440475) (leaf 4489627))) (.fork (leaf 4522395) (.fork (leaf 4538779) (leaf 4407711)))))) (.fork (.fork (.fork (.fork (leaf 4456863) (leaf 4489631)) (.fork (leaf 4522399) (.fork (leaf 4538783) (leaf 4424101)))) (.fork (.fork (leaf 4440485) (.fork (leaf 4407719) (leaf 4456871))) (.fork (leaf 4473255) (.fork (leaf 4407723) (leaf 4489643))))) (.fork (.fork (.fork (leaf 4506027) (leaf 4424109)) (.fork (leaf 4440493) (.fork (leaf 4489645) (leaf 4407727)))) (.fork (.fork (leaf 4456879) (.fork (leaf 4489647) (leaf 4555183))) (.fork (leaf 4489649) (.fork (leaf 4407731) (leaf 4473267))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4522419) (leaf 4424117)) (.fork (leaf 4440501) (.fork (leaf 4473269) (leaf 4522421)))) (.fork (.fork (leaf 4407735) (.fork (leaf 4456887) (leaf 4473271))) (.fork (leaf 4440509) (.fork (leaf 4456895) (leaf 4424129))))) (.fork (.fork (.fork (leaf 4456897) (leaf 4489665)) (.fork (leaf 4522433) (.fork (leaf 4555201) (leaf 4473285)))) (.fork (.fork (leaf 4407751) (.fork (leaf 4456903) (leaf 4473287))) (.fork (leaf 4407755) (.fork (leaf 4440523) (leaf 4489675)))))) (.fork (.fork (.fork (.fork (leaf 4506059) (leaf 4424141)) (.fork (leaf 4440525) (.fork (leaf 4407759) (leaf 4456911)))) (.fork (.fork (leaf 4489679) (.fork (leaf 4506063) (leaf 4538831))) (.fork (leaf 4407763) (.fork (leaf 4440531) (leaf 4473299))))) (.fork (.fork (.fork (leaf 4522451) (leaf 4424149)) (.fork (leaf 4440533) (.fork (leaf 4473301) (leaf 4407767)))) (.fork (.fork (leaf 4473303) (.fork (leaf 4473305) (leaf 4424157))) (.fork (leaf 4440541) (.fork (leaf 4489693) (leaf 4424161)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4456929) (leaf 4489697)) (.fork (leaf 4522465) (.fork (leaf 4538849) (leaf 4407779)))) (.fork (.fork (leaf 4440547) (.fork (leaf 4473315) (leaf 4555235))) (.fork (leaf 4424165) (.fork (leaf 4424169) (leaf 4506089))))) (.fork (.fork (.fork (leaf 4424173) (leaf 4440557)) (.fork (leaf 4489709) (.fork (leaf 4407791) (leaf 4456943)))) (.fork (.fork (leaf 4424181) (.fork (leaf 4440565) (leaf 4473333))) (.fork (leaf 4407799) (.fork (leaf 4456951) (leaf 4473335)))))) (.fork (.fork (.fork (.fork (leaf 4424185) (leaf 4456953)) (.fork (leaf 4473337) (.fork (leaf 4555257) (leaf 4407803)))) (.fork (.fork (leaf 4440571) (.fork (leaf 4489723) (leaf 4522491))) (.fork (leaf 4555259) (.fork (leaf 4407807) (leaf 4456959))))) (.fork (.fork (.fork (leaf 4489727) (leaf 4522495)) (.fork (leaf 4555263) (.fork (leaf 9663807499) (leaf 9664815120)))) (.fork (.fork (leaf 1204235) (.fork (leaf 10200743947) (leaf 10201686040))) (.fork (leaf 11274616843) (.fork (leaf 11275427880) (leaf 11543085067))))))) (.fork (.fork (.fork (.fork (.fork (leaf 11677319179) (leaf 11678081070)) (.fork (leaf 12214255627) (.fork (leaf 483339) (leaf 548875)))) (.fork (.fork (leaf 13691347020) (.fork (leaf 14227767307) (leaf 14228217940))) (.fork (leaf 1794187) (.fork (leaf 15033171979) (leaf 876555))))) (.fork (.fork (.fork (leaf 1138795) (leaf 1925259)) (.fork (leaf 942091) (.fork (leaf 1990667) (leaf 1138803)))) (.fork (.fork (leaf 1990795) (.fork (leaf 16643981323) (leaf 16644137080))) (.fork (leaf 9663832080) (.fork (leaf 9866182672) (leaf 83572547584016)))))) (.fork (.fork (.fork (.fork (leaf 9663963152) (leaf 10939924496)) (.fork (leaf 92368640737296) (.fork (leaf 95667175669776) (leaf 98965710602256)))) (.fork (.fork (leaf 100065222246416) (.fork (leaf 9664159760) (leaf 12550537232))) (.fork (leaf 9664225296) (.fork (leaf 13087408144) (leaf 112159850332176))))) (.fork (.fork (.fork (leaf 116557896908816) (.fork (leaf 14698020880) (leaf 9664552976))) (.fork (leaf 15771762704) (.fork (leaf 9664618512) (leaf 136349106503696)))) (.fork (.fork (leaf 10200743955) (.fork (leaf 10201751576) (leaf 1335315))) (.fork (leaf 1204259) (.fork (leaf 11274616851) (leaf 11275493416)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 12080021523) (leaf 483347)) (.fork (leaf 1531923) (.fork (leaf 1204283) (leaf 548883)))) (.fork (.fork (leaf 1597459) (.fork (leaf 13691412556) (leaf 14227767315))) (.fork (leaf 14228283476) (.fork (leaf 1794067) (leaf 1794195))))) (.fork (.fork (.fork (leaf 15033171987) (leaf 15033589856)) (.fork (leaf 876563) (.fork (leaf 1925139) (leaf 1204331)))) (.fork (.fork (leaf 1925267) (.fork (leaf 942099) (leaf 1990675))) (.fork (leaf 1204339) (.fork (leaf 1990803) (leaf 16643981331)))))) (.fork (.fork (.fork (.fork (leaf 16644202616) (leaf 10939990040)) (.fork (leaf 92369177608216) (.fork (leaf 94568200896536) (leaf 95667712540696)))) (.fork (.fork (leaf 10201030680) (.fork (leaf 12550602776) (leaf 10201096216))) (.fork (leaf 13087473688) (.fork (leaf 112160387203096) (leaf 116558433779736))))) (.fork (.fork (.fork (leaf 10201423896) (leaf 15771828248)) (.fork (leaf 10201489432) (.fork (leaf 16308699160) (leaf 136349643374616)))) (.fork (.fork (leaf 11274616867) (.fork (leaf 11275624488) (leaf 11544059948))) (.fork (leaf 11678277678) (.fork (leaf 12080021539) (leaf 12215148598))))))) (.fork (.fork (.fork (.fork (.fork (leaf 483363) (leaf 14228414548)) (.fork (leaf 15033720928) (.fork (leaf 1335403) (leaf 1335411)))) (.fork (.fork (leaf 1990819) (.fork (leaf 16643981347) (leaf 16644333688))) (.fork (leaf 94569274638376) (.fork (leaf 95668786282536) (leaf 98967321215016))))) (.fork (.fork (.fork (leaf 100066832859176) (leaf 11274772520)) (.fork (leaf 12550733864) (.fork (leaf 11274838056) (leaf 13087604776)))) (.fork (.fork (leaf 112161460944936) (.fork (leaf 116559507521576) (leaf 14698217512))) (.fork (leaf 123156577386536) (.fork (leaf 11275165736) (leaf 15771959336)))))) (.fork (.fork (.fork (.fork (leaf 11275231272) (leaf 16308830248)) (.fork (leaf 136350717116456) (.fork (leaf 95669054717996) (leaf 98967589650476)))) (.fork (.fork (leaf 11543207980) (.fork (leaf 13087637548) (leaf 116559775957036))) (.fork (leaf 11543601196) (.fork (leaf 16308863020) (leaf 136350985551916))))) (.fork (.fork (.fork (leaf 98967723868206) (leaf 100067235512366)) (.fork (leaf 13087653934) (.fork (leaf 112161863598126) (leaf 116559910174766)))) (.fork (.fork (leaf 11677818926) (.fork (leaf 15772008494) (leaf 16308879406))) (.fork (leaf 136351119769646) (.fork (leaf 100067638165556) (leaf 12080078900)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 116560312827956) (leaf 12080472116)) (.fork (leaf 136351522422836) (.fork (leaf 12214296630) (leaf 116560447045686)))) (.fork (.fork (leaf 123157516910646) (.fork (leaf 12214689846) (leaf 16308944950))) (.fork (leaf 136351656640566) (.fork (leaf 548923) (leaf 1597627))))) (.fork (.fork (.fork (leaf 13690830907) (leaf 13691740236)) (.fork (leaf 14227767355) (.fork (leaf 14228611156) (leaf 15033172027)))) (.fork (.fork (leaf 876603) (.fork (leaf 16643981371) (leaf 16644530296))) (.fork (leaf 13691805772) (.fork (leaf 14227767363) (leaf 14228676692)))))) (.fork (.fork (.fork (.fork (leaf 1794243) (leaf 876611)) (.fork (leaf 1597547) (.fork (leaf 1925315) (leaf 942147)))) (.fork (.fork (leaf 1597555) (.fork (leaf 1990851) (leaf 16643981379))) (.fork (leaf 16644595832) (.fork (leaf 116561923440716) (leaf 13691084876))))) (.fork (.fork (.fork (leaf 15772254284) (leaf 13691150412)) (.fork (leaf 136353133035596) (.fork (leaf 14227955796) (leaf 15772319828)))) (.fork (.fork (leaf 14228021332) (.fork (leaf 136353669906516) (leaf 15034179680))) (.fork (leaf 1794155) (.fork (leaf 1794163) (leaf 1990875))))))) (.fork (.fork (.fork (.fork (.fork (leaf 16644792440) (leaf 15033262176)) (.fork (leaf 15033327712) (.fork (leaf 136354475212896) (leaf 1990763)))) (.fork (.fork (leaf 16643981419) (.fork (leaf 16644923512) (leaf 16643981427))) (.fork (leaf 16644989048) (.fork (leaf 97) (leaf 2348851203))))) (.fork (.fork (.fork (leaf 4496334851) (leaf 2348867587)) (.fork (leaf 4496351235) (.fork (leaf 4496384003) (leaf 13087334531)))) (.fork (.fork (leaf 13087432835) (.fork (leaf 20341837570051) (leaf 20342374440963))) (.fork (leaf 77524764762243) (.fork (leaf 90719172731011) (leaf 108311358775427)))))) (.fork (.fork (.fork (.fork (leaf 108312969388163) (leaf 21442020302851)) (.fork (leaf 109411004637315) (.fork (leaf 79791760605864921497911300) (leaf 79791760605869319544422404)))) (.fork (.fork (leaf 110511187370119) (.fork (leaf 110511187370117) (leaf 110511187435657))) (.fork (leaf 118480929112868742923075716) (.fork (leaf 118482109776551452888604806) (leaf 118482109776551452888604804))))) (.fork (.fork (.fork (leaf 1138699) (.fork (leaf 23641312026627) (leaf 42334217805837))) (.fork (leaf 95118293049477) (.fork (leaf 113811198697607) (leaf 9346855575561)))) (.fork (.fork (leaf 30238650327047) (.fork (leaf 47832447049751) (leaf 1946378251))) (.fork (leaf 51129237069845) (.fork (leaf 18144022454295) (leaf 52228882915351))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 106113677861009) (leaf 54428443107331)) (.fork (leaf 54428711542787) (.fork (leaf 29140078338053) (leaf 56628540137479)))) (.fork (.fork (leaf 88858040197222780681601030) (.fork (leaf 33538124898317) (leaf 34637770743823))) (.fork (leaf 61027123585067) (.fork (leaf 61026049810447) (leaf 61027123585039))))) (.fork (.fork (.fork (leaf 91276186993368266130636814) (leaf 1482805)) (.fork (leaf 33538661834773) (.fork (leaf 64325524299827) (leaf 64324987412501)))) (.fork (.fork (leaf 64325524299813) (.fork (leaf 93091568007182266614972436) (leaf 65425170161715))) (.fork (leaf 30239992635415) (.fork (leaf 65424633258007) (leaf 65424633159703)))))) (.fork (.fork (.fork (.fork (leaf 93696104730989123407855654) (leaf 93696104703966975552176150)) (.fork (leaf 93696104730988573316399126) (.fork (leaf 96114251522628260181950494) (leaf 12953575585)))) (.fork (.fork (leaf 12953559201) (.fork (leaf 12953460897) (leaf 17248559265))) (.fork (leaf 1597507) (.fork (leaf 124807791796355) (leaf 55531042086981))))) (.fork (.fork (.fork (leaf 97926090784102505085681668) (leaf 97926681079912863791333380)) (.fork (leaf 117111747322053) (.fork (leaf 125907840344261) (leaf 112713432342661)))) (.fork (.fork (leaf 125908377215173) (.fork (leaf 117111478853765) (leaf 125907571875973))) (.fork (leaf 136617030286625992707948676) (.fork (leaf 98531217785703672605851654) (leaf 118211393167559))))))) (.fork (.fork (.fork (.fork (.fork (leaf 127007486189767) (leaf 113812943986823)) (.fork (leaf 127007083520135) (.fork (leaf 137826103698209809360273604) (leaf 137825513366366805143617672)))) (.fork (.fork (leaf 137826103698209809360273544) (.fork (leaf 137826103698209809360257160) (leaf 51132727140421))) (.fork (leaf 100344237589254090412032012) (.fork (leaf 121509793800333) (leaf 61028197556239))))) (.fork (.fork (.fork (leaf 131405532717255) (leaf 113813078204559)) (.fork (leaf 122609439662223) (.fork (leaf 139639713752531290929283214) (leaf 101553310987325458780586000)))) (.fork (.fork (leaf 123709085556937) (.fork (leaf 102762974726248130400632852) (leaf 121510330671253))) (.fork (leaf 65426781003799) (.fork (leaf 135804653068487) (leaf 66526426882133)))))) (.fork (.fork (.fork (.fork (leaf 66526426882073) (leaf 66526426865689)) (.fork (leaf 123709622509769) (.fork (leaf 123709622493385) (leaf 123709622395033)))) (.fork (.fork (leaf 51132995575837) (.fork (leaf 68725718491165) (leaf 69825364418639))) (.fork (leaf 7718346851) (.fork (leaf 6778806339) (leaf 6778806307))))) (.fork (.fork (.fork (leaf 6913024067) (leaf 6913024035)) (.fork (leaf 16309313731) (.fork (leaf 57731139264581) (leaf 57731139264549)))) (.fork (.fork (leaf 61029942616163) (.fork (leaf 65427854876711) (leaf 136904835899593))) (.fork (leaf 147498100659037338362216616) (.fork (leaf 68727329169461) (leaf 151125025727869210456785108)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 69826975031351) (leaf 66528306077753)) (.fork (leaf 113643749955258445950812216) (.fork (leaf 16846315755) (leaf 69827243728959)))) (.fork (.fork (leaf 4325659) (.fork (leaf 4342047) (leaf 4309291))) (.fork (leaf 4358443) (.fork (leaf 4358445) (leaf 4243763))))) (.fork (.fork (.fork (leaf 4276535) (leaf 4211007)) (.fork (leaf 4260161) (.fork (leaf 4243781) (leaf 4211015)))) (.fork (.fork (leaf 4342091) (.fork (leaf 4342093) (leaf 4292945))) (.fork (leaf 4309347) (.fork (leaf 4325755) (leaf 4211071)))))) (.fork (.fork (.fork (.fork (leaf 4292991) (leaf 4358527)) (.fork (leaf 4473253) (.fork (leaf 4440491) (leaf 4424133)))) (.fork (.fork (leaf 4424137) (.fork (leaf 4456905) (leaf 4473289))) (.fork (leaf 4506057) (.fork (leaf 4456919) (leaf 4473321))))) (.fork (.fork (.fork (leaf 4522489) (leaf 1138707)) (.fork (leaf 286731) (.fork (leaf 1335307) (leaf 12080021515)))) (.fork (.fork (leaf 1531915) (.fork (leaf 1532043) (leaf 1597451))) (.fork (leaf 1138755) (.fork (leaf 1597579) (leaf 13422362635))))))) (.fork (.fork (.fork (.fork (.fork (leaf 13690830859) (leaf 1794059)) (.fork (leaf 94567664025616) (.fork (leaf 109960827043856) (leaf 1335443)))) (.fork (.fork (leaf 11677319187) (.fork (leaf 11678146606) (leaf 12214255635))) (.fork (leaf 1532051) (.fork (leaf 1204291) (leaf 1597587))))) (.fork (.fork (.fork (leaf 13422362643) (leaf 109961363914776)) (.fork (leaf 14698086424) (.fork (leaf 123155503644696) (leaf 12080930868)))) (.fork (.fork (leaf 1531939) (.fork (leaf 1335363) (leaf 13691543628))) (.fork (leaf 14227767331) (.fork (leaf 109962437656616) (leaf 12080144436)))))) (.fork (.fork (.fork (.fork (leaf 13087703092) (leaf 109963242962996)) (.fork (leaf 12214362166) (.fork (leaf 13087719478) (leaf 109963377180726)))) (.fork (.fork (leaf 1597499) (.fork (leaf 1531971) (leaf 13422362683))) (.fork (leaf 15033917536) (.fork (leaf 942139) (leaf 13422362691))))) (.fork (.fork (.fork (leaf 13423370312) (.fork (leaf 1794115) (leaf 15033172035))) (.fork (leaf 15033983072) (.fork (leaf 1925187) (leaf 1990723)))) (.fork (.fork (leaf 112163608428616) (.fork (leaf 116561655005256) (leaf 13422649416))) (.fork (leaf 16309092424) (.fork (leaf 136352864600136) (leaf 154))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem bankLink {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) bank :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 19 0 44 0 (by decide))), (sz.lift (by decide) (m.pinC 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pinC 0 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 2] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 4] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [2, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [4, 8] (by decide))), (sz.lift (by decide) (m.upC 0 0 [8, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide))), ⟨(sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [1, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [2, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [2, 16] (by decide))), (sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 5] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 33] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 9] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 33] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 9] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 3, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 9] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 33] (by decide))), ⟨(sz.lift (by decide) (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))), (sz.lift (by decide) (m.sepC 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 6] (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 34] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 34] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide))), ⟨(sz.lift (by decide) (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 6] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 10] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 10] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 18, 34] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 3 (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 11] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 7, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 3 0 [2, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 7, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [7, 11, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [2, 7, 11] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 7, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [1, 7, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [1, 7, 35] (by decide))), (sz.lift (by decide) (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 36] (by decide))), ⟨(sz.lift (by decide) (m.sepC 5 (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 1, 13] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 37] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 13, 21] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 5 0 [7, 13, 37] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 21, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [1, 13, 21] (by decide))), ⟨(sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))), (sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 21] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 1, 37] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 5 1 [7, 13, 21] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 13, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [7, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [1, 21, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.sepC 6 (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 2, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 38] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 14, 22] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 6 0 [7, 14, 38] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 22, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [2, 14, 22] (by decide))), ⟨(sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))), (sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 14] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 2, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [7, 14, 22] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 14, 38] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 6 1 [7, 22, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [2, 14, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 1 [14, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))), (sz.lift (by decide) (m.sepC 7 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.upC 7 1 [6, 5, 3] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 7 1 [6, 5, 23] (by decide))), (sz.lift (by decide) (m.upC 7 1 [6, 3, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 7 1 [6, 3, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 7 1 [3, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.sepC 8 (by decide))), (sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 0 [12, 0, 24] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 40] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 9 (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 1] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 25] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 1, 41] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 9 0 [11, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 0 [13, 25, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [1, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 25] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 13, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 25, 41] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 9 1 [13, 1, 25] (by decide))), (sz.lift (by decide) (m.upC 9 1 [1, 25, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))), ⟨(sz.lift (by decide) (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))), (sz.lift (by decide) (m.sepC 10 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 26] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 26, 42] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 10 0 [2, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 2, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [14, 2, 26] (by decide))), (sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))), (sz.lift (by decide) (m.sepC 11 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 11 0 [10, 9, 15] (by decide))), (sz.lift (by decide) (m.upC 11 0 [10, 9, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 11 1 [10, 9, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 11 1 [10, 9, 43] (by decide))), (sz.lift (by decide) (m.upC 11 1 [10, 3, 43] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 11 1 [10, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.pinC 12 0 (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [13, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [13, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 8] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [14, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide))), ⟨(sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [8, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [4, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [4, 44] (by decide))), ⟨(sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide))), (sz.lift (by decide) (m.sepC 13 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 5] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 45] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 29, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 29] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 5, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 29, 45] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 14 (by decide))), (sz.lift (by decide) (m.upC 14 0 [15, 12, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 30] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 6, 30] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 30, 46] (by decide))), (sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 30] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 46] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 14 1 [12, 6, 30] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 6, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [12, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))), (sz.lift (by decide) (m.sepC 15 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 15 0 [14, 11, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 0 [14, 7, 31] (by decide))), (sz.lift (by decide) (m.upC 15 0 [13, 11, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 15 0 [13, 7, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 0 [11, 7, 31] (by decide))), (sz.lift (by decide) (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 15 1 [14, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 1 [13, 31, 47] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [11, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [7, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 16 0 [24, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide))), (sz.lift (by decide) (m.sepC 17 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 17 0 [21, 25, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [21, 1, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))), (sz.lift (by decide) (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [21, 25, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [21, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [25, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 18 0 [22, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 18 0 [22, 26, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [22, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [22, 26, 2] (by decide))), (sz.lift (by decide) (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.sepC 22 (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 1 [23, 18, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 23 (by decide))), ⟨(sz.lift (by decide) (m.upC 23 0 [22, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 0 [21, 31, 55] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 23 0 [31, 7, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [22, 21, 31] (by decide))), (sz.lift (by decide) (m.upC 23 1 [22, 31, 7] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 23 1 [21, 31, 7] (by decide))), ⟨(sz.lift (by decide) (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))), (sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 0 [29, 9, 57] (by decide))), (sz.lift (by decide) (m.upC 25 0 [17, 9, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 1 [24, 29, 9] (by decide))), (sz.lift (by decide) (m.upC 25 1 [24, 17, 57] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 25 1 [29, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 26 (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 1 [30, 10, 58] (by decide))), (sz.lift (by decide) (m.upC 26 1 [18, 10, 58] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.sepC 27 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 0 [26, 25, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 31, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 0 [31, 11, 59] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 27 1 [26, 25, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 31, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [31, 11, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [24, 12, 60] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 28 0 [20, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.sepC 29 (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 21] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 61] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 13, 61] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))), (sz.lift (by decide) (m.sepC 30 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 14, 62] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide))), ⟨(sz.lift (by decide) (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 23] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 15] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [30, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [29, 27] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 23] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [29, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [23, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [23, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [15, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 27] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [30, 23] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [29, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [29, 23] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide))), ⟨(sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))), (sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [40, 48, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 1 [36, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 37, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 1] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 41, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [35, 41, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 33 1 [37, 49, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [41, 49, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))), (sz.lift (by decide) (m.sepC 34 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 50] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 38, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [35, 42, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 42, 2] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 50, 2] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 34 1 [38, 50, 2] (by decide))), (sz.lift (by decide) (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 35 (by decide))), ⟨(sz.lift (by decide) (m.upC 35 0 [34, 33, 51] (by decide))), (sz.lift (by decide) (m.upC 35 0 [34, 33, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 35 0 [33, 39, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 0 [39, 43, 51] (by decide))), (sz.lift (by decide) (m.upC 35 0 [39, 43, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 35 0 [39, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))), ⟨(sz.lift (by decide) (m.sepC 37 (by decide))), (sz.lift (by decide) (m.upC 37 0 [36, 33, 45] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 37 0 [36, 33, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 37 1 [36, 45, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))), (sz.lift (by decide) (m.sepC 38 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 38 0 [36, 34, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 0 [36, 34, 54] (by decide))), (sz.lift (by decide) (m.upC 38 0 [34, 54, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 1 [39, 34, 6] (by decide))), (sz.lift (by decide) (m.upC 38 1 [39, 54, 6] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 39 (by decide))), ⟨(sz.lift (by decide) (m.upC 39 0 [38, 35, 55] (by decide))), (sz.lift (by decide) (m.upC 39 0 [38, 55, 7] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 39 0 [37, 35, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 0 [37, 55, 7] (by decide))), (sz.lift (by decide) (m.upC 39 0 [35, 55, 7] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 39 1 [38, 37, 47] (by decide))), (sz.lift (by decide) (m.upC 39 1 [38, 35, 47] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 1 [38, 47, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [37, 47, 7] (by decide))), (sz.lift (by decide) (m.upC 39 1 [35, 47, 7] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))), ⟨(sz.lift (by decide) (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))), (sz.lift (by decide) (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 41 (by decide))), ⟨(sz.lift (by decide) (m.upC 41 0 [40, 45, 9] (by decide))), (sz.lift (by decide) (m.upC 41 0 [40, 33, 9] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 41 0 [40, 57, 9] (by decide))), (sz.lift (by decide) (m.upC 41 0 [45, 33, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 41 1 [45, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.sepC 42 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 42 0 [43, 46, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 0 [40, 34, 10] (by decide))), (sz.lift (by decide) (m.upC 42 0 [34, 58, 10] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.upC 42 1 [43, 34, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 42 1 [46, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 1 [34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.sepC 43 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 43 0 [42, 41, 35] (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 41, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [42, 35, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [42, 35, 11] (by decide))), (sz.lift (by decide) (m.upC 43 0 [41, 35, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 0 [41, 35, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [35, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 47, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [42, 47, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [41, 47, 59] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 47, 11] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 43 1 [47, 35, 59] (by decide))), (sz.lift (by decide) (m.upC 43 1 [47, 59, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide))), (sz.lift (by decide) (m.sepC 45 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 45 0 [41, 37, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 0 [41, 61, 13] (by decide))), (sz.lift (by decide) (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))), ⟨(sz.lift (by decide) (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))), (sz.lift (by decide) (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 45 1 [47, 41, 37] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 41, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 1 [47, 41, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [47, 37, 61] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 37, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 45 1 [47, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))), (sz.lift (by decide) (m.sepC 46 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 46 0 [42, 38, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 0 [42, 62, 14] (by decide))), (sz.lift (by decide) (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 46 1 [47, 42, 38] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 42, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 46 1 [47, 42, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [47, 38, 62] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 38, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 46 1 [47, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [38, 62, 14] (by decide))), (sz.lift (by decide) (m.upC 47 1 [46, 45, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 47 1 [46, 45, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 47 1 [46, 43, 15] (by decide))), (sz.lift (by decide) (m.upC 47 1 [45, 43, 63] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 47 1 [45, 39, 63] (by decide))), (sz.lift (by decide) (m.upC 47 1 [43, 39, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.pinC 48 0 (by decide))), (sz.lift (by decide) (m.pinC 48 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 52] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 52] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [50, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [52, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [52, 16] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [56, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [49, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [50, 52] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [50, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [52, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [52, 16] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [56, 16] (by decide))), (sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 49 (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 57] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 57, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide))), (sz.lift (by decide) (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 57] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 33] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 33] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 57, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))), ⟨(sz.lift (by decide) (m.sepC 50 (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 34] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 18] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 34] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 54] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 54, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 58, 34] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 34, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 51 (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 59] (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 55, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 35] (by decide))), (sz.lift (by decide) (m.upC 51 0 [55, 59, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [50, 59, 35] (by decide))), ⟨(sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))), (sz.lift (by decide) (m.sepC 52 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 52 0 [54, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 0 [48, 60, 36] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 52 0 [48, 60, 20] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 1 [48, 60, 36] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 20] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [49, 37, 21] (by decide))), (sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))), ⟨(sz.lift (by decide) (m.sepC 54 (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 50, 62] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 38] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 50, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 54 0 [55, 62, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [55, 62, 22] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 38, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 1 [50, 62, 38] (by decide))), (sz.lift (by decide) (m.upC 54 1 [50, 38, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 54 1 [62, 38, 22] (by decide))), ⟨(sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))), (sz.lift (by decide) (m.sepC 55 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 55 0 [54, 51, 39] (by decide))), (sz.lift (by decide) (m.upC 55 0 [51, 63, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 56 (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 40] (by decide))), (sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide))), ⟨(sz.lift (by decide) (m.sepC 57 (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 61, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 25] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 49, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [59, 49, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 0 [61, 49, 41] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 41] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 41, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.sepC 58 (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 62, 50] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 42] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 62, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [59, 50, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 50, 26] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 42, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 0 [62, 50, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [62, 50, 26] (by decide))), (sz.lift (by decide) (m.upC 58 0 [50, 42, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 42] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 50, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [62, 50, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 1 [62, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))), (sz.lift (by decide) (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.sepC 59 (by decide))), (sz.lift (by decide) (m.upC 59 0 [58, 57, 27] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.upC 59 1 [58, 57, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 59 1 [58, 51, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.pinC 60 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 60 0 [61, 62] (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [61, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [61, 28] (by decide))), (sz.lift (by decide) (m.upC 60 0 [62, 56] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 0 [62, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [56, 52] (by decide))), (sz.lift (by decide) (m.upC 60 0 [56, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [52, 28] (by decide))), ⟨(sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 62] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide))), (sz.lift (by decide) (m.sepC 61 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 29] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 45, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 53] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 57, 45] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 53, 45] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 45, 29] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 62 (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 54, 46] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 54, 30] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 54] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 58, 46] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 54, 46] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 54, 30] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 62 1 [60, 46, 30] (by decide))), (sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 63 (by decide))), ⟨(sz.lift (by decide) (m.upC 63 0 [62, 55, 31] (by decide))), (sz.lift (by decide) (m.upC 63 0 [61, 55, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 63 0 [59, 55, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [62, 59, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [62, 47, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 63 1 [61, 59, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [61, 47, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [59, 47, 31] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 0 0 0 (by decide))), (sz.lift (by decide) (m.conC 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 0 1 (by decide))), ⟨(sz.lift (by decide) (m.conC 1 (by decide))), (sz.lift (by decide) (m.bitC 0 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 3 (by decide))), (sz.lift (by decide) (m.conC 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 0 0 4 (by decide))), ⟨(sz.lift (by decide) (m.conC 4 (by decide))), (sz.lift (by decide) (m.bitC 1 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 1 0 1 (by decide))), (sz.lift (by decide) (m.bitC 2 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 2 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 2 0 2 (by decide))), (sz.lift (by decide) (m.bitC 3 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 3 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 0 0 (by decide))), (sz.lift (by decide) (m.bitC 5 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 6 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 6 0 1 (by decide))), (sz.lift (by decide) (m.bitC 6 0 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 7 0 0 (by decide))), (sz.lift (by decide) (m.bitC 7 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 7 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 0 3 (by decide))), (sz.lift (by decide) (m.bitC 7 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 9 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 0 1 (by decide))), (sz.lift (by decide) (m.bitC 11 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 11 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 2 (by decide))), (sz.lift (by decide) (m.bitC 11 0 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 11 0 4 (by decide))), (sz.lift (by decide) (m.bitC 12 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 2 (by decide))), (sz.lift (by decide) (m.bitC 12 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 13 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 0 1 (by decide))), (sz.lift (by decide) (m.bitC 14 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 14 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 15 0 0 (by decide))), (sz.lift (by decide) (m.bitC 15 0 2 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 17 0 0 (by decide))), (sz.lift (by decide) (m.bitC 17 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 18 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 0 1 (by decide))), (sz.lift (by decide) (m.bitC 20 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 20 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 0 0 (by decide))), (sz.lift (by decide) (m.bitC 21 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 22 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 0 1 (by decide))), (sz.lift (by decide) (m.bitC 24 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 24 0 2 (by decide))), (sz.lift (by decide) (m.bitC 24 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 25 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 0 1 (by decide))), (sz.lift (by decide) (m.bitC 26 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 26 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 29 0 1 (by decide))), (sz.lift (by decide) (m.bitC 31 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 31 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 3 (by decide))), (sz.lift (by decide) (m.bitC 33 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 35 0 0 (by decide))), (sz.lift (by decide) (m.bitC 35 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 3 (by decide))), (sz.lift (by decide) (m.bitC 36 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 36 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 0 0 (by decide))), (sz.lift (by decide) (m.bitC 37 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 38 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 0 0 (by decide))), (sz.lift (by decide) (m.bitC 40 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 41 0 0 (by decide))), (sz.lift (by decide) (m.bitC 41 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 42 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 0 1 (by decide))), (sz.lift (by decide) (m.bitC 42 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 45 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 0 1 (by decide))), (sz.lift (by decide) (m.bitC 46 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 46 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 0 (by decide))), (sz.lift (by decide) (m.bitC 48 0 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 48 0 2 (by decide))), (sz.lift (by decide) (m.bitC 48 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 49 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 50 0 0 (by decide))), (sz.lift (by decide) (m.bitC 54 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 54 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 0 0 (by decide))), (sz.lift (by decide) (m.bitC 55 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 55 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 0 3 (by decide))), (sz.lift (by decide) (m.bitC 55 0 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 57 0 0 (by decide))), (sz.lift (by decide) (m.bitC 57 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 58 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 58 0 1 (by decide))), (sz.lift (by decide) (m.bitC 59 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 59 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 2 (by decide))), (sz.lift (by decide) (m.bitC 59 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 59 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 0 (by decide))), (sz.lift (by decide) (m.bitC 60 0 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 60 0 2 (by decide))), (sz.lift (by decide) (m.bitC 60 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 61 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 0 1 (by decide))), (sz.lift (by decide) (m.bitC 62 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 0 1 0 (by decide))), ⟨(sz.lift (by decide) (m.conC 6 (by decide))), (sz.lift (by decide) (m.bitC 0 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.conC 7 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 2 (by decide))), (sz.lift (by decide) (m.conC 8 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 0 1 3 (by decide))), (sz.lift (by decide) (m.conC 9 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 4 (by decide))), ⟨(sz.lift (by decide) (m.conC 10 (by decide))), (sz.lift (by decide) (m.bitC 1 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 1 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 1 1 2 (by decide))), (sz.lift (by decide) (m.bitC 1 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 3 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 3 1 2 (by decide))), (sz.lift (by decide) (m.bitC 5 1 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 6 1 0 (by decide))), (sz.lift (by decide) (m.bitC 7 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 7 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 1 2 (by decide))), (sz.lift (by decide) (m.bitC 7 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 9 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 1 1 (by decide))), (sz.lift (by decide) (m.bitC 9 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 10 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 1 1 (by decide))), (sz.lift (by decide) (m.bitC 10 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 11 1 0 (by decide))), (sz.lift (by decide) (m.bitC 11 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 3 (by decide))), (sz.lift (by decide) (m.bitC 11 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 12 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 1 (by decide))), (sz.lift (by decide) (m.bitC 12 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 4 (by decide))), (sz.lift (by decide) (m.bitC 14 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 14 1 1 (by decide))), (sz.lift (by decide) (m.bitC 14 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 14 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 1 4 (by decide))), (sz.lift (by decide) (m.bitC 17 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 17 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 1 0 (by decide))), (sz.lift (by decide) (m.bitC 18 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 18 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 1 0 (by decide))), (sz.lift (by decide) (m.bitC 20 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 20 1 3 (by decide))), (sz.lift (by decide) (m.bitC 21 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 21 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 1 2 (by decide))), (sz.lift (by decide) (m.bitC 22 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 22 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 1 2 (by decide))), (sz.lift (by decide) (m.bitC 22 1 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 23 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 1 0 (by decide))), (sz.lift (by decide) (m.bitC 24 1 2 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 24 1 3 (by decide))), (sz.lift (by decide) (m.bitC 25 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 25 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 1 2 (by decide))), (sz.lift (by decide) (m.bitC 25 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 26 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 1 1 (by decide))), (sz.lift (by decide) (m.bitC 26 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 29 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 30 1 1 (by decide))), (sz.lift (by decide) (m.bitC 31 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 31 1 1 (by decide))), (sz.lift (by decide) (m.bitC 31 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 4 (by decide))), (sz.lift (by decide) (m.bitC 33 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 34 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 34 1 1 (by decide))), (sz.lift (by decide) (m.bitC 34 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 36 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 1 1 (by decide))), (sz.lift (by decide) (m.bitC 36 1 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 36 1 3 (by decide))), (sz.lift (by decide) (m.bitC 37 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 37 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 1 0 (by decide))), (sz.lift (by decide) (m.bitC 38 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 38 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 1 3 (by decide))), (sz.lift (by decide) (m.bitC 38 1 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 40 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 1 1 (by decide))), (sz.lift (by decide) (m.bitC 40 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 40 1 3 (by decide))), (sz.lift (by decide) (m.bitC 41 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 41 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 1 2 (by decide))), (sz.lift (by decide) (m.bitC 42 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 42 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 43 1 2 (by decide))), (sz.lift (by decide) (m.bitC 45 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 45 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 1 2 (by decide))), (sz.lift (by decide) (m.bitC 47 1 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 47 1 1 (by decide))), (sz.lift (by decide) (m.bitC 47 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 47 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 1 4 (by decide))), (sz.lift (by decide) (m.bitC 48 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 2 (by decide))), (sz.lift (by decide) (m.bitC 48 1 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 49 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 51 1 0 (by decide))), (sz.lift (by decide) (m.bitC 51 1 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 53 1 0 (by decide))), (sz.lift (by decide) (m.bitC 53 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 53 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 54 1 0 (by decide))), (sz.lift (by decide) (m.bitC 54 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 57 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 1 1 (by decide))), (sz.lift (by decide) (m.bitC 57 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 58 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 58 1 1 (by decide))), (sz.lift (by decide) (m.bitC 58 1 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 59 1 0 (by decide))), (sz.lift (by decide) (m.bitC 59 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 4 (by decide))), (sz.lift (by decide) (m.bitC 60 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 60 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 2 (by decide))), (sz.lift (by decide) (m.bitC 60 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 1 0 (by decide))), (sz.lift (by decide) (m.bitC 62 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 62 1 2 (by decide))), (sz.lift (by decide) (m.bitC 62 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 62 1 4 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 7 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 7 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 8 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 11 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 11 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 19 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 19 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 21 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 22 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 41 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 52 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 8 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 8 1 (by decide))), (sz.lift (by decide) (m.pairC 7 0 11 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 7 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 16 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 19 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 25 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 7 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 28 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 7 0 37 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 7 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 7 0 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 11 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 11 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 16 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 19 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 19 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 41 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 44 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 59 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 16 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 19 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 22 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 32 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 41 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 19 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 19 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 21 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 26 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 41 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 25 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 19 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 19 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 52 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 19 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 25 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 41 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 59 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 41 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 28 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 41 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 32 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 41 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 47 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 41 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 32 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 52 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 37 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 37 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 41 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 47 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 56 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 44 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 47 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 47 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 47 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 52 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 52 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 56 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 56 1 59 0 (by decide))), ⟨extraU1, (sz.lift (by decide) (m.upC 0 0 [1, 16] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [2, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [8, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 17] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 33] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 17, 33] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 34] (by decide))), ⟨(sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))), (sz.lift (by decide) (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 1 [2, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [1, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [7, 11, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))), ⟨(sz.lift (by decide) (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))), (sz.lift (by decide) (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 4 (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide))), (sz.lift (by decide) (m.upC 5 0 [13, 21, 37] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [1, 13, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [2, 22, 38] (by decide))), (sz.lift (by decide) (m.upC 7 0 [6, 5, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 0 [14, 2, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [14, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 4] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [15, 12, 10] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 46] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 15 1 [11, 7, 31] (by decide))), (sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [21, 25, 1] (by decide))), (sz.lift (by decide) (m.upC 18 0 [26, 2, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 0 [20, 29, 5] (by decide))), (sz.lift (by decide) (m.upC 22 0 [20, 30, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 22 0 [20, 30, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 0 [20, 6, 54] (by decide))), (sz.lift (by decide) (m.upC 22 0 [30, 6, 54] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))), (sz.lift (by decide) (m.sepC 25 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 25 0 [24, 29, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 0 [24, 29, 57] (by decide))), (sz.lift (by decide) (m.upC 25 0 [24, 9, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 25 0 [29, 17, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.upC 26 0 [24, 30, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 26 0 [24, 18, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [24, 10, 58] (by decide))), (sz.lift (by decide) (m.upC 26 0 [18, 10, 58] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [29, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 32 (by decide))), ⟨(sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 33 0 [37, 41, 49] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 49] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 37, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 1 [35, 41, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 41, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 49, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 38, 42] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 50] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 38, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [35, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.upC 37 0 [39, 33, 45] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 1 [33, 45, 5] (by decide))), (sz.lift (by decide) (m.upC 38 0 [36, 54, 6] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 38 1 [36, 34, 54] (by decide))), (sz.lift (by decide) (m.upC 38 1 [36, 34, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 38 1 [34, 46, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 39 1 [37, 35, 47] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))), (sz.lift (by decide) (m.upC 41 1 [45, 33, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 42 0 [40, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 1 [46, 34, 58] (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 41, 59] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 43 0 [42, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 43 0 [41, 59, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [42, 47, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [41, 47, 35] (by decide))), (sz.lift (by decide) (m.upC 43 1 [47, 35, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 45 0 [41, 37, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 0 [37, 61, 13] (by decide))), (sz.lift (by decide) (m.upC 46 0 [42, 38, 62] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [49, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 16] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [50, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [56, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 33] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 59, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [61, 41, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 58 0 [62, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 59 0 [57, 51, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [56, 52] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 30] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 12 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 0 4 (by decide))), (sz.lift (by decide) (m.bitC 20 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 20 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 0 4 (by decide))), (sz.lift (by decide) (m.bitC 24 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 26 0 2 (by decide))), (sz.lift (by decide) (m.bitC 30 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 0 1 (by decide))), (sz.lift (by decide) (m.bitC 34 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 36 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 0 4 (by decide))), (sz.lift (by decide) (m.bitC 39 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 3 (by decide))), (sz.lift (by decide) (m.bitC 62 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 62 0 2 (by decide))), (sz.lift (by decide) (m.bitC 62 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 17 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 1 1 (by decide))), (sz.lift (by decide) (m.bitC 33 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 35 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 1 (by decide))), (sz.lift (by decide) (m.bitC 35 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 35 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 1 1 (by decide))), (sz.lift (by decide) (m.bitC 51 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 59 1 3 (by decide))), (sz.lift (by decide) (m.pairC 4 1 8 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 25 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 32 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 35 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 16 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 26 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 32 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 25 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 37 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 32 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 35 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 32 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 47 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 35 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 59 0 (by decide))), (sz.lift (by decide) (m.pinC 12 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
end Packed33Bank.Shared0


namespace Packed33Bank.L0Data
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def s0 : Replay.Store :=
  C5SharedInput.rootMap (Replay.get Packed33Bank.Shared0.bank) (C5SharedInput.unpackIndex 32 0x0).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def code : Nat :=
  0x0

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem check : Replay.Compact.run s0 2 code 0 1 == pos 20 ||| neg 45 ||| pos 84 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (pos 20 ||| neg 45 ||| pos 84) := by
  have hr := Replay.Compact.run_sound f s0 2 code 0 1 h0
  rw [beq_iff_eq.mp check] at hr
  exact hr

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  C5SharedInput.rootMap_claims (Replay.init (Packed33Bank.Shared0.bankLink m sz extraU0 extraU1)) _

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (pos 20 ||| neg 45 ||| pos 84)) (b20 : f 20 = false) (b45 : f 45 = true) (b84 : f 84 = false) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [40, 91, 168] := by
    by_contra hno
    have : (pos 20 ||| neg 45 ||| pos 84).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 40 : Nat) ||| 2 ^ 91 ||| 2 ^ 168).testBit k = false
      have h40 : (2 ^ 40 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h91 : (2 ^ 91 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h168 : (2 ^ 168 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, h40, h91, h168]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl
  · rw [show 40/2=20 by decide, show 40%2=0 by decide] at ek; simp [b20] at ek
  · rw [show 91/2=45 by decide, show 91%2=1 by decide] at ek; simp [b45] at ek
  · rw [show 168/2=84 by decide, show 168%2=0 by decide] at ek; simp [b84] at ek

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
  have b20 : CertH5.Sinz.extAssign p w 20 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (20 : Nat) = CertH5.slot 19 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (19, true, false) (by decide)).mp ⟨i, (coord (q i) 19 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b45 : CertH5.Sinz.extAssign p w 45 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (45 : Nat) = CertH5.slot 44 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (44, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 44 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b84 : CertH5.Sinz.extAssign p w 84 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (84 : Nat) = CertH5.slot 19 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (19, false, false) (by decide)).mp ⟨i, (coord (q i) 19 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  exact Packed33Bank.L0Data.block (CertH5.Sinz.extAssign p w) result b20 b45 b84


namespace Packed33Bank.L1Data
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def s0 : Replay.Store :=
  C5SharedInput.rootMap (Replay.get Packed33Bank.Shared0.bank) (C5SharedInput.unpackIndex 32 0x39b019b434da0a6c026d871b031b408da086c006dc3f581f5a07ad0dd605d6c07583b5a0dac05ade09ac01ad0f5683ab01ab61aac0aad0156872b032b702560456802b43e581e5b03960d9682cb00cb7c3a581a5a052d04960096c3c581c5a062d0d160516e022c1c2d0616810b020b6002c1fcd07e603e6f0de605e680f343b981b9b02e604e6807307b370766036686b341598059b0e660666813302337e00cc1f4d07a681d306d360b4c034d0ea683530153704a600a6879341c980c9b0d260526809307137831301134109a004c1f8d83e301e34371a0b8c038dc3b181b1a058d04c600c6c3d181d1a068c1a8df05460146872341918091b0446004687c341e180e1b86c302c34061a1d0c0d0d81430243402183c1bc1c180c1a1a0d05060106c3818181a040c080dc00183fea0ff503fa0dfac17e807ea1df40df5fc0be833ea09f500fa0f7ac1de80dea1af5057a017ae1cf40cf5027a823d003d61f740f7503ba0dbaf05ba01ba875d41ae80aeb04ba00ba879d41ce80ceb869d029d404ea1c740c75811d021d400e83f6be0fb407b50dda82ed00ed61db40db502da826d006d70f5a075a81ad43568156b015a0e5a832d012d7822d002d43e6a0f34073586cd02cd406683a6b834d014d4126a01341e35838d018d43468146bf011a0e1a830d40868106b001a0fea83f540fa837ab82f500f543baa0dd405d58275007543da81dabc0da835aa0ad5016a0e6ac19a809aa08d5006a0faae0f5407550daa82d500d561d540d5502aa04aaf8055079541caa06541a5582950095438aa0c540455c10a800aa1f9507ca03cac3728172a03941d95e0d94059504ca806507a560e9406950d4a054ae02941c95064a81250225600941f15078a038aff0d8a058a80c543a281a2b028a048a804543c281c2b818506854142a02141c158305010541028002bc3fc81fca07e50df205f2c07c83bca0de502f204f2e01e41ee5077281b906b960ae402e50e720672f81390239401ca1f640f6581d906d9416ca03641d65c1ac80aca096500b20f32c1cc80cca1a640a65e02641c65063281190219600641fa507d203d2e1ba40ba501d287690369605a409a500d20f52fc1d480d4a1aa505520152c3948194a04a504520052e1f240f25039286c902c9603241d2506920292f04920092878941c480c4b0d120512808943848184b810902094004a1fc40fc581f106f141788078be1dc40dc502e28271007161ec40ec5036286b102b1701620e62833140988118b00620fa283d101d1786d102d14068a1d440d4581510251402883c8b839101914348a0a4402458711031140888108bf801107e141f0a07841b8582e100e143b0a0d840585c1308030a1e8507420342c3508150a02841c85e0c8404850442802107c160f0407050d8282c100c170e820682814141208020b0f020702818106817c1408040a1c0506020202c1008000a1ff907fc03fce1bf80bf901fc877e037e605f819f904fc00fcf0f7c077c81be435f015f3017c0e7c833e013e7047c007c87de41ef00ef30dbc05bc80de075e7e0d78057904bc805e079e60e7806790d3c829e009e70e3c063c811e410f000f30fdc07dc81ee06ee782ee00ee43b720db805b9826e006e43d720eb806b9c3570157202b90e5c065cc0970117200b81f39f079c039c86ce4167006730e9c069c814e412700273878e038e40c721a380a39808e070e418700873c107000721fd907ec03ecc37b017b203d81dd9c1bb00bb209d900ec0f6cc1db00db21ad80ad9ff016c0e6c8336409b011b3006c0fac83d640eb036b382d600d643ab20d5805598256005643cb01cb3c0cb034b20a59012c0e2cc18b008b20859002c0fcce0f9807990dcc82e600e661d980d9902cc04ccf806607a641d3206981a9982a600a6439320c980499c113001321f19078c038cc3630163203181d19e0d180519048c8046078660e1806190d0c050ce02181c19060c81060206600181fe907f403f4fc37d017d203e90ef406f4c0bd013d201e90f740774e06e81ae9057480ba073a60ce804e904740074f0fb407b481da436d016d301b40eb4835a40ad012d3805a079a41cd206681a69829a009a438d018d3e04680869003487ea03ea607a81ba905d480ea076a706d402d4826a403503d530754035486aa02aa780aa072a4195204a808a9802a07ca41e500e5386ca02ca406521d280d29814a024a402503c53f838a018a434520a280229870a030a4085208280029c3f901f9207c90de405e4c07903b920dc805c9e09c801c90f6483b201b261ac80ac9016487320332702640464803243e901e9303a40da482d200d27c3a901a92054904a400a4c3c901c9206490d240524e02481c49062481120212600481f8907c403c4f0dc405c480e243b101b1302c404c4806207a270744034486a24151005130e440644812202227e00881f09078481c206c260b0803090e8483420142704840084878241c100c130d040504808207027830201024101200081ff183fc01fc437e20bf003f1c3be01be205f10cf804f8c03e03de20ef006f1f0d78057880bc439e019e302780478803c43ee01ee381dc06dc416e203701d71835c015c412e002e3c3ce01ce206710d380538c04e038e20c700471c10e000e21fb107d803d8c3760176203b01db1fe0db005b104d8806c07ac60eb006b10d5882ac00ac70e580658812c4116001630f98079881cc06cc782cc00cc43a620d300531824c004c43c620e300631c3460146202310e180618c0860106200301fd1f07e803e886f4417a007a30ee806e88174413a003a387b403b440da21ad00ad180b40734419a009a3c11a001a21f5107a803a8c36a016a203501d51c1aa00aa2095100a80f28c1ca00ca21a500a51f80940714418a204500851801407e441f2207901b91c172007221d9106c802c8c132003221e900e91e06901a91054880a4072460c9004910448802407c470788038886c44162006230e880688814402447c02203c220e1103080d08c142004221c1106080208e081000110ff083f801f861be00be101f00ef0f06f002f08278403c03dc30770037086b802b8701700e708338409c011c300700fb083d801d87f0db005b080d843ac01ac302b004b0805843cc01cc381980698414c202601c6183180118410c000c3c3f401f4207a10dd005d0c07403b420da102d004d0e01a01ea1075081a806a860aa002a10e500650f81280228401421f200f2181c806c84164203201d21c1a400a42092100900f10c1c400c421a200a21e02201c21061081080208600201fc107e003e0e1bc00bc101e087700370605c009c100e00f60fc1d800d821ac105600160c3980198204c104600060e1f400f4103a086d002d0603401d4106a002a0f04a000a0879041c800c830d200520809043880188381100210400821f800f8181e006e0417000703e1d800d8102c08260006061e800e81034086a002a0701400e40832040900110300400f8083c001c0786c002c0406021d000d0181400240402003c0383800180434020a00020187000300408001003ff).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1fa305194b8a61c760c7a9b14c2b4c180e0abb05ab893426453090506c88f0a617620c7b071d82fec6281382984918b14412a5302986008e7241c760c7b05d8836c415220dd10f68821a41b021ffb1ae4c5cec167525c99b0085b5273930bfb0503821a44393085d06e887c625d931f8b061587aac2ed209b905884cb261a52177905bc85fa43ea134c98ff98202c6c9138c9866e8328c2e9e09531d988236c6e93080b0ff949d2619ba2949067e8394c11b61edb040587c2c1b9609cb10a44a5265e6224b110a4cc2c43d913e498f8087c243d513649866e8216c11b60923067e8394a4493080b04ed4f12610b60a5b04058242c13b60adb05198278c1ca53f898f808322416e21ea893c4c200419ba0ba304de836f479123b311b848e0243e020a21047a823ac15d616eb04058242c161609db052d85b6c41113c898ff98382c1016090b042d8236c17b6208984918394c17660a329b84cb82410160dcb04ed8c2c414661ec90b658272c12161f0b052d87b6c12460bb307294b8261996085b046d87b2412460e53185882ecc3f960a330f8585f6a701325f11d7883a6416e209c9066585b2c1016090b04ed82dac14b60a33042a821cc124525f186948325475e20e6904b4827241a820acb05058322a75e334f10405823ac11b608f50b968394a69e30d2906e58b2c271e30801069483374187a0c9b074d8266c1016090b0f858332c1ad61f6b04758356c11b617cb0b858254c61623b310f64827246d621ea905f487c2410aa1f010b998321419e20d629c38c31ec14f60e3b069d83a1c2f0e3aa09bd8c364418f60bb09dd8c264410d12bb18f61821342e4523b1866e8372c2f961fcb04058242c3e16085b046d83a6c2fb625309b58c200416e21f710f80834d4144208f49e58c378c14652cb1864487aa2696317e30729492c62d96090b052d8248a61630d29074c832643d512f3186e58dcc61016085b04914ecc6100217a1063087c02466309230b61828ca5a6308691410824ca4a630c3d04918254c2d86213185d1828ca7c6316cb048582daa6c630add1c908370c5f212a318400836843f421f009e18c7b2c58630b0b0b754d0c63d7e1fb705ff829bc187e09ff05678303c52a2085e93e8c3664129a0a610f9187b246f220a5a96e8c30f410c6095292e8c2b4c75a20a050b5c8d34415ba0bc305c682c0c17f13ad1856e8b34417860b8d0581837e259a30ad31a68ce34449a30b1d04994e346180217c305c687dcc2d4209ad0fda4dd4610161ff30f804ed463fb217d90bb24cd461d060c1e91a8c250c2fb20c7896a8c5fb42ed13551860282dda4aa31ff9060285dda52a3094d18a8c8304558239c11728c392c2e96080b0f858276c12b62c209128c30f478a3080b064d4b14645c20ada9a28c5f8c187924518bd18254a70a30801070585b2c3e020e890b644be4612061f729bc8c242c2d95279186cc82984129a0d3099c8c370c3ee523918b658242c1a952d9184058236a6b230add04818300c1d19299185698208c4a412191858e8d9827d23171d06008d24412c20b6106c082cec4c22173b0ffd821a2692333111920823741c5216e706f3838ec11760bfb04bd821a414321eb09988c2b4c52220869060382aec16ae3911858e8bd8252230b19048c87ac41c520e7b1b08c5cec3df526118569828ec16760e3b0b9d85b9c12ae23a09a08c2b742ffa0bfd0fb94a046180208dd0b738379c1c7608bb0503825ec3e320b2106d848f8615a60bfb0603838ec157617c70b7382d5c2daa08dd058e881826dc30b1d1fd049b8619ea3ae1852d8242c15d532e1842e87c6245c3090b052d4f3866b0208689670c21a417f60c07071d82aec2dce0b57046e8bd863f3a09329bb0c38fc1b220d1e9db0c21fc1b22089e99b0c2b4c3ff6082704f38255c10d208dd0b8c831742daa3e6184d9824ca5cc308270b6a4d98615a60c7b04bd838ec11760bfb052b8379c10d20933062e8237250c3081504994c1862e3a0e3e9030c5dcc12653fa18569831742e3209330b6a8295c1c7617c691d0c2374163a2da1862e824ca6b430add040b8215c157a31a18fa985ff419a53ea1871d8211a5d430e7b0ffd8840413613aa18f5c87ee255430801069487c043d520c21054c834c24943083504064e28610020d29067082b841c613f21855e87ae414f2097d0fdc4ec861d36090b05ed4cc8615a60bfb05038295c68413521871d85b9a4a430cb305a14e4863f3a0dc305c64c48619ba1ff31d108ab025c430cdd06e5883047443080b0bc18ec0264430add0fde839f419a52c2197c08cf026843086904998e0863f122821860a87c62604308011a00834a27f83090b07054bf0610020ba11dc049f061a7608c69de0c38ec14760d8099e0c33741a46178319a04b70615e60a329ae0c33742f0623409ce0c20041a5224c10f808294417420d311b20826643d512ac18ff98382c4583080b04858216c17b62b409260c34a410c23a411b2087aa241830dcb0fe58202c3e16085b0bed8ad065f0233419fc0828ca46830cc3061e4f50610ba086896a0c34a43ede1ea892a0c367411b93941846e821746283171d0434485062f321f9904344b90650820d289b20c2a6412a20d309d20c266417c20b309920c2bec3df60e3b0b9d8295c13ce38419b0082372508308330f544c1061a520aa905194fe0615e61f2297c0c33cc2d86172293c0c30241b013b81843087c025703080106da87cb41b820cf496c0c282c18b53581871d82fea4b030c3d1cc0c7c045303099b18c0c7c2c2e152181863d838ec17f636818674821a24d0309571b008d20255030c01059d87bec1b02084907144d2061cf61ffb04f38a20617620db1046e82c6415d208689b80c2f9410d12701871d828ea7603085b06914ac0618020b3b0f7d838a4125208491280c20241b0139018fd285ee252031ffb1880c36c442030dd104344f80610d20ad106c04d80660020ad29300c300416760b47066383604110a080906224d0063e021ea907058242c2f95300184f982fcc1265) (ReplayFast.packedGroup 6 0x8d305ec8ef042f2d30d5871d85b1c55ca0c930b624dd561a3a095d0566836b256ab0c01056e8a5541ab21759138a824b416922ee494aac2bbc18022d950b8985c7415d20d1d06748fe5419c61f5310b287e5c1c760d3b051d8231c1b0220558fec825127f2b33950b9d888526f2b0a111d3482832772b1f090f644ae5644ca1f2299cac2b74102e3d15055e4b656452a3595856e82b4c3e3a0933052b8255c1c76173b0fa385e5c102e0abd067189f92452b0add0569828f41126171d057487c741a3a0ce904998f4542e760956938ac7b3c2fe209291e7289f042df53d15860082b74167609bb04e38389c10ae35a106c08234c100609830b6287cd43f0a16c0910ac279c53d13c15856e82b4c3ef616c7052b85d5c1c9209c504998380c3ee537e58b89824ca4fcb0c01056e82b4c3e3a0ce904a287f6414fa0d810ba982cec2e2621e58b9d8255c12652ee59572838ec3e8e0ce91e724ab963ef616c7072482b1279cb0c01056e825642eb20c449c72c300415ba0ce310b2838ec147630c506c0838243fb20945046382b1c1a7608bb0fcb836ec19a60c7d0b604859615ba1f470bcb8334c19d20a7d04a24a99611ba32658f8e8bd8244cb0cf316e04f196149a1fd51c544d1961c761ea704c64e1963e121f009432cb38415a53065857a8f0c413913fa58744833c4604137a5864c8322418320a2b07158202c14160ccb06058ecc43d9139a58f5a87c02534b086904e8836c2434b0d2904ed85f6c10161f0b041587f2c3d5230b10fb885da2594b0bd106d84d2962f8e0c270513838ec11760abb05fd825ec17ce28809392c309c2da93b2585ce824ca564b16ed13128c09410460afb04fd837ec64820e3b045d82aec14ae0917062b8a0924c4b082305fd8301c1c760abb0b738385c2f2e0b57046e8a0961b0639c49812c24a41c5217f11cac4bf16722208dc9be2c8f142daa31e9046287d8c3ea523c5856982594108a09330b8987d4a738b0ad306698234c15660e7304994bb1615b60e529b62c24a46c2226809d62c27bc558b176f04928d312458b09db0bdc8202c2d5534c5840f8307c2de627449462cb2641b0130c58600828ec17f62f4586c08224410d12745847783004780a088104248e9143da20b6f0f58831ec1cf60e3b0b9d82fec3df608290bf88a112748b0de10bf787b44720a304506d8831ec1c760bfb1422cdc0473913045872a8241473920e3b0fdd87e445a0a173b04e38c6141cae0b57069d82aec1c0e0c0712824c616490a08690bfd834ec134e2685860082b4c1cba0e0d058e83634131a230504994921618020ad3042e87c641c1a0b1d0683824cc11760ba706c682634460b0a730f50827125a0b1ffb04838941665c208689c82c7da410521efb0b9d839ec1b6217f919a8833bc2fae0bef1ecc87bba780b0e8312fc82dba680b178904144901617620c7b04bd838ec11760bfb05038295c184e360116fc821a417ca178910e44b7e615a616e91bec497e618020add0569833bc2fae0b0f045787dbc17de1fef0bf787bbc69b22bd906b787fe452720ad5072a89ee417f617fb0ffd8301c1c760d3b0b9d82aec2d761f57059d8205c16ae0d8105c0820247f3216ef193c82af478f20b1d06e1824ca64f31fd9059a85b0278f30add056982af41cba0b1d049982a4c3ee520798431830f27f7317a30fd28dee61bda08b293dcc20044d720dd10434837b42e3a16ef052687f547f321f231c5485e0418b6286905064dae62e3a16ee935cc300415a61eb1063d839ec1c76173b051d8249c2e4e1ea7052b85d5c3df60d810404820a42f1208690f8e839742e3a09331b18827d43f6a098c949cc300415a60bb1063d839ec12f60e3b0b9d822ec14760bfb052b87bec184e0d811b0082024105217890434839946fb316d50bf28ef663e3a093295ecc30041c0a0bd106f2836c418f60e7b04bd838ec2e7608bb051d82fec14ae1efb0613836046c0216d50404839944ab134d986008378452b20d6f070282f441b620c7b073d838ec2e760a3b05fd87bec1b020809044889566105239598bc4821a252b30c010ffc8f66450b20d81049d82cec59320d3b0b9d839543e620e070ffd821a42f1232e0942cc2e04152216ef1fccc29343faa1f231ab48296c1b6a090b057585dd27b3309910b77829343faa1f23042d8316c10160a0b0f7582fac4d331ef504064ea665b521f22954cc34a413320a990f544f26610ba08dc964cc28ec16760e3b0b9d831ec520130999920838a241330801066e826ac19360c3d1ae08210c62521f78918cc33742f060922968cc218c1059351984ce82ab24a3308010f64827241d1237e8908cc2cec62d2173b042e898663ff63a19868e821a254330c63046c889a2443326e10f914f066199609c8960cc360414760e3b05dd8238250330a5b048582bac11e93fe98b8e886425fd309fd19644dfa672521f0093f4c300414ae0957071d85cec18f60b3b05d8897a615220d809cf4c5e7410d129e98fce8237263d30ad305f285f9410d20933060382aec16ad2ae9871d8295a65d317b904918f3a65b021eaa9674c7f043e0134e984058282c71d309db041d822cc146520e98fa38231c1c760d3b05fd8295c3f8e214112e448da61bc60e529eb4c272414d20b309ab4c200462421f009cb4c5d342dad29698f8287b1262d30a3b059d838ec2e7616e704ab8e10274d30b3105f58282c1295226984a985ef419b60a0b06cd491a61a5223b10f544a1a614160bea9834c213457623ae1057a4bea6165a082c9bd4c7ffc1be2081d05d2822ca675316c31ae08f6a676420a3296d4c202c10b535a9846d87b6c10161f0b06e58272c6d513ea99798892c46d5330b104e449aa61002094107208272447220b309e54c3374137a09531254cb1443e4538a9857a8a2a615d630a984858296c3e453f299694820025e53093b069d823ea4e530a4904344eca61b620bb106e88eec246531ed106c04f4a610160cca9694c5cb43e0216c91c94c33c411e20d629894c208416f12129863487aa27c53)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xbef0fb7833bc3dde0e6d1afe8c7d252470add0bb6839247446175304e28200c3e713a23860082b7411260b53055e87f64128a0ac10bbe4e08e15a60933044e85c4c15c608ed0fa94df0e15ba1fb5044987ff42ea533c3856982ddc139e08af0ff782fbc3ede0cef07268366414c22cc3046e8e7142e062f4304998247453ea1eee9661c7eb411da1eef0fea8fd0c140a379504b74fd0e4c9a0d6e97a1c2b742e260b9d0fa98392419c609c5040182af25a871f7304e28380c19f21f3894a1c2c7450c931438b768202412513e43860082b7415a6095906ac85d64148a16c50fb18df9258870c6912fa8c80c3f5a16ed04768de0c70053f838ff9882643e01378385268dae24f0723031e948ec0a57070801066e8382c13160d1b0f80836d411ea0a350be683734187a0dd90656838e472020c130490828cc2ea221a49641c20043ffe0e890ba487c041c6a08f505968bc0e3f9a082d05998287276071ec904e4832247f49230386948372c13b61ea9185888994191216e50f6485b2c12160b6b052d8e80e10aa1fa511984c80e2ff20c051074833a479ca2403911e82dda70073fdd15fe4a00e1a520c9b074d8202c12160ccb0be58c0f277fb099b061e4aff651fa1f6f0677822bc3fde35fd858785f5c19ba3afd05418220c139e0bef061e8a60476613afd84e7831842f4217d705bb832bc447a35691c7ec38141add28fd845782c3c2fae377c9fbec326c45820e9a9bbec273c3ede0801066e891f43f2a30b106e585f2c3f96080b048587c2c11d6085b074d85f6c3fde3c7d1cde87b5413aa1f749e3ec33742f060b229a3ec38d415e9247d8ff78c1f270fb0cf1071a8c19260fb0cef06948a6f43d520dcb0be587f2c1016090b0f858216c1d3617db05f78e6f6651a2b9494dec322417de353d04058332c11d61ec906648245410020caf0f7782ddc447a28ad067883814651a088306b782a6c13360a0b0f85838ac12361f5b0b858b2343e01353d864d8276c651a0caf0f7782ddc515a0aeb04858296c447a0e051610835ba447b16d50be38309c1c7608bb1862825ec1761303d8f548c2c46fb93fdd93ee822bc49b937dd864487b224fbb08010694833743daa09d506ea834dc1d1e16df04178366414c21f75047582bac1016090b06e58386c1a961ea906988322469bb1fe90f964937651ba0a6104e74a37610020d29066e8f27419460aa30b51820cc136e174f0f6982cbc1cfe0d991a2e8392c1a96080b048587fcc1b960e1b0b6587aa419120cc90656833c458bb0db50f804d17610020d2913c882cc46d3a080b060d82c6c73da259d0f808c08418160de90ff48282c123608ac92cec3a241b6a0c5106568b90412360a0b05e54da761a520dcb070d87aa41bd21fe904564f27610020d2914368cc743f62087107278283c171e0d9906648fe34763b0ccb1e288ca32663b26ed05418220c6dda328d064d82a6c1336080b050587c2c1c960c1b058d8356c1236089b0fad85c2c10020d290fff88eb419520dd30be985f3c17be09630489836644f220b311cf687c041d120db507288d46273db08010fff87f841c820a41050e830b26ddb0c3311d649bb655da0c331ae64abb610020d2911d6832a42fa617cf1c368366411d60aeb0b758202c12160b0b0ff98386c3e36175b06a58296c3d960b3113c88b9b43e020a4104e48f9b61b2a1f229736c33743ffe0e8906da839443d92099d06ca82ab42e460cfd04894e1b6515a0bde9436c2adc2e6e38a107258352c1016090b064d82bac651a2e8c91d6c20041a5224cd1ae689cb41c5e28ad047582bac1016090b0ff98372c1a962a990f54834c416620c510f8087f842e3a0a2e9456c200415ea0cf51746838d46e5b0db51cc049cb610020d2906cc8d0b410160e4b0fa58332c11d62791059882bd419ea0c21072087c046042170b06f487c2c1992099b1746837c2685b0d290ff98372c3d522bf50400834a44f220b310628837a43e020e41052082bd478620cc89ae6c33742f060c7f06918216c14b6095b04058242c3e161ff306e582bac2e960af5067a838d4554124cd946682fbc651928cd8400834a419360e9b04cd8202c12161f0b07258332c2f96170b154c87aa41a620b3106f4831443e020a4106648273a6c9b0e350f8049936531a0d9912c6898347f1a31511c508392c1a96080b04858326c15d62e8c9fc6c20041a521fb104388332419961ecb040582c2c193616eb1746496361506088317864a6361bae0a0f10c6cc54455ea328c9746c337415ea0cf5051a8aa36136a0c3c9946c337415060883061e4b2361b6a1751060c87dd41d3a0dcd0489832b27e1b0c510f544bc3610020d29066e830f419360e9b04cd8202c12161f0b07258332c2f96170b1c508e7043f620871066449836171e173706cf8c5441bed220d86948326c1d36099b04058242c3e160ccb0be585c2c3d5230b11d988322419912bf5872585d2c10161f0b04ed8256c572925f595aa82bbc61e929f586b68c7d63faa3c65057a889946deb2249047549bd61a9a0e3e9d7ac35441a612af5864d83a6c1336080b048587c2c1c9617cb0b858e70261eb0add05698208c7faa171d057487c741a3a0ce904ae89cd4786a33950b9d8261c3f0e0947041385c5c12ae08d70b6a8350c12661f731e5a8ded412520afb06fd838ec157617e7062b82af4682208d29bdac2b74536a0abd0bf3838ec1c2e179704698208c656a08cd06c14a6d615ba341105018234c2f2e0e3b0fd382d9c6eaa3c14995ac208c2f860d049e5ac300415ba0a050f5c8fb541cf20abd05ec8305c1b020abb065d49cd618020add06ac85d644e2a3ce505a48c3543e8d2535856e8208c11263c35055e87d8c2fce0cd3071d8385c1b052a359fe082f6a646b0e4b0598488d65b520dca9e1ac2b7415a6171304498e0d612660abd04ab85cec102d3fd5856e828f4127a0ce311ea87d4c2e26359491eac30042f2e1f97071d834ec147608c706c08382440a93ed5860082b4c1046171d057487c7412ba093306a18d0441cf2) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x302111d187fca7af720bb145d8298419de094d0600834a45f760b8106c082cec2e761ffb0434831a43d520dcb0be58202c12160e4b074d82cc4651a1fe110c54beee100221bb0f8087fcc1c16170b04058242c3e16085b05ed8266c1466328d1fc0486ee15120d291a5d8202c1c961f4b066582cc43d9208c905348f46a69770c9b1946839b44fa128bb86008f16c15b920bb860087ebc173e324b0b8f49cee46760bef0677825344319233b865782fbc129a0cef17ed8a8c41b421ff306058382c1a16080b05058242c1616085b0455839ac17b61fab113282c143e462f33066e823f41a712fdb86008a96c6ab60d8105c088aac4e9626db040885e94166239db872582d2c10160b0b04ed85dac44ca0854936dc20041a520cdd1155823f451d60a890410834c41c960d4b04058242c1b960a2b05d5829ac2d961ea9058287b2418320d2d0ba24d56e1676173b0ffd821a418d2094d1a1585c0c651a35330fd68a33254b70c01056e8c16c78b7095905ac85d64190216af13c582aba60b70c011e3585c0c53360b8106c082cec6a66173b1946825343f5a1ffb0434831a45199299b8400834a419ba376b047e8a3ac15120821168d834c41c96094b06a582d2c10160a0b048582c2c13b608cb0b6585dac44ca1ec90464821541cd23d1b8636837c25a370d29066e83934144632eb04058372c14560bab05358326c160a0c3d0ba287af473d60a3104a58352c16960a0b048582c2c1196096b0b8d820ec2d96176b0f648232410aa0e690632831b46f5139eb86948abac3e221ea90fc58306414160acb069687b2255d736ab06944cbae1a52178b0725835ac1462085504b487c4251d708010f80834e418160a0b04554ddae100222ab0726831341446296b0f8087fcc10160e4b06b58e1aa52d70d2905448b64c1016178b07258332c1ad608c9042a839a458d53c6b84a68d0aa58d71f110518831444e55386b8400834a43e020c0b07058342c1416090b05858312c1cd617cb05ed87eac44ca0b05042a82d1411120cd10f54825a4146136ab84b4829a410aa3e3104644caae138609229155c34a476560a8916c98202c1c960ccb0598834c411920c51053489cae50a61ea89d95c20041a521f010ff98302c1c160d0b04058282c12160b0b0725835ac1cd60bdb0fd582cc444ca0b05042a82d1412d234929a15c2004180233cb050082e041b020b3b0b9d87fec10d20c6913458862a67970801069489d2c79960889054487c0460421ff307058202c12160e4b06b582f6c1662226504b48215279970d2916c98202c1c961f4b066582cc43d9208c906b6829a41be1274b840088d2c1042334b95fa834c246970801066e87c043fe60c0b07058202c1416090b042d822ac17b60d39113285bf42e45324b850285b5441d217c7071d828ec17f60d4706c0821a4110a0bd90704831124f170a050b6a883a43f8e3ce50522834ec15c60b7b0bc3834243ed21fb890c5c9cb41ada171d068e836fa4d17080115fa82cc43fc21f011e45c7fcc1c16080b04858216c51170bdb15ca4c22e721616d5107485f1c184e0e3b045d82fec12f608691201835dc79ca1f6905d84e42e2ff225f315b94c42e2dda27331d89836025c170c01056e82b4c12b217590f6785bb44e2a086905fd85fec180e0e3b069d82aec15f61f470b73823ec16ae0e290522823741a921f631d924d7ce1b821f0092f9c2b4c2fae08af058787fbc2ede3193067787dbc11ca34f304e7892cc2dda331318a14d3ce169217c505bb82fbc120a377304b74fdce3fe6080b06c54ddce766235fd05ba8fa4a56e70c01171985f5c115e0b0f0ff785dbc63260cef0fb782394496617c506578360414760b3b0f9d838ec2e7608bb0b8387d1c3ff6174704348221418d236b3051c82ddc17de090504b78aacc3f5a08ed12698cb8c3dde0cf105418262446063d290b644dace16ee090511598aace71ca0ce91b9948ace3f5a08ed0f778262458a524b386008273c2dda27330657836027e670dcb0f544bcce13120b449b99c20e418892733851d82cec1c76173b057d87fec6d0209289a99c28ec16763169071d85cec2f2e09571ce24b8ce18020c8105c08974c3e8e08c7071d834ec17f616fb04348c50c2fae08af058787fbc2ede31930677823943ede09cf0be2834743dde0d6d18a94974e41a61f6f0beb822bc161e1fef0bb78c64c19de08e5116985f1459a522d39a698f34e2dda09ce9669c934c69a730d30b774934e3f5a08ed18a987bba61a7171d14a14834e722638930f778e64c2fae08af058787fbc2ede31930472833bc3ede29930be28c54e10023653162989e4c43253653840082a2411121f01181087fcc1d322ba29629cb64c10160ccb16f18a14e179617cb05058242c1cd617ab12c949e4e3fe60e0b04058242c199617cb10a44b64e17560a6b12c9c2c141689399386368a64e762609ce98c9ce3f416ed2193861c87c027d271ff307058202c12160d6b042d85f2c17b630b111328e80a6927088918104924e7f0608009c49c242415c60d1d04a2821a43fb21ffb0b9d8d6827627314305698cc4e15f63241071d82fec14ae326504344e44e3f5a16ed04768273c5dc617d7052687bbc115e1f6f14f182c3c10021fd5057a823ac2dd6080b058587fcc1b961ecb0f8083a245bc609950be2833243ee22bfc96f1c5b243d921f71064c8b50253c7173f065f824fc149a31f49771c23b42fae0a83044187dbc65c70cdd0bb782c3c115e1fef05f7833bc3dde17c517d1830f27ec70c0106a28b10c10d20bfb0bfd87fec180e0e3b069d85cec15760afb0fa385f1c11ce16e7050b85e5c11f60c870f6387d5c1676081705ab85b542ff23e4306c08c50c5b45206384e487dc476052fa394018de8e1d3227a3864d8a00c5747080b0fb88f0624747080b04088c8d25b470ad306f688a8c43460933058e85bba43470add0b898aa8c2eda0e5d07248b50a554708dd17a18234a45470ad306fa8e08c3ec6091d0f598cf0c18620e0514918334c2e060a4d04e7822bc3fde) (ReplayFast.packedGroup 6 0x9531c3b83612695f0de71057822ec3da230af84bd836c2415f16e706f3838ec1176097b06d882ec41ba230c49197c27fc184a3a2e9697c2b6c12160d2b05b58a53a525f0e3b047382272425f0c010548826445189362f86128394a4c5f2d91064d4e8be19ba178304ff831fc2de60e8305318e0a2485f0c011b6289a042e762a810460890125f9f0a5704ab82d5c1c76173b055d831ec16760c0706d88a6dc420139cf8fb6833b4558931cf85e882b4c5e9e0db106ce831ec12f60e3b045d87a9c14ae175706f382e346c020933046e85ab4102a1f7297a7c2b4c17a20db1063d838ec132e0a570bab8364c6c020933040a891da529f0d290fff832943e520ca905cc8841a4c9f0d290fff8267413d20819042a4f13e3f460b849627c33341959344f866e8272c49621f0b067e87b6c1ca53f8f8400834a43f62087105644ee3e13120ac895c7c332c1396080b0f858e63c3db6380e92c7ca8d41465398f866e8326c13b63a0e90c7c2f8c521d3e8f8400834a43f620c7107424ea3e19ba09db05ed8202c121608db074d8254c681e0e529447ca83c1465308f9a9082fea411f0cdd05d1884dc1245370f8bb78389416dd3b0f85698295c2eae33769187cec1c2f3a31689687cd2046b9224f69287c24746cc1390f84a082722521f0cdd0be587f2c12161f0b074d85f6c741f2131061e4a83e19ba095307298318c13c60c3c9a07c318c3fc60c3c9c07c2f8c1ca5280f85698209c12ae31770b6a4bfde168e09c70f8285b1277ef0933060a85b5267ef3ce10be348fde7a8208dc9efbc8f8410d21fe51b708c45a73ef09db14fbcb6a42e4531f792db8276a43ef1f231e74826e25def0d29046d8d6a4101617711f994cbde10160e4b06984f3de14061fc2967bc7b444bd134f78be1824ca49ef0c0106d88a61c2da20d80907bc7f9413a216d516f3836c24eef0953072985e8c796133778fb9824ca46ef0bfb0603838ec157616e705ab8a5de5f8a0ad298bbc2d94126521778fe88b4127cef09571dec4b9de2dd216d49b3bc2f8c14652677873d87fec53492a7784e8821a264ef0c01059d87bec1b0208090414491de3f3a1f729c3bc336c14160c6a983bc3004154208a106fc4bede18020db105d885b4413a22f4499dbc30041b620bb10450823041b0125b78405821aa736f085b0f914a6de1802174d06d882ec43da2089106c049ade18020e29049482e244a0122b7856983864182a0e29057d838ec14ae30b7848e824ca416f0c33055b8393c46320c7f052d888dc12160861071a82bac15e935378f918296c77ae293784858378c5d892137867e830f27c6f0801046d82b6c2db6080b048582c2c5f2d223784008216c14b6095b04058242c3e161ff306e582bac2e962b969bebc28cc76420c3c9debc216c14b6080b04858276c15b6245105194975e13b60bdb04058242c11d60e0b1dab4bb5e10b60a5b04058242c3fe60aeb1dab48b5e19ba299707298254c2fc60863061e8c35e1936099b040587c2c11d6170b1dabcbf0451592b5785bb825347cae0e5f062f8a65c4b2d2557856e85e243d8a0ac506818264a7caf0c251fcb82f7c58ae2597072985d7c3dc617890f624b15e11b60adb04058242c193609db052d8e6f27f2f0a631acb4be5e3fe60dcb06a585bac572f1f0117e08aa6419ea0c2106984d65e532e095292cbc7f1410260e5294cbc236c2db6080b058587fcc193616eb17e08ba32552f3ea1063d4ca5e18020db1063d838ec14760a0706c082e243e313097845c82be2412f0cef130b8d85c462e0b651b308e31a562f3221198bc5b8c6b41231796a38e61a7a2f33610b9d87bec1c520919070c8c45e11ba16d505f382aec144d36178baa8a31a4c2f1fad0b76833b4482e3601052b838ec18f638c6920bcae9c4cce26e706e287c544bce0c250fe28317c52a20be51b9385b54530e2de78613822ec12f525e786af8d0c4178a2987056f825ec17ca08bb139249b9e55ce20e71a184ab9e1a5216f312338839c3eee372706d2891a43d520cc317984839e530e0c7b053d839ec12f60e3b069d85cec11760e870bc387bec184e1eb911238b99c14aa1fc91ce44b99e10520e190b6a4999e164a0bd904048d19c2e761efb1a028980268cf386705694919e186239869c33c261c3f0e082704ab87ae410f216d5060a87acc12652ba78f528355418aa0a6505b28a54415a628271b938a61c18f60a7b071d834ec1d0e1ea70bf38295c2eae1787067387ae412660c5d14e382274179230289f93c307c184a0b6e9b93c20041a52343106fb87ddc2de60c2505318254c11b60cdb04058282c3fe60dcb05d5829ac18d61f010f5485bc41b0a170504728204c18720d890fa24a09e17220c9104fb8d0c41bee1f77052687f542de60c2505318d5a412a60db50b6d8b0c42ee929c79b63820a43df6173b073d8e31a6d8f0add050c8e61c530e0a7b069d8339c113a23511b1882af2718f29871cc34a31e19aa3601052b8355c1c7608bb057d82e1c1b0e09290f5c8891a7a8f0919046e4b51e15a629870648831ec14f60e3b069d83a1c14ae17870f5c8d80414f21eb31b304891e630e0c009e23c295c16ae0e3b055d82bec180e086905f882d7412512f87851985b0c3ef12787856e82b4c10460e33057485c743f720a7912c3c25f41a85398794a882dda530f0c9105d84c61e11820cc10fdc4fa1e15a60bfb0bfd838ec1a7617c70b7382f1c2daa08dd0bb982852490f090504b74e21e14760b3b071d85cec18f61ffb05d883a4410d13b07856982cec62d2173b05ce87fec12ae3bd904344e41e6b8209229483ccd4462a13107848282dda420f0d290452830fc2de608549303c5e4c7ec6308b06028e01c5c1609cf188583002480f088506224e01e16920d990ff78efea400f0801069487fcc1b9627fb9f8687c0277f7176f0be287dbc161e17d7045789cec2e2a08e50572833947af60a610677830041a520caf04a682fbc4ef60b810bf08360416620b3b072585cec10161ffb06e5884a410d1277b90dd820043e02)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x56e10bff8303c12660c0506b9837e466a23430ab70c2b7415a60cd30fa985ff413460e7305c95cb8615ba0ad337b09c384c9c2173b19b087a8c13461f530bff5938618020b3b0f7d838a412520b8913c05c386183e0add05699ad84fec31ea304d187d4adec30857062b85cec157609e706fd8237412320e28b5b0c300415ba0ad319b085cec2ef61efb054383a5c10ae2b170714824a4171209190bc482864161208dd066085b9c3dce0e3b069d83a1c108e0a570bc3824cc18f21eb9293087d4c11a6087d0b715498615a60d130539822e41bf15c6185c987d4ad8c30c01046082c241c3a1790b230c33a412514461a3908335414aa0d553030837fc3e4a0d2eb030c2b4cb1420e6f0f978227c137e17ff049282c9499426ea104d483a4417620c7b053d825ec1c760d3b045d83a1c2e4e1ea70bf38265c14ae178706f38a9943eda322904fa839743e3a68a11ac88364add4346a10fe48b264b2022e291ce451a866902173b059d85dec3df65f210600836c4530e0d8105848228418514ca186768d2042e760b3b068e8943cb20158a18f928273ad1430add0569824cc3f3a3b0f06e185f0c7e415f21863d825ec1c7608bb05fd8379c47ed4721856e82b4cea426a210f518268c2e5e17ff0bf985bb469026d218fa985cec10ad7521856e87cf4117a0dff069785fcc2dda34810b9d82cec3df60e2904948cedc19d20c7b04bd838ec11760bfb06f38f51c10d16a218569955049e8247c10617826fc1a7e17f33a6089a04763e36c50b9d87fc43df608571287838a41b620a19043482fec1c7616e7046e93f06123a0a2d0499839cc3ea547c1b2e085fcc6c021f2f04bf8295c12ae0ced071d85cec6d8a0c7b057d82cecab8333b7071459706dd821f2f044f825fc19da26811b6285cec19d20b3b0f7d8bafca2016ec1ba6089a042e760b3b0f7d98b041b9e0b1f1b62838a43fe2250f19db58b06f9822ebf04e75f306c9820ce91b62834741c5d74c1847685bb41c5d64c1b7a0838bc11da250f1a528b43c1b6216d5068c821a47d0e091d18f45bd062dda5100a7a0c2b74127a173d073782ebc3d9e17f3067689a046d8a173b0ff887bec4a1e26250714836c4ea830a1904345550618020add0f6699004d4820c8104c0824f42e7a0e6f0f6785fcc2dda26811b6285cec19d2177b05848f45c564a2e0ab520c273c15ba7041071e82cf4137e17f30b7689a04694a36c50b9d85b543df60e29070c833a44c4a0868b820dae04113e17f30b7689a04694a36c50b9d85b5416761efb07148cedc1c322180b5c0c3004d3023601052b8255c16ae0e3b0b9d82aec18f60b3b0603836c41762298707488f802d3036a81074882ec418f60a7b071d834ec1d0e0a570bc382c5c3e3a0ad32c40824cc3d722786b540c3004a20216ed2b809c2041b620bb114c383644c90216d511af85f1ac9030d1904348a4bc17f5588185698b87c50c23e9eb840c2b4c18f6097b071d822ec17f60a5706138efdc10d15701856e82b4c10460e3338808b264b2020c7b071d82fec2e4e1ea70f8b821a413ea20f7042e837441b1a3cf704c65640618020db114c388ca2e2030df53d00544064d0236c51e8b85cec10d238870f7d82fec1c526601871d831ec676d7a018569821fc76c20bb117e7831ec12f60e3b045d82fec184e08690b6a95006182a24d0b200c5d5418aa237f073782b3c187e0bff04ff87edc14de1f2f044f826fc16ca0d6519a882b4c7efe0bb1063d829ec1c760d3b05fd8295c19ce0869049987ba418ba089d187f8a3fc10be302906e882e24652e0b81104b4a3fe1af2341e987fc7fe4683e085e9fbfc36447ebd2f7f93408db146cc2173b14c385dec1611237f955f85db44d023b1f118785cec2ef61efb063385d9c70fe2a7f061782b344f7d2a7f86008db145d7e08e905408347c14ca0b089c3fc300419020aaf0f678359414ca0b091b6249efe18020ad3175f8373c16ca0d6504998d98416260b9d06d88a61c175a08a106c04bafe6d8a0e290474894fc676d2abf86008a4fc2dda26811a528ec7c6d8a173b047485dec19f61efb042b838a44a7e0db105d882864114208c106a48df141611253f8569826cc6cc1293f86e7830bc3d9e0b6506b282b4c787e0d79170f8c27c5f3e09329e1fc300415ba0ad3106f828bc1b220bb1063d829ec1cf60e3b069d85cec14760bfb074387a9c2fce0a570bab85e1c10ae08690f5c824cc18ba302906e88d8c4157a235104a18360418f216a1053e82df4171a0a730ba94837e1bea3f5f844e8239c19ce0e3b069d82fec14f6310091afc38ec14760bfb1f004d57e14120ced1b624e57e13b60bdb04058242c11d60e0b1d98833d24cbf0cdd10fb87c8c1b7a2251042d4f17e70de1722962fc337419460aa305ff8294c2de624a8902fc5bcc77ae1f2297cfc2f44683e1f9d06d88ca7c11ba0c7b06b282bb41c7639c9049387a9c2eae36311c684fa7e41ee16d5111e8309c2da208bb18574ca7e594a0c7b071d83a1c108e16b905e885f0c13f1309f8b7389c0443dd3f1f8b7187d4a5e3f24f7063d8d6044add3b1f852b82d5c1c760abb063d85b9c180e2880928fc337465de0cdd064187c0c18793e1f9fc78283a5c3f0a5704ab82d5c1c76173b055d831ec16760c0717db4d07e18020add056982f441b620c7b04bd838ec117608470b9387a9c14ae175706138d80459dd35ef84008d6a43d922ef704788e19243df16e706f3838ec11760bfb04bd8beda55df37b1050f4cbbe12a60e5306318d14259df09331c7785f5442dd38ef8569824cc3f3a08150be1885bc761e16d506fc8d8c45cde31cf04fa833142dd2302892b7c2b4c3e3a09b3107b821a242df1f9d0be1836325cdf0c01056e8356416b216af05e8836c4552e1ef89637c39ec4cee099105d84e1be19ba33af05198276c17b6080b04858236c1d36213707294cebe19ba1f4305d9830f44c5e0e5292d7c26ac13b60a330b6187b943ef13eaf846e8babe123a2f609b57c326c13b6288e9d57c20041a521fb1063883612795f) (ReplayFast.packedGroup 6 0x288aba94c5d34695e08dcb294c7fcce7920e0abc94c384c15bd5929866e87b34dde245c939149d8a444ca1f23110c8216c136a2250bb14c337413b60bdb04058242c11d60e9b1546833d2e453080122148899413b60bdb04058242c11d60e0b057a92f2419e94429840087c8c443238a9042d824d410161ff3162e500a610020cdd0b7987c8c443238a9042d8202c3fe60c9b04da830f497930935162e5cf261016090b042d82f6ccb917dc9847582bac1016090b04ed8296ccb9322650b915172694927d490737837fc2ffe0c0f37648899417b6090b070599b22dd931f23042d8202c3fe666c99d9887cbc19da5ac98ba69ab26690236c50b9d87fc416761efb128795702b99308012c64829d42f8216b50f8087bd42f02080cac64c20041a521775062087c041b8209c105e087cb44c9e7889054e85fd417ea1ea91c8082ee411660dd9055c82a1411f20b150bb45f52619ba16f324a49952419fa24a90729595262e464549852d8242c15b634b0b4a4cf12478bd4949a6989f924ac915149861e8e1bc53ee0c9abf24c7c8c526e0a5ab724c34a43ffe0b69060e55926146639b704058e63c12a62c511fc052926132a0d95048a87c54f5e2668905bb8200419ba1f23042d8316c14b6080b05058242c1b961eeb0ff58386c19360c2b05f585c6c1b360aeb0666972242f020c410fc0821042eea09b5061e85ef417461f931cc78273c19da6989045685d342e1279899a408d8441c516989869487ffc1d3a1ea90bb487fb4101a0b0d0f7a5ba262eea36f505195da26187a3a99064d59a261cde0dff0bff8303c3e5e0ced0ba6890bc6abe0adf05e28357ab91353090737837fc2ffe0c0f0f97833b4fe117889840085c8c10b6080b0ff985fac3e0209c104465fc2610020c010f918216c10161ff30f8087b042e9a36c5108c89e029613174d048e8d07aa61308010694833743ffe0c251cdb8202c3fe60dcb0515832ac13561eeb0bf587fac1c361f1b064d82e6c13b61f01066685f041b8209c105e085dd4dbe21723047c8316c14b60ab905058242c1196172b0b8d820ec15b609f131f885b6497e2083504de85bd410a6088d3bf8828cc3fda17b31764830643d5177f1869487ffc2da608b3040e8ae041652099ca5f8c3374187a53f18bf1837f2c7e37df106ec887dafbe30cdd05de887dadbe30cdd2af8833f4195955f1866e830f4137a1f23062d8296c1416090b041d82b6c10a60bb31bdc828cadde30c3114a8951c4b5e250f12378c273cf5e30a25060f56bc61a5216f306ca87e5444ca1f2f04ed82f6c2fb6395f05308202c12161f0b2b388392c19960e0b0fe58f5a4554150f1b73887cbc81e3527104308e6dc10160dcb154c8337419367571057a82bac2dd6090b05858296c2db6172307298254c17660cfd1cc75d5c610020cdd1e5483904187a0b3106a585d2c12161f0b05758256c19ea0afd0b915b9c61b320a612938959c64d520af5047582bac1016090b1a168352c74815271911b87c8ac4e308db056d8202c121609db052d9d1c6e3221722aa38c2b7419da0d1d25d8832f42ffe1f9f0b799bec410d21fe5286885e24d7616fb185fd87fec1c76173b057d824a418122a8135d8dc34419bd4bb1b658832bcbb6264e10b9d8279c79315db1860082b4c10d2273305fd85fec3ff60c07071d834ec2e760abb057d85b9c188e0b570714824a411ba0c09048e8360490620aa1045098ac41266081506b98c1dac5630add05698310c1c861ef8b658c300415ba0ad33fa8828241812753130a8821a417f617fb0ffd8301c1c760d3b0b9d82aec15f609a7059d82d5c1c524831040a832bc1b0208a10b5082574123a093306218290c2f194d319d4c8276aea630c01056e900c410d20bfb0bfd87fec100e0c07071d834ec2e7608bb055d82bec2f8e0c47059d8361c16ae0e290b6a920c4f8620d5905ac85be4151a0af8be18c300415ba0ad306c08c1dc154208a1062182be42d720b651a7b520c6686216af0b798aa049ba14031ace88d0c42d5e16f3327085cec120e6dd1071482bec1c760d470b638265c3e0a75d1062e85e744aae4dd0b6e8c5e249ba370d1054f5d74618020e290f8c82bec2fa23bc0ace8d1344c9c2173b05238229c1b4e0957046b9564418020add0569821741c3a091d2868827d41266178905c4828643f1217c306c085e343ee6093b04818364c1a760d96a268c39bc2de650d10bc4826bce1a32c5712cb543461c521efb0b9d885dafea30c01056e824a415f616fb0f7d838ec1a76173b051d82fec140e08470b9387a9c3f4e0b670bf38265c14ae175704b38209c10d261513f288356416b216af0fe882be2c2a322b70ff285e7afca30c01056985b5413660e1d04ae95644126609f525c88d0c42de658510fc48e084191a17d10bd6836043dc60e9305c082a7c7c6e1fc507295614618020add0b668b15c4b2e0a9f0bc48b414151a17d10fb9836043dc60a93042982af41b461735071652e4615ba1fd110bb85f0c6642178d06fc85e243ee60b0306c95564615ba0ad306218390c2f3e1fd104fc526462dda0c1eb8c8c2b0c66815191b270821a417f60c07071d82aec2dce0b57384882372cd230c01056e9424417aa17d50b5f838f4167a09bf0f928cd842e761efb07148989410d20919050c8237468ca16e6b448c7fac1c362c4eb848d3f0415a55091a048982463e4a0c1ea048d3044195e0c1f06009704466c2173b059d85dec3df60b970714824a4f22264e10604821a41b022a8105fd831241c7616e7046e828b4adc1791186009044410d226b71e8b82c2411825410a088c2b4c17f60e3b0fdd85f1c11ce16e7046e9084447c216d5044e82acc3ea61ead046295b8284230a65363095042b8230add3fb082b4a9823179737b08f382a8230add05698315416ca0a65397089ccc10d20bfb0bfd87fec180e0e3b069d85cec15760afb047385b9c2f2e0c4706cb82d5c1c520929046e9d784113a4de13fb08a5da9bc317ff14bb5d78618020ad30604828b41b022a810550822841892)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1ff10ba690814161e0d6f067787dbc730d6d05a48287c74aa09750598d082b72aa0b0ad33002824cc3fe20a5722f4824a2920b0ad30bf8824a415f616fb071d834ec1a8e0a5704638221412661f6307225e81618020d81179483522940b0ad3071482bec1c7654b8a102c337417ba20b70bfb5b01615ba0a3d320287c74f7f1640585699e8e412e664b90b6a5a0161c166529048582b0cb9d16005856e82b4c12667bf9052b8255c147a0e3b0b9d8325c662d7bf9860082b4c12660a57072b8255c1c760d3b0b9d82bec1b2e0b3b1540977a41c527de905c95e7e63ffe0ce9049482bec2df61efb071d834ec2e760e87052b85e1c162e08270b6a9b3e41d2a0def3e5c87e343ede1fef0457973e285f31f232fdc83032b9f30cef333c5b3e6115e46792fbc95662a9f30ad3040a837941266088505598391291f30add05698208c14f21fb90f598961abef37cb90fc698de43ff208052ddc837d415a61f1d0499820543d727c79050f58de6daf216df0b9f832fcb0f16d79962f999e41a5208a50b52820fc15a61f1d0b8e824cc2fca0815125482d7c3d720953072987f8cf8f2265f048f599e6161e72e8a33cc7ffc159e0c3f05ff85bfc3d7e7cb90fc6991e4e5d17c79856e8208c3e3a0ae937dc8961c3f716479856987fe4f772085eac3cc2b4c3e3a0d1d0499824fc1b66205ea03cc7c8c101a5fb994348316adf730ad30f8e82ba412660a79040a87ae2f77308151dec56ee615a61f1d0b8e824cc102a099eb1dcc254c1ca60c63321c576e61a5208a5055282f7c14be0a631e57516e615a60bfb0603838ec157616e705ab823743f3a3e60bf5cc5ba4bd7364b90b6a9f2e4c8c176b9b4a4947a2ad730ad30b74833a41a3a1f1d0b6a9a8e42dc60933041c85f94480d7cb9856982bec64820e3b0bb9952e614ae3bd8b25cc209c2e761efb3230562e6180216e919b0930442e76177b0f7d98ce41252623904409464416115739867483474125216fb06fd834ec15760a97062b8fc7ac6730c01056e82b4c16761efb074b8215cbbd20d81049487d4c147a16b332cc524e6ac72173b0f7d993841c520e190b6a87f1c1a760ce7044e558e615a6082704ab8efdaf4736b193230568e65f82347cb51cc5bec1a7617870574829e2c4730929042287d4c2f2e0e3b261cc28ec17f626b70434590e63dc670190bf793762b0730c010be387f1c104e0e3b069d85cec14760bfb054b87bec10ae0929071487d4ccb320d8105c4821a42fe21ff10b7158f661c520afb071d8351c2d8e2968a6ecd216412aa081f3cec59766125260d907145e766dc3209ef060082b743ffe5ad906ac85d642f5e17f31b00839bc1cae0813069d826bc3d8e16c4ad6cc337481b255990bf98d80414ae095705ab838ec2e760abb057d8301c12520e29306c92364b4320adea46cc204c2fc6679928f4583668c322a80a06cc7ffcf2b20def066e85fcc6c020ced0fae87edc12fe768904008337419fa1efd31cc85c8cfb9217750f80888dc3faa1ec1060789fa410fd79598bc98204c2fc61fff28f4837bc6c021f5d052b8395c12ae0e3b069d85cec18f61ec7059d85dbc7e4e17d7362c8271464ee64590b9c8a41c1add6c598600821242f123c4706c059166180209c5193b832841b620b76a42cc207cbf3209ef0fff837bc2dda72e8afccc27bc195e5b99066e9ee64ed1167998bb78ac047e4d7b998bf18307ab7331793370c9e864f33173998b9d82cec676d639984008337419fa1efd3ee485dd418820cf4aaccc7ffc1bdd65998604820242dc57999860083374f2321f7d067e87bf4bbd217233ee485cec1cf61ffb041382b9cba326b190494838a4a932429906c0821241c6e7498a14cc2e0417e208690bc4838dc446d749997e0833d2a9330c010fff942641b020bf13b8c821a42f121f5ea84cc300411420b890424821a411ee1f690b585dc66d4320bf104348cd842f121f4d047b5ac6615ba0afb06fd838ec157617e7062b9d7a2ba330add051d832ec1c760abb0bcb8305cebd17919866e830f419360a9b04058282c10b61f5b0b9182ecc12256e19866e85c2cca521f0b067e8eff28c331789260c5e86619ba5a1987099da22d4330ad30494838a418120bf10434838642daa6c1984d98227298330bf104345d0661ca20a5104e15906610020861067a82bd43e1a0e4107185c0661b8a1f25049282c94dfd251e9060f5bfa619ba0cfd0b918216c14b6080b04858276c15b679290ff18278c12a63e29062f5f7a618920d80aef4c2b74102e08573af4c2af411a6087d0fa9517a61c760afabcf4c29841b320cc8b4f4cec7c695e2976b8f4c26d4195951e9be7485b4ca5d141e9a5749f3a446d208db056d8202c12160e1b052d85c8c3f660bb3045652ba68a921f22b974c23bcc5d152e9a8a483372c5d317d705779b3a2f9d34d312b24573a617b60a32b674c3374ad520b830bc187e0c10861faf0f7f87b7413ba09d304ff8348c2de6085b062d8296c12b6080b05058242c3e161ff304258372c3e5609ab05f582d6c2d960aeb056d85d2cf0d20c251b1788cbc12a65a6924b482ad419e9496984008ecc45f8243a9049785fdc14ea17c1067687c04d59217810fa682034177d5a69b1348bf04d35217f7258482e7ac4d30af5067a911a42fee174d06da8fca4125e0ced3564511a680d20800bc34c200412be4ba9057a833d4156a6fa92034caa64446e0e4105985bea6100217f70ba69d6a44b2e6ba90610838842ef16ba9859c8cb2297532fc10bfb9b6a4156a43a9840085dd418827888b6d4c5d34d35275a985cf8d07c12ca3e9f06f28965c11bd69a9840097aa42eea0c410f808270417821778af54c20042f8232c912cb82ce2ad535929060f85bccb5517aa986e0832b2b5533c8b0f918216c18b60a5b04058282c12160c9b05cd8276c1b360aeb056d900a43dde0801066e91ca42eea0e35051a87c04187a0bc129f887d0c19fa0a330bd18214a8e530801066e829d42f821f0104208aa34c65308630bde50ca65f8208610705888dc1216) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5ab586b085d841b014ab5866e8394c12a617e3103c50ad615ba0ad3044985c4c996b0abd05b1824caa96b0af11dc7592d619e21f00a25ac366454621ec8ac5ad304466c2173b059d85dec3df60b970494838a4a3224235060082b4cb17245350fc489adc2f12091905848237411821ee7069d8371cca6a0e330b599d41417256535b5b085d928a6b45b904345e4d6fbaa1f8d19b085cec16761efb05a38271c12520e2939ea85bcca46a72353270821a417f60e3b0be3916e42da97235a81a988d2a46b094d27ea588d6b86a42358b6a8f45c67ed5c35975f9a314129a17f7040785bdc2dae0c7704bb916e410d265d923f2540d6180a4fd52fea8bafc16ed5fd58b6a8d29416ed4fd5862a8386410d20bfb11f0838ec18f633b725eac293413ed73d585268253410fe5be506075f756183e5dd58b799be54115e0a6d3b2a9b95410020cdd276a87b5413aa177505758242c14b61f23060296b242ded4ed5869492354114a16a5041f92b54180a5ac9067b52b561c3a78d5043482fec3ff60e3b0b9d82bec12520c09154082d7c49522596bc6ad1d9418aa24a92db25235615a661550504824a415f61efb071d85cec17f608470b9387a9c132e0a570bab8cd8410d20ded070e8247412ba476504fa824cc456e0a650ba6820041a524b9112a89cba481ca08710538907a2c2ab7e5539629cba2fcab5ac91aa857956495263b8b72ac3a543ede5cf8bb2ac33743fba0ca3055187f4c106609b70ba78377417a60853046d82b6c2db6080b048582c2c3fe60dcb0bcd8352c14b616eb282a96b24101d505586028e7047c6e1723320c8270adf2b0801066e82c3cad2a1fdd041e8328c154616a30419826dc1cfe6f4504298236c19b616db04058282c16161ff3050d85bac9d2a080f2df287efc3faa082d0bba82bd42f821f810f8053a56180a5a391f1b55a56fdca08af37f287fe4100a0c05044a833bcd18a689506fb82c7c1b3e174d164c8bc7c683d549584a98394c4a3e1fa32c4ac378c7b516895bc2296452912b0a6304a98236c19b616db04058282c16161ff305d5829ac19360c6b05c585bac170a0d850b829545410022e8d0409821043e020dc105e087d12aa2b08010700824041cc22e8cac8accd842e760b3b0bbd87bec12520e2906b899854f42a16d7041b97f94186d6615a61c9980416ed7a1584008337416120b81300a8298c12a608db066d85b6c10160a0b058587fcc2e560c6b0b7587c04170a09d905de836d42ee96015870f82ddc193e5fe5978f8bdfadfcb63e5346298ba42e7e3537049f51f964d6e088515ab56f963e9a33613cc48db1443227398b1f2c24dc2dbe083f3ba282f7c45ae0cf70ba68cd84f31236c50b9d835c416761efb2edc8cedc5c524c38bf72c3a54184a1fc5045798b9414be0b5f158085cec3ff6082705738cd8485ca0868b172c33bcd9c942e585f285b541a9a7b64b672da314e5d14ce58fe285dbae9cb16f3060f553961802086905fd85fec1c760d3b06bd823ec1612088106a45039619ba1f8304ff85fdc177e171f0b798284485f14765848e924e2f6cb6c19056956d961ca6259704a987b8c2fc60b5f132f85e24123e0a6531ec5359613520c692d62833cc15e616f3054a836542f2a1f95336295664183e7eb9376292f14c0ca6c652332826dcf54946658400834a4f54a0ce1057085aa4146609db04058392c12623968b632c2004160217010ba78c1043e1e09db05ed8202c1216086b074d95692c0cb17f1049482bec2df61efb06fd9ba941c760d3b0b9d82aec10f60e8706a385c9c3d4e0a570f838231c162e0a9704138315cb04955a5866e82b747d1e3aaf06d1836f4187a1f7d055e9ba9412520bf104749b012dd4b0afb06fd838ec15760a57062b91f12f54b0ce9049482bec2df61efb06fd838ec1a76173b055d821ec1d0e0d470b9387a9c14ae1f07046382c5c152e0827062b91f141b4658250ff783474cc4a412505b79ec948e4b1f6f11325ec9610020cdd04ed82f6c1016090b04758382cea4a1ed504ea971142ee97525840087bbc10da1ef112eb87c0416ee0db50fa685dd43faa16eea092c200419ba0a59072c836bc3d5e56c504c25989610020cdd2912829641b5e1eaf2b6282e12a44b0801066e9d0943daa09d50b6f97114dd1174258fb7828cc3dde086d12eb9e112b04b0c0105698208c1cca1f63067185b541266171d2a7c94e141a861eb9044095ae28f8b0ad33a8285ba4d68a3bd8a5e2c337417ba17dd0bc1830cc156e0e4f06918216c12b6080b0f8587fcc2e9669c4ace2cbf0475e969c58ba6835342fee0bbf17e082cc41a621fe110035bb162fce0e3b057d99182ad8b31f7051959b16f58a5598a362c7d8c12657ac58b749c312b58b16e932625ab161afa4ac5863e8334ae58b08010694821c41c9e0acf0400834a414e21f0f0612907a2c98b4c453da2956641a3a68c58536821b412fd70c58fc697ae2a18b0a3319d48e7da818b0cdd065182a8c18a56f4585ff825b41cfd7745861f825b417bd674584ff825b418fd7b45a1a295662b68b09f50bc65ad1615a61efb358c85cec12e62e60a1a2c300415a65eb93b228220417e20929057d87bec1bf60e3b0b9d82aec10f617270f538295c104e0c570b6a94e1477b1764585699b014bd0a1f1d35225e91610da0dbead22c282c18956a458569824ccaa0a0957248285cec55017c458436837dab88b086d049f5b11610da0b8ea622de7e4ab325845060291116bd7278458ba682ddab08b0c0138c28220417e20929057d87bec1bf60e3b0b9d82aec10f617270f538295c104e0c570b6a9f2e4d30a5385856e82b4cc80a0d130bb982dcc102a08d30b8e87ff413ea174d041885e32d30b3bd90569526163ec60944b8c2c2b4cbd721f8d36029a214bd0b0e3332028344cb07257390b6a85fc42fca0815049482bec2df60e3b069d83a1c1a8e1f070bc38231c162e1eb9044282ba42e3a48f91b995a216940a08af0beb87fbc18026d051540821242e760d810413828ec2daa0e3b06f282bec1252) (ReplayFast.packedGroup 6 0x3b31326683184183e1ff306058382c2e16784506928202c1416090b0f858bf3c17a2176f0bc5837ac187609eb05ed8266c1b621ef5063d838ec124e17270f53827d442de09330699828ccb63a0c3d041a9a232b63b0c010fbe8284c3e860c73064e87c74ea52098d1ce485db42d421fb4aa8ec2b4ccc3a454d060f9e1142fe62fcf05e8918b4b2020c7b071d85c9c3d4e09f510b78bc7c1265661d866e8273cf03a4fed060f92034ac5a1eef0fea85dd4136a0c3d064d83a6c1016090b046d82f6c4eed781d841a93fb410020c1f2406958b42eea1eef0be093534dfdb08413aa653fb62f264d6cbbf6d07b42d7a0835057a823ac2dd67b4d040582c2c183e1ff306e587b2c2fe652ed0f64827248f1a6d8d0f7782dbc11da172505718d6842e7678452bda507b6b9da08eb0b759ed3410160b0b060f87fcc1b961ecb0bf994bb495db1ec922c682722a5db09cf0f92935b48c5a55f4ae76c200419ba0af5067a830d4136a372d061e5e3b6161e0801339682684dcda466d041a85dd42f8208010b8787dbc3fae08ef04f79ba3479160b771d9887c0418b217810420925b4eada16f33f36935b6f08a4460bab6c7c8c10b60c5b04058282c3dd60beb2e66525b6490e31931fbe8b884945a7e6d854a88b1444c96e6d84758202c13b61f6f11328a2a28cdb1f6f37468f22c76620b770b8787f5c11de09ef040f85fbc195e0aef04e783164bb5a4aad23d6990e475320801066e87fac1c360c9b061e826d42eea1fd5061a83334f552754ca3d6cc64c490e3f7d0f918216c18b6080b0505826ac3d5649ccaed6c200419ba08f30b7988994183e0ddb05ed85bb43e4a0a0b04858246c10360e9b061e87df4136a17750fea830d43dde0ccd3aa6991d41b824474a556c2004d95a1f01061a85dd419ba09b53b445b2b610020cdd0be0837042eea1fd50f779f52419da0c1f0bf987c943e46085b04058326c187a1f7d323a87b8cd121672d840098cb43ede3c8b145482bd419ea0c35162e58cb619e60af3309687dbc10020cdd05198f22c13b60bdb04058242c11d60e9b057a9063419e9612d841a82bd411d6080b04ed91c929c5b092b06b58a53aac5b0ced332690fd28c5b174d05e89e132b45b0c050530989d2945b28a90f918216c18b60e5b04058282c16160cab04d587bac3fd60e1b0f8d830ac2e561eab05f585c6c1076176b24e695f343faa6b4d0f7a9cb32af9b0cdd066690f34106a76cd1ae0830f41c2a1ee52e6494312879b08010bba9cb342f821ef50b869d5342f02084105068e404dc9232e8a4e6c2004122a1f153b6685dd42f82754d0bc0821042f7176cd8400820d4186a24931ae09d5341c7209c1047c5cb3610021775203c85e042f82754cae66c2ad44d316ccd8ba68b43c1a3a250eaa66cbabcea5164cd866e8ecc418c21ff30b858f22c10161f0b040285e2c11d60deb042d8266ca69a0835061e8230c1c457b4d945483a5490196b4d84028a2a4156a1774a9a6c5dd419ba16b5061e9a2342e1a0e22a6a6c218c44d1754d8400839847ee61f00a2a6cecc418c21ff3070594c341016090b041a9f8342f160deb04f587bd4d119764d8676937d2ac9b2ae9063d599366c020a5704ab82d5c1c76173b055d831ec15f60c070494832bc3fe26175043483a7c13a2175d06d85e1361476093b059d838ec1a76173b063d8269c3ff608a704d8827d41d22216f35ba59e3613ce71f4a3c6c7f5415ea08eb0b758202c16161ff306e587b2ccb197d8d8f6482724db1b0801069485dc411e23e48b2c6da6343d91458d8400834a41d123f88b4c6c20041a5209c90fb88e1f47c91418d861a830f4176a1f00b746c2004180a3c8b17e094a345152408d057a833d4186a728d861087c02a51b1f9511328276c2fb6080b0f858392c11d61fcb0598833d418221fe115505a2361a521ff51250835a41221608d86a68363a811b334b3f86dcdd455315f0d86a6828bade1b1f9511328276c17b6080b04858392c1c162fc1069852c368fea17c10bba54c3619ba1ff30b858202c3e16085b046d8266c1ca657f5061e5143679163b3122065643611d60aeb3ee48202c121609db052d9c642fc1b0cdd0b6e98834101608eb042d8236c12a60ba304de8388c15ea0ac312c78ecc2c41b1ff31d989103415d616eb048582c2c14b616db353a5103610020af5067a824d47349480d847582bac2dd6080b048582c2c14b616db07299a9d4afeb0cdd067e8388a8feb08012a4a9225411b61ef11ba85cfd69aca7934a9fac5ad44b0163f586c89b7d287eb4d652eea5f7d61b225df5863d9b7d617a209b0a6fad85d4125175f5aa3a82372abeb0c0104b082d841b0179f5840182b8c5fed69f586a6916d4bde971f58ba6823743f3a085d307a821a2bdeb0d9d046e85b9c13ce0e3b0b9d8295c10ae08d3066982b7415a60b130f89932d285eb0add05698238c2ec60abd0689824caa9eb0e89325a593d61c1a0d8ca27ac266c500658f58f859a3d62e163b30a47add1d415e209c8a87ac253416ed60f59f3b82b4a81eb0ad3043482c24deeb0c07055d82d5c616d57758ffd8291c10d21fe504e8827e2d6eb280f0ff2821a2e6eb3a9906e554dd61a9a16eeb1bac21741ba23099192082e2412520c010ba68237462d20de706c0822ec1182097b0f58545d62e9a2fceb0bad93843fe20868bf3ad5ed42e761efb042b93ed2eceb0d990464559d615a60957185b519d618ce0d670b66838b2d4eb0e5304a98e63c17660e22b13ac283cd8ea74752e3ac3654bb696c758664826542d917475985485b2aa8eb7eb50569591d6ba327874a23ac7b8c195978758600977a4d632173b0714824a43ff61ff1060497ed610d20b8906c053ed612521ff128c855ed615a61ffb04f38255c11ba091d068e9bad2e76b1fff065687cb42f66099cbedac5f8ce3d15db58fca8899413b63d291f0f556d611ba171d1cf4516d615a617e7040b838ec2e7616e70ffd8255c11ba7eb58b8e82c74dd6b2da1043453ad6cc020bfabb5ac30cc156e0e4f118c888d46161))))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xbfb0f538295ca8ea098cb9d1c3004bb460981070e94c8c175d5da3840f9ca8cb34642a322d19e28ccdb945a3b99187bbaf34723771ca05668e18020ad325be945d458de0c7b0b9d838ec16760bfb0423836042e3a0b1d0434824cc182a17c3183b8e722e54742a306b792c8c3ddd42a38f6699b72f94716b9043487f9415f14ca3840082134e8ea590d1c8782bd2f1471ecd1c3e82934a0fa09bf051f821fc1cde17ff35919a3f496f94f23856985fcc13e60bf3073785ffc5f9e0932b591dcc8c183d4b23b6919430ae64717f32ee154c8e10020a010678838d4a2466d23874c8c2c41b9617cb04058242c199608eb060d82c6c1c165ac2a891c272470fa50c3066582b2c2d961ecb04268202c1416090b05858212c1b960c9b0bcd8322c14b616eb0468823d418020cdd056e826d4187a16bd25e196f0c1b020b3b065d85cec15760987060b85c74f7861f1f050f85ae4157a0bc32bba5ef0e1b222ea0ade1c3004d4fa0adca5e1c34a419b232ab06a08248c1c224182aee1c32bc10024ac3064c83a6461620dcb05e585f2c10160a0b04858332c11d60c1b058d8246c11360e0b2d6187c04defa38510ba4959f2b5870cf1164185b229587081f22219430cc587080113d195df43e020e8906da87b242d961ecb048582c2c14b616eb047a828d4720d50c38400834a419ba0a010678838d413923069066582b2c2d961ecb04058282c12160b0b04258372c195609ab064d8322c3f161eab04b58286c16d616eb047a9f10c19726243061e9e90c3d5217110b728350410aa0dbd056c831943e660c2cbd21c34a416521f5112d785fb41cc60c2cb121c337415fa2fe8be21c3374136a2783061e85e941c220cd90bdc5110e10020d29066e835bcb206096f37418280419e20e351c3e82724109a0ccb056585b2c3d96080b05058242c1616084b06e5832ac1936179b0f558296c2dd608d1055c823d4136a0c3d1955833641b72092304dc825a483071fb304398de943d516e8386009140c11020a910ba082d0440c60801066e82b74199616cb0f658202c12160b0b0ff98326c16d616eb0f8082f4413620c7b053d838ec1a76088707438211c2fce0a57046385ae41b6a08f5051a830f43efa0abd2981829541a4a3096a981c2b4c9a0608550fb2827e42f8624d0a681c7a94134a0b6f0671825128a07080133fe83002b2070d913d019cff440c6080106008332c10161ff30f8082f443d8209b106c089c0418f57a03866e82b7419e20e3504e48332c3d96080b058582f44193616eb04d8823d418f60cb5071d82fec3d4e17e7052b826d4187a16bd055e82f0ca8ea0b8ca7fec2004180273fd33fec818c1996080b0ff987c043d822c18b9fec30042e82206304008337415ba0ccb0f658202c16161ff3064d85bac3e020bd104d8831ec14f60e3b069d82fec124e1ea70bf38295c2eae178706da823d4146a0c3d0fbe82af4128609790b8e951d418aa2cd11ce4533f62e3a0b1d0434824cc3fca36311c688e722d1fb0e7b0b9d87d9cd3d2092d0f76503f614ae2e1f071d8abbadefb084d0f5a833d2eefb1f012bbec7fcc1c16080b04858332c2f966b3ca5bec2ec41b621ed1109758df62dde0a4d23c6925743f2a0b953b5a5d5f62eda2540aabec20041a521f9511328276c17b617db04058242c3e160ccb070587f2c139279bd0f645d9f63e02567d86da9ced41b9a08f4bd3ec36044e020bbab53ec25641ab20b590b5782abc1b226c7d395e82fead8fb63f5063d829ec1c760d3b042385e1c3f720c5506b28a9dc15f1507d8400834a4c77a0953046d87b6c6b52080b0f85833c43ee21ff306e58272c3e021ea918588ee52c77b0801069485e8c10c6386f1c788d3247d522f3113a49e6f619e21f711f245a6f6109a51bd219e5c6f68b1a1ec8a8dec2134c4e161bdbd5e906f611b61edb1ad48202c3e161ff306e58272c8b1a2148bd5ec254c1ca617e313c48e3c2e57b0e3b2efa54af6e17a6bdd04a98a83c3f460a331b579d2f617b617db04058242c3e160ccb070587f2cfb1970bd846d87b6c5dee080b0f85832643fe609cb1af75dcf6a99a0ad2ab9ec34747a81673d860388ddc15760b571b005acf661622062a59ec2b4c3ff609ed10a058cf613da0ad2a19ec254c2f4608633b5c5b4f613b67190a69ec5cecea7b09e704ab8d80452ed453d84ab8d804f9b9593d851d82cec1c76173b0b7387fec7281413d8f538269c1c760d3b0b738395c52ed563d842c8273acc7b171d2608518f6108e0c47071d834ec2dce17fb072b9d7d2c47b0bdb0bed8242c3e160e0b0fe59c0f2e87b0b31381e834c2c87b0e9b04cd8242c3e1617cb0b859c0f610020d29040885f844ff57fdd8400834a41d36099b048587c2c2f96170b3deec7aa474821f00b5eec326c1d36099b04058242c3e160ccb0be585c2cfb194ddd8598834c4102217e110035177615ba0ad3047185d8c706949dd8ffd8279cab6951dd8569837cc3de60932bf6ec200413921ec936c687f0465ee0dcab36ec38743ddd46dd967482322f5bb0b3b18b485cec3ff609572a3a54b761a520d69053487f32f9bb1ffb04f38255cebe94cddad5a83002e9bb0d2906e582f2c10160a0b07258332c18960d3121ae87b22c1bb0bed0ffa50376c1ea3360bfaec20041a520d31059887f84182227fab3aec7feccf19475d843a9cd72f6bb1fff06d785b7c92ba1fdeb9aec33bc115e7d5cb1aecafd41661435d86f483342fabb495d2acc575766e92085ab6aed57d49abb0a3b059d838ec2e7616e70ffd9c7d2b2bb0afb06039d93292bb78ed0bfc87fe4100a0c0505ca85e541a2a0895074a8d544161e170f0fb787f5c11de09ef040f85fbc195e0aef04b7835bc18b277ed04d09547419aa0a553f4e8273c3e4a092505928307c2ede0b6f24068ea3cd33a659d3dce85dd43faa6ccd0f775ee7610020cdd04da85f04187a754d064d87e041082080b04358236c789e367707295967610020ced0f7787f549619699d8400820d418c61775113485f04dfd97e9d866e82b4c8a9a) (ReplayFast.packedGroup 6 0xa6b04f795e2c6326248704e78a8643eda22691d6282c141082081304728d7cc2e89604b86d88b3dc17617f8b84f795e2c632609cf0fb69102aaf170d0d28ba8273c19da608b0b5e9accc15ba0ad325be831ec1c760bfb049387a9c2fce175726b982af4e1160d790f77828d410c60953046d8336c15b6080b05058242c13b60d9b041d8296ca11623310699824cc7f721f9d04b78d8c41b220c551c385b22e3fe6170b040587c2c10b608db04cd8394c12a6208f1e445c22ebae60d6ea845c7d64c651608b867687db4c616670b07299802cc8720a4d06df59c2e11b616db040582c2c3fe616eb0b77829349559630ba5be831ec1c760bfb05038249c3d4e175726b99d02ca216080b046d9802cbae60d9ea885c33741c361f1b064d8276c187a4c0b056987ffc2da60d33049987e742e3a08690f74830543e3217e304da826742e120aaca605d502c15a5740ba20587bbaa8170a3306d9893428817600b046d82b6c1016090b064d8296c720d600b866e8394c12a60a630bd18eb143fc60be31beb59fce2f9e4e2d061f833b4101616f305ef8326c5a5e4ab4a1f9c2d243ede08af05f793bca9be716f33b5a88c6410b60c5b052d8202c1416090b0ff982d6c2d960adb1d988946412a56ef3aeae8348a9de717d730b95dbce11620dd10f688981a8de71f212d795ebce12ca4984ad79c39741c1a098ca579c2f44c5e60e3b39b958bce18020c7b04d882a4413220d9137c987c842e425f73072b8355c16ae0d3b045d82aec188e0d8706039f28abee70ad3072e82c741c1a093304c6820542f8617a706fc82aec1c8d737385fd8249c3d4e0a570bab975ce15a60e5d267e535ce1ba23140bab9c2b4c17a20e5d058e85c7412660869060a8d8c471a23028b0b9c7fbcdce541738b7990314719241bcb739d0eccece54e73b039986f2ece758730bd083184161e0cef040087c043fe60e0b0b858202c12161f0b046d82f6c13362265060f833746992456304a9561cec0e60b0f06778307c2de661bcb039c37d482c540738400834a419ba17010fd8821c4159e5c75363a8332c1396344f040587c2c19361edb16e850ece2f2608ed0bb682c3c19de6dd304d09e2cc8b670d291d9885e8418c21ff306058382c2e163193124387bbc10160a0b048587c2c6ad20d6b060d8216c18960dab0be582aac17b6099b04268c2c444ca44b30f5487d443ee248b2a259c5b947d2578b3847785c3c15de7b32a459cd5a41cea77330f72828cc2fda0c2d04918398c6b817733842a85e9410ca0cb917c35ecce13de73333599c5bbc96670a4d24ae5ccce76621ff307058202c12160ccb0be58c2c4ca666fd30f77594ce195e0add0569918cc18860a43069e92df418f60e3b049387a9cac661ed1072e83632ac671fb5072e83a328c67517525be831ec14f6097b071d834ec11760a3b0fbd82fec110e0e87042385b1c124e1ea70bf385d5c3d76178706e38309cffa6081f2fe95ff4ecfa61eeeafe9dba4c18016fd38b928349416de54b50bb759f4e97a66bd3228996f4e2e3a2728b5e9c2f9462814bd3869485dbc13120ac90fb887aa43dd23140b6e9c2b4c11de09ed056e82b4cf6a61f3d045e8310c14860e4305a7834f414fe577d30899614c98a652532abe8ba34149a17bf25699804cbaa54ad3866e9634c1d120db5047a828d4187a44d3042882f4412420e390bcf5134ee1a639070bcf5634e10021f0105c09d38ae1a70c010f6093d4c1522099106c08d724aee94f53b5a9826c43f6a0c7b071d8249af6a779132ea990d4ad6a709b1063d838ec3d4e0e5d04c650d4e103e0aef39295754e3dde557d040095df43e020e8918c98921c7f324c5320a98202c1b9630b131615054e2f160ccb059585aac11d66c750f649acf43ee20af1064a85f2c1a224052b929c5c3cff255253847585bac10160b0b06e587b2cd6794c539bd1913d2e8a70d3b0fcb5514e109a590d37be5114e12660b031c905614e15160e8b04058282c19960bcb359e5014e12162b82bfc9c32bcaf264f92b7c9cb06418014f93b1be9058c1b7d579386fa830043dde557d359192df4a2ea0c7b053d825ec1c760d3b045d828ec3ef6088707438211c2d8e09270f5385f9c2eae1ebb0bc38371c184e531339499ba4e1b02212f254982f44f5261fe51e145ea4e8a260e49042e8eb4295271eb931495ca4e10021ec13bbe58a4e18020add05698220415227b13238985b548a26171d07248374410ba0b1d049985c4c6c620abd059a8ed4446a216c10bb285e143e7216c4a389c2f9478517b1384a49144c18aa171d058e9c202a6270801052a83494aefa1f010f60884bc129239c904d48f0a28a27171d1ce45e44e10020a0105c09a84a92270ad51b009593413616113842d8296c1016090b06e585b2cd6797613864d83a6c1016090b066585f2c6d516a13843a9104c3f2a226504ed82f6c2fb6080b048587c2c19960e0b0fe592bb288277fe330b1837d4c02666dca409c3634131a17b50fe15804e96463192a009c26443d617fe3ba71825542fe609f305f99b38c1bea5be330de828fab7c70c0105699d78cabc616e10f7087ea43d6e17b704d895934126575e3b0de826faabc754e33cf1986f411fd79e3b4f1986f42d9d69e3b0de8300415a60e6f0bff93c8c12660a57072b8255c16ae0e3b069d85cec15760c7b070382cec180e0d810f6882c841362099112825b38e82c661bd043f5d38e2fde64e2aa71d86f41bfd64e386009358c2dc21ee104f085ea43f5217b704d8831ec12f60e3b045d87a9c14ae0de735b1837d496c661bd043b5ad8e82c60b36a5b1c37d415a62977047687cdc96460a3710b7893429ac7796330b1837d4da4666dca2b1c9e2418797963a65185c3c15a609ed04779f98cc2c716ef20b1c2934e6b97e63860082b741bea73a305ea85f542d7e5a63070e834fab4c70cdd0678838d4a18609c9074f8332c159616cb0f6582f4410160a0b048582c2c10960dcb064d85e6c19160a5b0b758234411ea09b5061e92f0c6ec257a384d8831ec1c76)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x171d2add87ba410ba737b06a985c4c11260b1d04998395c1a760e0704d38225c3e321fc305908df0c1719737b860082b74d5766f9305c082d042e8209453d798368c19c60abd0fbe837b410020ad33a3d824cc1cae0d3b07038269c3e32170933dd828d4e4f60cb506da82e343e0217432d5d5c9ee11ea28190475833ac1246080b050585b0c71d1747b86d98370c3ee60cd7056b822ec15760ba7058382e343e320cb50b8499eec146a08f504758d3a419d567bb840083374187a2493054d8266c10160a0b0f858332c11d6091b044d85c2cecfa0cc8aaddc300415ba0ad3043485fec180e0d3b055d8269c16ae7abb355d9be4c1c920b410ba082714f5e644530f9c5eaee2e263628ad5dcdcc43fe56abb860082c842e4209c4a95dd14f4ce7a413d3cd185cec2dce0cfb071d8295c2eae726aa25dc2b742eda49dd064983674d3ea413d0b9d977a417fa1ffd05c65bcee8a761fd7339e9e68c1bce08bb04bd8eca49a760caf0bb78c50417ca0dd1042e8a044f03609b0a69dc300415ba0bd50bea99aaa8a770aef249d832bc3ede5a3aa49dc300415a616e10f70827841d02087704d885db418f60e3b049387a9c14ae729aad1dc2c3c8476176f060f826842eda7a5aa11dc30042ede0b6f060f823b42eda1eef3d2d92bcc1ade76db0b8482c84df260a9105a085d04cfb60e57256d834ec1ba208fb072459f6e15a6655b36ad9ebcc12661f9d0b8985c745d42173b067d8205c1c921ee906e8826c418f60e3b05fd87a9c2eae3b0f0ba18dcc41a520dcb064d87aa4a0d61f71332d5db6e180274db0548826442e626f930f909972a95b70a57072b8255c1c760d3b0b9d831ec134e0b3b2f655d36e1802515b2cad826c41a420dd137c985d04feb60b57055d8301c62817f5b85699956cdab67af3049987e742e26171d1750821a42e7617fb05438271c1a7609c50fab8ce443e716d5b8569831542fca46c504a25956e198e173b0b8e8ba82b2b70c7b071d82fecd7a64512a8adc300416826f930f68826c414f60d3b05bd85c741a11665b852d8de44d8e97a5b860082b4c96fa51eb063d829ec12f60e3b069d822ec14761f7b05fd8221c1d0e16c7049387a9c2fce17570f5d85e1c1b8e0c273ab992a4c1b025bd3228985f9449a1679bbe159eb74fe557b9b8beb92e6ab7370ad528f58d80297371fd70b879326aa7371f25051458e6e14524d3d0f7d5f66eea7a173b07138215ce3361eb1063d825ec1c7608bb052b8379c52ed719ba34d834ec3dce2977070e8295cb0d60e3b05538345ccf56090ca34dc5a9c162e67ab048683874b0d5729b858e839741266098d0fda87e741b860d8ca64dc300415ba5c1b0bfc87fe4100a0b953b8d82f542faa1edf059f822fc2d7e0e9f1bb082f44af45771b865798cf42fde6e1b270d823bc18020b0f06b787dbc103e096f06c8933ac8a360b8105b08273c9ffa66dca28ddf7d41c760a3b2afa836042da209b104bd822ec1bce4af33cd15b86e13424e1ba2f58207c11de40fd25be8d804f3460c7b071d82fec124e1ea70bab935cce1155c1b84f79106ad8370c01041182a443e62481306c05106e3ede581abc0dc2a44df25581bba75823cc15aa17f304f982fccefd609a10477947ac2fde6ceabbf5c2b4c9dd6090f06478263c129e1f4f04998295c12ae0e3b0b9d831ec16764b7d2afa8283c80e60e1d05c7517ae2dce0de7071d822ec1476097b3b75547ae14ae0b57071d82aec18f60c071d9453bae11de56eabb75d812c180156eb8577832bcf9d64aeb060f986f4139d4aeb8569957d41676081f0bf788792f9d717ef28ba9b3ae103e3600a675c2f44922574ebabb582684eed608ef060082b74c6d617ef0587832bc103e5f2b0faa945ac139e0e1d22d95ddae87e678caabb5d72ac161e4e6b04779264418020add2c9e9b5acc6d70bd50bea822fc2d7e66aab6b5c32bcfe561f552cb59e5ac2fde516abcb5d70442ffd596b8bcb838ec147655f5331e545aef5ba673d1f48957d4132263750434539ae11de61ab3a559a9ac1c3a09cf2abe87bbad4d75bab2bd58273ae4d70c010569822c4163a171d2a3a824cc739236310590977a41626171304a4561ae18020add0fa09ab141169506b856e82b4c163a547504998d8c4157a16bd1c8355eaef2267baab3d5cc884532235a0bdd5c3874baa55bab8bf783004f3560c6f0640826048a7a673d3cd185cec1bce17bb045d825ec11c23b28bcd5d7cac139e0e1d359187bbae3570801235583372c3570c01056e82f542faa08bf0b5f830bc87e666ab98309caaa8d57084d2c869514c8a1a53f5067a5caaece7a413d04348374410ba098cae55c5bccd91658ab2a555d2ae87e609ceaa55c3874161e1eef283e8273ab1570b49047785fbc1c3a4b2b351582bbcce557f2baafa97cae96fa75290b8e831ec10ba3ce0b395c32bcd6567b2baafa8207cf5b96b2b840f9a7a296570b0f040083374632624870f779452c11b60cdb0b6d8202c14160b0b064d82e6c1b3616eb3b15830f46b8217e304da837f411ea0e391b265d8ae10020863051a85ef411ea0cd9162e5a8aee4564a2b8beb9858ae4570caf040f8273c15de7c2bab6592df4a2ea0c7b053d825ec1c760d3b045d82fec1d0e09270f5385f9c2eae1ebb0bc38371c184e4d73056e82b4c1cba0b1d0b8e975cc126608690f5c8305473923631194b87f2417920abd05489932c2da965cb856983974163a5af304d382e9c1a7608bb0bfd8395c1a0e2d30af65c300413620a91237983602ad9755f50be4828ec16760e3b0b9d831ec3ff6095726b982b4c136209910434950045a0974cb856785bb4141d64cb91a88c9e42ec978cb84d085f5c79a667f33a729032c2fde794aa065c20041a520cdd0fd8821c414e208a905678283c19da0b8f34de9452c11b60cdb04058282c1c361f1b064d8286cfb6a73b5061e829d45a31794b86578207c15de08ef0b879792aa2970953072992ad42f465894af25c307c139e0ced0f779a6f410027f8b0431828d4d9160953046d8202c1756) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4956adabc200415e61f9511329a014cb8e09db06ed85f6c10160a0b0f858392c18961fcb0698839441aa24957bd1387c02e2af3c8b332b87e5444ca09db0bed8202c3e160e4b0fe59fd72ccaf7f0d37d35195e10ea607329ba5695e6aa2589704d09e25c16ee6257a42b826541b2a0b0f222b5b15e1c96174b040587c2c12b65ea6a22bdfe9c3ede2bf5342bca2a4a52d4857858787dbc852e7f970f929985aff2f661737469023452a22bf53fd3821441ade16ef231e914f42e760a8736cb8aa6416624997381e9885adb2f0dcb0be587f2c1016090b0f858216c1d3617db1cde5265ea52e08eb040593774f346673d04b785b9c17ce0e3b055d8281c14ae175705139b31c18aa5bb91efb54a5e15ea6c17067a50a5e3f2a226504ed82f6c1016090b0725823ac1c167126bc4bc30cca62d5897ab8b837143eaa1f25059282fbcbe2e16f3336357c5e161e0c1f05b787dbcbca957178fb794c5cc22e0b0f3f0b82ddcdd1a46c73e0b54c5e19ba1783072785fdc1a46085b052d8256c446e080b048587c2c10c20dcb057585d2c88d20af4b08bc2c3cac2e7e17bf3a82ddc3dde2ed712eb8ae52ac2f7a17330bc307c8c2f16f320785e85efa920c0ead0bc21945aa16a1784f283a74183172178bc482f941589621784b7828141add7c17860f95e1c7e4d6c17840082cc4dc4e0d30aa0bc200414960d4b0be587e6c14b60d311ce08348ce83209c30f8096714f44d6fe7a373837143fde3551287a83374dbce1783072785fdc125e0d2336738366410b6374924d35b79e3ede0b0f05bb8273c1b3276e724739309cdf4e080b0ff99fb9ca57a4f671b875fb9e183e16ef0b9294f1c16dd76e7b2338a8c4546a2264a373d6a9c3f1a40e705879b39c85ce0cf7053085f3a85cf78e7040782984165d6ce7866e85e0c2fee092f06029bbcc546178e7b87383014eb4e48e79e458a8c2e1cf0e771aa88f22c766140e7bcb383014101e17f72dd353d9e10020d2926b3827243d920a89044487c0416e21ea906e58202c11b60e5304a987f8c431d4d6784e587c2c3db60e5323138254af2cf080106949f99c3f62087105548393c2e9e6274bf33d599c3fde7866b733c2094fdba74dd3ec65599e19ba1783061985fdc125e0d2306cc8216c12b6080b0f8587fcc1b96174b24d38365488d238a8b233c899444924c26bc33dee9c132a0d953ad382094bf4e0b4d06a69da9aff4f3a990ff957e9ebe4e5ba6b7d3cf22c8f4e080b07259cdd4feb947a786e59b09af74f73a72dd3c2d341a9a607304fb5ce9e8b4e75a6a9d3caa641b961fcb040587c2c10b617db3a385d69ebe1a0d4d05a692cca8b4f0d9906a682d34ed4e56a6a4d3c296c12b6090b0f8585b2c2e966ea6af53db4f42e456ea78f649aa9c139176a7bdae8277aad4f4c2704058276c44ca6e70ad53c7dbcc54d6aa7840082cc41a620a41167458a9e161e7ca6a153c2534b4597ca7ac9383a54132a0d9538538273aa94f082704f38237415a640dd19b085dcc5ced70a784129589c3fde0b7705f797c9e10020d2904a69023452a22bf53a3a89cb416620b291d20829a4e35679e90fe087c0419a25a4506055349e2e76085706698234c19c61f631e1a5649e3fde0bef3b138273ae24f080104a69bc3416620af5067a9b89e1c82728ca713caa64feb97627b3139589e14c20b76b313cd544c44d46278ff18ae3af44f0d290f5482f8474820a31062683342c44f0b7706cc9671c52a24026b613cafd4feb94c278400834a41c960ccb0598834c413921ec90534829043f820de918105009e1ade094d37388899413b64ec7040582dbc1c9663c70598834c414ca623d04b754f1e91ea66dcb1e3df71c8eba16eebee3c5c747bed5dc7842d8256c10161f0b0ba593772cb8f0c4d05a88b9441a6159c7af638a5441ade0a0504a689cb412de081131ae57b1e9d8e22653b6353b1ee97a09dabb63c2534dce156c786189cb1acd8f609104e751b1e2e76453d0b7756b1eee8e4f4718479d932e58f08750ff790b1ac58f1f4d229e50b1e17de5cc6be63db574968d5cc7bfa395662d98f0ad328ee85b541aca0b650434824cc14ba17c30f8c87dcc1bf23077066294982fe8f0c590ba69151c94554f479f5782b4aee8f0a5705ab838ec157616e7060395cf411b94b478b7693594f31236c51340962d42e760e19059d93ad410d1554784eb92ccc1b1d454786fa9ee6c1b8a0e9504ca83654122a1f150beb85c3c11de17ef040f9111c2fe609f305f982bbc18020ad304f7824cc12ae173b059d9311c2dc21ee124895311eb736644723785511e144a09ceb223c32bcabe9444784f79961c3fae63870bc9830943f8a0aef33c3832bcf70e453d0b9d82dbcaf0f2b01267259e1e195e7b2b3dc3d4e1cabea17c9059d85cecdb0d538786868e73ac70f0caf060f85bb49a76516ab6c3d5b2c1caa08b10b8e8b412cb0f698704e75161e695e5f2b3abe9e96ad30f0a250be282094de760e5505aa83814490e319305b782c3c195e1f6f057785dbc183e1fd7056983434ede644bb36fd9221cc10e3b310ff98202c10b677072843838ccf00e174304915221e2e2677072843d581c15a56087a78387bbc11da0ae33690914f29e0f47073b83c2174920e0e5d3cd151c1e18026e071fb19241cf346171d043482fec2ff60c07071d834ec15760c7b0f638269c16ae1eb12d7985a844d0949078b738379c1c7608bb05fd825ecbc0f401304345b81e15a61ee936039581e49a20a57072b8255c1c760d3b0b9d831ec134e0897059d87ac41c1a6c1ab603c2b4c1b660e333c0385d0cfff60922bc03c7dcc761e0cd7071d822ec18f60ba7327a87ac2fff7080106948216c18b6080b050587fcc1b9609db3d7d830ac3d520a330fa483a242fda1f01070885da2dbf70ad304d094aec11da1eef217d85cec3ff60957046b94bec2e3a2d05043485c243dd2085d058e824cc3ee617431b989ebee1a520dcb0f5487dc4ccb60922a97dc2b4c2e2624d0a17dc300415a60823067d82a1c198e09c705938205c10ae) (ReplayFast.packedGroup 6 0x170b3a1e5cdbe2dde0aef06579d6bc3f5a632f0b8183a0c651a0c9b074d8266c1016090b0f858392c19964c270be585c2c1a620b313733837142f8a0de1381e85fbc15a608ef06b7827bc183e0b6f0bb79885c12de0de50bf982994cf5e16d506ae8850417f617fb0603838ec1a760abb0bcb87d5c16ae52fb0ba987d8c126617c30fb959ebe2f8e1fc70413838ec1a76173b074385f9c14ae1787042b94bec2ea61f6334505d6bebd5e0dc5375785c9416de71af1946839b4dbcd71af87369af72a35f1ea90f88837a414827674af57d5abcdd5f3351060f82db4c65d56af8bf985fbc11de09ef205785cec10ae62af2957c39b4c65d62af8b818ca3419a608d3064d8266c10161f0b066585c2c1cda4c27373385f1416de176f0671894d2815f1ffb2e975fcbe967a453caf97d04bcf86d6f2f8b8a82a541b2a22651ced82f6c2fb6090b0f858382c3f962a313a1e58cbee8ea7fa7373397c9aba5f09e7259e8e5029a5f1715054a8365444ca39db05ed85f6c12161f0b070587f2c54627f5ca097cca34133631812be75b8be13fe67450b7983a0c8409662f8569901dc13da79cf27e785e4c2fe67c2f3117d40dc845f086d0f775f0be651a0c9b074d8266c1016090b0f858392c2f96170b154c8bf0416620d31321e9885c12de53753f5c99a429f9f33513462940daaf9f0c9b074d8202c12160e4b0be58aa64876d73cf8400834a43ffe1fb10438829c42e5208a905c79b114e76a0c7517815e73e2fae59cf847785fbc959e5437045799b3c3e4a7e750ba687fbced9d4ecf8ff9994daed9f0bef0fb79eb3acd9f33512367da6dca06d7acf858782ddcd59f407729ba52b3e125a08af2267833543e4a0e1d38679a33c66a2503722db954dce1ed44cf8fb782fbc3fde60ceb467c2ffceb6e60f6b867c27fcab6e60f6b067d9d3c2fe6360104ab85cec167655f5070e9c3dace9f0c01056983874d6ee70f729fb9893c99ee0e33130c85cec10ae414f0ff88302410d264f70bfd8201c3e420d21069d822ec134e0ca720075053e18020cfb0f7d8319c1ace0857051485b34164243f72a3b993dc786a17e50fa0977dac49f0c01056e82b4c13526d0f06e482c841c320a19327b87d04c71e56750b9d8215c8cea091d22ee824cc1cae0d57069d822ec134e0ca704fa9ce3c11a60bfd0ffe85e32e71f0add060196ddac71f0ad32047838ec1cce0e170bcb9323ced1e08e32a3b919d43ea616cd0b9d829cc10ce08a706d3834ec13ea0d270fda85e32ed1f0add05698208c157a0d830ff38205c11a60d3b0b9d829cc1a4e09a7045387ed4b6894c8f856e8344c1b8608d30fb987ff43eae0cd7069d822ec3e4e0ba72da25023e124e17270f5387e9c2fce175704fa85b3415ba0ad333bb82af43f6a08e30bc6838b414e609673a2987d4ada1f0add250794e6c15f616fb0f7d837ec64820e3b069d85cec15761fa70bf385d5c12ce5675062b85b34182a2d052a3b82a34157a0d130fb95283e18020ad3060482824c9ee17210f90834849fee0c150f8c8281c1c0e0d07071d834ec117617970f9382e9c801f09f5051685e3414e61f52a7fbd59d42e760b4704e382e5c10ae1f05390b828b4ea0a5c60a9fbc21743f3a79f6a1fbc300416420d48aefbc2b7419f60857233a977a41a9279f504695e7de18020ad3397b96bdca7360b21327b9e3dc2ec60933072b82d5c1a760abb047d8301c936e0d48ad7bc7bec2e76095d2bda5cbde3fe20c090504821a417f60e3b06bd903d299ef0ad3068e9bdd410d164f786009e9f43ec178f7860087d048cea173b2b3a5c3de81ee53b7043f583de1d065036a07bddddc1d06495d3a9b901dccb6d77778567901dc181d6777856e8370c3ee65b77848185e32d6ef55f505b0825841476093b059d87cec19760e3b069d85cec11760abb057d8399c2f2e0e070fab87fec12ae57b505338305c19620ab10b66999dc66a245b6b33bc2b7415a6787706e4951dc157a750524db8247485ea7a0504998257411a60e191a08551de15ba08e32562838b2f0ef539b0ff8821a4123a095d2b1c831543e314077ac5b8ca3419360e9b04cd8202c12161f0b072585f2c2e162fc1271352edefe8e1ff6b9dbdfd1c15ed53b7874198ede14da5036a1dbc34c4b38a0e513fee5b6de79162fc12e6b5d6de14da0bfeaadbc29b413fd65b785368303a8b6f0c3139639c6dcfd6d69b785368307a936f17891d0c5c6de9d6e0a6d07379b5743e5d7eb7b75b829b41cdd6eb78bf7934da9d6f0a6d06ff5dade16da42c6ab5bc28ec16760e3b0b9d831ec3ff60db123eb82ec2a56f0c57260882aec1bf66460ae5bc5b5cf88a5036a65bc300411420b892f03592de18020a3b05fd97ed2b16f71571e458bf02916f0e7705b68303aa16f1f8d339b82b546c0217f304a696f5c16da096d291b59cde129a0a4d319b87d54e66e0e6d2d1b5ccde2dde679b05bb58cde1cda6d370bc99f8dc139d6d3785bb934def26e09ceba9bc29b4159d55378536830faca6f17cb154c9505af26f61370faa85d34ceba173b211b9a312c26f51753b9e9a312fc6f76373f3a9e914a2d67c44bb1bc303ca2d6087eb31bdcfd4968e7e753e22568de1cee51753b9e821b41c5d523784a6945d4986d42378f7d96b1af86f6c571e458a8c4e9ad4c3786fb839dca86f0cd51b008295c12ae0b57071d85cec1576595ca81bddb5c11e60ad51b008255c2e760b3b35eb82534f7ad67d7b9638d5428faf1f693aa05ef5ee58e0b76adebd3c8c181d6bd78ff782c3cc7ad73d786cc90f5c3e4563d785f79775a87af0a2515189269abbaf55d70602821d4858e3550aaebd875cf3ae45d7b96387bdaf3af0caf28eb9c75c99ba0b76b8ebd0b1c16ed51d7a8ba82ddac3af1f6f21948afd4ff4e6d97154c9a15aedaf56c737f382d243fde50f50577832bcb4ae4657061985fdc180a5316be6bc38ec3f755cd7adab9b15ca74e74d784009971c1a620e5106a895d5c1016085b0b919c6441bb617db050587c2c79160c4b0fe59255aaeaf08010ff98212c1b96)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x899042c87dbc115e17d7067782c3c17de09cf5940c21d4129a66df26ef78a063faea2818fb785f5de6020b49220fa6004632608af067782c3c17de94810b7782935fe019481870e87bbcafde76d70b818ca3419360e9b04cd8202c12161f0b066585f2c2e1630b11d989d37cd9be0b6f337785dbbfe0316ef6b8097ffc2e760817042b90f7c2e060cd32eef8234bae031eef2bf79db5c1506328d064d83a6c1016090b06f58216c13d60bdb1132b1003e603d0014c008c41c115e0cef0600821d5aa020a4d468085b843dc209e10f6b9f66c166d8d0185bb8273ca2d616eeea80c2ddc3fae09cf3eefa28055202173b042ba840419a6170331176a40613ce0957046e908bcedae17031a99bc0047389a101860082b4c16761efb2afa824a41c52da01730087ac4143208a106c082fc415662864f300c2b4c14f60d3b067382acc19d2089ced00c300415d208c1325b9f35c3f218a0186008fa44f65662c71ff49eb74b2d61f31054885cec1b021efb0714932dc1712422f06039241cedae0abb046e85c0c16ae39c4e200c7f5416461ec319d487bd4c1b998018feb9bffbd003080106948d90414a27bdcf800d57d4a56db00186a791fbba0030859062c839dbc00350372e5b839b4fbbe0e76bfffdf37c65195fffa59e95ed2dfff08af0677973fc3ff20805060282e541d2a0aef0fb79cffe17de35510beb832bc161e75ff04e79b5748bbd75ff9aa885d34a94e173b042b832bc1ade096f0736940dc8dbe1703194682dbc11a60cd3064d8338c14ca0ae30fb18202c786a58810f778332c2ede09a1366f5f3fe1cda4b3eae7fc7dbc15de0caf327f5d3fefe1a4a1eaa7fc31b4a3dd64ff843a974fc8d7e0bef0beb82c3ccefe09a1311785c0c651a099b0f8585c2c5f825ebf05bb59dfec8fe0b493f3f830c4125a537f0ba69f31aa6ff17033c229529c6a66173b2afa87bec102e08570714824a4f83e2ebf1d8f8234c19a60ce91e8b90ad4a9c97e7fba3f8ca34abbe0b77064d9529ccdbe218d36cb8202c2e7616ef06b78aa641c960b27231e834c410a2171d3ef75d1fea06e63ef2e5b591feb0fe09cf2aef98afab0ff08013def940dc2e060a83194687bbc139e0c9b074d8266c1016090b0f858332c11d60deb060d8356c2f9609eb0b858c2c4e9be6cdf05b785dbcfd7e16ef0fea87dd4156a0db50f7a87c04c1ba0cf104b18bea419917ebf8fa699bbabd7f78452a538ec7cea52173b042b8e7128d7f7ddf05f785f5c139e5f3f0587972fc87bd62bf85bb83664cdbe56eeae5fc5c0c651a0c9b074d8266c1016090b0f858332c2f96170b18589ccfc2e7654a73f9fd4fbc803d5f3f840085e8418c20b0f0f8085c2c3e16099b194690f7ad67f52df063b52cfee37a7612b99fc215c19a60e6d05719d37c16dd5d3f8fc682534149a084d2a5385cec16760817042b9cf7c2fae0bef2fef940dc2e06088305418ca3419a608d3064d82a6c1d36099b04058282c12161f0b06658306c1636091b044d85f2c2e165ddf39e7960fca1ea5f2b0b77560fe16ee55f50b778273c616232e33a6f99bbc16dd5fdf84ba91f7ccc6e55f504fb83874b96d47dfb5ef9ef7e10da0e6d07175af7e1cda0e1d05175cf7e16ea0d750beb940da87bf0e6d281b5f77e169272deaeefddd1c85e96ddf867797b7a9bbf0a612b775d77ea16e5036aaefc5f5c161e601ea2efc2bbc12de5edf060f9077c18aa0d6535f7962d283bf44453c2294402bdbf08752a6f5bb7e180a6db719469bfbc133566df8602901da8dbf72c719468266cb1ea6bdca56fd0c7c19a172df86769e73aa5bf0b493cf48ec74f23d7cdfadf787dc489e96cdf8be29ee7cec2574df84129f632a9bf17930b7983a0c115e0cdd0fff9557c11460ca3055187f4c106609b705db85d3c119e086f055f85dfc1bba0bd3057f9357c165e08592eaf8203ceb6e72c6aeafc3014129a7d1ea6afc289416da4172aaafc33743ffe6c5f061982adc2d6e0e4f06a787ebc3e7e0b7f0f7f87b7413a60cff252f824bc144a0b6d2bcf937cc180a17f6a52fc216484be0c312adb9cb1a84bf17f7060282534a23d6c5fb22f87ffc1bde09ef35cf5917e16920a2505b695e7cbf3e0c0504a6836642fae74751f0f9bbbabf3f0c770b6b833dccf3e521eabcfc30c4bddd679f860297bbc16ed7b9f8f64833c46ca56b9fab1e823bcab3e0c050bf78207cf63e170f384f85b5c3fae46ceaacfdba7c1bae0a0f0b9782f5c2f9e0d2f070798edc3f5a631f073b9511cf03d6e9f860087f5ca13e17b10738825c413ae0a8f05a78333c853e094d384f829da853f449f053698c7caa8e0a773c0f91fbc1b8a639aa24fc7eb419da631f0bc79cc7c14ed709f85369fd1aa13f081f0beb87dbc161e671f053685fbca06e0ced2d5459c7e129a6b1f3d8fc7eb4c63e0b76b58fd8edc14da4bb6b98fcbb5c3e45531fa03b89bd2c63f0c313fa350c7e3f8208c8be8fd987c10a608db056d8f8dc1016090b043093b3af23f0801069487ec410e242a7063b5447e19ba0bdd0bee9b8bc1d0653170fd682db4b39e092eb30fc7eb416da6f453ce782cbad43f48e72e6b5287eff4e2fc135b75487e843e48b7340f5087e14da781ebe0fc38a4125208090bf895adccc0264b6b20fc288cde5d441f862c82ddaf03f094d230b5607ee58e0c76b40fc39dc144a6c8b1d98939cac03f3551200fc2ddc17de0cef35675bfbe3e16170b17e095f3aafdf1eef06b68273a8fdf0c05203b98232b7df4bef04cd5afbe2e9a3550a5f7c7c2cd1ea7612a9f7c30c4f08963ef84a69e73c845d7defbcd199cf4827a16e70434838ec10ba1fe5050383a1c14ae175712e887c62a3df080106cc912d4a9ea09c8af77c3a0ced6d6eef8b7983a0cff4e73d6ab77c7fbc8ddd66efa6939fcba8ddf0801069488634b6de1715054a8365444ca6f2f37868e76c13b60ddb05ed85f6c1662080b05058242c3e16178b06658312c1d361fcb19469735c8ede0b290534833443f827674a3b7c2004a35e0d28adb7d7cbce6dd6b6faee387c8a96df) (ReplayFast.Prog.seq (ReplayFast.packedGroup 5 0x4af322c373887ac420e89064487d45c581d6218400834a4d8ea0cf10fb887c043d52175106dab0883344308010fa483a24441a1f01071a838443eea5a1705968258c1059c221b50b828cc12260cad04e682f341165ec21860087ffc3faee1c16fe085ec41ce2097106d482ea413ae0d0f052782d3c199e0a7714a897b7c129a6edf2c5bac0042d9e0d8f5fe08383c1b320a617e2094abb7f831f25666077f06115e17ef2acc827bc161ed1c10beb821d4bdbe0c1f0bf98207d7e82bbc10477ba1037783e3c10f6f82bdc129a58b706ef8353506821fcf042c9cb7de481e3c1cee087bdc1cdad0012e5bb80041c3a4bd4cee0c2534431a74ff2c5bb5705b38266c74ce0757061a3e531f074f8281506820c2f0f9282164dffdd9c1bb67a0d033383c9c1042ca2b04145dc9c1ae7f98fbc179e0a0506e7747063f5a6ddf4e60787061862170f04f79b77c2fde92c10587832bc11de5599062c82bbc103e17d70677821d4115ebf416ea08307c2fe6da413aef82935e5827add2afaa2b061c3a7bdef960d3574abea0e6d051764b062e9a5598f160c3374187a0a9b0505822ac1b560b39047c6730610ea90c10b87bd303998308590b7698e6be9830801069487ffd61821fb104388323c3f1e0c4f04a787d3cb03e631f7b2094b7ca06e085905076c306ab32081f5fa06430610021fff06808275c196e0db75fa0d7b7cc63ee74122eb9cedc1aee16d725db82fdcb74e355161a079d06180a094d0beb99b7c195ed3410f6f82cfc117e531f6ea0a0d04a06e0859061774d062fde08ef04f794dd58683dd417ea060d061692ba40fea0d40dc11aad840eea0c7eb5c28209370447820fcc63e5edf067b830fc180a094d047685bb417be17cf186b8bb5c14c22e8d047585bac10160b0b0ff987b2c7cda54fef0a0f0504180a67d6e0a0d7b7d5c820ab77720830c4129a5316f720dcb1c2fedae41b18fbd9042faea640fb20c20041a521fb104389acfce995a641860f85bb479a60b775d20c36656501da41d92082bdc18b20e6d0fe79e73de483086d0bef6c906183e17f307368273c3e4a9380e120d7b7c183d82418bc9a6103f8831715054a8365444ca39db04ed8376c17b617db04058282c12161f0b0bc58332c18960e0b0fe5bfe03b0830c1f4c20c5fcd4b01e841847985c54152a0d950fca8899473b60bdb04858382c1d36bf81060f7fe073b02df80dfc0c5fbd3f01df819518a3e033f03081f1946a2e041692db80c7c0c20041a526a1f26979bcbc16620d3123b7ba00416520a69256f76e0797020c3104a69eb3d6501cb81a20f90f7b1703563d33639bffd4702938185779e1154501a38184a68bf0452a26f0d0598988f4c42d9d818400834a4c83e4d2f151882cc41a62476f05348e9048db9a581f140830c43faefa8137ff85f5c3ede08af4b4082c3c10ea094d05f7833bc431a621704e79f77ccc5e09a121179895cdb2e328d154c8326c1336080b0f858392c96dd968185a483664161e0bef0677aca03f503) (ReplayFast.packedGroup 3 0x84f06bf87dfde54309ef5950c22bc3fde17d77150c2fbc11de08750587b928419de5edf336382bbc183eb4a10fc68f34d0481b4a184e785bb4fe7e8240f250c2d2419dec4a1f61097b7c651a0a8304418326c15360e9b04cd8202c1416090b0f858222c1996082b0595823ac18360d5b0fed83a2c18960e2b04558246c3eb617cb05ed85c2c616222651d9882bbc183e17f33e7f83714122a1f15041285f142ede0e6d419087bbc11da82410fc69fcfb06439d2104a682ddc18b2e120ce90c20041a52b921363ab588419e21f71049c87c043d520db50fba824841b9a34dcdc90c20043e920e894d10888343e021ed9071a835043eea0b2d296e784863f1a0c23052682135048216ef67108c64c1ade))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xcaf0b8787ffc1bdeb5a10feb8207c6aa2f2a0dad0c30c418b21fd70477833bc103ef2a10bfc87fe4100a0b95074a82bbc3fde5edf68d0a8684cd8dd1a1af6f8307c2fe673fed0d0c7f5d9d4217ef2accbba8535420c0505fb7ba86103e3551715073a86186209ef2acc85fbcbdbe0bef060f85c94103eb2a105ca82dbc1cda46decd50c7ffc116e) (ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x1fd70b87827bc2fde1fef0fff837bc19de17d70477a8e8410eac24104768273c17ded3a1040f83a558941d3a1840f87bbcfffebf40d1d0c5bb58481c3a18beb85fbc13de) (ReplayFast.packedGroup 0 0x22bc161e1f6f61d087eb4195e))))))

private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check : (ReplayFast.runProg 8 (ReplayFast.evenMask 8) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = pos 20 ||| neg 32 ||| neg 36 ||| neg 43 ||| pos 45 ||| pos 54 ||| neg 56 ||| neg 61 ||| neg 77 ||| pos 84 ||| neg 96 ||| neg 103 ||| neg 110 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (pos 20 ||| neg 32 ||| neg 36 ||| neg 43 ||| pos 45 ||| pos 54 ||| neg 56 ||| neg 61 ||| neg 77 ||| pos 84 ||| neg 96 ||| neg 103 ||| neg 110) :=
  ReplayFast.finish_target 8 8 (ReplayFast.good4_fromStore2 (Replay.init h0)) pr check

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  C5SharedInput.rootMap_claims (Replay.init (Packed33Bank.Shared0.bankLink m sz extraU0 extraU1)) _

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (pos 20 ||| neg 32 ||| neg 36 ||| neg 43 ||| pos 45 ||| pos 54 ||| neg 56 ||| neg 61 ||| neg 77 ||| pos 84 ||| neg 96 ||| neg 103 ||| neg 110)) (b20 : f 20 = false) (b32 : f 32 = true) (b36 : f 36 = true) (b43 : f 43 = true) (b45 : f 45 = false) (b54 : f 54 = false) (b56 : f 56 = true) (b61 : f 61 = true) (b77 : f 77 = true) (b84 : f 84 = false) (b96 : f 96 = true) (b103 : f 103 = true) (b110 : f 110 = true) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [40, 65, 73, 87, 90, 108, 113, 123, 155, 168, 193, 207, 221] := by
    by_contra hno
    have : (pos 20 ||| neg 32 ||| neg 36 ||| neg 43 ||| pos 45 ||| pos 54 ||| neg 56 ||| neg 61 ||| neg 77 ||| pos 84 ||| neg 96 ||| neg 103 ||| neg 110).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 40 : Nat) ||| 2 ^ 65 ||| 2 ^ 73 ||| 2 ^ 87 ||| 2 ^ 90 ||| 2 ^ 108 ||| 2 ^ 113 ||| 2 ^ 123 ||| 2 ^ 155 ||| 2 ^ 168 ||| 2 ^ 193 ||| 2 ^ 207 ||| 2 ^ 221).testBit k = false
      have h40 : (2 ^ 40 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h65 : (2 ^ 65 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h73 : (2 ^ 73 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h87 : (2 ^ 87 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h90 : (2 ^ 90 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h108 : (2 ^ 108 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h113 : (2 ^ 113 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h123 : (2 ^ 123 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h155 : (2 ^ 155 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h168 : (2 ^ 168 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h193 : (2 ^ 193 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h207 : (2 ^ 207 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h221 : (2 ^ 221 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h40, h65, h73, h87, h90, h108, h113, h123, h155, h168, h193, h207, h221]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 40/2=20 by decide, show 40%2=0 by decide] at ek; simp [b20] at ek
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 73/2=36 by decide, show 73%2=1 by decide] at ek; simp [b36] at ek
  · rw [show 87/2=43 by decide, show 87%2=1 by decide] at ek; simp [b43] at ek
  · rw [show 90/2=45 by decide, show 90%2=0 by decide] at ek; simp [b45] at ek
  · rw [show 108/2=54 by decide, show 108%2=0 by decide] at ek; simp [b54] at ek
  · rw [show 113/2=56 by decide, show 113%2=1 by decide] at ek; simp [b56] at ek
  · rw [show 123/2=61 by decide, show 123%2=1 by decide] at ek; simp [b61] at ek
  · rw [show 155/2=77 by decide, show 155%2=1 by decide] at ek; simp [b77] at ek
  · rw [show 168/2=84 by decide, show 168%2=0 by decide] at ek; simp [b84] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
  · rw [show 207/2=103 by decide, show 207%2=1 by decide] at ek; simp [b103] at ek
  · rw [show 221/2=110 by decide, show 221%2=1 by decide] at ek; simp [b110] at ek

end Packed33Bank.L1Data

set_option maxHeartbeats 1500000 in
open Wedge Q7.OrbitH5 CertH5 in
theorem Packed33Bank.L1Proof : Packed33Bank.R2.H1 := by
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
  have b20 : CertH5.Sinz.extAssign p w 20 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (20 : Nat) = CertH5.slot 19 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (19, true, false) (by decide)).mp ⟨i, (coord (q i) 19 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b32 : CertH5.Sinz.extAssign p w 32 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (32 : Nat) = CertH5.slot 31 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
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
  have b54 : CertH5.Sinz.extAssign p w 54 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (54 : Nat) = CertH5.slot 53 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (53, true, false) (by decide)).mp ⟨i, (coord (q i) 53 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b56 : CertH5.Sinz.extAssign p w 56 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (56 : Nat) = CertH5.slot 55 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (55, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 55 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b61 : CertH5.Sinz.extAssign p w 61 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (61 : Nat) = CertH5.slot 60 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (60, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 60 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b77 : CertH5.Sinz.extAssign p w 77 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (77 : Nat) = CertH5.slot 12 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (12, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 12 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b84 : CertH5.Sinz.extAssign p w 84 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (84 : Nat) = CertH5.slot 19 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (19, false, false) (by decide)).mp ⟨i, (coord (q i) 19 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b96 : CertH5.Sinz.extAssign p w 96 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (96 : Nat) = CertH5.slot 31 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b103 : CertH5.Sinz.extAssign p w 103 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (103 : Nat) = CertH5.slot 38 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (38, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 38 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b110 : CertH5.Sinz.extAssign p w 110 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (110 : Nat) = CertH5.slot 45 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (45, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 45 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  exact Packed33Bank.L1Data.block (CertH5.Sinz.extAssign p w) result b20 b32 b36 b43 b45 b54 b56 b61 b77 b84 b96 b103 b110


namespace Packed33Bank.L2Data
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def s0 : Replay.Store :=
  C5SharedInput.rootMap (Replay.get Packed33Bank.Shared0.bank) (C5SharedInput.unpackIndex 32 0x7360336869b009b6006c0bad01d606d6e05ac1ead075607fec0ff837fa0bfc03fde06ac1aad05560156c3bf8195a04ac0dfdc0bf833fa00ac09fd87cb03cb40e5bc03f83dfa0b2c0efd80cb01bf40a5835fb878b02bf405f81c5b03160516808b070b7873f033f409f8105b047e007e87df07f3707e603e68773017360ccc04cd0466f803307d341e980e9b0da605a680d303df70ea606a6815302536014c1e4d07260326f0d260626811302136077c1b7d05be01bee1f8c1d7d03c605c6c07181b1a098de018c0d7d02be0f46c1d1812fa068c0a8dc3918091a088c1f0d83c302c3406180a1bc0c18341a0a0c017d879f039f404180cfb8103069f4001814fb013e0ffa83fd7e1c7c1bf505fa01fac3be833ea01f41ef5c18f81dea06f4047d813d023d43ee816ebc06e81aea05741e75839d021f434e814eb801f07ef41f780f7b0dde05de80ef7811d076f410e800eb07da03da836f016f70dda05da826f00ed601b40eb5035a0d5af055a015a872d032d601bc04b5005a0f9ae07340b35049a009ac3d781c6a1a35f051a0e1a830d010d6083400350fea07eae07d41bd5075e0eeac1ba83daa1cd40cd5e04d40755035e0d5ec1578057a1d541cbdc1aa80aaa0954015587950395434abc14a818aa0454085587e503e5407283b2b8165026540328197b074a034a812f07c5783c501c543628162b018a0e8a834501457048a008a87850385606141a15010afe1c140c15020a040ac3fc81fca07e40de5c0bc813ca1ee40ee581b902b9405c8117bc017839ca1f3c0ce58139023941e7801cb87d903d940ec816cb01b20eb2835978799039940cc834cb05320e328319011970432039e801907e960fa41ba502d204d2f00d2075286cf02cf61aa40aa5019e0152e1ca41d3d069e0792c0e480a7a1b25f049e0592804f00c961d240d2502920492e01241e3d0f120712c0c481c7a1a240a25e063c1a3d01120e12c1848084a08240025c1478378a0bc403c58771008f41b8bc0b88138a01c40ec581b106b141588058b8731033140988118b006207a281d106d1782d1075140a88128b072203228691009170e22062281110211600441f8507c2fc3708070a1d840d8581610261403080d0b86a100a143908190b0e1e0442802107c1783c106c1406083a0b06820282824100417061e0f0283810181600041ff907fcf03fc0dfc837e017e6043c09f900fc041ee0ef806f90d7c057cc09f011f200f81f79e0f7807790dbc001ec3af01af205780979c02f03cf20e781fdd869e029e404f3e1c780c79023c07eec1f700f721bb80bb9c07703b720db801b987ae03ae435701573c057039720cb808b9802e07ce40e70367382ce00ce43a701a73029c049c804e7878e038e434700873001c03ee86f701f6701ec06ec817607b661ad80ad9016ce1cd80cd9026c046cc17b83eb207581b59c07b816b20d5809598796039640cb3fc34b038b21ddc0ddd83160116410b00bbb81e606e6407303b3302cc04ee807706a6787b703b740db81533014c0e4c832601267018c0e8c83460246601181e19070cf0d6e0d0c8286008661c180c19020c040ce00180add05f4016ec07d03bd20de81cdde01e81ee9066e0374c09b811ba00dc08e9c3eb83ed20f680f5d875a035a40ad3e075c0a690dae0e34c18d016ba07a81ba9c07503b52035c05a9826a006a43ab81d53c355005520ca804a98357022a40ab812bb8057079741a501cbb00940f1481977838a06974145004530e14052e809707177062e00e4811702176005c1f9d07ce0e64f03ce0dce82e700e761d9c0d9d02ce04cee019c1e9d06a402a4c1d3812921e49f81a70392435380c93054e0d248292009270e24014e83120112608481c9d00240fc4f03c40dc482e200e261d880d8902c404c4e01881e8907440344c351015120289e1c880c8904440044c3e101e1207080c9dc3610161203081d0983420142412100c13c3410141202081c098302010241010001387fc03fc437e017e301f80ef8837c7c0be033e209f001f187bc03bc40de035e382bc00bc439e019e304780fb8812701dc7822706dc4013816e30f8e078e81c706c7701b80eb8835c015c609700671058ef0d380538809c031c6031c1d1d068e028ee091c047104380038c3f600f621bb1c176007621db00db1816c006c41d600563872c032c40960023b0f0e070e81877f0d0e0458802c03cc61b300b3101980e98e0d300531050e0498c3c601c6206301a31e02301c310618010ec3838106200301fd1c1fa00fa20bd003d18374030741da3c0da035a20ad0041d82070334409a0003b8234003441ea00ea30da805a880d40754783540154412a03ca307280328869407fb70628022883fb001461f900f9103c8f86e400e443b201b2302c803f68264006470f48074881a406a460a9002910e480648f04480df686c402c4603101d1102880d08e0a1002110e080608c08203fc20fe1e07e003e10ef006f0c0bc013c20bec03edc3dc01dc206e01ae182b800b8439c019c3c1ec00ec21b600b6180d80758412c002c38798039840cc034c30530013081187e086000610fd007d0c0f40374203a00ea1c0d4035420aa002a1877b072841bd80143c3e401e4207201b2182c800c841a400a438248004843c401c4303100d10828878088017b4104000430fe007e081f006f070ee00cf68270007061ec00ec103600d60f01600e608330027b604c008c100f60f76e0eec06ed0d760576c1e800e8202edf0da005a0873b033b609400e4103200520e024004ed06200220c10803f020f800781e08ec03810ec006c0c0b00130201801e81c01d80d021a801f6d83db02a040503c19000eda1b6c008182db07c041e000e0386c002c0406003a0301b60eb683407048000808780038061a000d6d02b604b6e0200016d0f360e00c180008020801ff).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1a448d0ac26a4282a1c158f6c86922282b19250f1c834cc21ca0b630f7284f961216041b0ef483ed423cb0d550c7c47b9613520bcb07358396c10d210a106aa869a221cb0dd3051d838ec1276090b05858222c179609bb070d87c641f691a658200832f411020c810ed283b0c1b460ddb04458272c2a711da588a4854e22b4b0dd3051d838ec12160b0b059d826ec1b660d328a52c38bc2f8918a584e38371c14f60e7b07438365c124e19c10dcc4649613520b3b055d8242c1d16041b071587a12284b0f6307598238c2f0a0a888be2c100413520cbd0b2282a041d22099104db82ea41cfa11490ee48396c1ab608a904858222c11960a3b045d8374c1a660f63047182a222c8b0b6f0d22c1004197a098107058562412160ec30ec445e16135208cb06658242c16160bcb050d87a1610d2168586aa83ed2350b0f1304e944a160802126104c045216197a0ebd04de836f4177a0fbd0fdc84c242b120f2905a48100415ae09808d02c31ec12f60a7b06bd8339c1f2e1b408ffcc28ec1276090b044582cec1bb61f088cfcc374c1ffa0e3b05858236a35f30bcb0be044be61d5a0af10cec8219a31f309a90e64821a23ef308cb051d867241ba513798491842842af31d610699465e61cd60e5b085083c122cf3090b076d469e614760d3b048583a2c17960dcb0d5c47ee6080209a90740837c417e20fa904278293c28311eb98dc48712435731049045444ae6197a0bfd06e9862e620e20c62885cc23c411d208688b9cc222c1bb60c62899cc36c412811d3984bd825022a730b490794464e612160aca889cc2e841a091e3985aa8248c1b460edb05ed8242c19160bcb048d841241f691bd985b482fd42bc20e868aecc238c1a6519d9853d827ea23b30949069447b6617960e2b048583a2c1db60a3b055d8368c1ba609230759834ca26b3107106e9475661c9208688aacc280427320a7b04fd83bc415e20ed107d8836c416d2094106c385e661af6097a8dccc580417e9139987438211c16d21999859e83ec41f311e99871a8316420920fcb05858292c12d60cb10e8047c6613520d5507ea821a415d20db28a8cc32f413a60e830582848641cd51a1987058486612161de88e0cc242c1c15141988a482ca2303310490794440661a660b1305b945fa61e320fb48df4c2604149208688ef4c32f41db60a3b06d18320c13a516e9865e86da41b460c8307e18274c1a660a3b0bb4c242c16751b69876d8376c1216088b059d824ec1a660b1304e9469a616320f048934c260412920e090434461a61c160f0b04858222c1db60a3b045d8368c13a60a73069947aa62252090b05e582cec20920d330794842a613960dcb044583a2c1bb60d3b06d1829cc13a51129856583b6c14760f2906d18274c20920a730715834cc1d160aba8de4c2954128a0fc48ee4c2d5412461ec88ce4c338c15c60a888f64c3c1427120e6a8d64c374416d112c9878982dca39930cbd05e5810ac1c56090b044583a2c1db60a3b06ad82aec3011114989848288c389116498789834ca34930949043444926192609d28e24c272c11160ddb06d14412613520e59062c821a237130bcb09c4c242c3b130edb06d145626197a0e0b078582a2c1216088b074583b6c147608bb07ad860223e130b630b84c368c12460d328984c32f4159609cb06e58242c11160e8b072d82cec1bb60d3b0c04c39f41b460dd3049186fc616c60d3289f8c222c1ab51df187da8272c11160e1a88f8c2af43cc20f230dd846bc61216088b059d8376c234118f1820082b841dc209808bb8c39f419c60dd289b8c314413011d7187b1836ca2ae30d5d05f4465c6170a0e7688b8c392c1e96090b074582cec1fb611a08a38c242c1cb5187186d1841c62b22093a8fd8c324c1cf917b187b18374a37630943057944ec6111609ca8ed8c3dc41396088b06a5446c625620e3a8f58c242c147516b1851d86ac612160eea8958c2c2c10b51cb1874683934119918b1856e84c4221630edd0500858c417c20a1104a0825ec36a20d7b06c382da22c6315d10e60822f415520ce704f3829ec16f60e8707fd82da415320cf08ae8c28cc39a20b6907c3823ec18ae12d1856e8464239a30d9904cc833c415520bfb0ba8c35ec110d1b518519831ec12f60a7b06bd8339c1f2e19e08b28c28cc1d0e0f87053d823ec1c4e0ce7062b82fd4117a0add0c084764615ba10108ac8c222c1bb519918f2082da223230d3d045947a4614660d87069383b9c1f2e0b69045e82e641e7a0bf50d88c21cc116513118519827ec1ff60a7b05bd83a1c1b2e09e705b4822cc1e7a08bc8c08c33cc11651011851983cf4173208b305fa8365c2bc30a7b071346786117a0add0f70c3cf4116516e1853d8231a35c309a90774827a41b6514e18200826a415220e9106b845d8612a208688db0c2c2c12d60d048eb0c356c111608ba8cb0c365c22c30a7b0673479861a7a0f2306d646986196608b28930c32f41c1617a10b9046186197a0bcb089085e8612160ec30d4044e86157a04030481810ca33430b550682446863a8212a08f50c1004340209a88d50c222c1e1512a1865e82e8c1d8618208c50c37cc1a6510a1865e83b0c20411721870583c2c2643090b044583b6c117614208890c2f2c1c56090b074583b6c157614218ea08608626820d328810c288c1cf91fc1859e82da22f8309a904b7821a2278308bd059e83b7416d119c185ac83d6416d11ec1852c834c41ee11ac184ac8214411e11cc185838221c14f60d7b06cb83b9c36831601045e44d061be60c628ea0c27cc124608628ca0c3e241281114185858276a3c830a7b0743459061d260ba48d20c106416d1124187cb85804370114418500825ec110e094106e482aa237030bfb06c383b9c2b030ef10578822f41b320a1905b446a061db60ba28940c325416ca0fb48a40c280412f60887055483aa41b92130185c4825023a03098504824540616aa092304424440615e21e0187d882da22c0318010519468061302086907858222c0855180187f98102c1165) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb3b049d85ec41a651b2b849c8289226570d5d06d9474ae14761af1049d464ae11ca0e9304e9478ae2dc209fa8b15c642c14021ef304bc85c4c30161df3053d82f9c2c160ef9057c82484231519cb8f48835ec110e0aa904cc83a64399708bd05fa8379c11f60f268fa5c3dd42515174b859382dec1ff5134b84d483b8c1ba60a3b071d824ec12160b0b044582f2c1ad60aeb070d821a42d9a0895064486f241f69158b850f82b9414dd118b855e82b3423a60403067e44a2e15ea160106cb8215c14f60b7b058382d1c1a8e0ea904bc85c4a32170f47073d82b9c3999160b850082af416720f2108e9833f2301709a706d3835ec16f60ee70643867ca3be70b070673867ce19520999045e47bce14020a3307238351c14f60b7b05838339c10ae08bd04cc83cf4195208b30690828841f660df88b39c107c14020a330c9982da41d0e098705c383e1c14f60e7b05bd823ec160e0b4706738241c1a8e0c57045e825e42e260ca90214824f411660fb3077c8388413f11933850082af417a20e890ac987d4c14f60e4705f3825e415f209f9059c83c8419fa1ad304778474e157a08cd022182b3235a70aa30753839ec1a2e0edd04ee8370a3ea70aa305838339c122e0ca9045e83b7413ba145304bc82be413f20b3906e14514e1466094706a3839ec16f60907042b85db408511593851982d1c1e8e0a7b073d8381c1b2e0f070573832a4117a137d021445c4e3a260a008d89c217411dd1313856883bc23a270a21069082be232270a4504374444e18f6097b053d835ec13f60d8707788274416d110138519825ec340a0d7b049e8361c1f2e17cd05b44478e13a60a3b0485835ac1dd60e4506d24538e14021c0304a082e241d520b070783829ec1cf60e8705638371c162e0b6905a28349419ba09dd071283ce4122517a38522839da374709a9070a8377c17e60fb48cd1c3a2c1a7511a385838221c150e0a7b06bd823ec17ce0d9707738265c257917238200826a41c160bcb0a91c56741301192386a8823e22247095506994788e154e09a706d3829ec1af60b7b05f38365c1dce0e97095e46f0e1c920e5504d24770e11e20e510c6e4670e197a09fd07d18248c1a460d330766826cc1f9918c3865e8220c17711f43872582d2c12160c8b059d8246c303a0fb488a1c2c2c1d551e4385418368a2c870b2306d14690e1c160f0b04858222c1db608bb0d8e47e0e1c4e0d270793829ec1af608fb05f38365c152e0de7095e46a0e157a0f7b09fe823ec198608c3020b833f22e070423063646c0e08020e0b0fbe8540e154209808c81c1004130209e10b01c382c12160b8a8901c2f2c10d11c03863d825ec14f60d7b05838361c34820ea889fec31ec12f61a05053d835ec192e0f970c3646bf61c160f0b04858222c1596042b0c0c47df61ad60eeb07228269226fb093d0be6475f6307a0e768abec100412b60b5b07ad82c2c19160e8b04f5823ac15161fbc883ec6cf408011fbd84c0839141a9209a489dec22a41a121d3c8adec44f41cb211bd872d844f412160d09082644af6157a0f9d045e861b4217b08c30661833f22e7b0a13067e46cf61c1610cd04c0474f61e5208a904a487fb2227b09a9072d8356c1216088b0565810ac35b9183d8222831ba207b0e5b09908356a2fbb0cbd076183e8a27bb0bf5071382c9c14f60b7b0f5683fec1de11add84348412412920f288a6ec29b410fd18dd87b8823c43d820e31062887a8226bb09a90c30821a42d3a1ec088aec10041cb60f5b048583a2c1c960a8b07b8823c41c6213708bcec354411e20f790f8e8252a2b3b0a310434466761d5e0a3f09bc8347a2d3b0e4b07a58242c1d160b3b07ed86c72213b1aa1045d47c7616160c6a8b8ec35ec1fcd1b1d8c0e8318a263b0d970459474761f2e08b3077384bd2223b0e6b059d854041a651a1d850082af41bb2043907124607613e618a0880ec292413011fed85a483c243d411bed85b482ec415e11ded8920823341af609a688f6c21c415e11eed871382c9c1e4e0a7b05bd823ec1d0e0ffb06f3856022edb093d045946db610ba08cd05538369c14f60b7b07438321c1d520aa904c486f3228db12d1045e461b61466043307e982ecc1ee608b289d6c2fa410d11dad8445856b6127609d28cd6c3aa42ea212408f56c280418f60e870956c250419a20b688a56c3bc413f60ffb053d82dec1d0e084706cb82c9c2c02122d05b482b541d9219988916c28cc1c32102c8a16c338c1cf9182d852e836ca205b0bf5076a85f3613ba08b28de6c3b2416d113cd8b3c8318a3b9b1d15065e457361a2208ee8ce6c2174173a0c7e8f66c21b41ced16cd84d48256414b208688e66c2cf4117914cd8e6082aa2319b194d02004433608020cbd07358396c1cfa10a104e18653622720f0488a6c32f41d860da28b26c25ec340a0d7b059e8361c19ba0b688826c2b2c11511f8d86ce8363411991b8d874e829341a3a096706b3829ec1cf60ce705cb86d02251b0edd0c584723614020d9707cb829ec1af609fb04bd83bc43a1b0ed104a04543628ea0d59071a84dd415ae0cbd082482f2c08560e2b04858222c1d160edb051d8356c15760dd30b7a826f43e1116f586d182dbc214112f5869e822f239eb0a33056a83b5416d208b307c386dd611f60c5689bac1004197a0ed904ec8235c11021e9908248348c36c20fca8a3ac1004197a1db50680822041f7a0a7d0a52476d6197a1fd50c9a867541d8609c304de821f41b461615076d8376c1216088b04e583ca411520e090f72464d6080209a907488264412020f010a4285294144618710a8c47f5608020cbd058083204177a0c7d0be246756080209a908a483ca411521f9507048242411d20ce90a428585414461a1904c083e841b421de906d18242c13b60e6b058582c1419560d390e4a47e5608021a15098a864943c720d33087282d8c284a0ac106e084f94392b09ab072d829e421421f15867c8368c362b1141063544c56382a09a88e8ac4de41cfa0da30b3c8396a3c2b0da104c04585634ca) (ReplayFast.packedGroup 6 0x40104c08d30413521a790794838243ab134c1820083d0471830f4906944a306197a0e7d1ba082614136a1c3e9ba0c100415ae10490e1f832e4348a19d5066083ff26a830e4505d249506080209a906f882fc41fe20d29071a859026c83193f18204990615960dcb048583a2c48820d3b0d5d4b1061fae09e505eb49106197a0e5b059d8441a60833e01056b8659c081e0def065e8e60420920bcb0485828ec13a60e8312c0c224c3e0d39818200832f45e020e8307528224c79021149065c876d4348a0f4106944f2060802139f05b1834cc3d520f3b075082c2c1d560bb89780c32f413a60a3b049d8242c11160b3b070d8376c52020a550f21870fa52030fb5075987fbc1a653e0187718238c15c60def0997841fc2ffe16e90200832f41cfa095b058583aac1b720fb90750869922fff0401065e838d41e6a147f0ebf8242c147609d30741839f412b60d5b05858222c1d56042b07dc83c0420911d7f8200826a417960aab082483a4413220f010cbc826e228ff04010b9f826a220ff040104d4832f4385e0d3304aa8224c13a60a3b048583bac17360c5b072d839f41306153f099f85cfe1be20ff106e244cfe1eda0f49020e454fe198a1b2e8c9fc2614136a0a35059a8103c1bde1dde8e1fc100414760d3b048583a2c15560dcb095782ee23bbf040104d4832f4313e08e305b182acc15ae196709cf8274c14760e3b069d8242c16160e8b070582f2c1ad60eeb072d834ac1b960e45073e82e941d720e4904c087f9c10d1139f8200832f41d060ea5073e8396c12b6090b058582b2c1d56181e8c4fc47bc32ce0401065e87fbc1a660b3b079d8242c16160acb051d83aac13a60e8307528607e17720ea1079447fbe112609d3051d8242c1ad60eeb072286cba23df136f069986dbc112609d3069d83a2c1b96126f065282b141a511b6f8a37832f226df0cbd079d870bc161613af07558274c1d060db88937c32f4295e146f89d78274c3af60e8304ad8450c1b7113af8200828ec1a76090b074582aac1b9609b90957c3a841f420f288a57c224c13a60a3b048583bac365f0f4905d244cbe19d60aeb048582c2c1cb60b3b071d847da345f040f056b8573a385f0cbd059d822ec1216088b051d8356c1ba61ebb04e94573e1bde1ab708db82dbc329e104905e5810ac1c56104704858222c1d16101b051d8356c157611f68ca7c100413521a0f06e9828ec1c76093b069d8242c1616088b07458382c17960b2b06b582cec15d60ddb06e58251420360bc509f5834cc166a0fd5044a82c2410d20981052483ca419420c9904b98368a341f08e3057187bdc128a180f86b583dac11d6090b04458322c147608bb05ad847de3af60d328f7bc26a4197a107704e9828ec1a76090b074582f2c1cb60b3b06dd8372c1cfa0d3307e18781c1faa089504e282dcc10d208990694441de1e260cbd0699822ec11160d5b0fd8456de117a11610743446de1e4a1267080d86a6a356f15e70cb382dbc3d2e0dd3051d838ec12760d3b048582c2c11160e8b070582f2c1dd60e5b059d84aec1a5608db06cd8376c1b9610490ceb83f54132a199a8cebc100413520cbd0aab82a4c11260e7d069983ff42cf615a5051a82ba411520cc10d814555e08020cbd07ff8478c1f4a0a3504aa835241a6609810b3d838243fce0e7d045482d7431e20da30b818318a3d2f040107498274c23c60a3b071d834ec1faa0e3504aa8242c16160e8b070583bac167612bb06958372c1f4a0d3306a482acc13021fe78a43810022fcf0a7306d146f9e197a0b630d558368a2bcf0e4506b583dac11d6090b04458322c147608bb05ad8374c13a61d6706998224c32cd1d6785b18799c32cf0e6f04f2829ba3ccf0cbd054982dbc1cf9126784d48411c20921ca7066282314112a0dd30434828ec1a76090b0745835ac1b9609450724834a2394f1c270e938224c2c8e0955048583bac264f0f4904324749e1b3e094506b5823ac12160c8b051d82d6c3af51c278ae3825141ad60f6b04858222c147608bb0aec8374a2b8f09a90b238242c1dd60b3b06998238c1ba60e3b058582bac144a09090434839541c920e9304324651e14660d97052b8796a2c8f0acb051d8374c13a60ac50552834a2208f0bcb0215838ac1216088b0745828ec1ed60abb06e98274c128a08e30b4d4721e11ba13108a43c382417d20b41045447c1e197a042b07158222c1d160d5b055d8441e37e20e7c8f03c100413520cbd04e9828ec1c760d3b048582c2c1d160e0b05e58396c19b60aeb06e582f141b8a0ae3048482c241cfa086904c083f0c14920d8304d083ca23af70cbd06e98274c15c60b13073e459ee080209a905b18374c33f215a5071d84ae4179a0d5d057482c2c34f20d1b066083c323d770ae30549839f23577089304e944aee13520bcb077586f0c10d110bb87638109c1a8a0e648d9dc3714121208688e9dc594416d209d50ec88732a3c770a01057883bc413621d0c8e1dc59e410c5143b84d4828ec34f2090b04848480a37b7090b072583dc23bb70a01057884c4c136209408f6dc275417620bf50ba582bc239b70bcb07158242c1d160a3b055d8374c13a60f630b244556e1f6a09d30739823523cb70af304594596e1d0e0f87053d823ec19ce0c57082dc51b414651f9b86aa855aa2f370f970be646e6e18f60a7b07138566e1c320bf48ccdc3bac16760da50b4dc224c1a651a9b8749864ac1476090b077582cec22460da48b8dc28041466099d0809825041d120ea905838730413ba0a7b049e84c7228370bfb06c386fb2203708e30bb5857ac1ba51beb869e82bca27d70dd30212857ae1c760b0b0575447ae14020af10778826c4176212ac8e75c280415e20ef106b0828841281176b85728238c192a0bc48eb5c248c3341156b869882414279a0e6a8f35c3b6c18c5166b8500825b415e20ef106d8833441281106b821882dc23f570a01055483aa4159213008ed5c2374116515ab8631866ae1bb612ab044583c4c2b591aab8641839f225570edb06ed8242c1116))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2a59874482da41d920f9e9e2cc2af4160e0a87053d823ec17ce09971a5448166157a0c7b07bd829ec11f60c97020b8d2a267330cbd073e8396c12b6090b058583b6c08760863053982e4a7d330fff1b348b5a41af60d8707cb8395c5dd20ea90554890641d6e20989c4cc3b2454d12899865e8c2661b263ac8904cc100414023819108c8e46412820d4107448260416d22829074c8266473d1391987ff8372448320c5e908cc32f46c320d93073e4d86608020a0107ad83a2c1516098106a08250415921a40920cc39b47ad1381985008228412820e8905b483b241d320999065e8e7a410c60edb04858396c1cfa0d9307374e7a614660bc3053982bcc34c20d329774c2a1c45d208fb04618265c1fa532e984398377245d30abd058382a1c14f608fb05f38265c19fa0cc307e94fda6197a0b3b045d8242c11160edb06ad86aac10c53d6988d18aaa25ad30abd063d83dec14f608fb064b8105c217a0fd29734c2db424813669854b88aa411860fd29534c3a2416d1326984d483254250209e30452839541f8a0c8904344c1a614a2042c9034c3594142a0de507f28aea464520a1e95d4c32f419060863076d8376c1216088b059d824ec40520a9305898374c2bb20f1e9354c324c1e262c289554c3aa408321e909154c2af41fce0a971a54c33f41fa60a0305e94a2a6157a0a4d071e82334199a08bd07018339c19fa0a7b05f348ca6129a09409e94c38f47c512d298500832341f1208cd1494c2384128131298632810d41f493e298adb838f4299a0bc904e485c6c16d132299614838cc5b920cbc9614c8b2473913429845d834ca4853096d1770822f250530e0b1fe483c2a40530d93072f4ff261216088b076d822ec303a086295e4c2d04130133c985a8823e24793093b09244f72636d2384896e4c39f45f221c3b072d4e7261a661e6b0485891041ba6107109a04db263702175105544eb261cfa13cd072d4cb26599208629164c4f3416753cc985058287a59930e230c104d326142a0a1e9264c280412f60887055483aa41592194097a4c280415e2131304a0821241ac20ca891a4c273415593d4985a68228c1d593549850082bc42626133894a4c29ec13f61cea90a4c66b415520fe90e75828cc10e613109524c377416ce0f67053d839ec1d0e0dfb08804e1265f2208629424c7b6c17ea13dd0593826c416f62ae093c4c27ec3c82343095c4c365c18ae0a7b047d827ec19ce0f870ac04e62608020c9504718374c1da60f430749825142ed60fc506e0824e245130a3f06ce82f7a59130cbd1358892265e120cbc9c44c224c1c920ed3069482b1417492f0987a182d0c1cf9270986cb83e5c18ae0a7b06bd823ec13f6097b07c3847aa721309a907da898241a66095507aa8251436752609847185dac1da608a504a2488267d222cf11604c38cc192a08e31cf84e02614020abd0519821c415e209fb07fd829ec16f608c705d38219c1b2e0a570593858047a6139f1852e8569253e308f905bc828e435c20f509778c39e411f136f1850082af41c1a090d07ef838fc1b3a1dec9678c603c265e33709278c75ec1ce60d5b07da8222c0856104897b8c100434f20f290a1d82c242039337184d4828cc65620f4f04eb8383c123e0d2f17b08e6c41a660c73045986a141476093b069d8242c11160e8b05e58386c1b9610491ad88cec41f6a08950434823741a3e088908ec4cec613520fd504aa83d547c2135b18771823741a3d39b1865e82cec1176090b0445828ec1ab626b186e98274c15c61fb09958c2804157a0a33043882bc413f60ffb053d82dec1d0e08c705d38219c1b2e0a5705938580468623d318459894c41a1a30309298c28cc11660d3d06ea8328c6062194705fa82a1423e23e511cb08273414ca0e190aac4d0c6146609dd043987b6c16d13031869e8328c13593fd18500826a4157a0bc317c882b8c1ba60a3b049d8242c11160e0b05e582cac16760e1b0824834cc18e6097306b983ed41e2a089504348246441a2090d06868247c10e212f89068c100414020a331f288bd84116621510218821c41b620c99070f829242226098106a08250242a33c5105784f94614020abd05ec83f641a5e08710578878ac19093c5184fd829ec1d0e245184ee82da270a320510485861c45fc12051851d8ba441ba52f91865e896441a660b3b045d8242c11160a3b06ad86aac13a52591865e83f0c14e60e7d10708274a7d23369113084ba461dc63c109b48c325411c60dd3051d838ec1276090b05858222c17960d6b05758386c4fc20ad7128882d3a6e230e5d06d949c461ad60aeb070d8944266230e6b059d834cc12460b550782494461352104907da829541aaa3e1184a2821a412120fc49308cb78454213a118691861c2542313790c3884e245fc13c1185198353c139e2f61177083674602316011008c22f47fc308dd08c84bf861cb60b3b08fb49f86080209a906f883fc41f8923e186e9857ac1f892de185718374c1476093b04858222c16760ddb0b844bb8613ce32e105bd836c455c30ffb05784cb8619ce09e7053d82dec1ff60af1077883ec43d5930e1842e877b241c31eb1072d4fd8627120b3a97b0c365c1f2e0c57053d835ec11f609fb04bd83e1c15e2166b0f004e58610e20a33103082bc41c7a09fb07fd829ec16f6086706cb8295c13ce0dad0b00822cc117a0e1d06ea82bca40c30a33043882bc413f60a7b078b8365c14ae0d530b00822cc1baa1bea92d0c26a41a2a094494d0c26a41a3217e890d0c32f41b961c4907458320c1a7609d29550c68bc16de3ca09150c4a343c753ca1865e8d9041ba60a3b071d824ec1a76090b05858222c1d160e0b05e5835ac1dd60e5b05758236c1bb60dcb1310826dc109e087d08a684124130a1c3e9310ca70457822fc104a28b08415ae34209610c2614275d342182008659c275e13eb0584867541d42098097e0c100413520df105f8834a257830f351ae0851fc161e09e506874d706128a104905e28b10253832541146083ae46d820ad708244db0615ae) (ReplayFast.packedGroup 6 0xd97054b88c361fa60433055e828cc10a60a531e6a4a436157a0a33020982f8c5c1b0cfd07c9822ca4c1b0b491faa4e83613520e5b06ad8242c1116041b0215841243d09380d85bb82db41fbd300d85b98bfd432720dba97fac100413520b7305dd83eec10f60b0b044583a2c1a160fcb05b5837ac1e56086907248326410ca0e29103a82e841c8a0b0904c04f3d61cee0b6d04774d3d65b6a088904544e3d62f360a32947ac269c61eb36350477483d6083219ac9fbac3b1c178e0b45049249dd6279a0bca9dbacfb641d512b758200826a411920b1914c24b5d6167a0fb10a668730415920ea90500825b4117a1a0504f38250416f60a2107fd833c278eb096d17b04b1d649920d8905b4491d6088a0e769c3ac39b451512875878a83f1260eb0d590714481d612aa0ba49fdac39b4456a164d06bd8eed6110e09a7155a4ced61cda20b491dac24a4156a0b2896dac5ce4139535b5941a828ca4b6b0abd10ea886d4490a0acc90dac280423a621d506c683334756b0d4d04a04aad6626a2f14995ac8754086522b585198361c1dce0f97045e8237419ba2034985acc4d4416b11a30f118d8d41d520aa906bd8361c1dce08bd020c8266416d13535871984aac1b453935867e82e341281313585008104412220940971ac35ec6c6b0fe7054b88f52746b0a3305f383f9c14f60d7b06738361c1f2e08bd141ac3b7415ba20358f7082da27fab21d506664bf5619fa0b8d119449f5614021a8315eac3f841c22094091eac2af443aa3669021983334159a09430681833f243ab10bd055e4fb56197a09d306e98324c28593ad5855e828cc1ca60c531e6ac33f41bc608b29a6ac2224718124d585a783d941cdd28d58b588c4a261ab0f1d064e8273a7eab0f0904c04bd561ab218f1079449d5616da1eec9daac287c1bde040f056b838bc12de0aef05a789224153a0ee506ac83d6c237a0e8b0545863c274ab339504774a95613520edb04ed8242c16160bcb069584eb270ab0d3304718569260ab18b919fc481561ba609d316448238c4f2b0f130abc4ee5615420ea104324ce56081e269491cac2db45cd219ad1b64835ec12f608870e758852413f619cb0cc84da564d5209d2934ac32f4482a0a6307318258c1bfe0bf3138a839b43d220d7b04bd8221c134e2f1587548bf1415512715867f828041cda1e9106bd83c7412f6088706538269c1fce0897066983aa4155233c5051d83124618a090b05908316c119a084d020e490561cda1e9106bd825ec110e0ca704d383f9c112e0ea90554828245f8a33c5050082af4618a0d41051082e241642158b08e9823347a520cfd04268ae1415fa3f650cb88e394568a33a49c72cc39417e627649872c3dfc10da0ef69fb2c90a4295a0b3d1a2249d96528a2a4507178c994688a09990ce5890a4770a0a7b05d38273445720bc31d32835fc10da0cf69d32c3c7433560da29932cab641d0e2cf9053d895141c4e0ce705fa822f418aa1cf505ee832cc574a138917fc4ae96614a2f9099d2c287c528a2a4507178bc9455b20e8705c38b3e414f60b7b12a28389c19ce0d4704bc82fd4117a3779062a873d417ba0cb310528c2961e3a199c9052c218c2cf22ff89792c1004197a344504cc82a6433963b85053d82e9c10ce09cd04d682f0c10c62829076d8376c1216088b072d8336c12760e7d141282a4c404a09d3174282602504b085f1812c3c7433552025854983ae41b052fc5850083e24128208e106f682332678b0a011e948596c16d2393904cc83a64159208bd04a08339c15ce0a210590872c414f60e7b08c5823341aa60fa7069682b741e5a19469862c2804157a0941047089a126e8b0d33044982b4a768b08e507374ad1617e60a1e99a2c453414be328506ed83a4c3b59254587648335437b129458200832f4081a0a0d051f8327c1dc60f1d1f7c4a91611fe114d04cf8ca141dc613589a22c280416d20e8704c3829ec1cf604070483821241b0204289dc2c2d9c4b092b8586ef8337c17e60f1d1b7c4b61613aa0bf512c2ccba41465398586a88a012530b0f7115e482dc2430b0e1911024fa1615ca33f89742c21dc1e3a08b69342c3334119a0e0307c64ca1613fe0f1d047f4f2161aa2169d05b84d216160e0aa89242c263419f93885865e83bac16760dbb0432834cc15060b729382c395417493b0587e582c2c1495330584d482f2c16360c5b059d836ec10d20d33072a810f416e60a1d0711831324c0b0f0b14148222c1c4634289102c10641d52088706bd8349c400a0bf49402c318c362a08f89002c8d64577221b897fcc32f41cb60b3b06dd840641cf933f986e98274c15c62b3896fcc28ec1276090b044582f2c1c3616cd07da4fbe61ba611b107764dbe613520e15068a8337c113e0ee311f04f3e625020d32967cc28cc1d0e0f87053d823ec19ce0c57045e834f4362137798500828cc33960b6907438261c1f0e0a7b073d823ec1c4e0ce706638289c18ce0c5705fa822f41a7a08b306598d6e46772158b0a408538c11c20d61055e82334199a0e03067e87984170625b895dcc39b411dd33b9847282b941f3e1481074f4d6e67b92322892dcc28041b920f61064282f5243730a3305838730414f60cf306cb85f3255730d510f8a4cae613c63710915cc2cf41cda08bd067383b9c14f60d7b04338221c135a0a9905544dce618f60e870fd582da256730d1310348fda417de32d9073a8107c6271393987548ab6415513139877782804157a0fff181c82f6408720daf0505858041f5e0b970749839ec1e5e0fc707324c0e6197a3cd911ac8282c2c020d9707cb8315c14f60d7b047d82c1c1f0e0ea905548ab646db23099072f4fb663f56098905b44db661d260c9317ac8c8a255b338990a204cb66083e34d91e6cc3ffc362609ee9a6cc3bbc125e30d89c6cc21a41caa1280986cced64197a27591d644bd661cde14810ac549d6619260a1e9dacc3d4c7d3228991eac48d661ffe09ee9eacc280467320b031154835ec1b0e20591e2c83aa415522a5904a0837241f3d)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa33121482cf41a7a08b304ee82da41d0e0a7b077d827ec5e920af107788dd8e195a0fd104908233256c70f63074a8dc4246c708f516b14f58e2cb6391c96b1c2dbc17de0fef056b8103c1bde0eef104e8dbf455fa3a3506bd88754110e09a707ae8868c3a560a1f05f98fe8c60c7158b07728aa8a7f4737a3139182bba6f4733a31661833dc1e3a332299d1cf68c798609ce9ed1c2804155210b107688250411c2092d04664868e143e0bf30c1e8e28c4546158b1551ced1429020b4e9151c9dd4494616cd1e1182d3a49473cc3067b4e28e1dca27750824839dc7e473b2305774bc8e15e20b6104a049c8e153a33229d91c2a745a46332386e983d8c19c635b89691c28ec12763a2304858222c1e120d0907058352c2e4618f107b84e88e14761a7904858382c31e13c239fe18107c1dde0bef1b7e835ec110e2bc305544ff0e083e0eef05f78827473862bc386f283f941cde0a6f144e83b8c45860c629ce1c2fbc6dfa0d7b04438269c1d522d29196149b0e117a09990e014ab0e16762cc89961cf30c15dd22c3948e8ac7279870f1d0ad54b30e17f230fd06f78287c17e62e7d14be85b3450860ce1073683b5c7a852b43877383e5c2c02105a9ea1c2af414663c4318a1823f41e662b8298a1c2804157a22430706824341ebe0d3f055f8fdf4087d224385f78ae0a78870a0107208313c1b1e0d6d15c14a10e13520f710f60838c410d2365d0d608922425092b8386708283c083e0eef0497833bc08020a01137e85c841ade209d157e8dbf41af60a0704438269c1c2e086f05a78c80c11ea0af504ba837941fca230305b882d04130208a104a0858ac2ce5230382008280413520d310718821a413020f5d0b2d83da41a82084905b48250415920ca89901c280415460aa907548b4a415de3dfd04a08510411c23b45046683c74151a19ab05618750416062c289efec3a2417120a6f0ac58bbf42cb60b69078e8246426952efd84fa87d2a6dfb0f9719be49bf61a860d6f157ec8674413a160106cb83e5c14f60d7b055383f9c683930fd9f1e837bc46f93f7d846682a9c134e0a7b06bd8365c66fb1601157648df6143e2e7d0b6682fcc5cfa267d14bec392c22e2090b072d892225cfb042b121e861824cfb040104d48eef416e20d310718821a453ba0a9507a08fef418c60a5d152a4fef649120e5b0485824ac42793bbd8200826a41ce20c5107288a77410d20ea106aa8bcf416860f431244841f412b60d5b048582c2c1116041b075d825ac117615010482834cc1af20fb50469860b25e7b103d0fcd8318c1af20edb04ed8242c16160e6b088e826ec110a10a105b1860b2427b0a5d05f44f8f6707a09ff05f985f741db60fdb048583a2c17960f4b0b668ae72487b13f112444e0f67fba1dc308ae8b67422e13fdd84ac85b3426ba042b04458356c5b3933dd872583d2c12160e8b059d83f6c303a0fa294eec10041302160306f04fb7610ce0c67053d839ec19ce0b97082d4cb76157a0fe7054b8d9a443aa0e530b9e810ca51bb0cd905a74c376659a3134906ec231c198e0a7b073d8339c130e0b971d464cd7611760abb044583a2c1e160e2b18ae4e57611e20f7118aec100413520e5106288548a6cbb040104d48356c1eb6088b0745810ac1516345d843486b041301385d872d8356c1eb6090b044583a2c1596042b05458b132573b08f107b88394418a2172296cec2dbc5339359d8b2483b4a4b3b0401194e82602533b2489050f4c676134e363490cec35b4746a2aed104e835ec134e341c954ec227415dd329d8200822a41e52244d06d086f6c1795389d878a83ed2513b0f5d05774c2763c2a0e28904ec25ec340a0d7b06c383e5c6b693b1d873082a12563b0edb06ed8242c11160b3b049d8dd124a3b0de51c9c4e4761fca3b74948ec3b6c13b60ddb05ed8242c1616088b064582f2c15d6093b048d8c9a415a5341d850082af4159a0ccd054683a34756a0cfc97f6c25ec340a0d7b1df6c2cf41b0e245119b648fb6626a097b0d02835ec1a7a0b3d11b64a7b6145231ed8500822441b020f109776cc4d41ada097b06bd8abb61b0e0ee707cb8ea3279db19611d6a4b3b616da3ecc9a76c2db441ea23949c76caf54140128ed85ae836ca61db0d510516483b6149a0e3d045e8339c14f60ba7043388d2266db1d1d051948db61b0e308c9eb6ce3d43d212d6d877982fcc116a0eb506da82ed4303a0b3b045d832ec1576090b04458322c1d160e4b0565824ac10d60f0b05d5838ac11de0b6f13d64beb619b237ad8d418c2d24f5b0d6f020f82fbc1ede0a1f02078283c1dae0eef049783e74785a292d1e7a839dc15b2258d020a82f94142a0a6f073782d3c589a040104d48338437020d7b04bd8269c1fce25b50577822241a520aa107248260410d20b4104ae82fa2525b362d0c7882d3c19b20a151c164d8b6080209a907b8823c414a209510a914f0b61dea08f518e68cf346f99382d8670863c4676a0b4e9016c26a43d82176104784df361cf20c6f07c28648c10dd33cd84d4839b4350630b505a7863c43d8210b904544c73679ea0e771f66c788c4faa363506bd8eb361b0e3c4c9566c2db44b1932cd863d825ec1ef60a7b06bd823ec19ce0c9707cb8105c1cda12bc97a6c5a7411e1374d8d5882b2a4e9b1c19076d4ed3618f6097b053d835ec19ce0d871a464d536160e0f8719264e5361e523f8d04544c53619ba1c8690a6cf1d47c9b3fe112144b9361466096d1126499361e8208c105124a93619c619f89926c2e744719224d9818876aa789b0ee71a464b1361e5208a91226c100413520909058486fa2409b08fb07c34fe36080209a905a4849a24f1b27750b664ee3614760dd295c6c861474a9338d96c682d5a471b2c7507544f636142a20b496c6c86146729358d9e3a858024b1b27d50f118b8d43701318d850083e5c4e120d7b070883f843a713a8d9ada822f2551b0ba704338273413593c8d85368e8d44119348d84b689236117a0d3d059e8c23671ea0b689046c38f4117a0ce70773829ec1af6) (ReplayFast.packedGroup 6 0xd331ac983a5415de15a5155a82d74169e17c1082485a127bf70fff0677882746dfa0d7b04d3883ec3afa1d2b06368348c1b4526fb86b18f5ec19de209d07ae8dbf415de0d7b067183d8c134e337b107dc28046f360edd049683b4431622f2304664cdee3afa16e90ee64f5ee1b9a2c3b05a7828cc759a0d7b062382f1c084e09a707f38aeec4eaa2b8912148bf2c17ba0d3d0577822cc4f360ce307b1821cc14762f9105fa8242c18aa2ff895ddc2af418ea0d7505228644c3afa11491785829bc56760f35074a85ba43b9a0afd067187fe419fa0aef04e98474c1c9a0d1306c68333411720a431fba82c9412ca0a090624834a2567709a90f1c8e8ec1b460a230e64891042092090b04358106c1f6a0d5502028cf2410d13a3b876d8376c1216088b11e48910258773b4d1d66835ec110e09a7055483aa4556a23130577829bc6ed63ee295edcdb6c11de0b6d050f8562c768a0ae5077282d3c64e6148106bd88ad4732536db9676823ba4db70f291ba682e9255b70b79160d834e245b70435047283414319a0fb8926dcbe44371138db820d8386c1216088b070582f2c13962c4c93adc25ec22260d7b06348506a46b7201105194f56e1b2e0c57053d823ec19ce0f8711c5822f242b70ee505a74f96e29023b44972dc26a41796086906848368c1bb613b111da4f16e13ea16011a2dc365c18ae1c8d053d823ec13f60f87150d4be6e1eba0b8e9bcdc4a341de1279b86e98274c7daa0f6313ca48e6e1c160a8b048583a2c1db60a3b07ad8274c1ba61be70c344ba6e4e9a0ba29b4dc372c33463ed49d4dc34ec2ee12a9b820a82f9414de34d507374b26e13160d8b048582c2c15960fcb11f14826e1db60ddb04858222c179609cb11f14ac6e1f3a3fd4998dc2b0c1e99231b8784869e41ba60ce307b18be443d71291b8a868287a62370e5b06ad8242c11160acb021586ae27437165b09e04a86e15e20ef1075886b22783735b506d64b06e080208f9076082de270370e0b07858242c11160acb021588f8a6fd7040104d482ed4303a0b3b045d82aec1216088b074582b2c1e160e2b045483ca41e1236eb868486fa24dd7396b1c2e8374c3af608e306998bf8469d708bb055d8242c11160e8b056583c2c1c562c4c9bb5c902c5f5638ab07b7835bc1ffe0ed70507827bc15b23a6a9cb5c28ec1a76143b048583a2c18b20e0b06e58bdc274d7092f177182fbc083e3fab04bd835ec1f2e16011435c2bbc11de0d9d115a4feae71da08ee97d5c3ffc1dea09f5047a875f4081e0ad705b78107c1dde0d6f05f7824bc1ede0ed70507827bc15de08ef06ce85934456a0d7b04438269c556a2f0b05a74e2ae1ffe20ab056c827ba41570fff1c858b4ac1a6e0e8f07af834fc1e7e0abf06df8dbc25a570fff1f15827ba4a5709a90471832541b660b5d1c6c4f8ae17de36cb1be583bbc1ade19cd05078107c24820d7b04bd8221c125e3de315c48bf2c69660c7e97e5cf934146537cb8500828cc1b220b9104b4835a41f6e0cb7067882e7413f60ffb053d82dec1b2e09e718084db2e14022b4b06488364417220f9104b4835a41aae0fb7065b83d5c19e209fb1785829ec1bae086706cb8b9325697224b04f8829a41cd20957072783e3c1bee2f0b0487821c415e209fb053d82e9c10ce0d9704e68b93244970a3313c58335c086e0ab705db822dc44120af5059b836745ec23e4c93c5c28cc1ade0c5d020f8f62a47170cdd0fe04f62e44120af518c58263c159e2a8b15504c62e14663c1115508aa2c17ee0b8f06ce8853255172f0b16048ff4430e20dd304e98bf841d8a090b020d893c47ec20d329785c984411c60c9506e9828ec1c76093b048582c2c11160bcb13884e42e14660fff07fa824dc151e0caf05af824fc167e08bf075f828fc45122f6117708c04248170ced07718374c14760e3b049d834ec12160b0b044583a2c1c160bcb06b582cec15d6085b04dd8386c1bb60dcb05b789f4c19de24b30699831cc11de2273056b83ffc61662fb319398fdcc15b208d905e74fdce46b2237307ab837dc199e08cf06e7881ca46e70a01055e8d9cc1c1a090d069b83a3c1ebe0d3f055f836fc61c1367387778283c1dae0d6f14394c9ce2b9a0b4e9139c100413520df1020482bb4179a0eec9439c2fbc083e3db29039c10bc145e35b297d9c26a42092088919d883ed41a5208950d244f6ce6b66092f1a594d6ce1466220916598353c1e9e2f6104388e14411660af105e1827ec14f62151059e8aa32596720b302004d2ce10ba24329259c38cc192a0e5d1c2a4c2ce124618709059c412411122aa117b8834a4118215029599c21b410fd3333992983d141dc62055051d838ec1276090b05858222c1dd60b1b062d82cec13760e1b06cd8974c486627d305388964a486725930920835ec5ec2097b05038221c134e2c9293e9c75f42f4623d31029823da47a71913067783c546572170892e9c3ffc1b9a36fd104e8103c1af6088704d38934c1cee0c6d1e69823d450253cd39ef188a8474220c6e9269c100413520fad0b668df8c4a3a0e6f07498854c1a66095516fc8225410d20cc9021e8287410ca388504308313242a709a907198325425020e550434835742b49325398298dbf4413a0a6f06bd8d24c110e09f51eb14c14e732625929029c21b43afa097706d18248c6b260d3317c882cec19c6090b1dc64d64e1cba271292c9c7b3419dd399397498490414de0d7b04bd8d24a5d2709f505378a44c160e0887053d835ec1d0e3c4c9649cf78c4dc5349387f28b6342c020d97062b829ec11f60b0707c38e4724e270f63074a8569256272d75020c8d11246270b8904c48dce414f608a705538c31252270fe5075482aa4171209891b9c829ec13f608a705538339c60260d7b04bd873ac618a281384fa8f68a60270d8707cb8e4742c0226c29bf1c3e1c2cb608fb062b8580267c7209d1c7648f8e209213bc9ef1c2bd42c0219ad05548a5241b2d29e385198361c18ba19c09f71c3c746dc52ee3862e828ca6dc718b9199149b8e1402)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x341f93758c7bc32cd381f850f833bc082a3b3705374ffbe433a2fef9d1a887526fdf276f0c788427430392bef95dc8eeba67df0cbd076182bdc1f9e0b85174d863c273df1a430c784a7be772a040098f7c1004135230ef045483ca41a920e4904c08382410d20bcb0485828ec13a60dd305498960261df0dcb0745834ec13a637cf06e949dbe303a1769143b4adbe1cda14dc99b7c690c4ade090b072589dd46c59256f85e58e1da72df16cd05e5838ac12160e8b076d82aec6591266f87cc82da274df0ddb07ed8222c1d1609cb07a5891ba68df2ac30431491be1e523daf04544a1be143e0cef04b782fcc47363b2e9bd7c26a4122a1ba29dd7c24bc12de39ae99d7c3f9c152e32b49ed7c100411e20f71056087852735f040f10d74a6be1dca2df70694486be5e5e3caf05a74babe1a4e0ee7045e828cc7ada1e9106798566a795f0ee507b2833941ede0a1f0537823bc1cde3fcf196e4bcbe1fde0def171782d3a765f086d13ba85a747c5d232f850082af41282094d053083d34151a0cfd07218f06a7c5f16cd1b164b8be5f9e0ce1073b82e1431e20f0b0445822ec303a239b18178b19c7f9e09a69817c287c734e2b769fe7c35ec56ed2fcf8cb889f3a6f9f0a93132049f3e08023b77154783804419e0ef705f988e6c5bee31cf176784122639f08a907948fe345d9f0bcb0215838ac1216088b074583b6c14760d5b055d8374c13a61be70bf3834ca419f0d5911a78287a5e9f09a90434821443582097107d682ac2469f040104d482fcc2a1a2df71375822a41e520dc1056083824531e090b05e5826ac1cb60869073c82c6412e2094b06a582d2c1e960b0b04458322c1d160c6b05f5824ec12360fdb06e98274c53421be707bc83652531f09a907258a1dc12e20fad058c82ac4760a08689547c39dc1ab2348f15a28a46c7a1d348f82008396c1ab60f5b188d8242c11160e8b072582b2c08560a8b07948a43c13013d0f82008f7dc13023e0f16fb8287a521f09a905248f5dc10d13e0f845483ca414920d49050f89bac5dee380f04858392c11963d7705444e03e13520bcb07f5821a419d23d7706a582d2c11160c8b049d8246c2ab53df791cd8287a5bef0acb06e58868412160e8b069d8374c21522440977bc32f465ee0dcb10d083a2c753532f784d4832f411520f2906848292410d20bcb0485828ec3ef209d3073e8320c37113b7791bb839da56ef0d8707738923246ef0d59193b4f5de080209a90474838243c2a097094bbc28041f020a41021f8dbf41af60afb04d382c4458cd32779ccb83dbc5b6e247704368ba9a48ef36e706774e1de2d3a362c943bc100413520e4b0565823c41ee208a90794823a415820da1058c87a825b6f0c6f16eb88adc303a0b3b16d38242c14de0e4b171b823c41ee20b9519ae821ba456f2b371d9b833bc348630b7045482c244b3930b785658272c1216088b05e58352c6c593b379a7a8a272566f0a6f171b82e541f2a086f0f48835ec1fce0a9704778875477ce0432971bc2804157a3dd7047787e0c3c460bf506ea8f5b41af60ca707f382a5c51ea366910ea810cc14260e13067e8250c1e9a042107c64f75e1dba1d3a96ebc2af41466259304778e8d46dfa21d51d0d835ec513a0ce7054b8d9a46fd60a7b104d810cc1a260d9706b18eb541cde0f49079482b2c1d9609cb048582c2c11160bcb07758316c167609bb070d8f15c14de2157850983f8c5c192e5784d483ed4250208950699821a4087a300c9e2bc100413520cbd06d188e5c1f6a12810432822541a660a831982821a4087a0861050e48e5e1faa35969ecbc3c54494e3597872a82554482d39979e338fb9c4f4e3a351b7e835ec15f60a9707b7831bc63da0f8510ea8d9a410de043306898358c77ce0fad144e8dfac74360ce7053d8826c1b2e3ad5073783d241e520acb07658242c16160bcb06b583bac15b60b3b0575826ec502e0f1512538cec41caa2417869984cac2f812817855e829bc1c8a0a13103a833f4160616429df3c979c6bce0a6f070982bbc6fd60c629af3cb69c363925e7876d83f6c12160e8b07a58ae727dcf0f6f10d38db9e746a36fd06bd82a5c11de21d51b34810cc1a2630e69273c3eb41e62117107b84c39e513a37eb1d0d8339c14f60d971d6a839bc14aa0f49136d83ca4159609cb04858222c1ad60eeb070d8391410ca0fb5094082ae41972089519824f19e6b4e30669633c2804157a0e0d0486823341fbd306793d38dbf41af609a707b78c3d24f4f0c6f12c9833bc1f0a086f06a88bd325b4f34eb059d4d69e1ede31a71cd3c35ec51e929a79e768e86a634f36fd10d3c964c19de2ea78c30845c4405926a795998ea9e159a202706664ca9e124a1a1d06b18282474460dd29253ce36c713938a78538824bc081e20a787f783dbc4b8e08f5047782db4664d2b279a6482d3a664f3f471193cb9a457120d7b04bd8269c41f631269493c3254657131278500828cc48520b3d069e822cc13ba0b690743829ec1df609fb077882bc46a9237629413c64ac1d2628d49013c28044f8e0abc97e3c10041182190293e3c39345fa93bc7850082af4563621d5072682534726a0acc92e3caf6c558e0e8504c2823bc16da2acd06378f31c698e38ec9563cdb6c458d32c79566823ba458f2cc704774f31e17f231469663c2db4418d34c784bd835ec7ada1e9106ea86e6a418f2f471fa3ced3471d92f4784b78c61a6e8f2d8d063a811145a8e2e4699a3c8ad41af6097b1dda4b51e413a36fd06bd8221c134e281298a3c21c47012278905784b91e14020a331da68eb347a520d7b04438291c194e09a7044b82aa41d522ab511898c31456260d81074482c84727211d30743821e414f610bb05b38254c16660ddc98c3c28cc143e0def05f989bec1ba60a3b049d8242c11160bcb059d836ec1c360d9b06ed8f7ec769a3acd06bd8221c134e340713aa8ae2448520bdd069e82cf411660cb30439827741a660bf505b483c4c18aa0e8705b9829ec124609fb08f6831ba680f19130ebe8368c1246) (ReplayFast.packedGroup 6 0xb7107fc8381411f21b1507d156f8612960f4b058583a2c18d60fdb047c810141f455de184d483a54152a0d3304348248c1a620b7106bc8cc4493c3167907d15c7861dc661e0a8f0c3f7416e561e19cc48d67283c30bcb02158242c11160edb06ad8922418c566e1865e837f419f17ae1865e837f41dfa0a24a570c2804159a0ccd05908a4a285c33bff07da5f3861c6a09551295834ca99c30ac305665d3861b0e0d2704738b61416d178e1adb09638679920a1f2470c39b456ee2fed06bd8269c1fce3bc6afb0c227415fd6f619757835ec12f609a718ce978841ded7b6184bd9f882b6c30f5322b083a14130a0d850736865c418de086f18c689d6c2c021ddb18a69c5828ac30e6d23309458419de0f5d38b0c3c7415dd516186e68964c193a0b4f249082bd413ea6e211c7f8d24c48654661bd508373412de0fef0207837bc34862775064e82d3ca8c24921073b85b34c8c15461b71091a82c8c32fed32d0845c48d420401050082af4456a3d5b06bd88d6c134e0a67073383f9c19ce60a1053d826341b1a202705d38219c19fa094106668273411420b8304c083ab414a2106ab2d0c31bc5fda46a1115a8f56c1af6235b04d38299c1cce0fe706739828414f60ba7043382734e64146a19f7182bbaf543096f07f78103c1bde0c9d067782d3cd94227750b668f08ad9430cef3450839dae94309a907ea8355416aa08691476834cad1433c5b07ae93482e14309a71893542861cba1d70b050c2804157a0acd04668474c8e42094d067e823b4b641472185009a88415795b2184a08280c1f120becb990c2804157a098d06c6833f412820c711ea4534866dfa209d06bd8269c41f608f516a38c352d24309f51ac6524865fda3acd1ba3835ec11ea7e2184d39788657123126b710c2bd42c020d9707cb8315c14f60d7b047d8d532d4430e3d05268e1d441da1f8d07c1825041ac21b8cb610dae041de60af504fa8580414160d9707cb8315c14f60d7b047d833ec13f60b0705538285c12f60f8737a082eb4be820a7105c29070458ce040f050f837bc125e306307f79a70412de239b0c78823bc4b260b4f07ae8d8fad383096f11cd96304649a363f04775070619c236bf049795b02dd830d59195389bac165d56c18200826a4f9820df105f883ea4109e0a4f04a78e5fcee8209f6be60c287c1bde0fef2a608a7b4bc8154c1989a8856c12de239b2c60c2d3c1ab22593144e943060802231b04c08d23c5ded5f419b5f97502de830fef020795d02ee830d5914d755d061bde634104c282e141ede08ef04979950471da1970b1a0d6504ba82380d1b5f57506125e554104778e3b41ced55419e3a839daca833cf5073b847ac18dd594184b79b10481025a413d2093904125e6e412f20ce4fc159d6e41989a82d3a9c830d59050f83b9447363a6f06315e9069b0236bead20c2804157a6841262083564143e0cef077283d747e456c418670981029883092f05a78e4e4649a0a1f05778ed147dc56841870682434e083043f2ec083f7ac0831a430c5c863c4125e578107ef839b458cd578185a783aa47db20a1f1f42829bad70338a7121f828a41fde2f7f07b7824bcdb015d8186b68fdf2db032bb929805360681022b6ebac0dca04ca02396f02008939c1ee2093105989ea0412160edb04318b3241e760abb058583a2c34860a4b071598202f503040107058312c17966080b940c10041be60bb50c0e8981449ce0b3b079d82aec12160b0b07458392c14960e2b07b8824c41662608197a78260281031a432d8082ed4303a0b3b055d8242c1d160e4b07158d8b2b603278d19b75ac061d4229dca580c22ac19d61b2aa980c65c4c8020ce13300839dcc2020ab5075a8103c92016501872583d2c12160e8b07ed8d1ba9203096f1c9f8cdbcac01610182079f80282032fed189a5f806dc020a1527005b8066a7e4e019c9f8827450dd5601904e833bacc030cbd0761824cc109e0af705d1829fc1db60fdb17768242c1d160b7f070582f2c1e963e2eb200cdffc1aca08f5050a83f941bde600105f98ac9ac003040f050f829bc12de30549bffce3fc12de23fe9dffc246c19160bdb063148ffe1bde32ff1b7f8b5b43172367f177f8cd1c143e332305774bbfe6d2a097e9b7fc33bc11de23631ec68b63265ff367f1a7f48bfe140a098104608aae269ff2b7706bd888fa71ff0c7b0e018681414f609991a424bdfe175a2b7706bd825ec110e09a7070b865c41cee086d04b78c5fa72ff0c8f189a8263a62ff040f133f485fe132a15709f3fc3d54087a0c989b3fcc2d411dd267f9c5f83594142a0de507f28dafc125e3ebf1593829bc1cde08ef12c982fcc385e313507ae82bbc1dc60dd3051d824ec1216088b05e583bac16360c5b070d8934a7d7f0b7f1a5f827fa6d7f0a01055e82a8c1c1a090d04be82df466360fde9a5fc3d7417e633449c5fc3dbc125e2d3f05bf829fc6fc637ad19a38c4d413fe391d111f82fcc54892d3f929f8d4fe6f5a08ee929fca4fc727f313504774a4fe447e2b45050f823bc668e363f8577866ac39b63332951fc21bc1f0a0c6e911fc287c7cb6158a961fc348c1aaa0f04921fcafbc1aca08f5043a83fbc32e2271f05d68addc1af6097b057d8291c134e0fe71cef82d3a4bbf326915cf4e77e1bde040f073b8356410da3f5f0670863c458ce0f0b0445822ec12de181d11cd8287c4b2608ef04978875443393f5f84b788d7c17e6181d050f8b69c082a0a6e91afcdc7c143e0be5020a8a5dc4b260e6f0477824bc14de20dd10ea8b69c70ba38db10ce8a274111208a9056583d2470362c9b048582f2c673e279f072a8b96a4f3f1281172b8ae7e13260d3299cfc2f0c4b3e0c6f04918295479f1259f8200828046d3e098106a082c4418e23b1c9b4fc2804197a0abd0450825041d1a0f4d04268393419fa0c79057e82a141cfa04310541831826e3f239b1a0f49c7e197a311f07618213c15ee0fcf05d18cfbc1ab20edb0e0c8e9ba623f096f0207839dc169e0d591bf78e7bc50ee336f04858382c703e)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb6f39688350c433a0def07f78103cc9920ceeb4e4c257c1dbe09df20e45472617f2096f2b64507261dca0d5939688debc9d9324890a388106aad93040f050082af4d1920ff50706824341c6e0cbf04df9fa441f7e0bf32c6499324e9930b771c06877b2c9930b85043683564d2a158c9baa48333ad1930def36a483fbc15ae0b4f37a48f3d4798e0e76b7a4c29c4170a0d592da482eb410da640912c956d2616de6b49a1a49a94498a20a1f12449982286930cef06b699022ba93090925805b52614520fef2aa45d5261bde5549a2448107c125e0f6f2a448ae341a860e2f232482eb456ee34c706bd823bc1cee09a707f3886744d4d464985b7823bc433a040f0cb8839dc15ae6b89050f833bc17e62489072d8356c16b6090b04458322c11560ceb051d810ac117608eb0b6699e4419ba0aef3348835ec110e223f075491a4413120a6eb5c4c287c081e0cef05f9892241cb6095b06ad82d6c12160b0b04458322c11560ceb051d83aac13d6042b045d823ac2d9a67911fda82804e9c20aef06bd825ec110e223f075482aa4189246910537839141712148104a0839bc11420e9338445522611de648987368beb28913041f049783dbc69da08eea444d1c24156170898c618c4a2a113040114f78993413017f0984ad8356c1616088b05dd822ec25920d32a384c36841c517b0987ff92c24141609eea584c3ffc13de0a6f0737823bc1f3a092f196e835ec1b0e0a0f07369c3428a130a6f196e839bab213041b070d8242c11160e0b04e59042631e27ed0bf04c3d2414aa1df106945382673de7580bb04d902419dd56098b8e88752cc13086d06ac9e942f4131049064e82f2c12160a3b06e98274c1e260c930f8357026193a18f117aa8c46c7aee113cb204c35bcc011440984d19c542f0130bf32d78560261dfe2afd06a19b0841eba5f60b004d9fc41de60df505058f324b5e20eef06a18abf2cfe37bf1067a98fc2f7e379f107778abf41ea60bf306a196bc2c7e329e324f8835ec1ea60bf32d78825ec134e0fe706a18d072f3e33cc907778ffbc143d49f194f1835ec633a0a1eb0f8c2a7449120e5b07ad8242c1d160acb0545863c411520f091a4756bc61dde0b6f0717825bc1ede62f1a678835941dca0d6f049792f4299e30fef06b7913c2a9e30401064e958c289e34f71074282e14141e4cb1104e8dbf41af609a70497865c4b9625db0a7b8c2804157a0aa322388376408720cd705fb83fdc175e0b810220835f41efa7c7104d783234e2e245712cb88a78a8ae30aa31b7e965c61af609a7070b93382e2e30ce1373882b641a226c21064e8353adce30a772538829d416ea0cf5077a9fcc4314a0c9d3760529c66dfa0d7b057d9f4c414520b10be38db1c41e3a6c20b638c216415b20cd9053b922c41a9d4471a6d88283cb76158718200826a4463608a91b7583ca2c0e30bcb02158242c11160edb051d8356c13a60dd3067186f9c49b55bb1856b9e74410b20ad906f7839dc081e41b13f98576c668b61601107d536c619c20ad706f78283cb3620f5d3658566c6dd627eb1104e904c4169e0d5920d8d22c451397eb1842c9a2c451396eb18200826a41be20bf135588336413ee62b13ba05aac6d842209d2098827dcc5630a9d17cd50ac619b2209d189a572c615b233e2b658dd2c499630ad9073b5d2c6d842209d20988e3b418ee0a9d067b5a2c6c1627f30a458c2a74c162239b0c78582c6153a239b28605fcc61dae5f31a99883dbc1cda773185a783364b662209d0497904c2b6634b3104979e74296630ce12d80833baa6630bad04368a374fa636c2105a79e4c4087e2b4306bd8269c1c2e36bebc98d24c4155e23ed3ce8524c6413a413107ae83c74135d4131989a9e742fc630bad1b71578c613520da9051896742ec63085d05a7558c65bee239b17aa863c41692234f04c0528c61ffe0d3315b183a546a6a271306368288c1aba11e516fc550c61a4635352c18834caf0630ea107dc560c61e260b5528f0520c61e6a16cd05e5828ac12160c8b043582eac5de14fd18200824041e020de10a7051f461eee39ef04c78237c9b014bd185a783364fba20ed7050788fb2fba30ed705079b74671fe158b18318d24c1af609f515bb5e746b6c26c20ace8c234412e169d1872d83d6c12160e8b056582a2cfda3040106ac8bd544c1a08a8bb68c8ad41af6097b04d383f9c71da25b4b568c104c1f820becb968de384d84152d1870582a2c12160e8b051d83d6c7da94cd1820082e84318554d18200826a410d208d1058c82b0460e948d194f18dbf2e1a30d6f05f783bbc33822eaebfa8c28cc1dea0c5d06b782fbc91c208eeb3a8c32f480a20d5112f383e8c11e20f0307258252c1cfa090b0585837f4cdc209ab078d82cec1d36179d0ce1839e2d2a36a5112449e942e2a30935045a83ad4303a1f43045d82aec11160e8b0785838ac31e2395cbd28c690c31e2336eb528c396c1ab60f5b04858222c1d160e4b021582a2cc0a14c51849a822d41d6a181d0fa1822ec1576088b074583c2c1c5660518c788d8b280a3086b06358242c16160e0b04a5863c45739679186a891e46bb22619104858396c167624890b4e94a44bbc2601121705764608020d3530c88242c1c1609ab072d8922470ee39851e428328445fe0e78b0c8c392cc6225290bf48c2804157a0e0d0486834fc157e7040b348c39b45d5d4691878e9c782f523086904498add453de18c3043254a4608020b7104788328453ba08c1066097c441216086b054d83b6c1ef230ed07d1839e4165a0fab076683a2c19355f1184d583c6c1cf20f790635829ac16160e8b04ed8266c1f4630ed059683b32c62304010725821ac1db61dc305b883e8c1c620a0514ee823041ef1591184d493844c4220ecd06aa82d5410d20d3304a882d741c594e1187988348c16e2095124f0826a4179609ab0735821a414f22c3eb108c100413520fb53408834c41e620e31043483b3413020de906608c1a2d023040105b88740414a26b00b008c26a41faa0d55043483944b7c2) (ReplayFast.packedGroup 6 0x4fc8a182c3bcc126a08b5075a82ed4303a1f43059d83cec11760abb048582c2c11160e8b07c582b2c19d60a4b04f583c2c1c560a1f05f78107ce3f249f93602829c415b220a71e7a823bc1ede76d1154e5b0169ff26c21073b863c4f00a461912c95e016080209a9270493144e2a208f107b895344b4f20da90474922229ff30cf50ce08361c1f0e0d7b047d83f9c18ae0f6f307c82eb48fa2583919d78d9a41ada7fd907378358c1a260a6f073b833bca1124080a4fccac9ce9f171f984d183dbc11de6ef9159397be61cda60f8b77cdabe479ea0e772b3c82b64eda20aef044e8aa6ad5f3040104d49102498a218f1047883dc4a9a208e90d608c272e9f32bb907b7983e2c9f3040107a48a6bc1e12088904c0839141d422826b07cdd9e414e20ed736bc9076415ae096f0717919e4145208ef0207837bca6f20ce13fa854de67f9e319d3a3c833941eca4508b6bcc3364338229e307c3835ec11f60c5704b7838bc15ae040f06f782d3c11de78d9147a960e449aa6478bb3cc3b5cacf34cb11b6d839da8cf30b4f34ec823bab4f3040104d487b041c62345ca93cc373498f265990577831bc9fb248e0a63cc21b4aa317479b61c839dcc8f30d59073682dbc8572086d12c9923441af6097b057d8291c134e0fe71b348cebc43aa0d133a1c8358c513a0e6f044e83d246fd61afd34e88bd5459365909056583b2c12160b0b05e5835ac1dd60b3b04dd9bae493b22477151f88e5c7b2e3540b75cc29d41dea19c104c383e1c1cf608fb06638315cd9d20a6f19cf88e5c5cad42b9aa9c829d41dea19c114f18261c1f0e0d7b073d823ec12f60afb05238269c1fce366919d78331c18ae21d5341c9b3a4b0720aef0537839bc113a551916d383d246fd61afd34e88b26c4136590906778ce7c1f455539a4ec9c4e481026a51262899664cea22a3eb89cc33bc91a23a3506bd8d9a4675e0d1307ae8a69c15de0e6f044e83d2435fa2f55143b8272c1216088b06a58ae7461ce2a3eb61cc2db415b227d4ba1cceb54534e0c57102686702f0730e491382560e61fce51d8b41cc33d4338233af1b3483e1c36ea290cbfecc1054675e6ce91b3453f6614020abd17f688ad47ab60d7b11ad8269c14ce0e6707f38339c14f60ba7043382734e6420f4d04b0829341c9a09410476953a2d3b30a1517d652766bed20fef20ec54766675e3ad51b34507661c5e0b6f2f6cd5b641ede197104978cb1aadb3096f07b7824bcc0b20bad1757835ec12f60d0704d383f9c112e0a972a6c823bc559a0e76aa6cc29c410da58d904775e36619c228f4ac6cc2804157a0a33185a8d8d4675e366910ea833841ac644e9056b979641d9e29a71d0d8fb746fc60ce70573829ec1cf6084706cb83e9c465e0d8105e0810841f920f4d072682d4c19fa08f307b984e841a5a08ad076e899babcb30d5906f78964c513a040f14d38e86c113a0e6f06739b084e9d20f6507a4829ec1d46590907948365c15960ecb36748242c16160a6f05e582cec1376239713cf58166658e08ef056b8103c9f316f998ed88c1d29f3357992f7496262af3368992c4c837bcab320e7706ac9b6649c12126115b7863c4434e2fef3d0c5b6661a86771929749e862ab330e7732ccc356498a26a5133049ea648dd218f1070583c2c1216088b020d82a6c1db60ebb02158226c11764498bd4cc392c12960b4b07a58242c16160c8b074582f2c1e360b3b074d826ec12360fdb224cd3ba421420fa2ac4cd9224169d689986f790264fe320d59073b582661aa24830a04cdbc64fe3348e1186e82d3ade330e772b8c9dc6619c248e0ab8cd2c649c124d8120408babcac127a18a58cc350cca320e6d1757835ec1fce33af1b34993a415de5519844e9f3a2ca337a193f0c8392c1a96090b04458382c179609cb330c8e532fc330f710598824c4f502090b143b9986619de4619844e8a272f433040107ff8adbc5d5e1a830f11835ec19de0fe7044b8d8d4675e366914d38e86c7dba37e31e468a2741ac60d1307378339c1e920a7b044e8365c4ede28771c0d83ca4d9d2232f048583b2c13960a6f06a083a3417960c5b052d82cec1616088b04c083d34109609bb06a5821341c9a3d97050e82d4cbc620c73051e57ba61eca0ce53d8453ba6197a0efd0ce19d2841f6946e9847883dc43d820a5104a8838c43d4152e9869183cc467ba0f70be74ce06c616e4108b674c2af442ae0a32ba74c3ad46fd554e9b568833f2c9d33d5b1486513a6157a230d05298365c19fa0a7b06818339c1e9a091d045e57da6d8d20ce10497825bc8ed20a1eb3b4c3d7476a9476985f9838bc1fde0def29b4823bae6d30b85373454da6fad20f6f2134865c2fad30f6f213482b5c081e5e69073b985a416de416906ac833bc1ada62f128b4d87c4513961698772905a6169e2eed0677579a61cee6e69843682dbc81022489072d8356c1eb6090b044583a2c1c96042b05458f8ba84d30b6d1c7685e645d5d6c698497838bc11de0a01055e94724fc5265a907fa83834121a0e3706478357c197e09bf048f9fa441f7e0ccf2be48261410da0bf314be8b9f42d9a679114219fca4be620ae5047282a7c173e0e6d0db6596a6b3520b4f1a76839dab3530a7105c28287c17e6096f06f781004a5520a8106db8ce3449120d43072d8867412160f3705c58392c10da4fd0a954c2dbc1fde040f063782d3c571a0d431244886741eb60cef12c983a2c52fa2e7d054585b346c5a67913f94c26a416860f4312448396c12b60d5b07ad8242c1616088b07458106c15360ebb0755825ac1b56089b045d82a2c14f25911021a834d445b608d3340884de41a620db305ae821a2fc53742905df821dc129e0fbf04ff837fc1bbe0b1f04c2970a414e20d5935a482eb461ca086d3004570a61dee0b6d2c049bd82e8530bf3077282b5cb79257c93814835dc16da2326b814dcb441a866029873b8f3d45cd20d7b04bd93f26134e0fe71d5355f2614020abd070682434e9915bc985c2977241fea0c8f06af832fc137e64c93f4857726d392))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x279b0e6d94b4455420e3b069d82c2c1d160cab06e584ef4596608c1071c5e6d64912095b08de94554161619670755827accd697eb58670856f4277a24891b4d5dad610d20e933c1c59ad61d265b04a35ac2b5c17de0eef04978283c1ffe09ef365a83b5c083e19713d9a5b2d61ede08ef330a954d464e60b6f379a82614125e0bef07ff827bc141e0ed704778107caa496f35849782fbc083e0a0f11ac83b5cf66b0e2f07f782b5c1bde040f07b7823bc16de56153d2a8ad148a6a0a1eba9ac2fcc8a695535842e83444cc294535851483b941dde0def071783ffc13de0ad7020f9e154163a7d5506ad8222c085610492d1a932c484695a35858e9f5541cb60f5b048583a2cd2a9423586b7823bc1ede0e771e7a9b794163a0d9d222a9f55415de0b4307a1919141cb6095b06ad82d6c2b7a0e6f048582c2c11160c8b067083e2c159608ab0435833ac08360f9b051d83aec1d56096b0215836ac117608eb306a8412481aa1967053791b5418de1d7d073c83354631a1601142482c54172a2adb043751b5691aa0a790eb5834cc1ec60ed3266a8e8341a120d5d069483fb415d94cd587ea82654120a17c104588252432060f09069452356a1aa0fd52aaa54356baaa0fb4b06ade0c4080140d5a2aa89684080209a9332298a141faa0a5504aa8395472120e790699821a4118208e314f897522faab2489222a57556741a0b55069983d8c26555555874a84de484a94555844483b8c50ea5154b4aac392c15960a8b2e04545561cb60d5b05ad8242c11160c8b0455833ac147608bb047591a42f4ab0ed705078107c17de0b6f11ac83dbcc8a9425584d483ed4152a0e950434834cc087a7f08b22add8c4bbc94455877296152f0ab0f6f2ef2561561ea60bf311ac823bc083e0f6f36f2836741ade0aef3d04953c4fc620e77056c82fcc1dca2df711cd82bbcc0e210492c3883384fd2a1d7d0c898f30c4f360a3b071d824ec12160b0b044582cec1b7609bb06cd9f452fd2b302513cd828ec1c76093b048582c2c11160d6b072d82cec1b7609bb06cd993e41cde3c750b0090c54c62a5895063783354509208551c04562561ffe1d2b304a83734a8620c6cb04ac28cc19de4d15065994284549208b306d182c5418d20ed5085084f74161a2a4d04508bf1ac62b2209053750c5659661966be8ad50c494620e33268acc2cc1a657515844483b8c1ba60a3b071d834ec12160b0b0745835ac15d60dcb07e2828941a5225a106a48bf1aac2b0f9d2ef259856083e7de504b783fbc1bde0fff340a836d4982a0437051b8223cd7ca0adea60ac8d64141e0e2f056b82dbc081e0ed728125a0561ffe57e504c2832d413de0ed706b78283c16de0e2f056b96f12afcb0ed7056b88d64141e53e535f2c3c3c115e0b5f2ef254f961c5e0b6f020795792fbcb0e6d11ac577961dde6de586b794094577255e5acf2828a411de60652a925679651ba41e504779d824169e42b10677507961b9a586507a9823bc169e736506b2823d415ea0de507f2839bc14de42e5073b8c9cce05142e584d4821b4d8ca41013968892241cb6095b06ad83d6c12160b0b044583a2c1c96041b075d83aac13d6042b045d82a2c2d9a7ce11b1684a041f6a0d33044a9ea42e6cb4a6504369f59419c27368beb2ce3fcb8ca0d4312448396c1ab60f5b04858222c1d160e4b021582a2c2d9a362d33c89fca418de68652b64858041b2e0a7b058382a9c1d524ae10554529961cee327334909276418ea2475172357196dba24130b632cb9f452fa0a550b6691ba4da4a7f293b9856196564e7324b432ca8fc1aa2609920f091e42c0cb0d6f06f783fbc1dde50253652839dc1ab263a535d2821b4d2a25124b5d2c33bc1ada732507729f912c74b0d65067a9729419de0d6d320483384fc8a0a1f05f2810541cde0a6f07ae8295415de08892d52822745536590936108b69c15960ea3048582f2c4f3d5aa587a482274df3228773f04834c4121608950d7c5729610da6598b652c29c415b20b6d20528359411ea0af51fa39cb445cd20d4306bd8abf4f6c140a5b99283b94c64a0ce11c76825ec1af60c9d07cb9b0842c0224890ade8a1aae64b0a1f0505983e2c64b0ee53ce88350c960a6028b692c3c541f6a4ec9217055496824a0d65065a83b941ede0fef0777835bca24b0a1f050597be2824b0f6f07f7835bcd38a0def077796f14a04a5425042c837d419ea0ad9073b9f094143e0e6d36bc5f0961ea664c935a4833bc175a63f0aa12d80941ab258e107a999324d6920cef05d699022a04b0bf32182580963afa0e7706378f3d45cd2270906bd8580412f609a711508c49ab78b0e8506c282e141b6a4cb139688350c1cee0c6f04378f3d45cd2270913ad8abf41af6160138505a71619c27ac5053882b6416da38ed0ebe831bc1dde097b0d028c6341af616011df65eb16f98a0e8504fa823d43afa0eef06f79f91481897cc586f7865c41cee0eef06ac9fd141bea0cf5206283d4c17e664c90677835b4a2d27808a062d91e4143d7f45bf228287c860a0a0b2f6c821d417ca04150737829bc1cda43450436902041a865278a1a2c33bc6dfa3a35104e835ec15f60a4704d383d7415de514507a482274d70a235ea8a2c3d24113a6b85188f5f9161ea60bf33264833bc1ada6769227859916f9c26284a322d6914193a0a1ead22c287c49120e5b04ad8356c16b60f5b048582c2c11160c8b074582b2c13d6042b047582a2c20920f490200826a41e520d2907a0826041d425b85072a821a412120e4507498c4a2b70b62850abe5ae16080209a90444834a415960ecb04e58242c1616088b05e582cac15560eeb059d834ac15d60d1b042d826ec1c3625df294283f5412aa0e552f82834cc10d2292706ae8278c42fe09ed04e082232a50b6f0504d458a1613522489072d8256c1ab6090b05858222c1596041b051d827ac085608bb07da84a04112a0d331c44821a2be0b08893d705bc161f6a12810993822541a664cd11f3f821a2b60b29ef0c6184c9a960b09f51d668bfb41af6) (ReplayFast.packedGroup 2 0xf9d06ce865c41bde041f050f821bc18de3cf505a782bbc15b2318d0b0096ed4fd6a275b0eed827ec1ff60a7b05bd83a1c164e747512448256c237a51550585829bc1d5609eb05ca82fd419aa66b507375d1d61352279b0e6d828ec1a76090b0745835ac1dd60dcb09de9d45414de0e4505ca82fd43db60cd505b4839bc1ed276b4addac1004f36a)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0xb1d049783b5c141e0eef07b782fbc1fde0fff04f782dbc15ae0d6f0d8995dd4f66a0e7f051783e74ea6a0bfeabbac3a14130a0d8505c2826d41b6a0a35059a832d411de) (ReplayFast.packedGroup 0 0xe2f0207825bc8d6a)))))

private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check : (ReplayFast.runProg 8 (ReplayFast.evenMask 8) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = pos 20 ||| neg 32 ||| pos 36 ||| neg 43 ||| pos 45 ||| pos 54 ||| neg 56 ||| neg 61 ||| neg 77 ||| pos 84 ||| neg 96 ||| neg 103 ||| neg 110 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (pos 20 ||| neg 32 ||| pos 36 ||| neg 43 ||| pos 45 ||| pos 54 ||| neg 56 ||| neg 61 ||| neg 77 ||| pos 84 ||| neg 96 ||| neg 103 ||| neg 110) :=
  ReplayFast.finish_target 8 8 (ReplayFast.good4_fromStore2 (Replay.init h0)) pr check

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  C5SharedInput.rootMap_claims (Replay.init (Packed33Bank.Shared0.bankLink m sz extraU0 extraU1)) _

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (pos 20 ||| neg 32 ||| pos 36 ||| neg 43 ||| pos 45 ||| pos 54 ||| neg 56 ||| neg 61 ||| neg 77 ||| pos 84 ||| neg 96 ||| neg 103 ||| neg 110)) (b20 : f 20 = false) (b32 : f 32 = true) (b36 : f 36 = false) (b43 : f 43 = true) (b45 : f 45 = false) (b54 : f 54 = false) (b56 : f 56 = true) (b61 : f 61 = true) (b77 : f 77 = true) (b84 : f 84 = false) (b96 : f 96 = true) (b103 : f 103 = true) (b110 : f 110 = true) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [40, 65, 72, 87, 90, 108, 113, 123, 155, 168, 193, 207, 221] := by
    by_contra hno
    have : (pos 20 ||| neg 32 ||| pos 36 ||| neg 43 ||| pos 45 ||| pos 54 ||| neg 56 ||| neg 61 ||| neg 77 ||| pos 84 ||| neg 96 ||| neg 103 ||| neg 110).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 40 : Nat) ||| 2 ^ 65 ||| 2 ^ 72 ||| 2 ^ 87 ||| 2 ^ 90 ||| 2 ^ 108 ||| 2 ^ 113 ||| 2 ^ 123 ||| 2 ^ 155 ||| 2 ^ 168 ||| 2 ^ 193 ||| 2 ^ 207 ||| 2 ^ 221).testBit k = false
      have h40 : (2 ^ 40 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h65 : (2 ^ 65 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h72 : (2 ^ 72 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h87 : (2 ^ 87 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h90 : (2 ^ 90 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h108 : (2 ^ 108 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h113 : (2 ^ 113 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h123 : (2 ^ 123 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h155 : (2 ^ 155 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h168 : (2 ^ 168 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h193 : (2 ^ 193 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h207 : (2 ^ 207 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h221 : (2 ^ 221 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h40, h65, h72, h87, h90, h108, h113, h123, h155, h168, h193, h207, h221]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 40/2=20 by decide, show 40%2=0 by decide] at ek; simp [b20] at ek
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 72/2=36 by decide, show 72%2=0 by decide] at ek; simp [b36] at ek
  · rw [show 87/2=43 by decide, show 87%2=1 by decide] at ek; simp [b43] at ek
  · rw [show 90/2=45 by decide, show 90%2=0 by decide] at ek; simp [b45] at ek
  · rw [show 108/2=54 by decide, show 108%2=0 by decide] at ek; simp [b54] at ek
  · rw [show 113/2=56 by decide, show 113%2=1 by decide] at ek; simp [b56] at ek
  · rw [show 123/2=61 by decide, show 123%2=1 by decide] at ek; simp [b61] at ek
  · rw [show 155/2=77 by decide, show 155%2=1 by decide] at ek; simp [b77] at ek
  · rw [show 168/2=84 by decide, show 168%2=0 by decide] at ek; simp [b84] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
  · rw [show 207/2=103 by decide, show 207%2=1 by decide] at ek; simp [b103] at ek
  · rw [show 221/2=110 by decide, show 221%2=1 by decide] at ek; simp [b110] at ek

end Packed33Bank.L2Data

set_option maxHeartbeats 1500000 in
open Wedge Q7.OrbitH5 CertH5 in
theorem Packed33Bank.L2Proof : Packed33Bank.R2.H2 := by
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
  have result := Packed33Bank.L2Data.last (CertH5.Sinz.extAssign p w) (Packed33Bank.L2Data.link m sz extraU0 extraU1)
  have b20 : CertH5.Sinz.extAssign p w 20 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (20 : Nat) = CertH5.slot 19 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (19, true, false) (by decide)).mp ⟨i, (coord (q i) 19 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b32 : CertH5.Sinz.extAssign p w 32 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (32 : Nat) = CertH5.slot 31 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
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
  have b54 : CertH5.Sinz.extAssign p w 54 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (54 : Nat) = CertH5.slot 53 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (53, true, false) (by decide)).mp ⟨i, (coord (q i) 53 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b56 : CertH5.Sinz.extAssign p w 56 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (56 : Nat) = CertH5.slot 55 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (55, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 55 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b61 : CertH5.Sinz.extAssign p w 61 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (61 : Nat) = CertH5.slot 60 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (60, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 60 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b77 : CertH5.Sinz.extAssign p w 77 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (77 : Nat) = CertH5.slot 12 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (12, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 12 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b84 : CertH5.Sinz.extAssign p w 84 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (84 : Nat) = CertH5.slot 19 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (19, false, false) (by decide)).mp ⟨i, (coord (q i) 19 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b96 : CertH5.Sinz.extAssign p w 96 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (96 : Nat) = CertH5.slot 31 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b103 : CertH5.Sinz.extAssign p w 103 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (103 : Nat) = CertH5.slot 38 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (38, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 38 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b110 : CertH5.Sinz.extAssign p w 110 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (110 : Nat) = CertH5.slot 45 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (45, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 45 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  exact Packed33Bank.L2Data.block (CertH5.Sinz.extAssign p w) result b20 b32 b36 b43 b45 b54 b56 b61 b77 b84 b96 b103 b110


namespace Packed33Bank.L3Data
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def s0 : Replay.Store :=
  C5SharedInput.rootMap (Replay.get Packed33Bank.Shared0.bank) (C5SharedInput.unpackIndex 32 0xffe).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def code : Nat :=
  0x0

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem check : Replay.Compact.run s0 2 code 0 1 == pos 77 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (pos 77) := by
  have hr := Replay.Compact.run_sound f s0 2 code 0 1 h0
  rw [beq_iff_eq.mp check] at hr
  exact hr

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  C5SharedInput.rootMap_claims (Replay.init (Packed33Bank.Shared0.bankLink m sz extraU0 extraU1)) _

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (pos 77)) (b77 : f 77 = false) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [154] := by
    by_contra hno
    have : (pos 77).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change (2 ^ 154).testBit k = false
      exact Nat.testBit_two_pow_of_ne (by omega)
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl
  · rw [show 154/2=77 by decide, show 154%2=0 by decide] at ek; simp [b77] at ek

end Packed33Bank.L3Data

set_option maxHeartbeats 1500000 in
open Wedge Q7.OrbitH5 CertH5 in
theorem Packed33Bank.L3Proof : Packed33Bank.R1.H2 := by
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
  have result := Packed33Bank.L3Data.last (CertH5.Sinz.extAssign p w) (Packed33Bank.L3Data.link m sz extraU0 extraU1)
  have b77 : CertH5.Sinz.extAssign p w 77 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (77 : Nat) = CertH5.slot 12 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (12, false, false) (by decide)).mp ⟨i, (coord (q i) 12 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  exact Packed33Bank.L3Data.block (CertH5.Sinz.extAssign p w) result b77


theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 :=
  (Packed33Bank.R0.main Packed33Bank.L0Proof (Packed33Bank.R1.main (Packed33Bank.R2.main Packed33Bank.L1Proof Packed33Bank.L2Proof) Packed33Bank.L3Proof))
