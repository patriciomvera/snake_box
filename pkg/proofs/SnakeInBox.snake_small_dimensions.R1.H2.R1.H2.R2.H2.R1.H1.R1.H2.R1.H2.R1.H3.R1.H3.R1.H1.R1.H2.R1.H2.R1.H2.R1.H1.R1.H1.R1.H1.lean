import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1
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
  (∀ z ∈ ([(31,true,true),(45,false,true),(31,false,true),(55,true,true),(19,true,false),(42,true,false),(19,false,false),(38,false,true)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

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
  (∀ z ∈ ([(31,true,false),(45,false,true),(31,false,true),(55,true,true),(19,true,false),(42,true,false),(19,false,false),(38,false,true)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

theorem main : H1 → H2 → OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.H1 := by
  intro A B s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 jall
  by_cases en : ∃ i, q i = (fun h : Fin 6 => (31 : Nat).testBit h.val) ∧ (s i == s 0) = true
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
  (∀ z ∈ ([(12,false,true),(31,true,true),(45,false,true),(31,false,true),(55,true,true),(19,true,false),(42,true,false),(19,false,false),(38,false,true)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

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
  (∀ z ∈ ([(12,false,false),(31,true,true),(45,false,true),(31,false,true),(55,true,true),(19,true,false),(42,true,false),(19,false,false),(38,false,true)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

theorem main : H1 → H2 → Packed33Bank.R0.H1 := by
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
  (∀ z ∈ ([(39,false,true),(12,false,true),(31,true,true),(45,false,true),(31,false,true),(55,true,true),(19,true,false),(42,true,false),(19,false,false),(38,false,true)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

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
  (∀ z ∈ ([(39,false,false),(12,false,true),(31,true,true),(45,false,true),(31,false,true),(55,true,true),(19,true,false),(42,true,false),(19,false,false),(38,false,true)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

theorem main : H1 → H2 → Packed33Bank.R1.H1 := by
  intro A B s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 jall
  by_cases en : ∃ i, q i = (fun h : Fin 6 => (39 : Nat).testBit h.val) ∧ (s i == s 0) = false
  · exact A s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 (fun z hz => by
      rcases List.mem_cons.mp hz with rfl | hmem
      · exact ⟨fun _ => rfl, fun _ => en⟩
      · exact jall z hmem)
  · exact B s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 (fun z hz => by
      rcases List.mem_cons.mp hz with rfl | hmem
      · exact ⟨fun h => False.elim (en h), fun h => by cases h⟩
      · exact jall z hmem)

end Packed33Bank.R2



namespace Packed33Bank.L0Data
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def s0 : Replay.Store :=
  (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 638797008801739530532833755139)) (.fork (leaf 40133315338247) (leaf 40133315338245))) (.fork (.fork (leaf 42332338626565) (leaf 42333143965709)) (.fork (leaf 17043571204103) (leaf 82209907429036952849072136)))) (.fork (.fork (.fork (leaf 82209907429036952849055752) (leaf 26)) (.fork (leaf 698225385127853240133640929290) (leaf 35736342749201))) (.fork (.fork (leaf 35736342732817) (leaf 62126769446929)) (.fork (leaf 8657575969) (leaf 1712209))))) (.fork (.fork (.fork (.fork (leaf 123709085573325) (leaf 123709085573321)) (.fork (leaf 123709085573265) (leaf 98))) (.fork (.fork (leaf 876496006111077417330701516834) (leaf 62129454243913)) (.fork (leaf 62129454227529) (leaf 62129722662989)))) (.fork (.fork (.fork (leaf 68727060930637) (leaf 69826572574823)) (.fork (leaf 111225898279995991730552880) (leaf 111225898279994892218925104))) (.fork (.fork (leaf 122) (leaf 935920755438411884356153589818)) (.fork (leaf 70927023743041) (leaf 70926889525313)))))) (.fork (.fork (.fork (.fork (.fork (leaf 4210947) (leaf 4235779)) (.fork (leaf 4276483) (leaf 4301323))) (.fork (.fork (leaf 4342019) (leaf 4366867)) (.fork (leaf 4227345) (leaf 4342033)))) (.fork (.fork (.fork (leaf 4210971) (leaf 4292891)) (.fork (leaf 4342043) (leaf 4211043))) (.fork (.fork (leaf 4276579) (leaf 4358499)) (.fork (leaf 4227441) (leaf 4358513))))) (.fork (.fork (.fork (.fork (leaf 4211067) (leaf 4292987)) (.fork (leaf 4358523) (leaf 11274616843))) (.fork (.fork (leaf 92368640737296) (leaf 11274616851)) (.fork (leaf 11274616867) (leaf 11274772520)))) (.fork (.fork (.fork (leaf 11274838056) (leaf 109962437656616)) (.fork (leaf 112161460944936) (leaf 11275034664))) (.fork (.fork (leaf 123156577386536) (leaf 11275165736)) (.fork (leaf 11275231272) (leaf 97)))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def code : Nat :=
  0x5f201dc00f6007e00290014400ec004f0039801d4010e0079403a201f400f000cc4083a026500d6806c4036a018400c600650033001a400c8008301c90105406d0083806d003ed009c008e4038201c900c200650033001a80704017101e2808c4034201a901a000610032801b800e402b600b880da00732018400cc006e00702016d00d480d0002c00898034001c0071c02300704017101c080d2012b00404024a011d00908044002280aa805e2016000b88062405fa02d900c60059017b00580065805d80342031900c200570157005000f50067404f2019400b2006f00b500534034201a500c200630037001b0057c02a0029c01fc03e401c402ec018100c480610031801b80152016e00c0806240308018c00dc00710047005a802a2016402d4017500b0016e00dc016e012c010600e2023a00c0806240322018400c600650037001c400da008e010b005340332025500c20057010d0053402b0015402a401180254019900ce80610032801c000de005b402e20178040c01250098004b0095005d403280728026807480358054802a2015c02dc01010084020200be017600860106

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem check : Replay.Compact.run s0 128 code 164 291 == pos 20 ||| neg 32 ||| neg 56 ||| pos 84 ||| neg 103 ||| neg 104 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (pos 20 ||| neg 32 ||| neg 56 ||| pos 84 ||| neg 103 ||| neg 104) := by
  have hr := Replay.Compact.run_sound f s0 128 code 164 291 h0
  rw [beq_iff_eq.mp check] at hr
  exact hr

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 7, 35] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 37] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 13, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 14] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.pinC 12 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide))), (sz.lift (by decide) (m.upC 15 0 [14, 7, 31] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 15 0 [13, 7, 31] (by decide))), (sz.lift (by decide) (m.upC 23 0 [31, 7, 55] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [15, 63] (by decide))), (sz.lift (by decide) (m.sepC 39 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 39 1 [38, 37, 47] (by decide))), (sz.lift (by decide) (m.upC 39 1 [38, 35, 47] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 1 [38, 47, 7] (by decide))), (sz.lift (by decide) (m.pinC 48 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 55, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 35] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 49, 37] (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 53 0 [55, 61, 37] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 50, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pinC 60 0 (by decide))), (sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 63 0 [62, 55, 31] (by decide))), (sz.lift (by decide) (m.upC 63 0 [61, 55, 31] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 0 0 0 (by decide))), (sz.lift (by decide) (m.conC 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 0 2 (by decide))), (sz.lift (by decide) (m.conC 2 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 0 0 4 (by decide))), (sz.lift (by decide) (m.conC 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 7 0 0 (by decide))), (sz.lift (by decide) (m.bitC 7 0 4 (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 12 0 0 (by decide))), (sz.lift (by decide) (m.bitC 12 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 0 4 (by decide))), (sz.lift (by decide) (m.bitC 48 0 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 0 2 (by decide))), (sz.lift (by decide) (m.bitC 48 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 55 0 0 (by decide))), (sz.lift (by decide) (m.bitC 55 0 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 60 0 0 (by decide))), (sz.lift (by decide) (m.bitC 60 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 0 4 (by decide))), (sz.lift (by decide) (m.pairC 4 0 19 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 7 0 19 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 19 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 19 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 28 0 (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 19 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 44 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 19 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 56 0 (by decide))), extraU1⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (pos 20 ||| neg 32 ||| neg 56 ||| pos 84 ||| neg 103 ||| neg 104)) (b20 : f 20 = false) (b32 : f 32 = true) (b56 : f 56 = true) (b84 : f 84 = false) (b103 : f 103 = true) (b104 : f 104 = true) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [40, 65, 113, 168, 207, 209] := by
    by_contra hno
    have : (pos 20 ||| neg 32 ||| neg 56 ||| pos 84 ||| neg 103 ||| neg 104).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 40 : Nat) ||| 2 ^ 65 ||| 2 ^ 113 ||| 2 ^ 168 ||| 2 ^ 207 ||| 2 ^ 209).testBit k = false
      have h40 : (2 ^ 40 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h65 : (2 ^ 65 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h113 : (2 ^ 113 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h168 : (2 ^ 168 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h207 : (2 ^ 207 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h209 : (2 ^ 209 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h40, h65, h113, h168, h207, h209]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 40/2=20 by decide, show 40%2=0 by decide] at ek; simp [b20] at ek
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 113/2=56 by decide, show 113%2=1 by decide] at ek; simp [b56] at ek
  · rw [show 168/2=84 by decide, show 168%2=0 by decide] at ek; simp [b84] at ek
  · rw [show 207/2=103 by decide, show 207%2=1 by decide] at ek; simp [b103] at ek
  · rw [show 209/2=104 by decide, show 209%2=1 by decide] at ek; simp [b104] at ek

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
theorem Packed33Bank.L0Proof : Packed33Bank.R2.H1 := by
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
  have b32 : CertH5.Sinz.extAssign p w 32 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (32 : Nat) = CertH5.slot 31 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b56 : CertH5.Sinz.extAssign p w 56 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (56 : Nat) = CertH5.slot 55 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (55, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 55 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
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
  have b104 : CertH5.Sinz.extAssign p w 104 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (104 : Nat) = CertH5.slot 39 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (39, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 39 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  exact Packed33Bank.L0Data.block (CertH5.Sinz.extAssign p w) result b20 b32 b56 b84 b103 b104


namespace Packed33Bank.L1Data
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def s0 : Replay.Store :=
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (.fork (leaf 738238467) (leaf 2348851203)))) (.fork (.fork (leaf 4496334851) (.fork (leaf 738254851) (leaf 2348867587))) (.fork (leaf 4496351235) (.fork (leaf 1275158531) (leaf 4496384003))))) (.fork (.fork (.fork (leaf 2348965891) (leaf 4496449539)) (.fork (leaf 638797008801739530532833755139) (.fork (leaf 9060786307) (leaf 9866092675)))) (.fork (.fork (leaf 10939834499) (.fork (leaf 13087318147) (leaf 9866109059))) (.fork (leaf 10939850883) (.fork (leaf 13087334531) (leaf 13087432835)))))) (.fork (.fork (.fork (.fork (leaf 955748349207967563039883952259) (leaf 1089541)) (.fork (leaf 7147429601283) (.fork (leaf 11545476112387) (leaf 20341569134595)))) (.fork (.fork (leaf 37933755179011) (.fork (leaf 11545744547843) (leaf 37934023614467))) (.fork (leaf 20342374440963) (.fork (leaf 37934560485379) (leaf 37935634227203))))) (.fork (.fork (.fork (leaf 78582687194285503361908741) (leaf 77524764762243)) (.fork (leaf 81922811273347) (.fork (leaf 90718904295555) (leaf 108311090339971)))) (.fork (.fork (leaf 81923079708803) (.fork (leaf 90719172731011) (leaf 108311358775427))) (.fork (leaf 90719709601923) (.fork (leaf 108311895646339) (leaf 108312969388163))))))) (.fork (.fork (.fork (.fork (.fork (leaf 117273036364967636236304517) (leaf 1105927)) (.fork (leaf 8246941245443) (.fork (leaf 12644987756547) (leaf 21441080778755)))) (.fork (.fork (leaf 39033266823171) (.fork (leaf 12645390409731) (leaf 21441483431939))) (.fork (leaf 39033669476355) (.fork (leaf 21442020302851) (leaf 39034206347267))))) (.fork (.fork (.fork (leaf 39035280089091) (leaf 78624276406403)) (.fork (leaf 83022322917507) (.fork (leaf 91818415939715) (leaf 109410601984131)))) (.fork (.fork (leaf 83022725570691) (.fork (leaf 91818818592899) (leaf 109411004637315))) (.fork (leaf 91819355463811) (.fork (leaf 109411541508227) (leaf 117877573070759544562450567)))))) (.fork (.fork (.fork (.fork (leaf 1122313) (leaf 13745036271623)) (.fork (leaf 40133315338247) (.fork (leaf 40133852209159) (leaf 13745036271621)))) (.fork (.fork (leaf 40133315338245) (.fork (leaf 40133852209157) (leaf 40133852274697))) (.fork (leaf 79790579942186610048679940) (.fork (leaf 79791760605864921497911300) (leaf 79791760605869319544422404))))) (.fork (.fork (.fork (leaf 84122371432583) (leaf 110510650499207)) (.fork (leaf 110511187370119) (.fork (leaf 84122371432581) (leaf 110510650499205)))) (.fork (.fork (leaf 110511187370117) (.fork (leaf 110511187435657) (leaf 118480929112868742923075716))) (.fork (leaf 118482109776547054372307076) (.fork (leaf 118482109776551452418818180) (leaf 118482109776551452888604806)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 118482109776551452888604804) (leaf 1138699)) (.fork (leaf 14844279480323) (.fork (leaf 14844413698051) (leaf 23641312026627)))) (.fork (.fork (leaf 41233498071043) (.fork (leaf 85221614641283) (leaf 85221748859011))) (.fork (leaf 111610833232003) (.fork (leaf 1155085) (leaf 15944059559941))))) (.fork (.fork (.fork (leaf 24740152582149) (leaf 42332338626565)) (.fork (leaf 24740957921293) (.fork (leaf 42333143965709) (leaf 42334217707533)))) (.fork (.fork (leaf 42334217805837) (.fork (leaf 80999653353768227677749252) (leaf 81000834017446539126980612))) (.fork (leaf 81000834017453136398098442) (.fork (leaf 81000834017453136196747268) (leaf 86321394720901)))))) (.fork (.fork (.fork (.fork (leaf 95117487743109) (leaf 112709673787525)) (.fork (leaf 95118293082253) (.fork (leaf 112710479126669) (leaf 112711552868493)))) (.fork (.fork (leaf 95118293049477) (.fork (leaf 112711552835717) (leaf 119691183188135269071143044))) (.fork (leaf 1171471) (.fork (leaf 17043571204103) (leaf 25839664226311))))) (.fork (.fork (.fork (leaf 43431850270727) (leaf 25840603766799)) (.fork (leaf 43432789811215) (.fork (leaf 43433863553039) (leaf 25840603750407)))) (.fork (.fork (leaf 43433863667727) (.fork (leaf 81604190059559036492267526) (leaf 81605370651179753903570950))) (.fork (leaf 81605370723237347941498886) (.fork (leaf 81605370723245044522893318) (leaf 87420906365063))))))) (.fork (.fork (.fork (.fork (.fork (leaf 96216999387271) (leaf 113809185431687)) (.fork (leaf 96217938927759) (.fork (leaf 113810124972175) (leaf 113811198713999)))) (.fork (.fork (leaf 113810124955783) (.fork (leaf 113811198697607) (leaf 113811198828687))) (.fork (leaf 1187857) (.fork (leaf 9346855575561) (leaf 44531361898505))))) (.fork (.fork (.fork (leaf 82208726765350394861289480) (leaf 82209907429028706310520840)) (.fork (leaf 82209907429036952849072140) (.fork (leaf 82209907429036952849072136) (leaf 82209907429036952849055752)))) (.fork (.fork (leaf 97316511015053) (.fork (leaf 97316511015049) (leaf 120900256527653245146988680))) (.fork (leaf 120900256599719085723467916) (.fork (leaf 120900256599719085723467912) (leaf 120900256599719085723451528)))))) (.fork (.fork (.fork (.fork (leaf 1204243) (leaf 14844816416771)) (.fork (leaf 14844950634499) (.fork (leaf 85222151577731) (leaf 85222285795459)))) (.fork (.fork (leaf 116008879808643) (.fork (leaf 1220629) (leaf 15944596496389))) (.fork (leaf 29139004497941) (.fork (leaf 46731190542357) (leaf 29138736029701))))) (.fork (.fork (.fork (leaf 46730922074117) (.fork (leaf 46732801155093) (leaf 46732801187861))) (.fork (leaf 83418980840614172431630340) (.fork (leaf 83418980840616371454885892) (leaf 86321931657349)))) (.fork (.fork (leaf 99516339658901) (.fork (leaf 117108525703317) (leaf 99516071190661))) (.fork (leaf 117108257235077) (.fork (leaf 117110136316053) (leaf 99516339626117))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 117110136283269) (leaf 122109329903209914249134212)) (.fork (leaf 122109330011298504530632850) (.fork (leaf 122109330011298504329281668) (leaf 1237015)))) (.fork (.fork (leaf 17044108140551) (.fork (leaf 30238650343447) (leaf 30238247673863))) (.fork (leaf 30238650327047) (.fork (leaf 84023517546404981246148614) (leaf 87421443301511))))) (.fork (.fork (.fork (leaf 100615985504407) (leaf 118208171548823)) (.fork (leaf 100615582834823) (.fork (leaf 118207768879239) (leaf 118209782161559)))) (.fork (.fork (leaf 118208171532423) (.fork (leaf 118209782210711) (leaf 118209782145159))) (.fork (leaf 122712686017380005652349062) (.fork (leaf 122713866609000723063652486) (leaf 122713866717087114120544390)))))) (.fork (.fork (.fork (.fork (leaf 122713866717090412655427718) (leaf 1253401)) (.fork (leaf 13745439023113) (.fork (leaf 48929945346069) (leaf 18143619768329)))) (.fork (.fork (leaf 84626873552489231146975240) (.fork (leaf 84628054144109948558278664) (leaf 84628054252200188107210772))) (.fork (leaf 84628054252196339615170568) (.fork (leaf 84628054252200188107210760) (leaf 84628054252200188107194376))))) (.fork (.fork (.fork (leaf 101715094462613) (leaf 119307280507029)) (.fork (leaf 119307280507017) (.fork (leaf 119309428007063) (leaf 123317222723171364021371016)))) (.fork (.fork (leaf 123318403314792081432674440) (.fork (leaf 123318403422882320981606548) (leaf 123318403422882320981606536))) (.fork (leaf 123318403422882320981590152) (.fork (leaf 26) (leaf 2080612379))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1946378251) (leaf 2080595987)) (.fork (leaf 3959676955) (.fork (leaf 3959644179) (leaf 6107127827)))) (.fork (.fork (leaf 698225385127853240133640929290) (.fork (leaf 10671595675) (leaf 12550627475))) (.fork (leaf 14698111123) (.fork (leaf 14698111115) (leaf 1015176725534081272640691126410))))) (.fork (.fork (.fork (leaf 1286173) (leaf 18143888236557)) (.fork (leaf 51129505521691) (.fork (leaf 15944730714125) (leaf 33537051025429)))) (.fork (.fork (leaf 51129237069845) (.fork (leaf 33537051025421) (leaf 51129237069837))) (.fork (leaf 51131384569883) (.fork (leaf 85837127663781805736230924) (leaf 86322065875085)))))) (.fork (.fork (.fork (.fork (leaf 103914386186389) (leaf 121506572230805)) (.fork (leaf 121506572230797) (.fork (leaf 121508719730843) (leaf 1302559)))) (.fork (.fork (leaf 18144022454295) (.fork (leaf 18144022454287) (leaf 52229017165851))) (.fork (leaf 17044242358287) (.fork (leaf 34636696870935) (leaf 52228882915351))))) (.fork (.fork (.fork (leaf 34636696870927) (.fork (leaf 52228882915343) (leaf 52231030431771))) (.fork (leaf 86441664369572614550765582) (.fork (leaf 87421577519247) (leaf 105014032031895)))) (.fork (.fork (leaf 122606218076311) (.fork (leaf 105014032031887) (leaf 122606218076303))) (.fork (leaf 122608365592731) (.fork (leaf 125132013540254747425161358) (leaf 1318945)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 35736342749209) (leaf 35736342749201)) (.fork (leaf 35736342732825) (.fork (leaf 35736342732817) (leaf 35736342700049)))) (.fork (.fork (leaf 123708011454623) (.fork (leaf 123708011454621) (leaf 123708011454617))) (.fork (leaf 123708011454609) (.fork (leaf 54428443107331) (leaf 54428711542787))))) (.fork (.fork (.fork (leaf 124805644050563) (leaf 124805778268291)) (.fork (leaf 124806046703747) (.fork (leaf 124806583574659) (leaf 1351717)))) (.fork (.fork (leaf 29140078338053) (.fork (leaf 55528894275589) (leaf 88253503491431971867082756))) (.fork (leaf 88255274378863047984037892) (.fork (leaf 88255274414891845003001860) (leaf 99517413499013)))))) (.fork (.fork (.fork (.fork (leaf 125905692565637) (leaf 125906229436549)) (.fork (leaf 126945623549545180858433668) (.fork (leaf 30239724199943) (leaf 56628540203047)))) (.fork (.fork (leaf 56628003266567) (.fork (leaf 56628540137479) (leaf 88859811120685952419553314))) (.fork (leaf 88859811084653856798556166) (.fork (leaf 88859811120682653817520134) (leaf 100617059360903))))) (.fork (.fork (.fork (leaf 127550160255335989672951942) (leaf 127550160291364786691915910)) (.fork (leaf 90068884532266470469812234) (.fork (leaf 90068884532267569981440010) (leaf 128759233702948603344208010)))) (.fork (.fork (leaf 128759233702949702855835786) (.fork (leaf 33538124898317) (leaf 59927477723179))) (.fork (leaf 59926403964941) (.fork (leaf 59927477723149) (leaf 90671650296583557193433100))))))) (.fork (.fork (.fork (.fork (.fork (leaf 90673421238059478307651620) (leaf 90673421184014633310388236)) (.fork (leaf 90673421238059478307651596) (.fork (leaf 90673421238059478307602444) (leaf 129361999467265690067828876)))) (.fork (.fork (leaf 129363770408741611182047396) (.fork (leaf 129363770354696766184784012) (leaf 129363770408741611182047372))) (.fork (leaf 129363770408741611181998220) (.fork (leaf 1433647) (leaf 34637770743823))))) (.fork (.fork (.fork (leaf 61027123585067) (leaf 61026049810447)) (.fork (leaf 61027123585039) (.fork (leaf 91276186993368266130636814) (leaf 91277957943850287122169894)))) (.fork (.fork (leaf 91277957880799342247591950) (.fork (leaf 91277957943850287122169870) (leaf 91277957943850287122137102))) (.fork (leaf 131403519221927) (.fork (leaf 131403384938639) (leaf 129966536164050399005032590)))))) (.fork (.fork (.fork (.fork (leaf 129968307051481475121987726) (leaf 129968307114532419996565646)) (.fork (leaf 129968307114532419996532878) (.fork (leaf 1450033) (leaf 62126769446959)))) (.fork (.fork (leaf 62126769446957) (.fork (leaf 62126769446929) (leaf 106114751783085))) (.fork (leaf 106114751783057) (.fork (leaf 106114751766673) (leaf 92487031319405306755432466))))) (.fork (.fork (.fork (leaf 92487031319406406267060242) (.fork (leaf 131177380490087439629828242) (leaf 131177380490088539141456018))) (.fork (leaf 1482805) (.fork (leaf 33538661834773) (leaf 64324987412517)))) (.fork (.fork (leaf 64325524299797) (.fork (leaf 93089501971846011145191444) (leaf 93091568025198314593337380))) (.fork (leaf 93091568025198314593337364) (.fork (leaf 93091568025198314593222676) (leaf 103915996995733)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 134702322573477) (leaf 134702859460757)) (.fork (leaf 131779851142528144019587220) (.fork (leaf 131781917195880447467733156) (leaf 131781917195880447467733140)))) (.fork (.fork (leaf 131781917195880447467618452) (.fork (leaf 65425170161715) (leaf 34638307581975))) (.fork (leaf 65425170161687) (.fork (leaf 65424633159703) (leaf 93694038668630720082395158))))) (.fork (.fork (.fork (leaf 93696104730989123407855654) (leaf 93696104730989123407855638)) (.fork (leaf 93696104703966975552176150) (.fork (leaf 93696104730989123407757334) (leaf 135802505322647)))) (.fork (.fork (leaf 135801968320663) (.fork (leaf 132384387839312852956790934) (leaf 132386453901671256282251430))) (.fork (leaf 132386453901671256282251414) (.fork (leaf 132386453874649108426571926) (leaf 132386453901671256282153110)))))) (.fork (.fork (.fork (.fork (leaf 1515577) (leaf 35737953558581)) (.fork (leaf 35737953558553) (.fork (leaf 66524816023607) (leaf 35737953542169)))) (.fork (.fork (leaf 66524816023605) (.fork (leaf 66524816023577) (leaf 106115288719541))) (.fork (leaf 106115288719513) (.fork (leaf 136902151184567) (leaf 106115288703129))))) (.fork (.fork (.fork (leaf 136902151184565) (leaf 136902151184537)) (.fork (leaf 67624059232283) (.fork (leaf 67624193450011) (leaf 67623924949019)))) (.fork (.fork (leaf 138001394393243) (.fork (leaf 138001528610971) (leaf 1548349))) (.fork (leaf 35738221977645) (.fork (leaf 35738221977629) (leaf 68723839311925))))))) (.fork (.fork (.fork (.fork (.fork (leaf 35738221912093) (leaf 68723839311917)) (.fork (leaf 95509714816837451367415836) (.fork (leaf 106115557138605) (leaf 106115557138589)))) (.fork (.fork (leaf 139101174472885) (.fork (leaf 106115557073053) (leaf 139101174472877))) (.fork (leaf 134200063987519584241811612) (.fork (leaf 1564735) (leaf 35738356211759))))) (.fork (.fork (.fork (leaf 35738356211743) (leaf 69823350956087)) (.fork (leaf 35738356146207) (.fork (leaf 69823350956079) (leaf 69823350956063)))) (.fork (.fork (leaf 96114251522628260181950494) (.fork (leaf 106115691372719) (leaf 106115691372703))) (.fork (leaf 140200686117047) (.fork (leaf 106115691307167) (leaf 140200686117039)))))) (.fork (.fork (.fork (.fork (leaf 140200686117023) (leaf 134804600693310393056346270)) (.fork (leaf 4362592317) (.fork (leaf 4362592313) (leaf 4362592305)))) (.fork (.fork (leaf 4362592289) (.fork (leaf 8657575999) (leaf 4362575929))) (.fork (leaf 4362575921) (.fork (leaf 4362575905) (leaf 8657575997))))) (.fork (.fork (.fork (leaf 4362543153) (leaf 4362543137)) (.fork (leaf 8657575993) (.fork (leaf 4362477601) (leaf 8657575985)))) (.fork (.fork (leaf 8657575969) (.fork (leaf 792320313167227029817276104736) (leaf 12953575613))) (.fork (leaf 12953575609) (.fork (leaf 12953575601) (leaf 17248559295)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 12953559225) (leaf 12953559217)) (.fork (leaf 17248559293) (.fork (leaf 12953526449) (leaf 12953526433)))) (.fork (.fork (leaf 17248559289) (.fork (leaf 12953460897) (leaf 17248559281))) (.fork (leaf 17248559265) (.fork (leaf 1109271653573455062324326301856) (leaf 1597507))))) (.fork (.fork (.fork (leaf 54430456635395) (leaf 54430590853123)) (.fork (leaf 124807791796355) (.fork (leaf 124807926014083) (leaf 124808194449539)))) (.fork (.fork (leaf 124808731320451) (.fork (leaf 1613893) (leaf 46734412161093))) (.fork (leaf 55530505183301) (.fork (leaf 42336097181701) (leaf 55531042054213)))))) (.fork (.fork (.fork (.fork (leaf 46734143692805) (leaf 55530236715013)) (.fork (leaf 55531042086981) (.fork (leaf 97926681079912863791333380) (leaf 97926681115943859833552900)))) (.fork (.fork (leaf 117111747322053) (.fork (leaf 125907840344261) (leaf 112713432342661))) (.fork (leaf 125908377215173) (.fork (leaf 117111478853765) (leaf 125907571875973))))) (.fork (.fork (.fork (leaf 125907840311429) (leaf 136617030286625992909299906)) (.fork (leaf 136617030286623793684693124) (.fork (leaf 136617030286625992707948676) (leaf 1630279)))) (.fork (.fork (leaf 56630151028807) (.fork (leaf 43435608825863) (leaf 56629748359175))) (.fork (leaf 98531217821735768159698950) (.fork (leaf 118211393167559) (leaf 127007486189767))))))) (.fork (.fork (.fork (.fork (.fork (leaf 113812943986823) (leaf 127008023060679)) (.fork (leaf 118210990497927) (.fork (leaf 127007083520135) (leaf 127008023109831)))) (.fork (.fork (leaf 118211393151111) (.fork (leaf 127007486173319) (leaf 137221566992414602499211398))) (.fork (leaf 1646665) (.fork (leaf 40136939708425) (leaf 44535120437257))))) (.fork (.fork (.fork (leaf 57730333810761) (leaf 48933703852041)) (.fork (leaf 57729796874249) (.fork (leaf 99135754527527676485877828) (leaf 99135754491495030974873608)))) (.fork (.fork (leaf 99135754527523827993837576) (.fork (leaf 99135754527527676485877768) (leaf 99135754527527676485861384))) (.fork (leaf 128106595147973) (.fork (leaf 137826103698209809360273604) (leaf 137825513366366805143617672)))))) (.fork (.fork (.fork (.fork (leaf 137826103698209809360273544) (leaf 137826103698209809360257160)) (.fork (leaf 99740291233316286277107722) (.fork (leaf 99740291233317385788735498) (leaf 138430640403998419151503498)))) (.fork (.fork (leaf 1679437) (.fork (leaf 51132458688581) (leaf 59928551710789))) (.fork (leaf 59928551710733) (.fork (leaf 59929625501773) (leaf 59929625468997))))) (.fork (.fork (.fork (leaf 51132458639373) (.fork (leaf 59928551661581) (leaf 100344827939109294114947140))) (.fork (leaf 100344237589254090412032012) (.fork (leaf 100344827885064449117683724) (leaf 100344827939109294114947084)))) (.fork (.fork (leaf 100344827939109294114897932) (.fork (leaf 130306960629963) (leaf 121509793849485))) (.fork (leaf 121509793800333) (.fork (leaf 139035177055746581992079500) (leaf 52232104534087))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 61028197556295) (leaf 61028197556239)) (.fork (leaf 100949364644900102929465414) (.fork (leaf 100949364581849158054887438) (leaf 100949364644900102929465358)))) (.fork (.fork (leaf 100949364644900102929432590) (.fork (leaf 131405532717255) (leaf 113813078204559))) (.fork (leaf 122609439662223) (.fork (leaf 139639713815582235803861190) (leaf 139639123456720932223631502))))) (.fork (.fork (.fork (leaf 139639713752531290929283214) (leaf 139639713815582235803861134)) (.fork (leaf 139639713815582235803828366) (.fork (leaf 62127843434573) (leaf 62127843434569)))) (.fork (.fork (leaf 62127843434513) (.fork (leaf 62127843418185) (leaf 62127843418129))) (.fork (leaf 62127843385361) (.fork (leaf 101553310987325458780586000) (leaf 102158438020456222074355730)))))) (.fork (.fork (.fork (.fork (leaf 140848787191137255437123730) (leaf 140848787191138354948751506)) (.fork (leaf 1744981) (.fork (leaf 51133264076821) (leaf 48933972254741)))) (.fork (.fork (leaf 64327403610133) (.fork (leaf 51132995510293) (leaf 64327135043605))) (.fork (leaf 102762089264516544363790356) (.fork (leaf 102762974726248130400632852) (leaf 102762974708232082422267924))))) (.fork (.fork (.fork (leaf 102762974726246480931749908) (leaf 102762974726248130400518164)) (.fork (leaf 134705007206611) (.fork (leaf 121510330785941) (leaf 121510330671253)))) (.fork (.fork (leaf 134705007206549) (.fork (leaf 141453323878914215296663700) (leaf 135804250415303))) (.fork (leaf 135804653068487) (.fork (leaf 135804653068439) (leaf 135804116066455))))))) (.fork (.fork (.fork (.fork (.fork (leaf 142057860602721072089546950) (leaf 142056975131983386175389846)) (.fork (leaf 142057860602721072089546902) (.fork (leaf 142057860575698924233867414) (leaf 142057860602721072089448598)))) (.fork (.fork (leaf 1777753) (.fork (leaf 66526426865737) (leaf 48933972287513))) (.fork (leaf 66526426865689) (.fork (leaf 66526426767385) (leaf 103972048137830297584173128))))) (.fork (.fork (.fork (leaf 123709622509781) (leaf 123709622509769)) (.fork (leaf 136904298930391) (.fork (leaf 123709622509721) (leaf 136903762043033)))) (.fork (.fork (leaf 123709622493385) (.fork (leaf 136904298930389) (leaf 123709622493337))) (.fork (leaf 136904298930377) (.fork (leaf 123709622395033) (leaf 136904298930329)))))) (.fork (.fork (.fork (.fork (leaf 142662397276985583665217688) (leaf 1794139)) (.fork (leaf 138003542139035) (.fork (leaf 138003676356763) (leaf 138003407855771)))) (.fork (.fork (leaf 1810525) (.fork (leaf 68725718556749) (leaf 68725718556701))) (.fork (leaf 68725718491165) (.fork (leaf 105181121531399715726983244) (leaf 105180088500219139439820828))))) (.fork (.fork (.fork (leaf 105181121531399715726983196) (.fork (leaf 105181121531399715726917660) (leaf 123709890928845))) (.fork (leaf 139103322218709) (.fork (leaf 123709890928797) (leaf 139103322218701)))) (.fork (.fork (leaf 123709890863261) (.fork (leaf 139103322218653) (leaf 143871470688569400049107100))) (.fork (leaf 1826911) (.fork (leaf 69825364353055) (leaf 105785658228184424664186958)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 105784551419033653416149022) (leaf 105785658228184424664186910)) (.fork (leaf 123710025162959) (.fork (leaf 140202833862871) (leaf 123710025162911)))) (.fork (.fork (leaf 140202833862863) (.fork (leaf 123710025097375) (leaf 140202833862815))) (.fork (leaf 140202699514015) (.fork (leaf 123710025212121) (leaf 123710025179297))))) (.fork (.fork (.fork (leaf 141302345474265) (leaf 145080544100153216701431968)) (.fork (leaf 98) (.fork (leaf 226) (leaf 6913040483)))) (.fork (.fork (leaf 7181475939) (.fork (leaf 7718346851) (leaf 6778806339))) (.fork (leaf 6778806307) (.fork (leaf 7181492323) (leaf 7718363235)))))) (.fork (.fork (.fork (.fork (leaf 6913024067) (leaf 6913024035)) (.fork (leaf 7718396003) (.fork (leaf 7181459523) (leaf 7718330435)))) (.fork (.fork (leaf 7718330403) (.fork (leaf 876496006111077417330701516834) (leaf 15504023779))) (.fork (leaf 15369789635) (.fork (leaf 15369789603) (leaf 15504007363))))) (.fork (.fork (.fork (leaf 15504007331) (leaf 15772442819)) (.fork (leaf 15772442787) (.fork (leaf 16309313731) (leaf 16309313699)))) (.fork (.fork (leaf 1193447346517305449837751713954) (.fork (leaf 1876069) (leaf 59930430972003))) (.fork (leaf 64328477483107) (.fork (leaf 57731139264581) (leaf 57731139264549))))))) (.fork (.fork (.fork (.fork (.fork (leaf 64328745918563) (leaf 59930162520133)) (.fork (leaf 64328209031237) (.fork (leaf 64328209031205) (leaf 55531981545509)))) (.fork (.fork (leaf 107598678076773038304034852) (.fork (leaf 130307766132963) (leaf 134705812644067))) (.fork (leaf 128108474425541) (.fork (leaf 128108474425509) (leaf 134706081079523))))) (.fork (.fork (.fork (leaf 130307497681061) (leaf 134705544192197)) (.fork (leaf 134705544192165) (.fork (leaf 146289027247455171178430628) (leaf 1892455)))) (.fork (.fork (leaf 61029942616163) (.fork (leaf 65427989127267) (leaf 57731273482279))) (.fork (leaf 65428391780451) (.fork (leaf 61029808365639) (leaf 61029808365607)))))) (.fork (.fork (.fork (.fork (leaf 65427854876743) (leaf 65427854876711)) (.fork (leaf 56631493189671) (.fork (leaf 108203214782563847118569510) (leaf 131407277777123)))) (.fork (.fork (leaf 135805324288227) (.fork (leaf 128108608643271) (leaf 128108608643239))) (.fork (leaf 135805726941411) (.fork (leaf 131407143526599) (leaf 131407143526567))))) (.fork (.fork (.fork (leaf 135805190037703) (.fork (leaf 1908841) (leaf 66528037642343))) (.fork (leaf 62129454243913) (.fork (leaf 66528037642341) (leaf 62129454227529)))) (.fork (.fork (leaf 66528037642313) (.fork (leaf 108807751456828358694338600) (leaf 136904835915977))) (.fork (leaf 136904835899593) (.fork (leaf 147498100659037338362216616) (leaf 147497805479605312215908520))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1925227) (leaf 67627280851043)) (.fork (leaf 67627415068771) (.fork (leaf 67627146567755) (leaf 67627146567723)))) (.fork (.fork (leaf 138004750229731) (.fork (leaf 138004481728683) (leaf 68727060930661))) (.fork (leaf 62129722662989) (.fork (leaf 62129722662957) (leaf 68727060930637))))) (.fork (.fork (.fork (leaf 68727060930605) (leaf 62129722466349)) (.fork (leaf 110016824868412175078228012) (.fork (leaf 130307497500845) (leaf 139104127393965)))) (.fork (.fork (leaf 148707174052606756505026764) (.fork (leaf 148707174052606756505026732) (leaf 1957999))) (.fork (leaf 69826572574823) (.fork (leaf 62129856897103) (leaf 62129856897071)))))) (.fork (.fork (.fork (.fork (leaf 69826572574799) (leaf 69826572574767)) (.fork (leaf 62129856700463) (.fork (leaf 110621361574202983892762670) (leaf 140203773452495)))) (.fork (.fork (leaf 140203773452463) (.fork (leaf 131407143362735) (leaf 140203773255855))) (.fork (leaf 149311710749391465442230446) (.fork (leaf 1974385) (leaf 62129856946281))))) (.fork (.fork (.fork (leaf 70926084202605) (leaf 70926084153425)) (.fork (leaf 111225898279995991999184976) (.fork (leaf 111225898279995991999184944) (leaf 111225344864161882050265136)))) (.fork (.fork (leaf 111225898279995991998988336) (.fork (leaf 111225898279995991730552880) (leaf 111225898279994892218925104))) (.fork (leaf 1990771) (.fork (leaf 67627817787491) (leaf 67627952005219))))))) (.fork (.fork (.fork (.fork (.fork (leaf 67627683438675) (leaf 138005152948451)) (.fork (leaf 138005287166179) (.fork (leaf 138005018599635) (leaf 138005018599603)))) (.fork (.fork (leaf 2007157) (.fork (leaf 68727597867109) (leaf 68727597867093))) (.fork (leaf 68727597867061) (.fork (leaf 66528306045013) (leaf 66528306044981))))) (.fork (.fork (.fork (leaf 66528305913909) (leaf 68727329300565)) (.fork (leaf 68727329169461) (.fork (leaf 64328208916533) (leaf 112434676557187077582389332)))) (.fork (.fork (leaf 112434676557187077582389300) (.fork (leaf 112434676543674628493180980) (leaf 139104933028069))) (.fork (leaf 139104933028053) (.fork (leaf 139104933028021) (leaf 136905641205973)))))) (.fork (.fork (.fork (.fork (leaf 136905641205941) (leaf 136905641074869)) (.fork (leaf 151125025714356761367576756) (.fork (leaf 2023543) (leaf 69827109511271)))) (.fork (.fork (leaf 69827109511223) (.fork (leaf 66528440279095) (leaf 69826975162423))) (.fork (leaf 113039213253971786519593046) (.fork (leaf 113039213253971786519461942) (leaf 113038991888536552793096246))))) (.fork (.fork (.fork (leaf 113039213249465437307715638) (leaf 140204444672231)) (.fork (leaf 140204444672215) (.fork (leaf 140204444672183) (leaf 136905775440087)))) (.fork (.fork (leaf 136905775440055) (.fork (leaf 136905775308983) (leaf 140204310323415))) (.fork (leaf 140204310192311) (.fork (leaf 151729562424653919393988822) (leaf 151729341059218685667492022)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 151729562420147570182111414) (leaf 2039929)) (.fork (leaf 66528440393785) (.fork (leaf 66528306077753) (leaf 113643749955258445950943320)))) (.fork (.fork (leaf 113643749955258445950943288) (.fork (leaf 113643749955258445145505848) (leaf 113643749955257345633878072))) (.fork (leaf 136905775456473) (.fork (leaf 136905775325369) (leaf 152334099125940578825339096))))) (.fork (.fork (.fork (leaf 152334099125940578825339064) (leaf 152334099125940578825207992)) (.fork (leaf 152334099125940578019901624) (.fork (leaf 152334099125939478508273848) (leaf 122)))) (.fork (.fork (leaf 250) (.fork (leaf 8523849851) (leaf 8389615731))) (.fork (leaf 8389615723) (.fork (leaf 8523833459) (leaf 8523833451)))))) (.fork (.fork (.fork (.fork (leaf 8255332459) (leaf 8255332443)) (.fork (leaf 8255332411) (.fork (leaf 8255266907) (leaf 8255266875)))) (.fork (.fork (leaf 935920755438411884356153589818) (.fork (leaf 17114833147) (leaf 16846315755))) (.fork (leaf 16846315739) (.fork (leaf 16846315707) (leaf 1252872095844639916863203786938))))) (.fork (.fork (.fork (leaf 2072701) (leaf 68727732084845)) (.fork (leaf 68727732084829) (.fork (leaf 68727732084797) (leaf 68727732019293)))) (.fork (.fork (leaf 68727732019261) (.fork (leaf 68727731888189) (leaf 114852675792886373586534460))) (.fork (leaf 139105067245805) (.fork (leaf 139105067245789) (leaf 139105067245757))))))) (.fork (.fork (.fork (.fork (.fork (leaf 139105067180253) (leaf 139105067049149)) (.fork (leaf 2089087) (.fork (leaf 69827243729007) (leaf 69827243728991)))) (.fork (.fork (leaf 69827243728959) (.fork (leaf 69827243663455) (leaf 69827243663423))) (.fork (leaf 115457138711701987074490430) (.fork (leaf 140204578889967) (leaf 140204578889951))))) (.fork (.fork (.fork (leaf 140204578824415) (leaf 140204578693311)) (.fork (leaf 154147487882384119948886206) (.fork (leaf 2105473) (leaf 70927023743041)))) (.fork (.fork (leaf 70926889525313) (.fork (leaf 70926621089857) (leaf 141304358969537))) (.fork (leaf 141304358772929) (.fork (leaf 141304224751809) (leaf 141304224555201)))))) (.fork (.fork (.fork (.fork (leaf 141303956119745) (leaf 4210947)) (.fork (leaf 4235779) (.fork (leaf 4243715) (leaf 4268551)))) (.fork (.fork (leaf 4276483) (.fork (leaf 4301323) (leaf 4309251))) (.fork (leaf 4334095) (.fork (leaf 4342019) (leaf 4366867))))) (.fork (.fork (.fork (leaf 4243717) (.fork (leaf 4227337) (leaf 4227341))) (.fork (leaf 4243725) (.fork (leaf 4210959) (leaf 4260111)))) (.fork (.fork (leaf 4292879) (.fork (leaf 4227345) (leaf 4260113))) (.fork (leaf 4292881) (.fork (leaf 4309265) (leaf 4342033))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4227349) (leaf 4243733)) (.fork (leaf 4210967) (.fork (leaf 4227353) (leaf 4260121)))) (.fork (.fork (leaf 4276505) (.fork (leaf 4325657) (leaf 4342041))) (.fork (leaf 4210971) (.fork (leaf 4243739) (leaf 4292891))))) (.fork (.fork (.fork (leaf 4325659) (leaf 4342043)) (.fork (leaf 4227357) (.fork (leaf 4243741) (leaf 4210975)))) (.fork (.fork (leaf 4260127) (.fork (leaf 4227365) (leaf 4243749))) (.fork (leaf 4210983) (.fork (leaf 4260135) (leaf 4210987)))))) (.fork (.fork (.fork (.fork (leaf 4292907) (leaf 4309291)) (.fork (leaf 4358443) (.fork (leaf 4227373) (leaf 4243757)))) (.fork (.fork (leaf 4358445) (.fork (leaf 4210991) (leaf 4260143))) (.fork (leaf 4292911) (.fork (leaf 4358447) (leaf 4210995))))) (.fork (.fork (.fork (leaf 4243763) (leaf 4276531)) (.fork (leaf 4325683) (.fork (leaf 4227381) (leaf 4243765)))) (.fork (.fork (leaf 4210999) (.fork (leaf 4260151) (leaf 4276535))) (.fork (leaf 4227389) (.fork (leaf 4243773) (leaf 4211007))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4227393) (leaf 4260161)) (.fork (leaf 4292929) (.fork (leaf 4325697) (leaf 4227397)))) (.fork (.fork (leaf 4243781) (.fork (leaf 4211015) (leaf 4260167))) (.fork (leaf 4276551) (.fork (leaf 4227401) (leaf 4260169))))) (.fork (.fork (.fork (leaf 4276553) (leaf 4309321)) (.fork (leaf 4211019) (.fork (leaf 4292939) (leaf 4309323)))) (.fork (.fork (leaf 4342091) (.fork (leaf 4227405) (leaf 4243789))) (.fork (leaf 4342093) (.fork (leaf 4211023) (leaf 4260175)))))) (.fork (.fork (.fork (.fork (leaf 4342095) (leaf 4227409)) (.fork (leaf 4292945) (.fork (leaf 4342097) (leaf 4211027)))) (.fork (.fork (leaf 4276563) (.fork (leaf 4325715) (leaf 4227413))) (.fork (leaf 4243797) (.fork (leaf 4227417) (leaf 4227421))))) (.fork (.fork (.fork (leaf 4243805) (.fork (leaf 4211039) (leaf 4260191))) (.fork (leaf 4211043) (.fork (leaf 4243811) (leaf 4276579)))) (.fork (.fork (leaf 4309347) (.fork (leaf 4358499) (leaf 4227429))) (.fork (leaf 4243813) (.fork (leaf 4211047) (leaf 4227433)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4227437) (leaf 4243821)) (.fork (leaf 4292973) (.fork (leaf 4211055) (leaf 4260207)))) (.fork (.fork (leaf 4292975) (.fork (leaf 4227441) (leaf 4260209))) (.fork (leaf 4292977) (.fork (leaf 4309361) (leaf 4358513))))) (.fork (.fork (.fork (leaf 4227445) (leaf 4243829)) (.fork (leaf 4211063) (.fork (leaf 4260215) (leaf 4227449)))) (.fork (.fork (leaf 4260217) (.fork (leaf 4276601) (leaf 4325753))) (.fork (leaf 4358521) (.fork (leaf 4211067) (leaf 4243835)))))) (.fork (.fork (.fork (.fork (leaf 4292987) (leaf 4325755)) (.fork (leaf 4358523) (.fork (leaf 4227453) (leaf 4243837)))) (.fork (.fork (leaf 4211071) (.fork (leaf 4260223) (leaf 4407683))) (.fork (leaf 4432411) (.fork (leaf 4440451) (leaf 4465183))))) (.fork (.fork (.fork (leaf 4473219) (leaf 4497955)) (.fork (leaf 4505987) (.fork (leaf 4530727) (leaf 4538755)))) (.fork (.fork (leaf 4563499) (.fork (leaf 4596271) (leaf 4440453))) (.fork (leaf 4473221) (.fork (leaf 4505989) (leaf 4407687))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4424073) (leaf 4473225)) (.fork (leaf 4571529) (.fork (leaf 4424077) (leaf 4440461)))) (.fork (.fork (leaf 4424081) (.fork (leaf 4456849) (leaf 4489617))) (.fork (leaf 4506001) (.fork (leaf 4424085) (leaf 4440469))))) (.fork (.fork (.fork (leaf 4473237) (leaf 4407703)) (.fork (leaf 4456855) (.fork (leaf 4473239) (leaf 4424089)))) (.fork (.fork (leaf 4456857) (.fork (leaf 4473241) (leaf 4522393))) (.fork (leaf 4538777) (.fork (leaf 4407707) (leaf 4440475)))))) (.fork (.fork (.fork (.fork (leaf 4489627) (leaf 4522395)) (.fork (leaf 4538779) (.fork (leaf 4407711) (leaf 4456863)))) (.fork (.fork (leaf 4489631) (.fork (leaf 4424101) (leaf 4473253))) (.fork (leaf 4407719) (.fork (leaf 4456871) (leaf 4473255))))) (.fork (.fork (.fork (leaf 4407723) (.fork (leaf 4440491) (leaf 4506027))) (.fork (leaf 4424109) (.fork (leaf 4440493) (leaf 4407727)))) (.fork (.fork (leaf 4456879) (.fork (leaf 4555183) (leaf 4407731))) (.fork (leaf 4473267) (.fork (leaf 4522419) (leaf 4424117)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4440501) (leaf 4473269)) (.fork (leaf 4522421) (.fork (leaf 4407735) (leaf 4456887)))) (.fork (.fork (leaf 4473271) (.fork (leaf 4424125) (leaf 4440509))) (.fork (leaf 4456895) (.fork (leaf 4424129) (leaf 4456897))))) (.fork (.fork (.fork (leaf 4489665) (leaf 4522433)) (.fork (leaf 4555201) (.fork (leaf 4424133) (leaf 4473285)))) (.fork (.fork (leaf 4407751) (.fork (leaf 4424137) (leaf 4456905))) (.fork (leaf 4473289) (.fork (leaf 4506057) (leaf 4587977)))))) (.fork (.fork (.fork (.fork (leaf 4407755) (leaf 4489675)) (.fork (leaf 4506059) (.fork (leaf 4424141) (leaf 4440525)))) (.fork (.fork (leaf 4407759) (.fork (leaf 4456911) (leaf 4538831))) (.fork (leaf 4407763) (.fork (leaf 4473299) (leaf 4473301))))) (.fork (.fork (.fork (leaf 4407767) (leaf 4456919)) (.fork (leaf 4473303) (.fork (leaf 4424153) (leaf 4473305)))) (.fork (.fork (leaf 4424157) (.fork (leaf 4440541) (leaf 4489693))) (.fork (leaf 4424161) (.fork (leaf 4456929) (leaf 4489697))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4522465) (leaf 4538849)) (.fork (leaf 4407779) (.fork (leaf 4473315) (leaf 4555235)))) (.fork (.fork (leaf 4424165) (.fork (leaf 4424169) (leaf 4473321))) (.fork (leaf 4506089) (.fork (leaf 4424173) (leaf 4440557))))) (.fork (.fork (.fork (leaf 4407791) (leaf 4473333)) (.fork (leaf 4407799) (.fork (leaf 4473335) (leaf 4424185)))) (.fork (.fork (leaf 4456953) (.fork (leaf 4473337) (leaf 4522489))) (.fork (leaf 4555257) (.fork (leaf 4407803) (leaf 4440571)))))) (.fork (.fork (.fork (.fork (leaf 4489723) (leaf 4522491)) (.fork (leaf 4555259) (.fork (leaf 4407807) (leaf 4456959)))) (.fork (.fork (leaf 9663807499) (.fork (leaf 9664815120) (leaf 1204235))) (.fork (leaf 10200743947) (.fork (leaf 10201686040) (leaf 286731))))) (.fork (.fork (.fork (leaf 1335307) (.fork (leaf 11274616843) (leaf 11275427880))) (.fork (leaf 11543085067) (.fork (leaf 11677319179) (leaf 12080021515)))) (.fork (.fork (leaf 1531915) (.fork (leaf 1532043) (leaf 1597451))) (.fork (leaf 13422362635) (.fork (leaf 13422911560) (leaf 13690830859)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 13691347020) (leaf 14227767307)) (.fork (leaf 14362001419) (.fork (leaf 745483) (leaf 1794059)))) (.fork (.fork (leaf 1794187) (.fork (leaf 15033171979) (leaf 876555))) (.fork (leaf 1925131) (.fork (leaf 1925259) (leaf 942091))))) (.fork (.fork (.fork (leaf 1990667) (leaf 1138803)) (.fork (leaf 1990795) (.fork (leaf 16643981323) (leaf 9663832080)))) (.fork (.fork (leaf 9866182672) (.fork (leaf 83572547584016) (leaf 9663963152))) (.fork (leaf 10939924496) (.fork (leaf 92368640737296) (leaf 94567664025616)))))) (.fork (.fork (.fork (.fork (leaf 95667175669776) (leaf 98965710602256)) (.fork (leaf 100065222246416) (.fork (leaf 9664159760) (leaf 12550537232)))) (.fork (.fork (leaf 9664225296) (.fork (leaf 13087408144) (leaf 109960827043856))) (.fork (leaf 112159850332176) (.fork (leaf 116557896908816) (leaf 117657408552976))))) (.fork (.fork (.fork (leaf 14698020880) (leaf 123154966773776)) (.fork (leaf 9664552976) (.fork (leaf 15771762704) (leaf 9664618512)))) (.fork (.fork (leaf 16308633616) (.fork (leaf 136349106503696) (leaf 10200743955))) (.fork (leaf 10201751576) (.fork (leaf 1335315) (leaf 1204259))))))) (.fork (.fork (.fork (.fork (.fork (leaf 11274616851) (leaf 11275493416)) (.fork (leaf 11677319187) (.fork (leaf 12080799796) (leaf 12215017526)))) (.fork (.fork (leaf 1531923) (.fork (leaf 1532051) (leaf 1597459))) (.fork (leaf 1204291) (.fork (leaf 13422362643) (leaf 13422977096))))) (.fork (.fork (.fork (leaf 13690830867) (leaf 13691412556)) (.fork (leaf 14227767315) (.fork (leaf 14228283476) (leaf 14362001427)))) (.fork (.fork (leaf 14362501206) (.fork (leaf 745491) (leaf 1794067))) (.fork (leaf 1794195) (.fork (leaf 15033171987) (leaf 15033589856)))))) (.fork (.fork (.fork (.fork (leaf 876563) (leaf 1925139)) (.fork (leaf 1925267) (.fork (leaf 942099) (leaf 1990675)))) (.fork (.fork (leaf 1204339) (.fork (leaf 1990803) (leaf 16643981331))) (.fork (leaf 16644202616) (.fork (leaf 10939990040) (leaf 92369177608216))))) (.fork (.fork (.fork (leaf 94568200896536) (.fork (leaf 95667712540696) (leaf 12550602776))) (.fork (leaf 10201096216) (.fork (leaf 13087473688) (leaf 109961363914776)))) (.fork (.fork (leaf 112160387203096) (.fork (leaf 116558433779736) (leaf 117657945423896))) (.fork (leaf 10201292824) (.fork (leaf 14698086424) (leaf 10201423896))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 15771828248) (leaf 10201489432)) (.fork (leaf 16308699160) (.fork (leaf 136349643374616) (leaf 11274616867)))) (.fork (.fork (leaf 11275624488) (.fork (leaf 11544059948) (leaf 11678277678))) (.fork (leaf 12215148598) (.fork (leaf 1531939) (leaf 1335363))))) (.fork (.fork (.fork (leaf 13422362659) (leaf 13423108168)) (.fork (leaf 13691543628) (.fork (leaf 14228414548) (leaf 14362001443)))) (.fork (.fork (leaf 14362632278) (.fork (leaf 1335387) (leaf 15033720928))) (.fork (leaf 1335403) (.fork (leaf 1925283) (leaf 1335411)))))) (.fork (.fork (.fork (.fork (leaf 1990819) (leaf 16643981347)) (.fork (leaf 16644333688) (.fork (leaf 94569274638376) (leaf 95668786282536)))) (.fork (.fork (leaf 98967321215016) (.fork (leaf 100066832859176) (leaf 11274772520))) (.fork (leaf 12550733864) (.fork (leaf 11274838056) (leaf 13087604776))))) (.fork (.fork (.fork (leaf 109962437656616) (leaf 112161460944936)) (.fork (leaf 116559507521576) (.fork (leaf 117659019165736) (leaf 11275034664)))) (.fork (.fork (leaf 14698217512) (.fork (leaf 123156577386536) (leaf 11275165736))) (.fork (leaf 15771959336) (.fork (leaf 11275231272) (leaf 16308830248))))))) (.fork (.fork (.fork (.fork (.fork (leaf 136350717116456) (leaf 95669054717996)) (.fork (leaf 98967589650476) (.fork (leaf 12550766636) (leaf 11543273516)))) (.fork (.fork (leaf 13087637548) (.fork (leaf 109962706092076) (leaf 116559775957036))) (.fork (leaf 11543601196) (.fork (leaf 16308863020) (leaf 136350985551916))))) (.fork (.fork (.fork (leaf 98967723868206) (leaf 12550783022)) (.fork (leaf 11677491246) (.fork (leaf 13087653934) (leaf 109962840309806)))) (.fork (.fork (leaf 112161863598126) (.fork (leaf 116559910174766) (leaf 117659421818926))) (.fork (leaf 11677687854) (.fork (leaf 11677818926) (leaf 15772008494)))))) (.fork (.fork (.fork (.fork (leaf 11677884462) (leaf 16308879406)) (.fork (leaf 136351119769646) (.fork (leaf 100067638165556) (leaf 12080078900)))) (.fork (.fork (leaf 13087703092) (.fork (leaf 109963242962996) (leaf 117659824472116))) (.fork (leaf 12080341044) (.fork (leaf 12080472116) (leaf 16308928564))))) (.fork (.fork (.fork (leaf 136351522422836) (.fork (leaf 12214296630) (leaf 13087719478))) (.fork (leaf 109963377180726) (.fork (leaf 117659958689846) (leaf 12214558774)))) (.fork (.fork (leaf 14698332214) (.fork (leaf 12214689846) (leaf 16308944950))) (.fork (leaf 136351656640566) (.fork (leaf 548923) (leaf 1597499)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1531971) (leaf 1597627)) (.fork (leaf 13422362683) (.fork (leaf 13423304776) (leaf 14228611156)))) (.fork (.fork (leaf 14362001467) (.fork (leaf 14362828886) (leaf 1531995))) (.fork (leaf 15033917536) (.fork (leaf 876603) (leaf 1925307))))) (.fork (.fork (.fork (leaf 942139) (leaf 1532019)) (.fork (leaf 1990843) (.fork (leaf 16643981371) (leaf 16644530296)))) (.fork (.fork (leaf 13422362691) (.fork (leaf 13423370312) (leaf 13690830915))) (.fork (leaf 13691805772) (.fork (leaf 14227767363) (leaf 14228676692)))))) (.fork (.fork (.fork (.fork (leaf 14362001475) (leaf 14362894422)) (.fork (leaf 745539) (.fork (leaf 1794115) (leaf 1597531)))) (.fork (.fork (leaf 1794243) (.fork (leaf 876611) (leaf 1597547))) (.fork (leaf 1925315) (.fork (leaf 942147) (leaf 1990723))))) (.fork (.fork (.fork (leaf 1597555) (leaf 1990851)) (.fork (leaf 16643981379) (.fork (leaf 16644595832) (leaf 112163608428616)))) (.fork (.fork (leaf 116561655005256) (.fork (leaf 117661166649416) (leaf 14698479688))) (.fork (leaf 123158724870216) (.fork (leaf 13422649416) (leaf 15772221512))))))) (.fork (.fork (.fork (.fork (.fork (leaf 13422714952) (leaf 16309092424)) (.fork (leaf 136352864600136) (.fork (leaf 116561923440716) (leaf 117661435084876)))) (.fork (.fork (leaf 13690953804) (.fork (leaf 13691084876) (leaf 15772254284))) (.fork (leaf 13691150412) (.fork (leaf 16309125196) (leaf 136353133035596))))) (.fork (.fork (.fork (leaf 117661971955796) (leaf 14698578004)) (.fork (leaf 14227955796) (.fork (leaf 15772319828) (leaf 14228021332)))) (.fork (.fork (leaf 16309190740) (.fork (leaf 136353669906516) (leaf 14362042454))) (.fork (leaf 14698594390) (.fork (leaf 123159664394326) (leaf 14362173526)))))) (.fork (.fork (.fork (.fork (leaf 15772336214) (leaf 14362239062)) (.fork (leaf 16309207126) (.fork (leaf 136353804124246) (leaf 15033172059)))) (.fork (.fork (leaf 15034179680) (.fork (leaf 1925211) (leaf 1925339))) (.fork (leaf 1990747) (.fork (leaf 1794163) (leaf 1990875))))) (.fork (.fork (.fork (leaf 16643981403) (.fork (leaf 16644792440) (leaf 15033327712))) (.fork (leaf 16309289056) (.fork (leaf 136354475212896) (leaf 1990763)))) (.fork (.fork (leaf 1925235) (.fork (leaf 16643981419) (leaf 16644923512))) (.fork (leaf 16643981427) (.fork (leaf 16644989048) (leaf 97))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x9b50f4682f525f931dd9056c4df2610021d710bb882a043caa1f2104da4f72646921f8314e44d7261502174104da4e7263d1a0a0c94e4c7a4c2c16090b0e85829cc2ae61f730bcd82c6c173637489164c5f241432081904944d3263d260b0b0645829cc3ee6151b0f4d8296c6e9316c313a4c544c3a261e6319a4c334c12a52349854e8582c7b620a9d0e858f8243ee6083d05cd8744a7c9317c90f4987aa4135215e50b528254c2a4623909e24c2004153a160b0415878ac2e561e9b0e898b6242ae60b2b0f7585574147a33898eda88e26136a1e8d1cf84b626100217c90f4987c2c10b60929050c87d243d521d710bb885794150216a50f908254c136a15230f2a49226100216610ab082a0261130a9d0f49831cc12e617730539855cc3ee6151b0f4d8216c2bd635098e89855747213083d0a918c4262d86210986218254a7c130a9d0f498582c12161d0b0539855cc3ee60aeb0bcd82c6c1736155d0b618744c18863ff18a918254a5fe315730f754dfc61216157305154efc62d3a2b610f2189ac247e30a730ab982bac2f360b1b17d04e7c63e420bd494f8c5a742a6a1fa10fbe82a325de3267104674dbc610020c610f3082a0255e31e1905c6875842e921db51a78c542c49e30b7306554e3c615be08ff0b4b82ffc189e169f0aff875dc147e15d71c38829ba46e3155d0b918744a5ae31eed0fa94d5c618021d43054682acc2f421fcd0e9a4f9c611220a809738c316410b20b249338c27f4105d3a718b41821642a7132718b528579244e30b8d0eb08aac459621db49238c55e42f2d387185c68c1c250e30aeb0aae4c1c64842392113908bec62be61ff3053987dcc15d633b18bcd87c6c5f413db18aae8b6c614e60aea9ad8c5a9412a525b18b618e6c66aa2159a94d8c748c3a2531b18b4e831d43f6a153d0e8685fd24d6308fd05594eac63f2a155c9558c78643ac20b8d0b584f2c66962090a9658c22ac6963157305f9492c614e61e9a9c58c5a7411fa0b7d0b86482c6132617431db04bcc63aaa1fd50fda49cc63dda3d909d98c27b418023131047085b84108208db11e88e4c619b6087b0f944c4c6686228c1064e87724178e082705ad85b6c2f760b3b0f9485ba43b61343184c98bf443e520a7b04ed8299c7fa31eed15284bf463bd209e90ed8877243a7633d1866d856ea47a309930ead8236c16b60cdb05e38219c612131d1860083274178e082705ad85b6c2cf60b3b0bf482a842f613cd184c985eec14f60b5b04ed85c1c178e0a670b8a832743dda329093a8c7bb445213b518ada8ad4616361573045548d462a3a17e89ea8c557416061dc29aa8c55cc1635255185e38e54664821f2894a8c7ca42f760a7b05ad8276c178e0a67064e8a946123a1f529928c2e7c3ca2092e9e28c7cfc3ca21f2e9a28c264c10f608870fe38219c3e520c9d05f4874742e2a3b91861987d4a57230cdb044385c5247231d030ee94f6461326093b059d82d6c2db617bb0bd38209c3e521f530e8e832724d231fa50fa94ea4613da0b9e9548c2b0410813291865987d4a452309930e8e82fa43ea617150bd38a24616b617069848c32743dda3f118e8e87d4a5e23169d0b138569c762309dd1588c324c12fa16929188c2d6c3df53d118b4e8264c3c460b530ba982a5c2aee09bf0fb785cbc141e17f10b1285de43c0a2c11066d8301a58231d3b043d894041761381184ec878e2502308010be482a0412520b21060c85ac24fc30801045087c843e0933e18521857542eb21eb896f0c2f1c16b608c692f0c2e542de939e1840e82cca53c308010be4828442c220cb09770c7a4c5a8220a10ee14eb865a8209529570c5a44125132e18f398752c3d713ce184ee827643a7208bd0f1c4e3863dd61573042d4c386132617bb0b3d85e9c674137618bd389d8616b60bc69db0c2f4c2b052b61848e8790c15192361846987d4a7ac30a9d0f49831cc7cc239209cb0c2a743d260b0b12108f98614e60c03050189a024cc3169d0a9e87cf42d2532618b5287ae244c32d410ae18d2842aca1f9b062d879cc16e61d4b06258a9025f432d411d504de86153a155d05ea895042dd533a18f9487d4c7b430c89043285fa26b4308011a0085f227343157304b94a68610020a611320486863aea0a749f50c7d6c2df52ea18fad8201a6d431d5b042049a863fda0ae89d50c2a743d2634a105018fc84468209529a50c2a743d261ec30ae18300c414309b304a94fc86153a1e930501897024e4308010be48888415021f51053085ac45982161904944e486153a1e930639825cc2ee60a730ab987dcc2a36085b0af58cf02444317c904b089304598209289210c2a743d260b0b0f858322c14e615730fb98546c3dd60a5b19e0cb50412a609b311a08570c4b831f830aae4e70613b21d3894e0c54743e5131c18be487b3c3a9e09289760c2874193936c1864e85474758309ed0f944ab06123215190f9448b062f922b410f494b30618320cd10b58493062c321f110f584a3063d7615bb05ad8336c2f4e1fc713a0cd80419393b418fd18277256830c530529824a2468309b30e818770a5a831eb306218570a4a831e730e954e5063b920bc90b448850617e208409f20c258418aa1db49b20c5ab43b7d264184b082a0274831e730e8d4a90615b21eb89920c2d6c2f7522418aae82a04588315eb1a20c7dcc2ee524418581873d270830b5b066d8756c2b763f81842085a243b91378184338d8045b013b8186008236c2b7608410544877225b031d3b043d87f1c73031fb10bd8832743bd20a690f944ba063b4a1f289b40c2d6c3ab526818a8d87b0a75031fc506228579265030c01046d856ec3b920bc905448e2063be208409440c79e42d7130818f49825e446020bc504a987f642db22b018b528cc0618861db89180c220c184a16389680c21ec6a0317b11280c58c43e5139018f948a4063fa208409880c31b43a3e157f05bf8d806600209929300c300411b60bfb06038210439f21df105024d0061502092904b9855cc3e15300185d987ecc3ea5) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xc01133a82d6c12761fb10bd8831442c620c311cbac7ca41082087b10bac336c11b53e759b0085c525ceb08e30a894d9d63c1e31b4933ac5eec2cf61f29193ac54742c6217e89e3ac2594103222c90b85879cc3de61d4b0ee88a2027f6b0af30b458792c2f5208390ec84aed62f920aa50532824a413521dd29adac5f2413721eb9047487742636b3e250a738a2d27d6b0a9d0f498544c3a260c7d0f31826e42a961d4b0539879cc794a1f9b19a44a2d6100217c9054e87a4c3ffe26550b3089554438a27551244831c414e20c29051b8f7243f061d4904b28cf543d36159b0539855cc2de61f8b0aa5853ac2f36095b058d88da42d861dd10edc856e418fa0ad90441820741666095299eac2a743ffe15130e89831f43cc6087d1e6a829cc2de6154b055585eac29d61db9053a8307473921dd09e6ac7a4c2a363ca511b48334c12a61f9b0f3987bcc3a961dd10edc49d563d260c7304b9829cc2ae61e9b1e528216c4e912555854e87a4c2f8616770e89892243d3636558539831ca4cab0a9d0f498fa5448aa21c50be1859dc472a1d12922ac20042f920a9d0fce89e5418e20a371bcacf72416912795854e8a654177a151311cac7a6c17360a730fb982c2c3a16219494cacd32453922195916485d227d2b08010be482a7414e22be510e28ad943d3a3d1505398582c3c56172b0f4d8544c3a260bbd043e8d324136a22c90fa485d043a9a1e549e8ac7a4c18e60b0b0bcd8256c459227a514e487d244e9217c90f498266c2b361d9b0f39855cc16e6092b0515832ac6f9209290bb487da42bca09d313f2c254c3cc60b3295f2c2004153a1e930be1856743f3a086f0e8987a6c1336159b0ecd82e6c14e61e730ab982dcc3ee60c730585854ac12560b1b06558742c459223690fa48df244582090905ea8d72256cb17c9054e87a4c438a1e9d14528f29414e60c73058588b244f4a16c314e48746c1636171b0fa4879cc2ae60b730495822ac2b36162b1be48744c125216d31bd2c5da42bc927a5840085f24153a17bd05de8544c13361d9b05cd879cc16e61f730495832ac3a1609b50fa485d046f9232a585408242412513ca5854e8546c3d3616c31c52c2ef42a2528a5854e87a4c464a16c305de82e0c2a263b2584a987a6c664b0a730bcd48c963d26151b058d829cc2ae6179b0acd8254c3cc615129f12c5f24153a1e9306018280c3c061d17043b826742f5e16c30a8d8746c16360a730f39855cc18e60b0b0aa5824ac121608ab124488b242e921f491be4824a42ed231c585b4856e2438b1e93161c85b9c146e3cb917c28744c3d36159b0ecd82e6c14e6157305b987dcc18e60b0b0a958586c2f360a2b058d832ac3a162489116485d243e923e4519228254c2c861e8d11a04f91610020a9d0b618570c187a23889522c75c412513245840085f243d2608430e99857943d520929048482a042e823fb897c2c2004153a1e930a91820f4147a163d0f918b214491233051d8282a043e4209b50b95822ac19560a730ab982dcc2f360b1b0ecd8bc12590b1e930639825cc14e615730a8d87a6c10b62f058b618dc162a2627058b198254a760b080105008dfe2660b1e931902829cc1616179b11648254c2e92090b0e85855cc3ee60b1b05cd85b0c2c6615129902c7a4c2c16151b0f4d85d242d8615131164858cc19163ff984a987dcc14b537f98f4988de459f221f9053985cac2a361e9b0eda826d42d8615130f46891e243f317c90585854ac459209290bb4857941456157304558c0a259f31e93050c875c43e92160b0485829cc2ae6179b051582c6c12a615e50e9985b0a46f317c90bb28f9e43d5215a90fa4823043c161e7304794f9e63d262db90b618770c3d1a3fb9053985cac3d3609b50a89891e62c660bd504a9874ac3ce61f9a9fdcc7a4c2a56161b0b21858cc17aa151304da893c43b352db984008546c3a360b1b0539879cc2ae61f8b0f2585f2c121616d9051287d242a820c389e5cc20042f920a9d0f498557415d61eeb0af5829cc2ae61f730b05820ac3c56172b044d87a6c3e1617730e8988b24491217490fa48df2412521769048485794150216d304fc823c42b452c398fff8a4a47b9230891fec8545c2f6e2d689fecc20042f920a9d0f4982c6460322de90b8083044142216110f088239c13ce0b170b008540410523d1904a9893642aba0aeb053987a6c3a261d231af44936659d21d030e8987a6c1336159b0ecd829cc3ce6157305b987d2c2a561e6b05758762c3c961ecb047582fac3cb60a2b058d832ac754223691dcc8be643e6a1e490524824f466320a390af28766440b31f25047c82fe25f3335e90fca82f5413693b998fff8e264169217490bb2828e43ba60ae70fb6855342ef21e510a78824f43f621ee70f4c824ec2a76162505ad87d6c11f616fb1c084e2663ffe1f35049e8cc6414721dd30ecc87db429e21f8d1a8c4cc66184a1fc50ecc4f4662d4a0c4314f44d4663ffe15230e818744c1336159b0f39855cc16d608eb0f2d82c6c3ba623410fb687cd43e99341999808258c2eb13819854e8e4243d253019854e85e6c10b60a730ab987a6c3dd61d130aae85c8c6bd22de9841b8b5a26bd31ced060b497a62e461f230b784a7a6153a15b90aa58752c14e61e730a8d87a6c2dd616c31174c744c79d3083d0aae4b3a6153a1e93041e8548c5ed209529874c794412761fb09fb4c59443e512f698b528310c2d8615b90a8d829cc2a952369852187a342b852d69840085f24153a22c9124485d243e9229a90539854ac15d6179b0aae8fea41336159b0ecd879cc2ae60b730f2d828ac19562c289fd4c2004153a1e930e89820f4147a152304a98310c2d860b1b0ab9822ac671129a9840085f243d260bcb041585cac2a36089b0f4d8f1243a261fc90552824242bca0a8104fc85b4c11e2174105128568c3b6a09b50b8187a3417aa16c30e958310c3ce61f9b04a94a4a6153a1e93058587c2c19160a730ab987dcc2a361e9b0f758296c6a112c299f24824a412120a810ba08c0a63b6a) (ReplayFast.packedGroup 6 0x1ecf10d14fd8e100217490fa48fc3477453b63846d889b419b6151d043d8b58e2dda1f289ab1ced443b8525638b0587d2272c709ad0baa87ed262c70cad0bea878b4118e0cc705ad87d6c178e1fa713a04898e10821d5b05ad820ec2fc124638fff82c6c3e3615730fb9822ac2cd62ba29bd1c27b44e6127a3853e8d6d277472d0d05404ae8e136a178c99d1c30042f4e086705ad8336c127608db0fd88c68e18a2084090d1cd70c3c3209651fe18539c49453aa38f498873414e61e9b0e898334c5b9934a39bb087d4a49470a9d116482c2c3e160c8b0539855cc3ee6151b0f4d87bac14b615130e898948c133a38189291c2a743d262a2306018334c12a61e630ba7855724c470c9d1d11c78743e512a238b6185d3c7e412223848e83272784709930ed282e943e521f53053d8276c14cd202385ad85e9a7f870801054e85c643e321f670e808f1d445920a43197085c2a6b870801054e8bb0c3c021d0105ce8317468b92ec3854e87a4c74863e4315a18d10c14061e0304ce85e742d8631bd0a8d82c6c14e61573048585d243e921d711c1e4ad0e100217c90b08878443a2e16010a808c7b468ba1f8312d88fad27c870a9d0f498300c29ce34429d21c2004153a090105808767410ba3e9c9a21c20042f923dc90ba487d2456061d7105b885aa43d5231ed18de87e0c4eaa0a810b9087c842a42228d0f318e20c4d060a730aa588a0c137126838f4987a6c3a260cd3180e48a0e3d261f8b0bcd82b644907088304a94e20e794a16c305398746c2a961e7304dc8762c2f3226029581c20043d26217d14fe8d00c4f3a2e0d04a989f742a46259d0aa082d04447a26038fc582bac15b23f211101c58e42d862c039d208792a680708010be482a7414ca240d157a8a294590a09291d3682da42a120a810ba08c6b45bfb25cd0aae85b0c6d9a0aea94fec7a4c785a2cfd04e9877645f921f8b053982f2c3d360a2504fc8744a59fb17c9054e87a4c4f3a327d053982c2c3f16154b05758256c12520ad90aae8fc84154a0b690fb48220c3b720953063e82cca42fb2cbd1c3e89e7464fa0a731c1e8740c4379327d8f49820ac3d3615e50e8985a946691387d840082a743d2609d310de829cc11361e9b0e89827e4107a15a312e6823c4637a27551f5a8a6f62a420a8098decc7746a3921bd8be482a743d260b0b0bcd8e0f4125209530f4e82da47a312cbd840085f24153a3e3d157a824a412120b690a848bda46a7a0a7306398e0f415021e9d0ba08a1b26a7b1e930f4d8f2942a261d130b698b2b27c7b1e9313ce8b83412a627dd0a918e0f4447b0a7304158f2942bca0aa512164e0f62f920b0b0aa582bac12523f2105528c7124fbb1d130f4d8266c2b360a730f39855cc16161e5b05158aed42bc931dd840082a743d261d0105808bd7418060a030fc985b0c2a360b1b0539855cc1536090b0acd85d247e1a151297aec2004153a155d1ee482bac2dd617490539879cc2e421d090a9087a6c3a96169b15808b9d25cbb1e930e8987a6c13360a730f3985e6c3cb61dd304a94d1763c1e3e9c922ec7fec100e0b5b0fad85eec2f4e1f0715608f9d24f3b17c90bcd8296c14e61f7304158322c4839359d8552824a24b3b1e930e9185b4c16463a1d0b784fa76100217c9054e87a4c5a3a1f010b08878443a2e08290aae8f7247a320aeb0f7587d2414e61573040587a6c10b61d1304a98748c164616f0968ec5d3c6a3b0801054e87a4c15020c731844829cc18060a030a8d85b0a743b17c904058302c14e61e730585830ac483b09291c0ec2a942bc9281d864185e32603b160b044d87d242ee20b710ad149fb62f920b1b0f8d855cc3ee6090b0ff98d7b63e9216a90f584e7b610023d6105404c7b6153a1e9d04ce856743b3a0b9d1a6687b3c469230890ba487d246cda08010be4854043a123a6d0f548e5b43a261e9b04cd8566c14e61e730ab985e6c3cb60a2b1f244e5b6153a1523041e88cb45c1a2cad0a894d9b6100214e705404e9b6100215010484890b244db1d5b046d82d6c19b60bc7043389d0250db17c9054e87a4c469217490fa4875c4485a0aa505b485424635a083d0e818f0b43a263d191d924c6b65e5a152311968544c595a0c430b618546c14e60b8b0aa58d062595b1e9304a98238c3f3628ad8f3985a6a615b1eb10ed5879cc3be52f2d84008744c525a0b9b05a087dcc5f99232d8f4d8566c14e615730bcd82c6c7031292d8e89824f413361e7305f54b8b63ee61f1a9b16c5f243d260a29055282744683209529e16c2a74107a17031806490b62f92292904944a0b62b1a0b031016c76d456a21dc297e6c742c3e9137cd8f39876aa4f9b1e8d11b48ad443b6933cd840587a6c4bd21d1296e6c97347d6a29e892e6c7a4c18863f211c708254a439b154b05758fc842b7136cd85398546a4d9b1e9b05cd829cc3ee60b0b0e8588d32599b1e7304954d336100217c90440831c414e216290f14821dc2cee379493a6c29cc161622c895a6cd3245392234d916487d227a9b08010ba0875043e923cb10f584a536153a0a3d061e8f9363a2639b10ee14d936100217c90f498abc444e21db505b4858442e561f2b0455832ac14e61e730ab982dcc3f960af305f9828ac1636150b0ecd87ac42b861dc30fa48544c2d5216330aa085e442fb215e50b6282c14157209a49146c544c2cfa1e9b053985faa491b17b10fd8858c47ed1308d861882102411b08db04204fc363a1208e29786c2004153a1dd50f90855742e920aeb1e86c29cc2c152d0d847887dc42b45250d8e9087ae2721b0a9d0aae8fc8414fa1eb89f06c22a412512e0d8b528310c2d86151b0b8d829cc16e60b0b0b1588b242bc9240d8f4985b4c184a300d8e8982b643d360a730fc54dfd63e521715144885eea57eb0b2304a94cfd616b6093a91fac7ffc16d608eb0a7682d324beb0993053d8276c14ce2d7090fac5de43ca21fb1049d82d6c2f763ac0957ac7a4c16160c8b053987dcc2a361e9b052d85b0c3a260c430b698254a5eeb16c31cd88744a4eeb))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x247b0fa987bb4199d247b8b4e85b8c5f760aad0b8e85e2443b52fbb864e88f6c152527bb84c9825d4717617a3041989cec16f234bb0b4e82ab42f1236bb044987e143afa08d89b5dc30042d3a09e305898277418b209050be085af269770c930af185b3a717709930fa9877b42dc60c630ad68324a6e771d2d045f49cee132614e70bcb8233c3eee08370f0785f3c3b9e1ecf0ea785d3c3b1a1e190eb08c0ec193a24d30a7e88f6c60e21f530f2782bb43af20acf1fe58593a6077092d0ad682ab4159e1d9519ed875e47096164e99edcf1ac3c9d23db8b4e85b8c2c3a0c930bc48218c3f0a1d7d04ee4876e15661f850fbe82ee411b126db8b4e82eb4193a24d3116dc77f417fa09dc966dc218c13b934db8f768a6ca49b71fad0ef882f2251b70c010b4e8264c11320c990b4c858143b0a17a31e054cd6e6696235b855685b3a7ab715e50b61830944211255b86398bb8c1501295b85a687d3415a614ec9f2dc5c0c2ab92e5b9e4d85e5a6cb71f73132dc57ac2ab93a5b841b8539c153a305b0f7e82bf43eee1dcf1c2dc557458822488982dc7ddc2ac216610a7385e5c121e1ecf1e4d8e7b447370b790f274f66e3d260aeb0f75829cc2ae6151b042d8b50449062ee0974dc2a743d260c0305018270a553708550eda4ca6e11e2085518d94f26e2e2a1707064382d6c2db62453059d87ec24137160b16d88aaaa5e3708010fff832443a8215410a7683332463708010be482a743c3237eb0539857cc1016160b0b958546c55621eb10eda856d416421d411ad082da415a215490ba485bc415ca1f950ae185ef46f4137eb8be482a7418e60b0b057585e6c12522bb3117582fcc3fe6342b0ab987dcc11561f1b0eda856d42b862aeb861e85ef42ab922eb840085f2455621eb10ba882da415021d410aa0876d469e215489bb5c20042f920aeb0f75857ac14e615730fb9857cc2c161f0b0bb98cc4c125216b10f5882da42ea20a810aa0855243eed226b842a82a0278d7206b0f0c8a1ac3d6e0a1718384a1ae3dfa0afd1e95481ae16ce1dd717d5cc1c447962aaa93d5c5ac43d622cc10fa8822446b413dab8be487a4c72c209291660857cc3fe6342b053987dcc1106179b0f8d8eb8255570a9d0f7e82bf42ab93cab840082bac2bd60a730fb9857cc2ee616b10f5887d447ce1372b864187a443d620c391265877ca4657175104944f4ae100217c9054e8557415d61eeb0af5829cc2ae61f730af98582c3e16177314f089c8418e20a710aa44d0ae2be61ff3053987dcc2f361f1b1fc54ff2e3a5a1d9511d9876d457662bcb999285caa67970ad10b5848f2e15d61eeb0af5829cc2ae61f730af987c2c2ee627209f65c5a742e8609e31865827742f460a270b4982d6c2a4e1ffc9a65ce68410b524cb8f398792a719715f30f584a32e6d9a0b0a9865c5a74132616e304f18dd2e3ea609dd04338336c2c4d334b96b987d3c18023b8b0b71827b414d216ed06348d12c10c60c9313b98269c16b61f5b0ead8201c10820c5904824d12e5f160cdb11054e12e19061e911856827d2409709090ba44fe2e57661dc297c5c5a742c4e3d0b04ee4ee2e6d16169d04c9857b43ea617a7043382d6c19b61ffb0f538589c13ba08631c054da2e2d3a09930eae8278c13da0a690af685bb418d21f531e858336c10cd308b8bd387d4a4117177704f882f2473e62ea104dd4ec2e3f5a0bad0f7b4cc2e10ce220b0fa94f42e1802169d046d82f6c120e1e870ad38bc4410820a930ebe877f43b0a0cd504028208244171fc711114f02e2dc61f529605c552c2f362b0104a94e02e1802169d04c9857b418d20905062c85cf410820893046d85b8c7be70cdb043387d4a6be7169d1f798277273e70c010b4e822642d320a049f79c30042d3a086313b982d6c3ab62453042087fc418b2090504038281c3eb616db04d385f6c2d260b3d041049dce2d3a1ffb0f5385a4c18d2173d04824b5ce1802169d044c832642d32098f0af1876142c0e0b5b0ffd831a414092a7384c98289c2c4e0b5b066d82f1c10ce3873864e8a1ce2bda2a509839c264c3e521de90e8e876c43ea61eed0ea84aece3d261eb3105048ece2b1a0c830eca880b26b670b5b04a387c327367090905404a6ce52a2099298d9c76d469e21f489f59c575415012eb38f94828c42f6126b39bc087ed419b60b869959c78c42f6122b38b838321c150e0b5b0b6d8276c2f760b3b06138e6027e6709930bdd829ec16b609db0b8382f1c14ce1715064e824944a67161d0fa94e4ce3f5a343314e985d0c3d761dbb05dd8a30416b616db04ed85e9c164e0ba71de94d0ce2e8617bb053d82d6c13b60bc70a9387a9c14ce0c9d1de9c7ff449a52bd38bd687ed42b0e178705ad85b6c2f761dbb14e9c2f243b9209f116494fb4e7fa20c9c9769ccb4c2e2a3c230f4285e8c192532d384c982494180a1f530b718324a49a709930b4982a4c2fa61f330fa94fd4e2f52092897a9c5c543ff2158493a9c2f2467a2378095a9c7ffc2a361d1b0539879cc15561d8b0f25876ac11d616750f7a85bd44bc21d950bca823b42f3223009129c5e6c2c720a730b254d14e7c2608409229c30043ab617bb1829c21043f221f289fc9c21ec12f623510f9449e4e3f62093b059d82d6c2db617bb0b3d85e9c190e3601174987ca43b4a0889193a4ba4e132616690af685c54174a1f529949c316411aa08209e49c57b43ea52c93844487ca26927093d0ef582fac14e61e730bcd8746c62112f1396fe82a726e2715e1046749c4e2f5a1dad04ef4ac4e3b1a17969989c5f242c320c1904944b44e2a3a0c9c9a89c273c179e1ce70fe78a84a62271ebb05ad8581a7c271d5b046d82d6c19b6093b16804a84e18021f4f1bf1859c43ce20bd70f1b826dc2c6e0a1d0ea285ab4518215c89bf1c30043eee154f0b678253c3a8a16ad050e87a245182226d0ae48aa443b9121e39460877227dc72ce304004bb8e10020a9d0f498552c15d6155d1f908780c59c7250d0adc4d38e153a1e9306018280c2d8530e38b9187d3241c7) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x178b042d82d6457661e9d0fde857942d8609d305414847e100217c90e84855643a42241f0539873cc2be6160b04588e9ec1291241f8be482a7416161e8b0fa58272c15d6161b0bcd87de42aba2bb30642893bc116221ef12f7c56a42d5215e51bf88252243df17c90f4985e4412520af30574879cc3c661d1b04a98590c3a0616c29277c5f243be60bf30bf9879cc2ae60b7306058762c2f960beb0485858ac3b32174904a4857943d5216f10512825343c9a1d03049e4d9be10020c01054e87a4c6c5e208f042083104435e224f0e90874242ab216b10af987fcc14e61f730fa58272c15d6179b0f8d87de42aba2bb3064288d044e0a15c290d7c5f24715e1d091393829cc2be6160b0f5885ac4129217510b54892be454e09289c57c20042f920a810639859cc12e61d730539879cc2ae60b730af9820ac2b96085b056587ac457661f790af287c142b523a069b17c20041802169d1ae782804188208410ead8236c3db60b5b066d8276c10f61e270f94822a47c1e231b1407824b43d7a09dd043189dca6b9f08010be488d3c719e15090e8482a046b420c7304b9829cc2ae615f304158216c3d622bb30ad485792719f17c91393829cc2be6080b0b0587ac42e9209490e9685aa42de1234f840082a74449e08a10e90855642d6215f305f98d0ac14e615730575822ac2aba0c3d0f5a4893e10020a9d0540831cc2ce609730539879cc2ae6151b0bc58216c16b22bb30fde8570a671f1d790b8a891742e0e0b5b0ead85eec3bf608410f94873e43f321ff1050249a3e3af21715122e87c1c73e616050fad8318c3e7616fb060487ea43c71208f8ead8236c3db60b5b066d8276c2e0e0bc70f538219c3c4e1715136d8c43a721f2a1705d68f5da621f1eaf0ebc854ba7c1f231b0e96827b42dda163e9d07c200415d615eb053987dcc2be617730f58832441501280f840082a7471ee1eb1064882a044fef0c7304b985dcc14e615730fb98546c10b615eb15d98f54253ef0aaf0f178267c3af217151b7bc5c1c110e0a8705ad8336c13b60a270bd38569c184e26da9c7bc2a742be6342b053982c0c50e12f778b4e87b6c542e09db05fe877f43c4e09dc9ebbc2ab42bbd2d7784f687ca42f76087b053d82d6c19b609db05e387a9c2c4e0a67136d4a9de4f6e1715122e85c1c190e0b5b0b6d85eec16761f29172d82e5c73e61fa90fd849ede2cf2273718cb4aede1802169d04c9822642d3217770fd68822c3e5217bb0fdd829ec16b61f5b04ed87aec3ff60bc7055d8299c3b921605064e821242f462532985bc22a46b4120b78400831cc4e4e1621054049cde132614e70f07820dc2f9e154f1d1387b3c2e9e1d4f048787c94746e1f77138b87eb447f624da9d1bc3124148a2b570620820043d2617970ee785de42c9e34d7156b858842cb22f87051087c144e4e1f7905398232c1996082b0f39855cc3a961f0b042d8ac0445922bb304a9830942bc92ad7840082a042ec23cd78639829cc29e534d7854e8598449123a5b104385dcc156a1e590fb98971c2bd63e5a95abc300410821d5b046d82b6c3db60b5b066d85b6c13b6157b0ffd82f1c3d4e087b043385fec3c4e26db0f94873e4119e08a90ab08598449123a5b1ad0831cc196a08190a84829cc2c161d490ab8828143c0a08630bcb85de414b1319786008e05c121e08410ead8236c15b60b5b066d85b6c2af61ffb043d85fec3e521cf90bcb85de446b63ef306348945a4e2f0c010fbb87eb4522e090f04204f45e16160928968bc7eb46a2f0aad0efb4945e14b20a049c8bc7eb4522f1d5b046d82d6c19b61ebb043d82f24742f0c690f944a85e3ab608db113682d6c19b61ea704338934a702f0c0104c08310451ce1ffb040382d6c3eb617bb051385e9c137617c704d387ca449b626db0a738783c106e17cf0aa78e89c3d9e174f046787c943a9e1f77052285bb4159e1d2d1ed34a39e44ce1d4f0a738783c106e17cf0aa78e89c3d9e174f0f928d59c148a39669ab3ca59c3f5a1f769cb3cc59c52cf326706674c59e125a15ad1ed382b3a5ccf3a670fcb875e410ad3a6785bc85de4185d326784f68d36a44cf235b04b68a01c159e33270a738783c106e17cf0aa78e89c3e4a1ecf0ba78753c6a4e0a451ed3c2004734e26a714538c89a734f08010e8485424150235a10639828647cf526a79393829cc2c1629fb1153c5c2c3e161e730ab98572c19962b269453c31cc12e60a730ab98582c3e1621949393c7d2c13962b278fbc87c12664f1d4f12938d49a7a4f1f291693c58747925352795fd87dda4a4f1d2d04678539c3c1e08370be78553c148a2a271d13c8e6c2f2d2a27911385e5a644f165905404889e1002169d0bbc8593c2a9e1dcf0f6785d3c19061f2519638971c150216591923877f417fa09dd0b138a9cc726125c78f49831cc12e60a730ab9820ac2a361f0b042d88b2457663d5a9963c53f410020a9d1523859643b7a0a810639859cc3ae60a730f3982dcc3ad61feb0ae582b2c2ad615fd0fbc8295417ba17970b6787b3c770e1f8d0549823342cc6164906424a91e2f2e32478bbc85b3c2c9e1dcf0f678821c3a123b8705498598c2d0a2f8784e58c61c14e6082a9dc3c7a9c3b4e0b5b0b6d85eec144e17870f948d7cc186a087498c3c5f243d2615cb0ee5879cc2ae6170b0fcd82d2c45922bb30af282094184a092904a987b4456012087840082a0418e6167304b9875cc14e61e730ab982dcc105615cb0f858216c159622c915d987de42bca1f0504128e81e2a1235a09503c956c100132078539831cc3e9609cb054087de43a121f049403c202418c616ed048287ca418b2087b066d8bc4257f724db04c988fee3d7628c105ad85eec2f4e28730f944a7ee169217490bb88206463812efb86008cd6c3e5217bb0fdd821ec14f60b5b0fad8336c13b61ebb0ffd85c1c138e0bc7049387a9c1576177b0f038799c11b61627053385c542cf228db04208936c4db62a7a9f3dc29cc2ee225629b3dc29cc152238ca9d3dc5aa42f212a7b84c9825b44f76) (ReplayFast.packedGroup 6 0xbc10f1c53e46132617bb0fdd82d6c3eb6170705e382c1c2e2a0c9d065983192c7230c0104c985d0c8d220841042887ec41276153b05ad87d6c11f676910b7d87c9c13b215530f1c874e410b221f504c153a462ef2164ebb48c264c2f7617a7324851a463ab608db05ad8336c1276087b0fd8829443e51429184c98236c44da0cdb0b0e821ec10ce64919e4987ca2892309fd18385e2465de2307104675a2462ef21796a448c5f243d260ac50b4f856cc2bc97f1186098bbec54ee15793f088aedc180209930fbb87eb4722e0841126d87aec51820b5b0bdd85e9c3e5215ed0fa9858742d9d65118f5d856ec17760b5b066d8276c144e17a70fe382e9c4db57e118624878642f9e7a10a708c20042f920c7305859184646560a80bd08c553c148a1d4f041b8539c882152118ac382e1c2f0e0b5b066d85b6c144e17a70fe38769c4db544118f079c30414ca15650f9283294114a55613fb085d3cdfc15fe185c68267adfc30c010be487b3c121e44010ee799084abc20c410448821043d6208db0af98336c14e6087b05858f8343e5155e18be482a743d2670e10e84978843d3a6ae1053982c2c3e9609cb0bcd824a43ef20953054882a1411061eb10ade8d0aad5c317c90f49857cc2b16164b0f5885e641522092904458322c16e61f7306258296c2db209532470c220c107170e1840082a046b42367b06395fd8610020c010f49875843cc20c61048787b3c2e9e1dcf046782a04d58235a105d68b5dc5eee097305ad822a494c20840aab0c200418021e933c609f304d8c21d610f3083184411e29f70f678233c15026ac11ad082104175a2d7704b982d6c11524a618ab987fec138e085b14038254c11a61decb630c5d3c88020c010be487b3cc8424ba106208210411b6208f066d821ec3e5208a9049482c2c3e160a730ab9857cc3dd61eb11555832447c1d4ba1840082a743d267aa105408d68418e6167304b985dcc14e61e730ab987dcc2be6151b0f798216c2bd61eb10b588254c2d2217d125408aaac2b8623410bc185572f54317c9054e85a743a125e210f5e99c8414e60b0b0fa58272c12521f79045482a143e52166305de856f42f76087b0ae182d6c19b627ed0f538589c125a09dd04318324ace4317c90f49873cc2be6080b0b05856ac3d6216b10ba48252411a216a9049485e442de2088b0645879342c9a0b730fb987aac14b6167504a987c0c39e95e218be49708414e615f30b0587ac4129216a9049485c2c3e161e730ab98572c2d360ccb3a10570863e9609cb054d9d0863ef20b63054259086100217c9054e87a4c3a0a65c12360874842ab216b10af9877cc17e61ff30539879cc2ae61f73058582bac2f361e5b048587c6c1252155d04a98252446821d0304d482f743ba565c18400830042f920c4104208236c19b6087b0f94822a412520b0b0539857cc2c161eb13360c5504129146c1854e8e77c3b7a224eb560c30043ab617bb042087ca4188230b6be60c30045afe169cb660c20042f9224c10b5482a043a120948bc60c3004171e17af19c782cbae1837281272087b3c3b9e6f40bfa0c7ac4152227aab7a0c5d3cdc822fab048792a04ba8221af20a08596418e60a730af98b3043d6216911ad05750610020c0105008310419223a0f042087ac4721e15f30ff9853f414e61f7319d8505061002322710d75790610b62bb2b720c2e34d5014e418eb085d3c153a1e931b78831cc2ce609730eb985dcc14e61e730ab982dcc3ee6082b0ad587fac2a36098b0ea58572c3e16084b0b558216c159615eb0fbc87b3cb7020a030f01826742f3a15b90afe87cc47ac15b81854e8aecc2bca5a8120c082b6495021d8d2ac0855747e421dbd0f5c55606153a1e930eee85f7413860c4305218254c2cea15d31220506062f921e93041283094125209530a8483344190a7a818f1982ba2b5033d613540c76349503090f2c005ca063d261ecf04878773c8802174f2480875843cc236f10630831cc2ce609730eb9829cc3ce6157305b9820ac3fd6151b0bc58572c2d36085b05658aecc3ef215e53e808893c3b8615c304428274c4e097d01854e87a4cb20208850ade82d8c2bfa16330eee8270ab2030a9d0ede82d6292030c0119bf8bbfc10820c4110d79480490020a91041287ac4cc0315f30bf9829cc16e6179b0b158aecc2bc95201840082a74449e15590e9085ac42be6342b053985c0c50e1440185c687634b00308cf16bb8333a900308010be482a743d2621af0ede8e77c3a121d210b58857cc14e60b0b0f4587d2c13960a9b049487de415d20c850f1982d8a5dff1d5b046d87b6c16b60cdb04ed82f1c3d4e087b04338789c4db61f290467822a4171a362f0a7e8aaac542e092d1bb54cdfe1802169d10bf8b5fe11320a990b4c826043a1e268f0a87485fe1802235f0a7e881fc18820841046d8823c542e0cdb155582e34125a087b0f94822a46ed5207f840085f24153a1e93176f876f473be1d090e908c2fc2d6215f30ef982fcc2fe60a730f39855cc16e61f4b04e582a6c2f3617cb0485858ac3ef22bb304a485794687e0c84985fc5f243d261d8d04c68330c57be0a73058587a2c3e9609cb0a7582a6c3ef20c85141f822c43be60bf30bf9879cc2ae60b730be58242c2c5609490af28d0fe3d520a250ac982d8a507f17c90f4987ffc77be09290574878cc3fd93bdf92f785f2257bf17c90e79857cc105608b10af2856a42f2139df840082a0416b216730f3985e2a5dbf080110d787634131a0cc31c6f82a0418e60a730af9820ac6f3d38df8be4874244e4e0a730e79857cc2c16082b04a4857943d52285e91afc20041802366f05c687634131a208f042083104793e32070be4873cc2be6160b041585dac6f3e1d090ba4825247f3e285f8bc8822c42ea224ae9fcfc7ffc2ee21f2c9bcfc20042f920a810b39825cc3ae61e730ab982dcc3de615cb0f858216c15962bb30fbc857943e0a15090be8824a42b5208b09e4fc2004153a1e93108f82a0418e6167304b9829cc3ce6157304158206c2a36)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x17b1050e824ec16760b5b0b6d8251c2f4e1667041382a346c021f53064e877343f4a0ab2ac54c264c3c6217b1049d82d6c154e17a70b3387f8c6c021f530fd29ba22ae5317c90f4987b1411f17b29859185fe2b6531d230fa65aca62f9209691bd25cca63ffe26a0a994c2a743a1629c90fb982ef417361512a694c7ffc2eea14ecaa94c2a743d26160b04858742c14e615730fb982bac16360b9b25e48544abc5337a33aa45b8a63c420a80a714c20042f920c710538875228c531703061c5e8a62c161d0b053987dccb8520b9b3e64588a6193a42298f0e8f49af85334cb04a9570a6153a1e93057585e6cd591542984b19bb22c8530801054e855742dd61e730bc5875642eb21e2118ee500a6100217c9054085d842c2209110f4685832cf9309d5040e51f2695920952bde4c3274b79327610bdd5af2683920800a5e4c58cc3cc63ce90b6158f26153a1e9306698548ca21216c2a6e4c553c3a8a094eaae4c22b4195a09dea2e4c264c2f4e16672a245a72685221e1d11365c7265b02217535245872615da3d90a0e4c75c42f520a410fa45bb26153a1e930f858322c2ae61f730f758296cd5933ff10aae52b26153a1d130a8987c8c3cc6155cbe64c258c2a255cc984c98221c10ce50490b8a5532617f609070a7c87612f1931f53043285c52d19339510b83523263d260b0b0645829cc3ee6151b0f4d8296c6e0a15c2bba4d01243d2557498f498274c2da63e4cbda4c7a4c12661d330a898e6c42b85534994e083272c6930993348485c1afa933cd10f9485e944ea27e70baa4da524180155498f498552c2f366488bca4c5e6c12a55949864190522d29317b10fd8820c4634551498bcd985266d9a15c2a0a4c770c58060838af24c5f243d3626cd053982dc47a2d66498539857cc2d617a498bbe82d0ab4930c3118d15a926180217b13fc8820c4108162498bd2828c42e2a7c710bd85b1262bca1513049982692a8930ab30fa9591262f760a7b05ad8276c178e0a673824cfb4c132550498e9287d4ac0931d311fc9501262a361e9b0ee18334c3a254f898a8d8770aef130aa53c4455e2610ce3c92b3c4c756c16b617072dc4c59a42e296b898ee18744c2a26163319a458e26180209930b5690a4410821ef105e487aec518215ed05ad85874611569898e9d821ec5d65718986008236c2b7608410ef887b22bd1316250b8a5ba26123a0ab2a744c3004174209a1053c59a262ae609d3051585792b5130c010bd887ec410620a31182958a26180217b10fd88268413820840a644c251416461fc50efc5922612a6448986218c982f1131e930668830642d72154b0ea5829cc3ce61cf30af98546c3f360ab10ee18b50412a608830f8185e42d61316ad0b6752c26180217b10fd8830c43f220840be84c2d4415615d0986008772417921f091c405542613261ee90432877243d76690985ad85e9ce2130aed0fa954426177a155cb084c20043d36159b0ecd829cc2ae60b732df8558261002151b058d87c6c14e615730fb9831cc161608ab0ff994fc2f8131e930a8d82c6c14e615730bcd8566c53620952bc04c577cb0131f5705c6875bc128a1dbf045f8200411461d130f4d8566c3b360a730ab982dcc123e5bf1863982c2c17e60cab29f8c2a04534233130ada82c842d616df18f4d88fc42b3575f19188824eaabe37f910428854ec7d421d38acf8c30042f62093b05ad8756c2cf608410f8485fa2bde30c010ba7959c4ece25f71040a8749468a23d91066d9fe442b760b870b1382f243b920bc104e085f0413d20c9d05e385f1c16b61f5b047d85bec13b2153921989814281e3266105318bc42bee35fd129b8984c4f86209d92d2892dc43c3a0c8914608272296e31f571c388577aa6e3613106009f0c413b25a5133189c8c416b60a272f18824e43c721dc121985a5c668a20cdb0add8772413d21ee93f38c32742e2a0c2704ed82a1aece30a152698559c6125a1fad0bd6876b42d5a42711b0085e9c16b6093b3198509c6b7626c70be38c321c2db60b3ab638deec43eae7f91049d854ec3a760b3b05ad87d6c19b616db047d85bec2b760c8704ec96944cf620be50b64899d2cf631ec923d8c7ba42e297bb185989a942b76317c90ee2820543bca16250e9291ac4166238711c7889c4c2ade15b304a28228c3a261e9b04cd8566c14e61e730ab982c2c3e961ecb0515824a466261cf1102c857928d630993305887d5cff22093b0a9d82d6c3eb608fb04a38289c2f4e16670b7d8571c13b21f530e8e902c43bda0cc913ba5c2c6105e094504a7582c610a21f56a058ddcc43d9215bb066d874ecc66177318b4e85ba4d4a27f910a9d87d6c2b8e1ded1d388efc413b96331bfc89a9428663169d063a903442a7a09dca698c24546c0217a7063382d6c2db61ebb057d873ec179209d92d28584c62df61f5b0be38b44abc630c010b4e821643f8240d104ee598c6170e1787066d85b6c3f8e1dbb31185c8c63d760bc73118c2724846309e9064e5f0c618020993047d873ec16b616db0f5d82f1c18ce0c9d04f48747413921f5305e08270410660b38afe8c264cff220851049d854ec16b61f5b047d85e9c2df609d91b00874e410663d90a1e8c5d3c3f9e0c0104c998e44c5a21f290bdd87eec18f60a7b05ad87d6c2db609db0f5d82bec178e0abb0e7d8299c193a09d92d28827241092161d0fa9820cc127215c10e9c58b461802169d04a887bc4a2a27b5105ad823ec144e09d90f1c874e410b21fc104ee9bd44c0a240d18b4e87ed42afa0c74b7a8c5d0c3b0e1f5b0f93827b42bda0982bda8c5d0c3d760bc70b9382724193a09ed0af69554413b21e390e9c821641305555184c9853ec39f61f5b0b6d82aec18ce253304245454613260afb0b7d82d6c3eb60cbb0bd3826ec2f8e09c9064e8b49c10915a51afc883002d4a317ad3028529464eaa3088b928c5e9c14ce0b5b04ed87aec14f61f290f7882274179154518b4e8264c2e8615530534827b43c721d39045e8260ac0a308cf1c3885e5aff2308510fd857e461382) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x56052022541162a6a1543044650116180273850b8a85c1c190e0b5b0b6d8756c2f760b3b0f9485ec4ff222900b9c2d7614f7f217b10fd887944dff15d8586008264c2e8615532542989243dd215e905f485ec412760b5b0ead87f6c11f6084704a38229c13b21eed0419879d4abe2084106468a7c416854a85a34887ca42f760b5b049d95be2f90b0aad0af1858b2d90b169d278282d743eba16df043987eb46f0222b313a98336c2e2a15bb0ee487ba418d234330f9453c16ea0a1f2f043987eb46f0222b313a98336c2e2a08db0add87724c5121ee9049d82d6c2f763a16ba82c3004ec0a36010bd38219c14ce0b5b066d8276c127608db053d85ec43f627f9105288e402ec0b64052b02c29443f62093b0a9d82d6c3eb608fb0bd385bec3e4e15ed36025f0163f5a5c058b56859fad80b09932bfc87d4c13b25450b202c3004b5f21fad2efc9efe42f621fb13fc887944dff21715311c85c1adff315e90f9493ea42f7557f984c990d644d225dd8bdfcc264c12760b3b05ad85b6c2f7617a706439e3243e515df98b4e8264c2e8615533d7c8f84cadf2093b05ad85eec108e0947045387ca43cea62490a8e858c4191a7a490f8655be6180217b13fc88c232f5f309753a7c56be66f02275334b88336c3e5246910add85eec3b926cf985ad824ecc51174f984c987cfc78a21fb124d4824ec16760b5b0b6d85eec190e1f290b8a97de610ca2d70b7bcc28543bca62790527875dc2d3e0bff047f857fc2d2e0c4f0b0787cbc2dbe1d250a928bbc4132666790fd8824ec16b617bb0bd387ca43ea61e690e8e9d9e49cf20a6f0b1897bc4b3e14e798b9c9e562ecf31e792b3cde56414dd66798f28918e28cf31f030ee15e9e66f0227531ec88336cff2208bb0b04589e6e3720aad1bc09db64d3920cdb045d856ec2e8e0ac727dc9c1e42dee084d35dc5c1e6180227533cdc821a42b02092f0b12858229f730c0104c08543c2eee15250b12858244ea56bb986008264cf37208f70e92854943ea63d910571858742f627f91051682684108179b993a98772410d26cb931445c6e6180274b90fd68de04456676d913a98336c10d208bb0b5d856ec2b4e1dc9365c85ec43f6216e904d08270410922ed30b045b2e613260c331ec85d2e611ee16f70bbb874942a4a0993205c85ce486b241d937ec87d4a81730c010b4e8264ccc7209f70f2887ec41276153b0e9d82d6c3eb60cdb0ead85eec11f60947051385e9c2cce16fb0ad387ca413b21f530e8e89dd42c623bf104ee8e9c42d0608410a9c85e842e7a0abd054685ccc1125663984ba918e63bda09c70ae382d6c3eb617bb0a9d8d402c4730b5b0ead85eec72015c398bf8876b44ea54c398bcd8216c14e615730b95825cc491215b4b41cd66642b8548398ad99f0243b855039840085f242c720839050885b62dfb31e313cac824742f6245d9064e824ec2a4a0bad05ad899d4130e09470b338efc46ae15dd9b12485c5479360c87041885b6ca8d145d99959824ec16b608fb0f7d87b643c621d43063c50766178e3681312c57b66d4926ed9849d8c904973176d98bd38299c16b609db049d82f1c14f63980a56cc7bdc135a15f6a96cc264c6f0222b337ac8336c3ea608db0fd2989642e2a0c9d0b34874747b221f29352485eec164a0b5b0a835fd66d6b20a9cafacd4d642bbd6f59a5cc82bb42f761d2f05ad824ece3917b59854e92b24d6b316fd0e7e85572e6b34e290eeb54d66ab9209ad045f50d662f4e0867053382d6c19b609db049d8236c14f65a88bcacc30042d3a09930f1885ec412760b3b05ad85b6c3df6084704a385e9c2cce0c871b0096162f4b316d9051c56966100226cd0ba4979243ee239b2b12cc2f1c104e0b5b0b6d85eec16765a88ba2ccc3a4185d54598be482994194a1ea52c4c561663ea670590f4a90e62e0b309930fa9824743f4a1d4321cc917242e2a0a791df897664cd521e7504c2859a44ee94b9984c9857b4186662490f9450e66123a1d430646576661802169d064c82a643a1e1e310bd89d7c410f15999854e87a4ced3209530bcd8216c14e615730f4d87baca2121512bb4cc2a743d260b830b1985574d7521512b54cc55b43ba54a998fa587b2c14567498b14cc7a4c2a96179b04a98310c2d4a15b8ba4cc5f24459215e50f9282a94b13308f9049482dc417f17099854e87a4c41c665190f4e87c8cbcd229290e898290c45921e9b0acd829cc2ae6179b051582c6c12a616c30b528f0b42bca29e90be282744485965198fff89734f7d21d130a8997da411460a730a7982a2c10560c6b0fb58206c2a3615c30b6196864503a51e8ad0cc2004153a1e930fff85a341506176d05e29dfa412a61f9b042d8296c3ce615730fb987eac3dd60c8b0aae88b2410fa279d35e4900a416e216210ea45dfa62d4a1e630af28a4a445917be98f4987a6c1336159b3bb4829cc3ce61573058585e6c18360a2b058d88b2412a615c30b6185a942d1a15e505e282a0aa3d30801054e87a4c41c66ce904a987e6c10b60c5b0f39855cc16e61ef30ea587bac1896155d056c831f47d6a0a211ada5b3a62d4a4ac90f318258c2dd61eeb1494879cc2ae622c90ea58212cc8522a40a074c3274fed30aed152857da63d260aeb0bcd91f22eed317c9054e87a4c3ffe1e9b0acd829cc2ae616f30fc58552c15d6179b04ad829ac1636155d04a98570c2d8616a50f3185e3419060b33056c887347dc614e90ee8579a63d261fff0f918744c3d36159b0539855cc2f360a6b058d8254c5a820c430bc682c0c2d855c6984139e1a42db60c312a34c2cec2f616469850e822b41939786985e38209c16b616db059d85ec43f62163112295fea62bfe094525d45bea669261e92a7d4c2d6c138e1decabd4c300418a216511a295eea6128a1512add4cb02c3d256ba9925882baa97530a9d0f498300c140615ff055f85f7c2b6609fd04518bdd2ab530c0113a98de0419b63b8104e089e4a935317a704338299c16b60cdb04ed824ec11b60a7b0bd892c244a0166a98f188264cb152) (ReplayFast.packedGroup 6 0xa810610824842c420a210f1085ad42b2a62750ae1876e43a360b1b0b6c879cc2ae60c0b0ec5824ac11d61e5b0acd82bc4d4ea1d9934ba87a74172a0c3d051e8784cf2ea09530bb6878cccaeb3fb522bac2ba4125179758f498564c11c569758be482a743d261fff0aae879542cfa0a130f318254c3e061dd305b6855d41252160d13505a9d6a4ea1e550bcc96522a4eb4275054e589d6b8ea1f76a13ac30f43c7a4148ae3ac5f24153a1e930ed6922d43d7a1e9d0fc182ef4170617830b6c8254c2cea73290469824a411525bb5066987c0c3c261e5516668266ab76b1dc30e8d82c6c3ce615730ec58792c12561dab0acd85e643caa1e13247082db412461ef50b8882f3cc36a3d1104eb586d6bd6a17f13d5a822babd6b0bc90f5d82d6c2f761f29048796854b5697ab5bcac8315ab56b0c010b4e82f243d7609bb0add82d6c3eb60cdb0ead8289c3bb61d0704438210413ba1715173882082916b0a9d0f4985574187a0a3d0ee182c6c2ae6159b0f09858cc11c56735840082a743d2614f30f158546c11361e9b05b08770c2b8609210b5a830f43caa1f030ad18784c2c660bbd349ad245412a549359c389fa54ec6a57d5209ac7ddcfc6b15450417578d6153a1db51575856d2ec6b17c90ad982b9413ca2bb30b0785e6c10b60a5b261c8758414e615730fb991e542be6160b04b98322c6bda2810bc1ac5574b06b0b8304a95a0d610020a9d0eda856d47c821d410aae87ac42f7a1ff317168570aafab42d50b0791f56872a096129ea829cc161633132eea54f562e56151b3ba48f904d0715dd5854e87a4c15d65ed50eda822ac1956157305b982c6c3b3615c30a898744c2c660bbd2e1457b5610020a9d14a6875042aba1eb105f987fcc2ae61f73045587c6c2b6a17bd0ae150b56100217c9054e87a4c3c321d6123ca958243b8615c338aa90d5414e60c730fe582bac2f3637eb054087f24e6aa0c3d1786855742b6a0b8304558254c134a6688b9aac200444e21521157850d56100217c90af98582c2e566c550b5887ac43e9215b5047482c842d5235a0b8aac2a748caa1db50ada830f42f7a2f0d202a8a03c14e61e2b0f2a519562e5608ab0655829cc2ae60b7306398dfac17e6150b366087ac2d8ab17c90e79857cc2c16082b0b9587ac43e9215e50eda85f642d5214f50bc85015610020a9d063982bac1502155d0e84830f455e147959ea6876d42e5608ab0539855cc6fd60bf3126050e56153a1e933084958243a261dc30ae18334c107a5998bccac7a6c2b360a730ab982bac2f360b1b20cad48542b857e958b4e876b42dda44950f6e831bc952a1f290bd29985419120a7ea54ac30042f76087b05ad8336c3d7608db0ee482f2417e208410b44829fa892b090f384a93f9419b61fc716895c256180209930f948a45c2f761fbb053d82d6c3eb609db0f5d82f1c13f60a670ee482f24193a0bf1057682104dc2a0ba104d0914543ea61fa5045993a228a2b169d04c98240c2a060878a48ac2a742f36085b0539855cc2a361eeb1ea85b85618021d0f042085a243b5d66158ee4856ec19b66048ad0ad54242f4a1faea50ac5574170615c2a90ac2a743d2608430bc18254c4682155ca60ad3f943e5217bb053d82d6c13b60bc7053394054193970159ad982f1aa02b7dc504c958056198a082ea00ac5a74b7ca0992aff2c7a9c97ca3950a7f2c300411b615bb0ee482f243e122140adf2c308c14460c92a5f2c569c174e0cdb04ed87f1c17760c9d04f4877229bcb0c010b4e8264c68a20cdb045d856ec3ef60ca70ad3903c43b920bc90f84827a4111216e90b048327417820bc70be382d6c3eb608fb0f7d85e9c2df61f530a9c82764c9ca4ce5864982a4c3a7a0a62b272c264c19c61733066c829e2d1cb467904a95239610260c92b872c2bec2df60b5b0fad85eec13761f070f9491ec43b915765863482f22cecb7525048a82f94102a53650eff83314101d536584c99ee94149e160f0f9785b7c2ffe0b450fa29be94b8ca1529052887ec41276153b059d82d6c3eb616db047d8211c128e0a27055385e9c2df608271c3985ab443ea1e750b8e857b4b34a38b10ff157196c8ca16c91f0995be467ea2674b232cb60419b608db045d856ecc64a7065860085ec4ff2208410b048268413916fa58ed68b60419b608db0b7698724adf17ba58ba283314141e08f70b7b85ddcfd4a0a510fd8824ec16760b5b0b6d85e9c104e09931a8b8e1cab34b169d04c987d4c123a45c90f218750c79c17ea5b592856b4155a171333528f84cadf166a5849d854ec16b61f5b065d85eec2cf608fb04238251c2f4e16fb0ae387ca42c620c0104c993c943ea61d1d0bf4917243f121ded0bd0879443e1a1d430afa8e7029e4b0c01133a87e2413d217a10f7696c963cea1f0cb592cb60419b608db2b7c98c9612760b3b05ad85b6c2f76082729a45d4962d3a09932f129109418460a23050785ffc10e61fad16c08324cfc4b0cdb0ad3578962d3a0cdd056e877fc101e08730fd68b60419b608db0add87724179262890634824ec16760b5b0b6d85eec104e42310f945109613266e453ea29d7142dee16df0fcf821ccbe8a37813b6c89d4c19b615f10add8569cc3921dc90bd885ba43e5217bb05ad82f1c193a7dc58576827343ea61f3306495d7169d8a08731b008583c2b7e17a70433876b416b60cdb13a9824ec3d7608db3762d8a243b914ec5a1628583c3e5e15bf0ed68de044ea60cdb06348236c2b7679b92d7c50b16be8a3781066d8236c2b7648c5047b874bc4ea61dc90af898724c51148c5a8629e6e43eed50c5a7a2831a44ea616ed0afb57d162b5a1fad0afb53d16868a15f70ad698724456671c90bd885c542bd21f2927c882bb4784543458fd696be2fa8b169d0bae82374149e168f0bbb821cc3b5a378113a98336c2be215bb30e48d0cc3b9217b10b7487ca2dc8b0c010b4e82934def2444504c082e042eba08dd052785ddc10e61fad1bc089d4c19b60c69045d85824d2e2393315db51116d90a160f047b85bdc10e6))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1db4bb1ec2004153a155d0575857ac14e61f730b958546c3d3617730eda8570c10aa0a810610910f4b33215453c1e510f6cc3a1e92bc1ed66642c8a0945241ec243c6a25703d854e949743b86151b0e8d82c6c14e61e730ab982c2c3d160aab0f35853ac15d617eb0bcd8256c3b560b6b047582fac3cb608ab0acd9c7743b6a69dd33ce94174756169dd99899a0d4ac1171dd85679477610020a9d0f499fd742d6a1d95042a87e5414ea0a810aae828842c421e213e6e9cb7617060bbd04a98748c3c257cdd8be487a4c3ffe167d35fa8798c12a648390ff68748c19ca16650eb28774c15d21d6d04945fd76100217c9054e87a4c3ffe1735049082a04148216410f209a5742aba17bd04ea821f42cea1f8d0a8985bd4169a5b290b32853b412a61fc91cf05a5762e46093ca4aec5f248c5216390b6c85d9414ca08250621824a4971a0b330fc688fd456a609d10fb182ba42e0a5ba8a92ec31cc12e60a730ab98546cbc821dc2a62ec5f243b5216a9066659176b8d20c9ca22ec31cc843a0972ac2ec7c0c3b2a16b53b869e7b2a0bb08011ab1880b43baa226aafcec2934926a5eed218e997b4cf3b08010be482a743d261fff0ad98770c6ac6202d0a8d8746c16360a730f39855cc18e616f3050582c2c3d161f8b0aa5853ac15d60a9b060585a2c3c9608eb064d8566cc13a155d0f1e828f4172a0c5514a68784c15020ce50b32875942a8a09450b2287c8411420b2105789e5d411c6176d2dd4878cc2db26574b04ec2004153a1dd5043e82a042a267ba90ea085d043e820ce50b32875942a8a16450b1c82b64e719431da60e997b42b66591d268ec2a743a060c3d041e876d4ac1a79ecac8ec2a743d26155d057587bac14e615730a8d8226c3d36085b0ae196874cc3b15933ba485914ca195a1d8f498254cb332163304a28568c3c25421d8539855cc2a36085b30f653076153a1e930f4e99fb411860b8305de85ef42b6a172b0655829cc16e6179b0ecd8254c19a61f030f09947d2cfdb0a9d0f499e7b42b6a087d32f6856cc2b861d1b058d879cc2ae60c9b0acd8784cf7525c0cb2f6c293c83da15d6bcf6c5cac11560a730ab985e6c163661ed95d98570a83db167f2e34991a2bddb6b4d32368293c3bfe17ff0aeb94bb45766085b0ab9825ccd6d972ed852082a02a5db60ed3bb682a74e9da1e9d33b689734efe974ed854e873b43e7e0b030641855742bd61f730bb989224cec960ed854e8234caeda776d0e818e16ce8d9776da3b68770aaedb546d33b6c570c8edb151b0539831ccd6db24890b079cdb63b5a536d96c089d4c19b615f1046d856ecc3926ec4bab6c2004e2da173504908275415021675052085bd2e2db08010b5a82504150216210510878842cfa17633136876e4416e1f050b6c940e414721ef9047a8774ac4db17c9045287c94125216d92636c26441471746d844199d92a8db1f832b3c591b610020a9d0f49856ccca5a1e9d13aa954b42b2657493ba4829cc16161f8b0aa587f2c155617ab0a759a6b42f7a0bbd0a898266c2b361d9b0f39855cc16e6092b058d832ac3b8616b50f81825043ca969ad840085f24153a1e930ae18746c1636171b0f39855cc16e60af30ec58792c12561dab04558566c2c5615130e89821f418fa1563066982c8c15a616b504a08795415021799051096cb4fe5a2301281c826446b397f2d8be482b64137209a50fe4873a42b22090d0b3a87bd2b65b17c90fff857943b725039269687bd42cea090d0eb4830729a5b17c9065485642aa5b2325341c594b6153a1e932fa6913342b267b493f16944b62aba599930a482baafc5b0801054e8a534845a083d0e8987a6c3b367995053982dcc2a560cab0b5a988b612420bd4a116c2004153a1e930ee18b2142a361d1b058d85c6c14e61e730ab982dcc2de60b8b0fc58552c2a560aab0bd582bac3c9617cb0ed5823ac1156159b0b159ed642d6a15130e89824842c661e3304b1858f415020bd50bac82904d59a46cd04fa829d43c1a6ecd2aa48d8b4485a0825056c5bb362f9216d90ae8918a43f920a24a366c5f243ffe0ba904765ab362f921fff0af28880c15b233e12a668783414ea09f50554823b2a99b17c90ab485742899b0a9d0f498254cee920a730575970a42aba1d131cd888d02be9b0a9d0bcd8216c14e615730a8d87a6c3dd622e90ee15ad3619ca0ae50b3287594fc6a4c0d04a28591410020a9d38c68770c2a361d1b058d829cc3ce615730b798282c16161e8b0fc58552c2a560aab0a7582bac12b6168b0f25876ac11d60beb064d822ac2b36500d050082904128216410f20858e42d6a0ad939c685574127a15230509970a49f1a0b333fc6c210c17a95f8d96c08cf443b914f8d8be487ffc971a09290bd485db42dea1ff50b3a52e362fda0bd4b9c6c5f24153a1e930fff87a7413aa087d1c8685c243c260bd10ad182b4c2b2617a90ff6915d2e31b0801054e87a4cb91a0941061e987d42e561f2b0455829cc3ce61573057585e6c12560b1b0aae879542b861f032c1a572363d266c0d058187c0cd61a770d0ae18546c3a360b1b0539879cc2ae6179b064d8566c12a615a30f318784aee1b0a9d0f4985ef4170616b515e58254ad61b0a9d0f49924542aba09530575829cc2a36089b0f4d8570c2b46520cb286c2a743d265e0d0aae85bac3dd61e730ab985a6c10b608e3310657836153a1d03041e8b2b43c25560d8f4985cac19560a7305b985e6c3b3609532906c58cc3c25620d99a48784a841b0b5b0bdd8b58ab81b0cd30ad15b03639da0ccea606c293c3bfe17ff0aeb8583c3b5a55a92e1c82fbc188a08eea806d87d4149e1dff0bff8575c2c1e1dad2bfa5dfd6e3ea0a6eabfadb7d4a3ea0c833a925efd62f060843349a5afd6100215c30a8d829cc18e617ab0540828842c196df58400830043b86151b0539831cc15020c2113a98ed8c428171f585769e562a3eb1ced0f9f587d6100217c9054e87a4c3ffe09450b2299cd414e60c73058587a2c3f16154b055585eac29d60aeb0bf582a6c2f36) (ReplayFast.packedGroup 6 0xb47046385e9c3ea616cf25098587410820a2d05f882132ce2716cf2389c7a242a9d7b1384c982f243d7615bb05ad8336c3ab60b7b0b038231c2f4e08871bc087d4cbc260a570fab82e943d12161d250987e148b9208d90bdc9b68abc270c01198985b3c2a9e1e89250982e94108217150b349cd8a9427161d051a878b2a427099305778577c3d121dc90f5d856ec16b60cdb0bd387f1c3ea6161d064e5a04e166a5f22a409d0a8c3b7d7013860991f8cbfc673e2a009c336c11b66288aff1d838c3d7a79e32ef187724fdc616cea3f1c21ec19b663e328d15af8e17927ee30ee45cf8e17925de331f1c7af4c1c543e385f8877c414c55de38b4e87aec17760b5b04ed8289c174e7ea2bcf1c5a743ab61edb05ad8276c3d4e1e273f515078e111250e2bf71c30042d1248e2b771c30cc3bd94ee3854e85e6c10b60a730ab98546c3dd651090ae152b8e3ac660e2b971c569ca3461dfd054950b8e180217a704338299c16b60cdb04ed87aec11b60a7b05e48772491c7084106449438e3de21f28b071c2a743d26155d38b182bac2c666148bbb1c5f243f8a3a81055185414114a0bf90e78824a2e6c7169d05e487aec16b60a270bd39658c13ba360105a887d54156217112d5a5658e2f763a2318705258e11a2160cb8b1c2a742aba0b63145685baafcc7156320315798e11a21f510b215398e3ab608db05ad8336c3d76087b05e4877242be20c890f945498e19220af4b131c2a743d260845066282d143e8a7fa30aae82bac2dd60a730f398546c2d3615c30b1982d8c80c71ecf3ed15fe8e153a0bbd0ae18546c16360a730ab985e6c2b36082f0f498558c3cc61d130f778afd42cdd7da3a05187a4abb47168904205b68e1326087b04bd8221c10ce1f530fd2858747b4217150b3487ca2a347169d0b138569cfd4709dd0549874f419254ea38b4e85f54143a1fb5043a83274167a0bc704ee82d6c144d52a3841a82102c5471eb72151c287499457ca38bd082102b94708c705ad87aea99477bc9050e8878c2d120c8931c487ca2b1470a1d322e5a28e3ac21e190aa45c28eedb25c6938245828e3ffe67c8a051df48c2b266f22af91c2d3c9e456f23a89682a729e4714e70fa79b48aae471f0304a959c8ea3ba093d3236970a4142615230672859943aca4f8d05995f48ebe9a44ccae91c216c12a56d23840082a743d264a4304018300c140616030f0182e3c3dfe099d0bce82e4c3f2615ff0f61856cc2a361d1b058d87c6c14e61e730ab987dcc18e616f3058582e2c2a961f4b04e5854ac15361e4b0ed58326c1156159b0ff99bb0c15f209453fd4829348b864dc30eda856d4bd8615d5056b82a043f7e1d410fa085e54115a0c390a9f9db64a6da52d91b3a87fda9b87248914d087fdce6da0ad6a2e1dc70c53424e43056b9c7d42f5d71c38eda97b0c15ae5c69323487efabd876ac304005bb0e1002176f0fbc9ed0c3b6a15b53fa194b0cd58733132b04875043d6152c3840082b5c898654c33a6182c84114209b8ba61c5d646b6954c38b2287c94818544c38bd79e564124a5dd90b92856942bde16452061c9f8417a97f43840085754150208550ad18784c3a26164504715ed0e1002248914d087fdc15ae614324a185cd412420a810fdf829043c8216ad061c85bd4165e153f0f288ecc2928708010b5a82504d7e96143a72185ebcfc8779590f189bb642f614e4384009a90c2d6a09410540828843c4209b8b521d88b410014a43854e87a4cbf3a082f0ad99c0f4d17a5d830bcd8216c14e615730b958546c3d3609730f758570c491257830aae97d34107a16450f09858ccbc195783840082a743d3a65830bde82ef42d6a151304a08591415020c21241e5760e153a467d0f4e9c5f4cd065982b2c1c2514b506275514d05660e153a1e933b4182ef41706095306698784c3d360a73063995a0aed07445d2b41ca6842f2d6683859896a0c121e6d02ad41c20042f920a9d0f4982514aa5a774913aa991b4ae92159306698220c14e67c090e8982c2c3e9609cb0ae18266c3b3617bd0fde82ef43ce60b730ec587b2c195616b504a082a041732162126449eca411f21cf10b428229412516d03840082a743d2662033f7e8558c2c8a552d3ba489d542a26646d0ac9829cc3b367c090fa58272c16e615c30fbc832ac2f7a1fbd054285ad42c42094105405880e10021e931eb087e0cf3da15c30a8d8746c16360a730f39855cc3f16154b0a7585fac12b60c1b064d8566cdbfa088304a98798c2d4a0b3339fe85ad42cfa094137145cff62f920a9d0fff829f4b75214e9040e5b7f6153a1e93056c927f419a615a305419552414fa585ca4fec2a743c261d13063e859943d717efd8f4996bf41706095304698220ce97a0bcf3cac8793ab5fb79ed222e8570c4912151b0e8d82c6c14e61e730ab9879ac2fd6092b05b58326c2b3648fd05e79edf291fb0801054e87a4c2e6a0921043e82a043f1a1e130b208334c2b46096d05a65edf610021e930b5a8250415021e210b3e8798c12a61f8d0f818334c11061ed30f2a87ddce97a174d3584855c44ea5717d8400827542f0679ed0ae185ad42a36094105399afd4155621a0a33ec2004153a507d3cf6911742b86151b0e8d829cc3ce61e6b057582dac2aba0c3d041e85ad412421f8d0540859043e9a0acea83ec2004153a1e9305679d6f43f2a1d03041e8254cac1a16330b5a8784c12421e9b04cd829cc3ce60c7305b582a042c82096d06665d6f610020a9d0f498557415d616eb0af5829cc3ce61f730b95875ac3d361d2b0bb989224c57a1735049082a042c824abd3fc68254a957b1e93066987b4c199962bd840085ad412820a810610910f4f07974bd8637877bc2e5e1f6f0ad285894bbb168bda68e9ecf4fa7a0acea85ec2a743d2617bd05de82e0c2b6a095306558334c16e61d9b0f095ecf62f36085b0539855cc2e56151b0f7590cf6bc6a15c2be9ec2a743d26713d0ada85cac195679ed053982dcc15d61d9b396e85572e27b0801054e9d8f43baa17bd3cf69117444d6)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x9210b2082a02d6571579315998422e65757cb0f07920ac3cf209790abc82d942e9e08cf0567854b43d9e692abc95c58843c421684b495cd14419b608db045d856ec17921dc90ab8958aca9666cf90bcb558ae153a16090620910ac11461d130f4d8266c14e61e730f358762c3d960b6b0bfc82e643c7a1f8d1871510ae145e1797045797b64f4f1482ba1519182c10be7e0ab015d742488e61608bfe5cd144bf1a275313989004aef971f033c3955f2e11ca09450b228783ce7961e6f21e5853bae7977dcb05b787bbc87976dcb19405f72e2e9e4dcb36e5c336c68a14dcb86008236c2b760bc90ee49872c8c1616890f44821043be2166eb0e5d3c8c98e541cbb1519ab2afd97378113a997e3419b608db0add98a24f372093b34b88e542d59772cb2151831fae5973451066d8236c2b761e8705c38589c2d4e0bc90ee493a2cf5160c010b4e9fc2c188209c105e0877c42f8240d1219887ed4854609dd0f6a8247c2bba7d4b12389cd2c8e16744ab9a5d8d2c2b664d4ab1a5c7cfc3b1a15d6bea5d91744f26151d35855352e10be1dbf0fdf8783ca2966b0b04f4991743c7e1d8d0fab5452eab5247d30bdd999cc16b670e53d8582ce42e0e0bc70b8a832742e4a3c2305f68234c90e66d7305398546c2d8658730ec6878fae897082f042f876fc3f7e1e0f35c591f4c2f76667305ad9ec2c2e0e0bc70b8a832742e4a3c2305f68234c90e615c31b669b5cad7170801054e9ac2c13d216e934b89d42c16b6084704a3879d4191a1d830ae1911742a360a73057585fac2aba16ef2f458285c15015e8b8ab1855642cf94e8b860082fc4108217a10f6687ed2f5170c012151991243e526d3304f487ba43e120c9d042082f1c2f8e09c10be08bcc416b61f5b219887ed43fc61e470bfa87bb42a1a45c8bf85c30042d3a08410bd09a82aee17095304b18244ace1716450aa751c2e2b66082ebd85c22242b4a37f4b585c30043e5217bb0fdd82d6c3eb6173b055d858242d020848ba85c271c8a15550b8bd285c548a176ee304c95e42e3d226b72ac85c5ac4e5da0ab0a485ca6846795710b8bd187d4aa21716693bb95842e197a0b3d0b495f82e3d1e1dbf0aef8247c18fe1eb734095982e99ca169ca305c59fc2bbe152d045f5a82e10ea1fb5059e85b52a417088720f98336c3de215bb05e45b02e2faa082ca605c320c3d22780aaa05c7a4c12a625cd28a45e02e68560ab0ac05c5e9c85c60b5b0b449402e3d761dc8b005c7a4cd7e609130f4d8566c14e615730bcd9d7cc163609530a998570ad7e71e9304b193b8c12a553f3854e87a4c2f861fc30489577ce17fe1ebf0a96820faebe70a9d0f4982bac2f36095b0aae8254c17060b3336b992b8c17dd41f3860085c1c70820886b779c30043d4e0ba705ad8276c3ab60bbb1fc056bce144e16270f1382d6c19b609db0f5d821ec3db66be2b679c9fdc15394cf38b859d3ce3ce61ef2aa79c5a7413c60a930ebe85e12b1e708370f2785d3c3a9e6050a879cac442d3960f385ad97eca81e71e9304b9911742ae608432e915ddce18d20bc90add8336c110e53730b8a5adce19061dc31601828e2a6e7707325c958dce867a1dc2a1b9c770c2dea37cd0e8d5b5ce153a1e93057585e6c12b627e50aae5e5ce132615ed04f687d4c3f4a09aea8b9c744c2a261f233c595f9ce2bbe0b8d0fab5b9cef7ea1e92a739c21d42faa098eab39da5c4bb65667384c985eec14f60b5b04ed82f1c14ce0c9d048e8ee4284e7166937d985c54e0e65764a639c5914128a79931940855ba88e70c413c045e1ceaa5a7da2ac39c7e5c19060b56a439c97343b5d707384c987aec51820b5b065997ece2f4e3c92b7d9c221c19b615bb2bb255ece180216691a2897f9419b608bb0add906cc17927cb30b40930542c115db384c987ca468a25fe50bdd8f34419b60c9305ad856ec138e0bc90be9827343bd941b3860085a74132608db0add8329c2b4e51a3042082f2419261d5d0fe990f8ae5670c830f488880ac56729a1154d50ace15466a98be59c2f24180a0c930f5382d6ca9671d5b0bdd974243e5178b38b319898c9dc60bcf0fff9354c3fca77533a99831b42b1e1e7f1880821cc2f4e08670533823fc16b60cdb04ed9464c3d760a7b0f778d904da670bc923e987722ea6709930fff938cc2cda1e6d04bf9be4c10e614ff28c9827bc177e1e890ee49728c14594e33860085a743ffe6c33064c85a643b1e08731b008293c3f4e51930fad82c3c3c0e1d84b619def4c972608731b0085e9c10ce0a6705ad8336c13b61ebb046d829ec17921dc93f7191f4ccfa6167ebbe9d742413e21f28b3e9d464c2ddd47d3a0f18ee02f7a71fff39e99c14c10e65c04b9e9c2a74182651933b6982ef43cc615c325c98d8042f5a16ad0ed685e9c3f4e08670b77822fc16b61f5b066d9f02412761e07046d9334aeda71fff3ed18573c6c0217ad0bd387e9c10ce0b5b0fad8336c12761e07046d8553c99a770b10a739234c3f0a7189206987d64f1221e4ea469c30041512088939288210281a70c010fc29c6242b4217b10bcb5dd4e2d3a09930fff8788c15fe08730bff9464c3bde43530b56829fa86a70a7f0f448772462260b84a6a9c5a7413261fff322987b742c460b5305bf82bfc98a65a53200a85ffca3261def053f87a243b921ebb05ad8231c143a0a2cad29c7a9c174e0b5b04ed8756c2f760bbb05e487724fdc60a7ea629c5eb43f5a6813061f5914eaf266f93242987ffc6c821e7ea429d814c972570538b7f87ab42f7d60538bd685ab43f5a68130aef5be4e3ffe097f0b5682efaaf2709cf048796e4a8f27092904528ea02b727701339c992e4e3ffe15ceb9c9c2a743d2661930aae82bac2dd60a730f398546c2d3615c30b199a64af3270aef0f7797c8ad32708e328c99838ae3272761064e5464e2c8a7e62b0c9c2a743d7a0bbd0ae18546c3e360a730fb982c2c3fe64a9339498558c105d4a93a1518285ae52748133409820bc18021e9304c98798c12a608d329099ec4cce261dc90f5d82d6c3ab6) (ReplayFast.packedGroup 6 0x9e515d985e6c14b60a730fb9857cc2e560c8b0f58856d42d220c91140858fee2f920b031220897843b521590a6fdd76ec153975fb840087ffc2f2a329b0aa0875c42dea0af50f81823b2a3f71e93375d89224ff7669db0f819ecf412a576fbb27d8cc4c16161f0b0539855cc2e56151b0f7598dcaa5f709e515d985e6c10b60a730ab9857cc12e629a10b58593ee997616b0a27dc2a7418e609730bb9829cc2ae61f730a8d87a6c10b615eb0a89946ec2ab9777ba3bd95dee81e61d03292e51dee49125a7abdbdc5cac115679ed0539855cc15d6179b058d94852faf70a9d0f4987a74fcf60a730b958546c3d361d130a91820f4147a0ac30eda8210cf8522488bf3dc31cc49125a7b0455832ac2ae60b73058d8766ca8b55a7b8400876d42b6a0c551f59549ee153a0c730b3985dcc14e61e730fb9856ac3f5615eb203d511eea4ba1f030f49825ccd9e6445d0ab982e0cba45407ba99d9976aff771dc3292e8546c4e9a6ebabbddc2a743d26172b04559e7b414e61573057585e6c163663bb8ee182c0c3e067834aeddc5cac11560cab0539855cc16e60aeb0bcd82c6c3b3615132d5d946ee153a1e9305de8798cae460ac2b75dc200449121db50ada82e542f2a2f0d054056aeea8b6155cb55dd442cd3d54abb84ea88902e57709d50aae54aeea2167a6ab15dc58743f4a0ae30559572ee3e064d5b04a9532ee2be60bf30ff98d0ac14e615730fb982bac11561f1b219e542ee3ca2093b205dc78c417617f3b854e87a4c2a8a473b0aae82ef41706563aa39dc2a743d261e9d041e8590c2c660912a99dc5e0c13aa160ca19dd74ec16cd7d3ba1ad82f22ba77510b20e55b4ee93523600a69dc336c11b65a3aaa9dda7243d125a3b2fc65e4eedc365211238d8b60292770c01043390d6419b61ee1067088232bc77639b064e5b8ee108e09470f3a83232ac77095306698244a8c771f85066d8241ab4770c01047085b841081723b8ba2823142cdd623b8ee18570c2e063f20ae1ddac6cc8756c3b864e824742a3a543bbb6d87ca2c8770a1d064e82f1c3f8e0b5b066d85e9c2b4e603b854985a4c2d3a0993057187b8c983577db8b4e8589c2b4e0a930b4987b8c76816bdb84f687ca4582216310efa8323287b7572304e15f76e3b8615c30f819b9ca9bb75b8904c9983cc2e0d65db8aae82c0c4bc179db8fb99676e2ee62488b4edc5b9445921f0b216d855cc3dd62aaabf6dc8c6caf3614f10fa453b6ebfc20956bb6dd5e24132556db85c39ec6c119d46db863489d4af5b7580b1b0056b6e17f60c070e7c85812e5b75cc90bd287ca2c5b71ee304ee50b6e1616515b053982c0c9f114cdb84c9821ec14f60cdb04ed8bc4414ce710ab46dddf4c179148db840085f2416120b692c855036e85461f56bfadc54742c6221e3146087c2417920c01064e889b4104e08410b6d8270416761db0b1add0a8c2d9d435ba7f2857c43e515d5b85bc9442cfd954d5b8ff98e3dc3ee60b830f8d8570af2b70b790bcb5656edd360cdb0add8569c8335515b854e82c2c3e160a730ab98546c3dd64a14bb2dc20043d620ab1051085f42f4b715e328d15696e3c320948b52dc264c94b7086738845c96e11460912a92ddba6c76c60cdb0add82e1ce3356c5b90f187874e8b715ed0f945516e153a1e930a898744c107a5c290b1982b0ae0b716a30fa65416e148616d10edc5016e3bae4f9b2bcd9be6e15ca509aa7cdc552419ca0b48abcdc582c1216150b0539855cc16e60aeb058d832acc6e5639ba68d8264a873779e306009468cbbc60cdb0ee482f2410f615f105f89666e3e521f0904205266e2c6a0840b8cdd7c6c17924e8b0ee45066e179215f1260a57a6ec4361692b74dc264c10f61fc704338327415da16ed2a8d56a6ebe36651129089ec6c17921dc9066d821ec3f8e0c9d0634827a43e51549b8f498564c11067c090b615626e186a0a35244dc27743eaa0840a84dc27945766179b1e869cd62be37571b06005bc6e3f8e0c9d04f68e88aae370ae104f0821028e370cdb3d8dc589c2b4e661ab58dc264c144e162705ad8336c178e087b0433832749a3709ed0f769546e7e221f28b28ddb3e42f75451bb10d821d2f2370883051c5646e13ba1f5529515246e3d2616530f298745c10ee34e3146588b22dc370c0117bb9d86e19c21ee104205986e2d3a621b397185a4c10ea0c75047e832f413b9621b916d85a728437169d04c98278c2dc64c1b84ee8768c3ea5541b8fbb829142a9d441b845f82cb43bed581b8f0c8dbc42e91481baff28d14419b608db045d856ec2d4e0bc90ee493054a9d60c0104c995eccb3d60c892e848222413d21609064e827042f8e1f5b0e839e7ac2aa61fd328798204af3d74de50592567aecce61f28b4f5d072cfcd63451066d8236c117615bb05e48772492d615b329759cbac9fca1f290bdd82d6c2e0e53aab975d2dace9d552eb8ef287ba4bad61f2905c68763479a21edeba75d13aca9d7171534b89a32289d779b921519182cbed6088f04cf85cdc17ce6673301587ca2bed70b8d04ab8259c3d2e1d97333987ca4ba12160906209602296d715792eb590dacf3721796a1b5c5c5445661796aeb5c77943dd21f290bdd8f34416b6093b31448755c2b1a0b56a4b5c28fc2b1a0b8d0f9f9ff2c2bad7e6bbd35820babcd717c90a8d8746c14e61e73058585a2c7ea57a6b8ad999aacb8d61dbf048f87a3c10be746b0abc9eeaab8d74e632ed59b72c2b75746bb1d587ca42f76087b053d82d6c19b609db0f5d85c1c11b60a672ed587efc18fe15df050b87adca7565bab3dd5d4db43ead5bab84c9912443b5e1fa5388454eaecce61714b1d5db72c9fc943ab8bc18275412195dab9ca083002db570801054e87a4c112a0c950bf78297c2abe099f0b5a9e7b42e5608ab0655829cc2ae60b730bcd82c6c3b366b88b355c2004153a1e93041b9ccac3cba095d0be187f0c10460c53052987c5c107e1ebf2ef98784c3d36099b0ecd829cc3ce60b73063982dac19566b2b0f6b9ff2c167e1d950fa685ad43b6a))))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1cf4b15bc29cc3fd542b78bea82874193a6cb785e382d6c108e09472d92592de66160992a25bc21eca87578b7bb6d8d142b16f1d19345bcbddcb53548b7840085f242d621eb1064885a448c215f378be48b30455c21eb0bb9bd4844dc367b1b239bc336cf66f087b2d8356cde166a6b378ba78783cea6d73379a1587ac2a66f0b690be858cde2f92099b1366879cc3d5217cb05125d4de972655378f679f8daca6f36550a8d514deb47679378ead8236c16b60cdb05e3821ecd87561378f5d829ecb10d7e37bd8b859e43cf209790abc85b943dca1e650472891c4106e0c370ea78739c169e09cf0fe782f3c121e1f4f0b278793c16324f5704309b35c122a0be537ab82a743d260993394389224868e15610417831cc2ce609730bb985d1414e61e730ab987dcc93521e310aa7873cc2b56155b0b558216c2bd617b10b3a824ec16b6098704238251c3cea43990fa98234c12a666d70aae82e54c7f566d7860087af43ac60b83059982fb42bda645d0f86899d4155a17a10e9a5b35e13266f573943820bc10e649a90f189af1cadf2093b05ad8211c128e1e7521cc97b643ea56f57b6b387dda9eaf51570aee82e543b6a172b06559d11c14e60b730417831cc1616150b043992e5c2e921f4925839641c159e094f0ad68231418c62f11066d9ba6aa2af0801054e90e5c2e561f2b06559d11c14e61e7305b9820bc18e60b0b055585eac15d61dab04758542c10e6155d0f5e92e5c2e921f4925839641c159e16cf04a7856b4118a16253bcb82a043a12154f0ad28ae44f4b577978be4875c4ebf631c10b3a87da416d243aaa5cbc7ddc198a676535e3968ea872f0a9d0eda856d43b2a179505679b89c14e6160b0a8d87a6cb52e155d0af587dcc2ee66ebb0fbb85b3c3b5a0a1d1db18a304b4765347048a976aab52f08010be482a743d2617bd043e87754158615130b6782a043e06082f050e822b42ce6097304399917444da1e730ab9968ec39d6155b042d87ddc12a61749059987da4c1457b17841b82004153a6c6704309879c9dce1e9d0aee82c0c172a16b5049082004186e1d4f0e7382d3c139e1fcf05e78243c3e9e6407223d85e5c49120a81058c87ddc18821641052087904ebce62170ad99c79ccec962178b4e8770c922a7b470a8d8746c16360a730f39855cc16161e8b0a9582aac3cd614eb057585fac12b6168b0ed582dac11d60beb0f2d8566c2cea093d0b6782034124616ad3391820bc10e60cc52d799bbcc762175e7a7488e89c7b36396138f394f1ca9ce5e8732965c79e3eca225315d95879e2e560a730bcd8753c576677baa773c753cc80e447b124485e5c186e1ce705a78273c3f9e0bcf048787d3c3eee0b193fb395d9cdace54e79d1393a4419063d9b0ee18546c3a360a730f398552c3c9644c6bfb3c5acc2b66082f0fd683314c6b5576784009159c150217950f209b59c744e4e911cb08320c7b3653c73b43991b2dacf16cf24d4828742d5a3601322e5159e10020a9d0490878842d6a1d950567991b43b5a082f04398331484ce151b053982bac2fd6155d0f5e90e6c2cc6167d1f909756c3c9d42678ee18320c9d2275c4b633c2004153a1e93331396f1c3a9e6407223d9deec3b6a15b50eca85e543daa6e270540829cc3baa08a10f9082c8410160a8b0a8d8226c3d36155d248a8770c2b8616eb0f758320c3e0614f50fba968744b9a1e730ab99a89cc1c65a0717338262c2b961f0b0519854cc3a6644a728fd85a14105e17970e7382d3c139e1fcf05e78243c3e9e16cf0fbb97d142a9e0873058c83314aa7544a78be48211419ca1d650574824a42f527d27052287914105e17970b2782d3c139e1fcf05e78793c159e154f04a7821cc163263490ad297a22fa4f0af1057c83114e16217970fbb8739c169e09cf0fe782f3c121e1f4f0b678553c10e65f45058c954eadc4f0801054e831cc15d64606b313c7acc136644270ea79a89e10020a9d0f498254c88f6179b042d829cc2ae6172b0f75876d4cc0e15b4a213c2e543b6a172b053985e6c3a9e2bb2a813c2a742e5608ab0655829cc2ae60b73057582c6c3b36155d1c528570ab78f0b9514165af1e3c624886a5e3c55e43ac2405aa9e3ddeec3b86151b0e8d829cc3ce61f8b0aa58272c155617eb054d8792c3b5608eb0f2d9131cdd8e1d953223859d4f68d6ec7854e92b1c172a7f471f908557414ca16a53ab69502a958f08010b5a9ed1c12421675040696a1c14821e4104fa88c048d9a2202a263c20042cca1d653fa385ad412425a870520879042c717f47840082e542f2a2a071f9096a1c12b20a210edc5ed1e100216b521b98290412425a86a9a3dc7242dda61c8a1a3c2a743d2624890b308558418e6167304b985dcc88f60a730f39855cc3ee61e7904bc873cc2e5615ab0a8d87bcc3f56085b0af59a61c172a17350aae85e0c15861f030a7a875d412a6527b050685fb42ba17447bbdd823949bf56447840082a743d26097906419deecfbb616b50a8d8746c124209d50539879ccb50e4915058587a2c3f16152b0f3582bac1536095b0f2582dac2c820a410f2087e342aba2301382d9257412a5798784b687e34169969878b5a82a7413aa155d058198fec101a0ac2af43c79e4ed0e4e8785819df2aed0f1e93241c8564cf0e6172337d456a1e10020b611e6b82a02e50f24890ab0831cc12e644fb0539855cc172a7d7b0e79856ac2d56167531fd5621e3b5a7d3ab443c808c127548878ead85d6c11b60b5b0fad8336c12761547043d8311c17621e75052890e64e5b55b078fe39b0ead60f0a1d061652c1e3b2a1db50b95832ac14e60b73063982c2c2a165106ba83c264c138a15c50b8a5141e2e921f492c83c20042f920b710fb88ca92a20f5e070ba45841e15c6161d04165f81e548a0a80af03c20042f921f490bb88ca6c654966078bca9181e2aba1dd505405681e18021e7104b88265c2d6e09b705bb82c642b5a0a1d0439991a45bc20c2cb203c20042af2447b14d097fecef7676fb0eda856d42f2a7ffb859082a02bff7) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x411ea38fcac4c199d7b1fa98f8de04129e0cdb046d9947aa63f1d1504a79687c3d7615bb05ad8336c2f765b06aa8fd5fbc8bdd651f8fa2974ec6c0217a7053382d6c13b61ebb053d9f9da823f1d2306128b972bc3f7f5b06349ac2a9c3f1df104f8952cc16b616870ac39fc2ab43f1f4505e4877243be209f12a5982d6c127616870ac382f1cd03e0cdb046d98a24fe16581f8e8a99dbad03f087b04339f9dc6c025caeb00fc29ecc89209db05338d802dfdf637724db53fbe2bca09d3178d55fbe122a360113a987724d9f217a6b5f7c264c10f60a6d156054fbe153a1e930f4d8566c14e61573057585e6c163663bb0ae1517be18020993322e85474123a1f530af687ca42f760b5b0b1d824ece0ca17b10fd899bbe161a1d510ee087ed2b5df09930ee48878c3d76161d05ad87d4c2f766c5aae77c30042d3a0c752c4d821d2a9df4ea3060085a7481a2157d04be87554bb46162ca877c79442ef21fb11398854a443e96f6f8fda8555413ba097d239759dbe18021dc91d9883144108217a105fa87ed2a6df0c010ee48ecc42d1231a2aeb7c5514995e22c90bcb955bee2de0aceb2b7cf5845f6239611b78940bad2df17b10ed082102e2df0b2d2f37985be3a26416f8e9185c8cf0e55e6f8f4d8566ce4de0a730ab9823c42ee20c7305f9938446de216b0b937c7a6c4d9a626f8539831cc6de17c6fb9d787f3c139e0bcf31bb9833cbe9e0cdb05c385d1c158e1d2739bb82934109a16cf060085a742e866baf0420828d43f6a162d0aaa825f42ff96baf8eaa85f543f6973af8fe78793c139e0bcf31bb9833cb55e0cdb0b0a8245417ca0b450fa28232417b60b870b139443c2a9e094f39bb830041146432f0ae19f4bc3b06164f2744979dab55f0bcf2c975aabe2f920a9d04949d96c3e224c5d061e85952b95f0c9d04f48a45a995f0a9d0f4982c2c2e161f0b0645829cc3ce615730fb98206c2a361e9b0f0d87bac14b615c30ee19fc3ca42a6b2ea397c2874d8157b2f857585e6ca4296b2fa39d82a0c2aba0cd305de8244a865f56773abb5f4be3d2615c30ee18220c2e06600b35f9874cc764a725aac97d24bc6c02635aa497d602c2d9d712f8b9c9ad3c3b9e082f28a79653c6626502f04308739cd45d662f866d918be3f8e08671b009c122d45f169d04c99a0bcf85e16dd0ea995f3af85f0c010b4e960bc152a1695060f8257c16be734f05cf560be179e57ceb417c30043f020a772be7540be2f9216b1166087d441252740f12609fd6473d957cf8430830dc3f9e09cf04878333c10020c0120678e484169e637730678336c117615bb05c38593c3eee74cf0b0a82454102a0b450fa295b3c15620a410540830841082537121e855b3e10020c010be4833443ea209290540873b4c89208a90620858243e5208410f8482722e99f0c010ee49633c108216890b675633e3aaa40d128679c33e9d4616cea867c7454ece160cf84339b53a819f14fd05a797d3e91ee63771b0085e9c10ce0b5b066d8561c2c4e6c76b5a7dba3c3b9e4d4eb9a7c7ed42b0e0b8705ad8336c2f4e6d4f9b00976da9a9f082f28a78cc4c2b66514f20a79653e2be62fb1053982bacfeb1514f8f8594a3c72c1414f840085f24b89e0ab1066887d441252508f041285904a49e3d9b311d825b4bcd5524fbfac82bac14e60a8b2f475713e100217c90b98822441522508f049487884154a5d8f0f49873f42dfa7f59150385bac3dd60a730f39855cc1056165b0ea58216c56021db90b5c8254c3e8615d90af28584cfd1d5d8f9ecd9de24c47615d905ec8546c3a360a730f398552cb7521e5b0edc8fc842a467e8f84b68774abd1f096d0bd45ba3ec51e15ff0ad98ba6c2a361f1b053987dcc16161ff319899bbdaa51f2ff13fac58a3ed91e7f411e5596bdc5f616c8f8b0c8cc4c7b561f0b0ab987bacb5ed788f854e8fc8419721fdd23145c23efe1e1dc2a847c200415023cd70fb05fc3ec61e1e92af87c756c11b60b5b066d82f1c10f636c0a387c251c2a8e0b5b0fad82f1c3f4e7048a987dd83c861d630fbb078920a861f1e930af98d0ac14e608833ca45d43e2d3a16270ad39cb8cc43609e3166d85a4a921f1d190fbb5c43e13da5fe4a887c7bec13f60b5b0fad82f1c3f761fa72f1d5d83e153a15c30ee182e0c7cb57a0f842d8296c2ae61f7304b98322cf81d620f8f5885ac4f81f08010be482a4411224610ba07c20042f921eeb0af5855cc3ee61f0b0bb99c03e125224c105405803e100217c90f4982bac3dd609eb0539855cc16e61cf30af98582c2d96082b0f858216c15961eb10b588254ca8b215e50be282f141252179105b499b02b3ef0aeb0f75857ac14e615730fb98582c3e16177322835bbde3d6216b10548822449c2166f7a47b98edc3eed7af795558233ab5ef174f397b5abde10024f7705405cbdefeb2082ea97bc5a7413261fa305d18dd2ab9ef087b378d5b3de170e7b1aa67bd4844f6360cdb043d87f1c193a161d0f0e950ea91ef6b1b2edb98ddc19b60b87363b5fdde132617b30ed987d4a9eef08010fa485d24b20e1521332482c2ab6ef0cdb061d99eda96ef7e2505495cdde39da0acea9bbca6f412916377846d889b419b6087b043398e6a9aef49770b4e5d5de3d26151b058d829cc2ae6179b0acd9dc2a92ef17d5050e85ed4105a1555316d5f9de3e8a68daaf3bc21043aaa5e310aa882082acef151b0e8d82c6c2e360a730f39855cc16e60b0b0f658566c2c56776304895b1de1802169d063a821d42aaa1d5524cd82772b0ef08db11368336ce0ef151d043d9d16cc96d4077af8d8236c44da0cdb048e85474896d57b7862499ede180208110b4087f82b76f0b0b2464829ccee9173b78aa285cb46c9963b7af8d8236c19b65db7843d87f1c10ce5e3abadbc2b7c13fa45b6b2dbd1b6cfd9545b7ae9d94aeaf36f154504fe9b6aad36f1da90476526deec360c00b8dbc7a4c2bca279d1ad8506de2f920b0b0b85829cc3ce615f30b0587bcc2d6253370ba456ade16da1dd2b55bc320c3d2216f4b95bc7c0c2ada) (ReplayFast.packedGroup 6 0xc510b2887945fc021ea10b50b79043f4e0c67053387d6c2db609db04fd873ec14f65bfeef20c264c2e3a1eed0efa87d4c3e1a1fa50ea18751c14f209db0afd699062f76098704a385e9c2cce8a40ed20c209ce7fe16db062882cec17618a4184c985c74a9bdb241854e87a4d50821e5d0629859dc107e9c4105ff82ab418fd9c41840085f242b6653f312aa87a6c173626cd053987dcc18e60b0b0e8588b242e920c7f04569317c3d7da84191ad8233c3d9eb040f820c838c175db04185e7afe0500829f810f878207da70180418beb824dda701bf81852787a7da7019f818ad9b5e0449124a5113aabf2042b1a6cf2ebc0fe2056902795f6b40aae04115a1f9f0b5b826fc2d1e1e1f6d406ae06136e0a7f062f8263c2a3eda80e9c0fe6042cc21561041b85d3c10020a810639825cc2ee60a730ab987dcc3d36085b0af58aecc105e0a9d252889d5570021d12fcc0fe2056902c9816a8082adc115a1eb6e4c0f06043e2a0b370b2f87d7d430208ad042f686077102179ee0c0f1a05cd02795f6b40a3a04115a1f9f0b5b826fdb5018e8184db829fc18beda80eb40c32fc115a0bbef340eea05da0215bee340c56ccaebe15bf5d40c22b42cfdda818ad98868df902b28105bcb4804115a1daed940c3004a8becc817080856bc184231a3376f7f20618e6275505398f2e43d368c810e8973206115a16cec640c2a743d3a2f84da40c767c3e7e08b70ad99e57c3c7e08ad0b1f7e20612ea8800dc40c20042f920a9d0f49bb404112a0c95056f826d42b6679b70b95822ac19561e8d0ac68918c14e6157305b98767c16161f8b0aa585e6c1456150b0ecd88b242a261d130fa485d243a46177104a9824a414661ea50b19879a4d6520b690b618bf244bea15b90f948e89c155e1651376f7b406aebef50144009e57c3e7df50184ba9e57c105dd501840085f24153a0c810638829c43aee6f9b27cd8582c3a165329053987dcc15d6b10185cd88dc3a203083d0b61644062b1a7e36f080c200548020a80e080c7a34f6f640deff00c898c1801be018e8a8d804d10e0bb0f700c5aec158e0c5f050e91cbc185aa6010af1858c41711a601850e9c054eebd860185d69146bf40317fd0bda6e80611e226cd510082a743a2617230e9185574b3322b4ce900c56fd380215aef100c868c105da201857587bac14e615730b0587c2c46999c018ad98868bd803155d16d8831ab980316510ed8630062d3a09930ba1879f5000251a2f200c73b42d6da401ec00a600412ea66ff39bb6e0065f0a155cec00dfffd3003880106677a006143a6469049a9b2db1003158d359b7c0061762093b05ad85eec128e17a731cd87c330003173305a15fffe93fe7376afffd91246d816fff8f1682a342e660b7d05a159ffe2f621fb10fe88fda2b7ff1ed90f9485e943f7173ff860082f1cbbfe0b5b05508da82bbff0bc7041382d6c2db617bb059d82ec42ca21f290bd2899d293ff08f1042a87d242c161e0b0539879cc3cd60b6b3cc35dbfe105e0873217f59bfe143222c9058587c2c14e615730eb587dac12d6537ea17fc3004a1fe084f04c082e042fc2083b061d82d6c19b617bb0bd387f1ceabe098ea87fc2004dafe0a19116482c2c3e160a730ab9875ac3ed6097304b594dfc15020c210fe79c5faa6ff1e930fff823c410aa1f8d14ad5b5fe10021fcf339f941fcb4fe160b0539831cc15020c2138bfc5b3c18020aad3baf98ddcc8920827042085b6c18a20b3b233fc2ec4f4ff16311d60569fe2d3a1f490ba4853c43c1239a7391d8553c2d9e15e305569833c19b6174705638569ca346084d3e42855f41525507f840085f24153a1e930500823c410aa329b0fa489f342c161e0b04858542c14e61e730ab982dcc2de60b0b0fc58552c2a561e6b057585e6c11e60af30f2585f2c16d608eb064d828ac16360cab04da9e2fc15b264bf0aae9f2fc12520b910552823042bca163d0acc828942ba60cccbe5fc5f243f921dd1314c875b419460cccb25fc2a742f7a27a2bc5fc5f24153a1e930fff82f543f1a463f0bde87d34169a1dd10b618334c3f9214ecb39fc20043c9e5bdf0b27910fc140208f1042a8ca6c3e921e8d0b058782c1216150b0539879cc2ae60b730b7987e2c2a96152b0f3585e6c3c960b6b04758326c16360cab05e8826d48c7f17c9054e87a4c17aa1f8d0f4e85ef414fa1f4d05a685b0c19a64d2904d1876a413323080a21fd60fc18a26bdeac1fc200418027ddf060087d242e9214f10f048e69ce476154f0b67856942bc60aad31bb9577ab7bf1e513cef5af7e3c620bb1059d85b6c104e775f0b675f77e2c160a73063982a0418422262aaefc2104c19e16a1231d5e77e3c620bb1049d82cec16b616db0bdd85e9c104e5edfbaaf85b3addbf09930f1882ec412761d3b059d82d6c19b616db0bdd8261c128e17a70b3387b1c104e7049043682874a9bf09ed0f7687ca43ea617a51df88d5c44ce970df8bd390d6416b67458a06fc7a342baa15b4afafc7ec42f620c312bd45dd7e155a2ec0abafc20042f9209e515d985e6c10b60a5b0539855cc3ee6160b04b98322c3e924c5f0ba45d57e13260aad31145957e10823681041d5e57e100217c92d2f8744c3d360b9b1366829cc3ee608f10bb8831cc16161d0b0540824a44592204aad2fc20042f921d230b91966647972275515a68d3244f2a4c5f847885dc46549545f84c98756c2eb608db31bb82d6c3eb60cdb0b638551c10f608670e769b67adf3f1e932ccf967dc3a264ac905918254cbed26b9f842d8296c14e615730fb98582c12e60c8b22835b67e10da0a1d35ed87bb43ea61d4310d1856bab33f1e9b05cd9792414e61f73040c831cc3a165a58af4fc2b3c119e09ad374d5da7e936e08ceab4fc5f2416461fc50f818774c16da4792a54fd4a7c1325729f8b768a702a53f7f69322e58a7e94a23dc9384c82c8c3f8a1d130f4d8266c2b360a730f39855cc16164a98a44fcdc4c3eed709f85c6876343dbd609fa38f8de0419b649a9046d822ec2b760b872a8f59c7e2ada))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3ee30bac6b44702224b92e688c20ac14560a730ab9831cc1616090b22836944613267f770b8a854943a4a1f290fa982c743a8617e90559829e49d12098532726444611b64691066d854a4d3118111858ca4845e42214e748808333bdc2358a30f1f6b84685461e3ee708d03a413258e118bd38299c16b609db05e3829ece53e0c9ce308c7eb4a2165f8d13a98de0490360cdb0f748236cca361f28f908c585c127e158d2a9b6484612eab6e10422830dc169e0bcf0fe7aa04410e60bb30fd987d3c1802099304e787d4c10ce0cdb046dae0442a221d115f006e047adc2e811209a660462a8a1f76f408c243cb475a81184e7bdf8439ceefe104a287d3dbfc2090f35849833c19b6094f5ff0cca04ce15dfe184879ac251781efe18487820bc3f5aeee177907df863eee154505228791533c217e5060a8253c121e1f4f0aa7820bc39ceb5417af085b3b17c30bc7041382d6c2db617bb059db30043e51c3e1b0679807c8e1e5fff066d82f1c2d760b5b0bd38599d6641f5e18b4e82ab4b9ee15e3050e970ec8e1e0cdb28d1879f42afa0a8cccf0fdb8439ce601f2fff8209c2db60b3b1246bbb84121e154f1d60876942c62151d18e8b59841761eee1860085a742d2a1e9554107db8646b6082edb70c539dcdc1d6e18e8ab11846c01e6e18e73830dd49c1c6e18662857230dc315c93317856eb75c3462f066d87a1c2b4ea2e10ed8824ec16760b5b0b6d85e9c104e7048d170fd3843eb617c73824873b42f4ecd2105ad8591c2e4efe210bfa7d3863c8e1f277f1085fd439dacd20d270c30042d3af6610b3c879e412f216e50f72a03842d2a1e95060f8257c16be0cdf0b578c9443c62f000c070c243d1cc20bcf44b0bc584169e1ecf041b8793c3a9e1fcf0b2787945074287613cef820bb0ec30c014ab085b842d821f7737cf8253c2c4a40bb0b4e8264c1276153b05ad87d6c144e17a70b7d82ce42d061e8304ee87d4c12861fa50b67858743bc645c8cab0c3004a1760b5b0ead968ec1082083105d882cec2db6082764b0f9504bffd89618430bc587e8c21fcf05a79c37cbebe36012fff824ec16b617bb04c38251c2cce7a7f45208793b1cc30a6d04c97d986139e1d4f4d307598618a2fe00cb30c5a742c3a0ae3041682a4c2afa51a2dd30c745544c23600cd30f96842d661fe50e8a821cc17661fb3663082184169eec60d130c5e9c14ce33a305ad8276c12760a7b33ff7b18788c20bcf6fd0731873f42e860c630c73b4156df46185e38209c16b616db0ead82ced50c1c4618bd38299c16b609db049d829ec4919e86185a7b218350c3f8c10600721863e9e090f7fd0a4185bf82082ec830c264cb47608db0fe782f3c7be5ffa185e7926a5bf431fcf1b0067e862b6e158f0e8f8797c2afe0b7f1880823fc2f4e1fa704338299c16b61f5b066d8276c12761e7b046d829ec9352fda12d1d8547417ee1f2978208594507431e315f007f686180249a92d1d82fdde0821e3105d8831442ca208410f9482a842fd1e5a18f67bf28410c282a105a7830042d3ad4a105e7a268353431f730bc18996b13430837048787f3c1802637730678336cbffe601f2387b6f04178e08270bf28585416f20b5b0b6dbbc84114e0b3b0fbb8922412e61573042d8aecd0982082f0b67a0484143a5c3b06288594413628c010420899d42f420a8cc150e7d05b181fca1ffe0820ddae420b4f56507b28616f270a2d650df0141802169d2f87b1285a94316950f4a82d7c19bea820e250c243d778216157f90a0285de421dff043f9dd7cb9ee0bc7066d82d6c11b615bb0bddb0286b4766be2c050d00542ffdff218f5382d6c3ab65a3b38877bc86c6ee601f1d98968ec2ca27f5b0f9475c86169ea4216390a7d05a981c721dd90bac830e4315b52d3d9caeb76431ced0fbb95d7c159deb21c51085f942c2a0b790487b548366430c0104c9856c43dda09ed31cd87d4c4cea3bf105509468c15c616e30fc4734861802169d0f609842c15a9d52185e7b7884180216cf0417973dceebe0cdb05e38209c11b60b5b0b6d85eec1676812106288594410821f2904c4899d302437a7f0ed87f8864cc220b11788778862b6216cf2e7b8287419b60c9d0b138569c178e0b5b04a38229c105e4015321da3004151a1e3528d187f3413da2674c510c2f3c1802cc21042782604170260cf300f97ffc19b60827061d85b6c167617e1124673087b7821f770e769dbfc159dd4219bd187ec328430801641082a7348430c010b4e85a543d2a0b5f066f85bdd3e82a8219d48a408390431e8d3dbdb0404eef64abb0ada64086c03e470f0f94858c42a3a1f0cffe0c56cd1f82dfc18e76820dc159e795f0fbb73f063c62da40c7e0c3124169e0bcf41e0b570567820c5f053f98ddc131ebbc1ad1db6f06bebe645d04f6824ec2a3a3950c5e0d68ec3f9e6376d9e0d73dc19b608db0fa78243cb47658a2c1e0c58542d9e16ad2e7b8336c11b615bb048787d3c3f9e5a3b29b7757070b8214e77c40b7d042d5a1e3ec2e0f67042eee16ad04c7767063f9e1f770fa7a4b04bebe49a9049d854ec16760b5b0fad85b6c2f7608fb04c38251c144e16670eed85bec3a0e0c873d3f85a741326171d0f76827b514821f530f948276410ca26751df8967c42d920cc904ee8314549821714c960d68ec15921d5b046d82d6c19b6093b043d8219cf4fe099305d8859443e525f791fc9753066a2e160eca60c75dc3f5a1dd6d260ce9c465260b24c260f23053181f8c18bd8969243f61d8c1b58487ddb31830a9d0bb989d546cb5c8c1854e831cc2ee60a730fb98546c3d3615eb0a898744cc792083d164277d07220209f6cfa0c31243a9ecf40d7a0c2ab4123dcf418f07a3d06153a1e937aa0829742cba1d17043b826742f3a0b930fc985f7d5682cd410aff6ad062b66491b1a718546c3a360b1b0539879cc2ae60c73054d8326c1216159b12448544c7ec61d12e6a0c2ab43f7d8d41b29b87b0bea8314e759206d5062b62163106189fc43ca831e3142a082d6d4c8185418600824ec1762) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xd100e478c5f2412521f570f348542414ae15a50fac87e1417c63a271f999376c3e519f718f0ca5dc4105daf718be4824a43e2224c10458826342fa19771840085f242b6621a37c389be7c3e92174905a0855043ae29971053982c2c3f160aeb049485b6416d208b10ef982fcc2fe61ff30f39855cc16e61f730f2585f2c1936159b0b1587c6c3a261513359498f24144a46291686665c62f9215f346d8822c4131a0b690be8933cc125191718bcb87865fce2470b7100b19c3fce30801057587bac2bd6a2010539855cc3ee615f30b0587c2c2ee617494d3882a038ce30801423882a0594e2f8710417669c62f92090953d8824a394e31f490ba4824243a12082f37cfbc1c5b8e20a730af98202d4f6216f0ee38c5f243d260b0b0fe5824a43d52a7b105f985fcc2ae60b730acd858acd8918471c260820bbf0e3160b0e8594ca414e61f7305cd8744caa525c28f838c2a7540e21d0b299487dcd6201a0718be482a743e9217490bb88242412520b0b053987a6c679a15130aae82ef4699197b18bcb878652761a7b1840085f242d521d7114de822c3b7630c010ac085e04173e60cf066d830ec170e1de17d1864ec7ca621f4f4cd88e1c57b621d8d68186f6c7aa620cceeed8d0b54af365106f6d8c7a4c916e5cbb1a15636c6100217c90af98582c3d6216b10fa485d242d5215410a9082da46b4199b18f27bd4c57d622bb30bcdb60c414e6094f0af9b1cc43d6216b10b129e83c2c9dbeb1f858b3444b3eed83140188233d35620ccf223da9ac43e921f71357b69ac62c16090b0539855cc16160bf3245b66ac612ea6b1b30679886c19b615a74b9885a4c124673775158c5f243d2614f10fa48582c3c16090b0539879cc2ae616f3058582bcc12560b6b047582fcc16361eb10b588770c2b865215355787f2411d24fef0bc87c2c6129ec7310b12878942c9e345140988336c3b8616270ad38320c199e9731046791e5485aa579b0526969fb2e6372e3310daa4c42d25c731860085a751a620ccf2d9b8233c6dee52110b8a87e94f16e0cdb0f438589c2b4e56db39719886c2d26086306318277411fa17b50f6085b531a6309ed3ea47d4c6171a471f6a98c233d2a636b1b5b18794c78c62ee3156189ac6cc19e0cdb061d87d3d6c6267b6d498c5a750262e13104a78218c13ba1ee30b67784c6b3eed83115d99c23b0263151b0f8d829cc3ee61ff3377b7b8c62e721f4f78189ac6cb1e6b631b10da98c3ac63098d0b688bec42d61a631b21d85b3b8c63e4314c18aa8c3f4630c010b4e82a542d2a1fb50acf6a8c7586260cf066d82e1c3e9e7b1b0f278233c3af20b8d118d8593c15221eb1218787acc9975ac318f2791c7c199e1d790b278320c3d227336f218f60c457669831401887d3d09a208ceec18dae7c2f3598319c3887d3d1062c831866d95b6b106360cf7818d1c7c199ed0319cb08bec4be6de031b84fa80c618ea9ad1043a600c6171a579b216a9fb6c39e21f48f7e8c2cc58e22090f4be863f4619b60b870e9385ff49ce597d1841b830042d3a17cf44e882a542d2a1e9504ca856042f020b5d0fae8567d7ba217433d9b8336c170e1d270bdabb8042ff9bdd18af087ed44d6615870ec382e1c2f0e16150bbc82d6c3eb60cdb0b6d85eec2f4e1e3b0e9d87f1c3b760c9d05e4831a460e589d1f6688585523a208cee8e8d80543eed91d1f068b87466f0276d9066d8236c170eeb91776877b463e061fc521597bb4618020993322e85474123a1f530af687ca42f760b5b0b1d824ec3f6217b12b7c99bbb35a30c01456885a7355a30c9d0576894cb15a31fd52c8d7cb463d860b030641855743cb22260d168c30042d3a8601310d87f54106a489b063a7b3477e22a4d10b3c879e4119e793b0f27ae34591a249b6d268e9c45f1a1c4d1e7e0b258309a34cf70b677e34751a208cedc68c5ce4fc85d8d1c708b3844b7925886d468c7b3d21a1c8d1846d8336cf16e34510fd299e2321a3a0d17068de4dc936da0d18ea7ba54381a35d3b0bf282de5b6a28b50efa8c5a74193a0a2d041682f1c2f8e1d890ac4855f4176a0b5b0fad8914d17c209dd0f238c6c3b6a3637730678336c2b760b872c0f62d46180209933c9b9ecdc85460cdb0add87dec3d0e0b870b53877241792719b270f9fc2cbc3e16810f7885f04da6640d10bdd8236416b654c904e385f8c2aa61decf4a8c20bc3b9e15b36c288744c3d36159b0539855cc1616179b0515829ac1636b2513c9b9ecdc19b615bb05c3b9a443d264e911d138320c2d860c4304a999c7c184a0acf172e9c66c16da1f7718e088b247039b2518f4987ffc199e63770e769833ca1de0acf066d8593c2b760b8775c88e89cb03e6df10fbb85e3445920a430b619526c2e06095358c88c9c3b0a30a9d0fff8248dbd220ccf358d98ddcbe9e1ced3067943bc159e0cdb0b27905bc2e461d230451822ec2b760c0705c396664129e5a1f0fbbbae44182a3a2749c88868c7b92178d4ac8bb003d7230c016a10827b417ea0c5113989a5bc3f699391854e83054744e21a31ee4afa456322959114948557445920aeb0f75829cc2ae6085b193e656461002169d0f5e8d32413ba22c90b9e824142ae21d490b108ab5c188209ed06046c6462f920a65041287764754609d104948d3244859be9194528bc4bbd23635b0fbb9ecdc19b61d7b06038241c170e16275348b9a46b14616ced348c5a742fca0c150bbc93a44744e0c831ee498a7c129ec4910bb283094514a2f130aee85c8c465a09dd05678544c81a21fd50b3185d5410ea0a590ebe96b6c120a1f850ab8878243a91c4918be48b835412216c30fc18a4a4b85222c905398592c105615e50552822e498da0928d048c546c14e65c290f5e9c33b7e23a7110467820bce162670b04a2855143eee489f19408336cdd367b1ed388ddcdc119dc711859a85f3d0621fb118b4e8578cf4b60c930549855f4a9e6162d0a7c8318c1099d3118ed2a4c471c22ce110b768954386231ea1042060c463b9ead10fe88d14dd8c21bd118b32859143d72) (ReplayFast.packedGroup 6 0x76fb6d8482d457f92088d19898760cf3daedc8da54f34241539d4a985ad858eb29538f295714ad42589530801054eb58c42d6208d105689d03d3e520a730a8d8570ca42a17830fcd8296c2aba1e730fb995dec3de60c8b599467ca610020c730b7982c2d66518f298400826cc13ca2bb32079b58c42f361f9b052d829cc3ce61f730af987bcc191616b1046882b456653af71054074ca688f6ed2904f28aecc2f360a5b053987dcc2be60c8b245b7b4a63d26b3091989a34a616160c8b216d829cc3ee6151b052d9a3938a531e212847614a619060c38fc94e08a41539b92984f28aecc2f36085b0539855cc12e6bc28f894c91c5ad92086164e4a04a42f2da129afff9807d46918129ce148211419ca0ae5041bb18a5ac51ae298af987fcc14e61f730f8dac423ac531d4f0f67b19256612a9c8e314c2a75b612bc29053982bac2f361d4f0f67932ed8852edc904559e7b42ae60b1b0ee1820bd045350bd268e85573785315f30b95bb723385308370f67b30a3585358772f8d730a63a9ecdc96a14833152851d429e214a50a74e92c64931bbab823885368b704679901cedf63871265db6c2416a21e4f06679443cc19e0cdb0fbdaff2466261eb16de49f03dd491bfc9840082a741616170b0f85829cc3ce615730b958546c3a561eeb0adaa22242b8617bd059082f53b793edc90b95829ccddee5fff300f8593c178e0c2705ad8276c2cf617a70b3382a1d4a221de53cb99f523db931db56924856d39b9309e515d985e6c10b60a5b0539855cc3ee615f30b95825cc1916dbf1245bb192553936377066772726153a1e9306018280c2ca61e53043b82b5da1921ec30bef8546c3e3663b7053987dcc2a7e0c73058587fcd47e1d6c9b1ad821142c2a0cc50fa28773c2f2e9ac90ad9b474335931ecf041b820bc129e1d4f63a496edca2e6331304679b7c4a7de7c6f06677f3261056162b053982dcc15d6171b311d7332690361de53ea47d32618e609730bb99497414e615730fb98546c10b615eb3f877632619720a810f209cacb51931d5b148b889b416b609e9280574326153a1e9306018280c10ee0ad70f618546c16361f1b2b04829cc2ae61f7304b082c2c11561ff32f61876d34e93082f63a4c56cc8fa98749bd9b8336c11b60b870ba382b1c3a4ed3490bcb62d268e5e5cef04be93a8ba6930b8d76a464d263a6e5f1b0b9b68d26178e0c2705ad8276c2cf617a70543ac523da9389490662a1524121e08cf238f99bdcbe361ced0426953bc2d9d8549860085a742e860a950b4a82d743ebafa010acf625263e9e090f53246c52618028649060082104151216a10650857259c9209f17d2487ca42fca2350e724c264c29f2844905d2b4c443ea615ed0b0469926c6b6c649af8d8233b0c930ac16d247e92613e22e8117a9769262b9208891d607a9262c9e1d790f2772926105ebfe138587c92614860aa50adc7492610021eb179f885ac34493080104f982fcc3e160a1b048d82c6c3d6216b11390922dcf81e0a830f619798c2c860a812485abdc308930c0104208ee04151216a10ac27a1274c1208450be7891c56b127b37066d82e1c2e8e0ac70b1387ddc3b9e08370bcb878643b1a0b8d65c4821846de2fa3104b9855cc10b61d4f524487b3d0982082f238f8233c121e621b247b72e263d9e1d4f61c4856cc5766082f6c1882314129dc389fac4820bdb762471f04678243ddb13621b0e76821349aee16cefac4e13058d11b589854e87a4d93120c030501821dc15ae1ff70f61b12243c32151b1b2aa642393131d4f58c4626261056626f68846c626106e17970fbb878656912e289688487b3d1b62b3090539831cc16160aeb0bcda64243b867f0f17d0b76c5f512c689b7cfbc2249b91fa8984178333c118a094f22838782ce6ee1e73515882a8c2d460c1b054178a2610c236f10eb087b3c88f684c1048787d3c105e08cf0667a322691ee6b1b310d6d227c91236f11a65a9223c9131ecf7d84692263d9e2bb2e244c2a743d260c03050182b5c3fee157946a08dbc39113792b0400622270e420a9cf844c20042f92f7090fa485d243a1215090540875c412520b0b053987a6c2a261d130ab1950a3ee131d0b0fb982e6c2a26b9f10e8969c263c8a4f7720db9141bf6132bb31992a36c3b6130c730bb9829cc3ee6172b0a8d857acc6e5b3098f49911edda120a730af98546c916e1dc3064590b6c3e063ff8f684c2c2c2f36edb0e684c5dcc88ba577b54d06d42666260b0b0f858322c14e615730fb98546c3dd60a5b20ca6642616361f1b0ab987dcc12161ff34f046c426f65e15c2e884c20ac1456162b0539855cc16e60c73048585fcd3c1317496d0487d235c13082f06678753c2b6684c159f8758262f921e930b62922434c13090f0ea787b3d9411fa098b138569cbd35da09840087ac42d62154114de72826106ed208c504c2e34978df2098aa2be1c43a91d209c3f88239419ca0ae5660487ddb041308870fe383274132678b71a28832ccb711cc098aa2829143c8af7f10be787d3c2f2e082f0ee7ba024129e08cf0aa791cdcea1de809840085f24171a76fb1c38932ecaf36231b0f5887f24498216a94a109a28c2a420a810be89d3cc2ce5cff1866d8569d2fe1f7f1843085e5c3ac2b5f0cbf8c5a4c152608630bd18c32b0fe317cf0ee7b0fc43eeddbf1840082e34a5f61eb10eda856d5e7e31d413ffd6cfc63b1a4e872ddb8d0ad47e33313245b70fc7f3e208610bcb855e43ac236f104b9855cc10b62bb34260ad7c7cbe2fa31239b82e1bcbe3082f64189ecdb8be315b329f7985bbf3e324716cf86e7c62ac67a28ecf8c200418020a9d0f49a5ec522e20a010620a7dc42aae15d70ad98868d7402f871042b85d5cdd360cdb046d8241c1082e2f1116482c2c3e160c8b0539855cc3ee6151b044d87a6c3dd60a5b0e898544cc79209533dac858cda20215a2f178c2a743d266f9f0fa485d2418ae1d710f04b23c416161f0b0645829cc2ae61f730a8d8226c3d361eeb052d8744c2a2663c904a98b4342c66)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xdb9921519182bf1b30aeb0f75829cc2ae615f30f858cc4d0cb188d98a7382d3c179eaf5948f48783dfeb20cc52cad6036618e6fb98ffacc773dfcb22671427485f3dd4b1af598b67b4d65aeb226710e76a5d63aeb369c92d1d65d663c1e1dcf066785f3c3a9e08370f67acd63b6b30c010add8572415421e8970ac85b044c01b359dfcc85e5ba6b3087306628264dd2b2f959352d8336c2b760ac738848300414ce09db053d85bb43e520c89637082fc42d9ae1590f509ac1bf2b309932d1d8236c19b64a5af4acc2b8d12b20cdb6c2c62566158e15a758ace5984159a0c92c8acd43cc91c9e15986009957c17c1c1598ebbaf9642badfe599338b89637cb3bf99155582bac3dd615eb0539855cc3ee615f30f8585dcc5342a3f0d32ce04442dadc659c0888795b0cb316b1248582344e81dda59da548a6852951ea598ea785e5c106e082f0f6782e357f32152d43cc789661662c7114a2c82f3c3eee090f2d1d9a7242d9dec59860085a7413261743055087a84dffdd459866085f8328b3090f05e7a9e6348b31e9304b283294ad3e0952dc2cc5cb50621d859843d87f1c10ce755ed42cc2cb58be1c859866d82b1c8e5e0a7ed82cc2e9cbfca09db05dd95d9340b30c010ead85eecb335ff99938992b637f33d329223d8a6833f3315970b968575b5f330b8d0ac6a5e642c2a17976de0bb8432f33c79961cc87ddb4f33ab990fbb71e663a5a8799b9bb8333bf7331f0b1989a8923b733087368f4a47a48c15ab99c9cc85854f66e42a3066da76648c159399ac51926a4953e460ae1cceb845de4240dafeccdaaed8c2240daeecce59843ea59d998addb6343db33087b04438771caa161f28faccc750cc575b599f2ccbb28439da15aef2ccc73b42eada599859abba650b33999974cc820bb733363770e76ac6633333087304177a666f66e5877066d82e1c2c4ea2d0d8ccfbba42cfdd199c1048336c11b60b87367bbc7a42badfe99843d87f1c10ce5edecf4cc236d13d1ee998609a2a642cf21e7904bc8264c48e21e4f0b2790764927691111b009a924193a093b05ad85eec845216cec54ce1265f9320ccf31bb873b4159e0b2d0b67ac7a43eedfc9984ba91c7de9320b2d0b6782b3cd392d5e94af47d2663eeed9e9048a8745523d2a8c9328f9827b0933e11904ba87b3c3a9e17cf041b8773c88f6f1196f8c82cb42d9e0acf34e4beba4bd3e0cdb05c38589da831df198fbbbf065b3d217971989961dd1a322fb14f74820041802169d374da384419b6ce1105c385d1c3e8e162705e3af06416b60b550baaa6b44108e094704ee8210410ea1e750610879f41502088d06489f4231a331e4f2c3ba7ba4dd368e11066db3844170e17470fa38589c178ebc1905ad8211c128e1e757c0c7c4671a521e92d88cc546c3dd60a5b3847784663d9e1d4f0be7820dc3b9ef619066787ddd6c32712f26578cc4cf8ddf619cb0cad866199ea2190bcb6586616621e1932b78333cbade16cf0bea82554e69d9a19d714ad2a46de2c4a8e50cc5f243d260a65055285a9412525ab704a96886774c21ced440c60866170eeed0fe0cf47a42d9dbc19860085a7418ea1fb52068a5064106a09dd0626a9063a8335cef4a0cc300519d2169cd20cc21043a7a0bf10ae67e0661802169d05aa85d5413ba08410a989411310330c010b4e9833cbe9e6377358d8336c17b608bb05c385d1c158eeb910426830542c2adb51220db2fa413ba40d104be855f43aaa162d0420826843dda09ed05fa8f6443b61cbe9860085a7413261d3d059e85cf43f6a0a3504208314410421eed04f682824b5b629b30f0eb7d44193a0be31a51757a63a2a6d3acaf4dba6c19b60b87060085f54856e39631846767a6b0ee7b3760688336c2c2a89e985c3bc7a6edb2eed0d8f4fbba5a3d309153d6d647a6122a36010bd38219c14ce0b5b066d8276cc26d9ee98b67bbba62d3a0a1d064e82f1c3f8e0b5b066d82d1c118e0a2705c3821351691fae99b0085e9c3f4e0c67053382d6c3eb616db04ed8561c2a8e0a47053d83004143a17d50e768e58c3cea16ed042087c3412621f28c674c28742faa4ea3215b8e58c12fa084104d08c58b09d308010be4bcaa42d6609150e8a8d80410e617a70fd38219c14ce0b5b0fad8336c13b6083b049d8561c2a4e1547046d829ed0cd2f6690598855e4171a8d697d18bcda418e20a710b14878a42fae08770b3b875dd74d2492f0eeb7cda6105e1dcf0487a8da5c6d3ca494c0868da62f9e9d690ea787b3d098236f14554675a63d9e1d4f4260924bdfcd18d698430a1524121e08010be4b25a418e20a710b14878a410ee16770ebba4d2574d21dd6e4b4c20bc3b9e17cf0f67b85a4af6edfa8f0b4d7c6d30221d4f4260bf9a63eee1e19238f9cddddcd308015d0082a05fce2f070fb34e91a52cd1b6698467b1c4448e196698487b21a42f2ec7113b4f619a62f9e08376d346e9a63c32f208ed34c7b3d84d19a698aa287864e76e82695e148a5342b861dc305399409c15d65e34e134c773d78d182698aa28dbc53211bc69ca34879e42af21f4f7a348233d06222470fa34c243d10d249b71238651a760d284695234c555d8e228548c234c243d90d2986924db85e5b30d3a869418885e5b50d3769f0eab721a693521796c434c5e5cb5121e4ed834c753d7d52d3296cd4a96a5d752efa90487a7ea5bf53c6490f7b67ea6be361f76f7d4d32ecedf6db095fe48cc4d7852edc90539822acf3da0aeb0bcd855cc16361dc37c94820bbd7531e19041785514434684c17c38a26251b62581b37cfa6425e1121f490539b71c5621215c30ee182bac2c36179b35949fc3cfe765749319b696a61802169d0b4a87a5505528548ecd4c30042d3a91a9054a85a543d2a0b9f39a7a0aa42b3d91a9e55487864105e0ccf0aa2873b4aaddbea9843087d3d955236f10639859cc12e61773222e8f584a4bab4a90539879cc2ae61f730f4d8786c10b615eb3f9d820bb9553090f4554d24bc3eedf2a9f7e8ba124189217cf43a487d3c121ef128c154ee4a49976) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x988535f78336c11b60b870ba382b1c2c4e1ced48429b1db310b60cf2fa78336c170e174705638589c39da90858426b2414142da08584308539c3b9e0c374f82873b5c6099f05f382b5c14c6eeee050fbb878656e0bad0539bb75c163fd2ed0539bb79c16100217c90638829c5d60a1d190eebbcc1574d1eb05c27498ddddc0a1dd77982c2cb518c1b3058e8c98ddcbe359305858c9bfbbc60bc3055182c2c642f2dc305c27498ddddc0a49b70acb82cb42eaded05fa82b54135a0b0b2d7a82a13046de1f5058596a1305dcd1d5058e73a5417d20a1f4f5282c7ddc3a32de056c828243d15f1d9058430bb4a4199de9058ec69243de209c9058b4e85f54deddf1058fbba0414173e462f066d82e1c3a4e8548c082f7814151e4077457c77816c6ee090f7702d7c6d15f1ae0585c6b1d239c0bc7110aab638162a8a84c10aa2a5813ac0bc7110f4b658164912795ef302c5d9466260b0b0445829cc16e6164b06259e963d40b08010b00854043ec229e0f902c30043be209f11cba6481613fa84e90b96854b5c4b21756fe02c2a742aba15fd315b82babd80b1f730bb98a685f1b18c058567874b43eedb405854985a4c3dc60ae3297b69017080a15eae202c2b8d62b184058fb99676d4401b805ec2cb4d65600a97f8f402c2e3511b2d7f97ffcb6165600b1e89066d82fec120e174705638569df621fff9848fafe643c7e60cf31bb8336c117615bb05fd8241d4251d7f98b67a5fe61326d85934e48336c117615bb05fd8301c2e8e0ac70b138329c2b4e1cf90426a59850bf2cdf90b34bf7e4c1e60bc6fefcc32742bda0c690ae4b6d642f9a660ae6fcc264d7df21f29301d87d4c2f760b5b05e3830cd53f185f98600878741912c6e1061682b058621a9f9860085a7413260c9d0be98bc441926173d0be6858158dc20ac10b046fbe62f4e0a6705ad8276c178e0a7b131163be6171a88d90a9682b3badf31f770e8ca1be439ce0c37203b61be639ce0c375d7cea324e162e369328f8336c3a2a7b36c57cfba6509d1f2f9858c9a724936dd2f98abc878653c11e2f98600935dc2faa472f215b9ac1c2bc60ca10b7482e2359f369c96c2c926dc19b60b870b139886cb9dde4f98600821cdb0b242b7066d854c4170e162704209886c3d8217b4c47ce966509d1f0f984feae16361f30b951220743e62b6609fd6d84be20534d1c0f98be7b3de301f3169d0b0e82b8c156609431da087c4b5ef3cff1775c73de6100217c917d5bd5e42aca1f6505728aecda97252fb330085e6c3f36085b052d87ac414e61e730ab987dcc39e6160b0f7987bac19162aab4a54b35e43f9216a90be885484b4b5cd798400b8ee42f91f579d75cb15e36af38131384794c3c2d627a0f0f58715e6199e1f4f0487bc1e4125ac8b90a7e827f455560aeb0f75857ac14e615730fb9857cc2c168db10f8585dcc2d621eb1538482114148a17113e0782f3c13260b4f0f278273c105e094f0aa7ba9242c9e15a5043985895e8f217150f8e8ab042f761fbb053d82d6c3eb609db0f538799c14cec879044985e8c3ea61d4305597d1e62e0e1f07044382d6c3eb60cdb047d8289c2f4e16fb0ad3b21e4112617a32cd2721e6132616e316b87c1e7fb7208450f0a82454179e0b4f04c9af6e4182608c50f278273c129e5fff05e382d6c2f4e166765dc8aaac3dfa0aeb2cfba2ee414e61d2d044d85b3c3d46f59911b072ee74b72c988c5dcc264cc01e08d30b67bd6643ea5e3b9849485e4416d215412d2d7f6e7db72bdb99338820bc2e5ac8b8f6dcc21cc179e0b4f04e7b7ae419b615a762dcb22e54b731d2d39bb716e629fa2aab0b4982a4c15d615eb053987dcc2c16177370dc874b42d9e77db0567786e71b62a70905228253c2a9e08631f6577ae610f6b0b8cf5cc74b59171eeb9b5f79833b5d73db394d0c73ae6132615150536beae36d73ab394d5c8dbc418e60a730af98546dcbb1fab985a782f3dd33208cecd5cc2a7556720c830f48a04c413861eb104de857cc3be6155d0539879cc3fba82d90fc582aac2f361dab1b95956042db1f4b9d05c9fd652171d4b98ab287d9415ca2bb333008216c14b615730fb9825cc191636f13107722e6af36db095384ba02361731fc735f78db032173447b1b78acc2341730aeb0f75857ac14e615730fb9857cc3e1617735d9c73ce62aca1f6505728aecccc02085b052d855cc3ee609730645aece66de248b6ed9ccaaac2bd634417c6c6ace62c961e4b0539879cc18e61df31b789bbdbc6730c830f48b0ce7ea72c939053982bac2f367f591a15a38e51db2f9d9666c7d4e610021d65649c829cc18e61f8b057585e6cfeb2edb13c859302c1442d8c90b6c724e62be6f439471c7c4e610e6b0590649744e61802169d054a85a5412be0b5f05cf9cd3c2b3dde3984948258c91b6ae39e444964042d098e39840082ac43d620a212847879041282923905398592c2b56151b42949aadc138616d906068292c2cea1f7304d5648e63f160aab0b6ca14a43c96094b0f3987dcc3a360bab04e19aadc181a1674fa1cc20042be6164b0a8d9fd04156209c30fa8832e4a11e1e414294660e62f921e93401cb8f642cea0aa50b52824a412a616910f8182db43de98039840085b4414860ab10b5885a441922508f0f108248597b20a7304158546c13860b750f819258ce36e086b053287dcc2e96505ae5ecc5f2416161f8b0aa5824a415b2f248f1ecc20042f9215e57aec833442da21f510494859d415020ba904a09498bebb3080105588a2041922c528f2ecc320c3d2209c33c4782ac3f3b317c90f4982994154a16a504948254c1522088340ec82ac43e720ab9051c8b00c138581d98ef987fcc3ce61f730f2587c6cf23608b904e163b662f921e9306128209412a60929062183344156215d90bec98a646d9a09c2f56cc54b58e91aad9858587c2c19160a730ab987dcc2a361eeb052d9fd64e11d82d9854e877743fba1638ee6cc300418ea08750be09f28b99b3fcc90af26336613260a6d446cb936410e6635af26cc99c509d2) (ReplayFast.packedGroup 6 0xaae58f6782cc42af2d4e5056f85a5c3aee15ff05ff85a7c147e0b8d60ac8beac14def4e50624878643ac2c0f8fa72c7b3d954a160eea72c56cd71cac4e55272fcf14119dc4e58baf93b6d488a099edc72ea3949db60af73adb8267b51cbf3c5681287bdb11cb1f150acfbcf142dbdd0e5860085a743d9e0b357ed2ad195c6ca1f15054a85a543bce1d370ff78757c11be16af689c85b7c2deef7a50f3c876342b66594f28a78cc4dc672502f4732a5414128a164504b78af4c39dde365c1b287ddccb6e1796c1b2c2cc42af2082f0ad98753c3b9e08014cb287c043e2e433b3fac853f415d648f7053987f9c29e615f30ec6ba81332cb174f0be787b3c106e1e4f0fbb9aaec29fa7f59247b857ac199e471f0fb99653ca29e17731989922ddc6728e658be487b3c39fa16fd3fac82bac2dd61eeb0af5829cc3ce615730fb9820ac2b56165b0bc58752c109616ab042d85dcc15b298390b32875957a2216137aec897343e860cd10ee982db41251b465d83282b7c2d2e1d770b6f857fc17fe169f0537879e5e0ca0b310f0ca5a95d70a634af832e6e15a331b0658ad98551429cee7a57bd2bfe95c3a20956ffd2e23e429fadfa58bcb8de0419b608db67d2c2e1c2c4ea030fbd2c30042d3a0a950b4aa2693cf4b157975d287c543a6e1fef0eaf8237de34ad138f5d2e8e942e9e88f90a7e923dc3b9e17cf041bbc694199da3a58bf785c7c113edda4fed2c5ce43a9ef5a4eed2c55143c3288f96b04b3696feb22db104157d696106e0c010b4eb06943e2a0a950b4a8779c3abe08df689c85b7c2b66e1a578d2a26964d661556f8d2c7b3c2af21d8d0f0cbd2e3c34b1ecf555285bdb834b1dcf6d5285f3c29ce1f775752ae3442f2daea58598855e43c32d6a57dc291c7bad4b174f4b52c7b3d754aa0b9679c820bcfeb2c784dd52fee14199ddaa58f67831242f9ecaa4d552c773d954bc8250fe78243c3e9ed2a5e1129aaec29fa1e0f46529ecdd91a20cdb681285e5c170e1627247bb80c3194b174f681282cd491ee0837123885e5c29ced325045485f24105e0ccf0ad99fd6415d616eb0f75857ac14e61e730ab987dcc2be6178b0ae587c2c10b617731989824a4916ee3390b27854942d9e1e9304c99602ca41617150b92856943f4a154f338587d4c91b608d304a98258d5c71d3258417820dc199e15b30b7e9fd6415d616eb0f75827ac2bd60a730f39855cc16e61f730a79857cc2b1616cb04158596c131615cb0f858216c159617731989922ddc672525b76cc82b3c19b608db0addb292417921dc90ab8878242d9e0801060085f243d261689064491c4c1082f20506208253c17321f616f68b489548b21e2105108254c12527a810b42748962f8a15e50afca9164ae51c225a139ad094b0165aef240d832243bca1f292b39a30962f7617cd38c96d0979992595b76cc8336c2b7616a70ad382f243b92481b0ef2856942f4a9024e412c7f3c2e9e090f5be2996dba04b2ef1355d6409613261f29358585eec14f60b5b04ed85c1c14ce17150fd287d4d22b21da3266d6df161802169d054a85a543d2a158175e2bcf142dbe0c5f0f18a9803d78bbdd10acf6af163e9e65b6e5e2c32742c3afdc4f9e2c2cd55389b3c5840085f25480a17490a8487424fc0d83c5b083bf7161326bdc5857685bb57df21f52f6e2c55e5b4b22aab7602857abeb8b15795f2c6d7178e222aab0af59e76cb3eda5c5c92285f438b8b1dad446c61716189268a3104dbb113b38b0a455ba2a8803d38b1e4522836a716182615b304fe8783c153a1e930fff87b3d498a0bc30be187f0c10a60a530f8b8325c2cee09770fc78327c11be177f04ff856743f3a1d930bc9873fd258a0c0f0e8cacb143daec7110496bc915fcb1b2c58abc82e35c48992c58aa285cb44aaa53f34e2087a6c2b360b9b4274829cc2ae61f73058c831cc17e61d0b0f6b82e35a5f1a4c58ee7b63143ffe15cf04e7a5d13b18b0c490aa285cb59e8ac0c50abc82e343c321d610a7395e6ce6b2d0f8e062c7ffc3d2e0967066b8595d1e8af88157c282d5b9e8b0b31787c63d162af2f0f90bcb6dd162e9208f11cd365d16119e490f05a7bf5142af20bcf0fe787d3d868a0c370a738243c39ce84e90fbb85b3c2f2ef2456bacaae63868b092d452285e5bfa8b1f770e73830dd2a899d4585d88264c12760b3b05ad85b6c2f4e08275568655163f9e14e70fa7a2515528a092d4ca28243d1df199458487a2365ec89a94585e79ac2509d1894585c685635428a092d0b56a2914fce5a145cf2285e3c151e84e90a96873b42d1d9e45fb22be91509d286456dccabe63ec8ba6454274a48142a5af2450bab699162d7e152d532c61917748afa458e76874fb748b84e9552287d5de48ae258d522da724b4761796c522c2cc50221f2459b00b6e649a760866c922c54841291e245da228784c3d36159b3084829cc2ae60961406c7b116100217c90638829c514121e96da22c24b42e5a5df3446c8303b488b172d3cdb71116129e750f0aa77e1172952b4a91b7876117e99229a15abc82bac3dd60a730ab9857cc3e16620ec822c78643ac29eb8d022c755c2eae15970e96a44037f0b09930e7687bb4109add98d7c2ede142b2e9f994702b96636f0b0b8d5702bab642e5a1ced0afb71e163b1a1e19485c7ee16169eeb84ddc2c330da971db858ad9a0613370b14ff5ccc7ae17c70a16b3058a821cd3332818504e7853f4be9de385e1c287855db09c385e2c28273cbe9e0c130ad9853f50309ed85b5f7ae61419b60c130ad9a061411b60b870b13853f4d8edc585cccc8273d1912082edcc2dafbc19b66cf704177a616165a7f590575857ac14e61f730b0585dcc6de21f490478bf9c3030b09cf0ba78783c3d9e1d4f7742c7d3d5d0bd685042285514169e090f6b7c75a162f9e0b4f7d4279a1618020ca10b5087ee5d8b1fa85f142859e42af20c37518298ddcc19e0cdb05c38243c48e29305464278a16121ea085061bad21515f21fe9058c8773c2f2e08375b82b5413190ba2611b00bae43690b))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x86b4e35acdbc5496986b58fe7a34d59a6a0c49685ab2ad3d56b0b191d33b8553956bd2b5058c8233c3e9e8534e95aec2d42f2e36f1525a9ecdc19b616bb05c385d1c158e1627046787d3c8e3efb855a5ad886da96b1ced0426b8be42d9da4b5840085f243d9ef845679cb52e43d6216b166bcabd543f9216a952e26c2d63c2a9134e85ac2cd449129d35405a82cc5886980b5d182a13a55a6a16150ba28553c3e9e17970b67a30152e6a158d360665cd772aa9b95066d830ed966a1e4f254fbacd589a20ccef59ac25d43c62f3e4e59ac5f243ffe1ecf0e768333dceaafb950b3a8230c7e4225e134dbac3e3ba6b1e1d18e8674d63d9e1d2d2baf6b4d63e9ee834e69af474522698d35866187d3cf5eee53568e8b84d3ca6bf9350bcb82c650a6bacf90b677e4d6100217c90f67aee159e7236f10f5885ac59af216a9126094ddb226b1f4f709ae60d416621ce7691ab855429ce1d4f0f07b58d51c6aa5550467638d6166a1f7756ca85b3bac6b0c490f0cbe8d4106e1dcf0ba7b10d3f46b08cf041b8773d546a0861675c6a8d68e6e6cf753aa87914148ac444e91ac7fa43a322ac135f7829ec19b609db05338753c3c1e14e70ba7820dc3b9e1f77621a8233ddb2a85552a0da1d53886b1ecf059a82e35eb8a1d6148aa660d639cee8358ea78539d63aa0c495182ac0d7deaa3a273cad85e5c9d221e0f0ba7820dc3b9ea71167ea8333c2b1ae3d4e7eac7b3c39da0acf4602bcaa429fa2aab057587bac2bd60a730ab987dcc2c161f0b0bb988b244912e9c56ce28253d5ef2154ef1eac333dabaab955066d8569c2d9e775f050ead014178e0b5b0453a3005d02a6e3aeaeac7b3c159e8c05795487bf455560aeb0f75829cc2ae615ab0a8d85aac10b62bb3506a6c757aeaaef5534488739c2e9e1f775f6ab6554119dbed5860082cd58daa158d4b6a854443a220b110ab3aeb84102d96d58bcb87dddde420ccee36ac5e5c39ce1f77540aa2355fd320cdb046d856ed45aa5a3b0ee4bc4e42d9e8c25605068b5618020993046d856ecb4760bc90ee4b6355c9aa1db10b748268410821ef10be98a6cbc9ab09930a9d87d6c2b8e17d30634877b3b1ab0c0105348270540b2d4a90ea862357178260cf31bb8336c2b76536f0b67683563d9e0c830eca8270c148625cd0b3a9cadbdeab1ce770aa6bd56100217c90f678b3043ea2700eebaac746416321596f3aac290df729a755e2aa85e5d0eab1e190ba7acd548e3eeeb9066d82e1c2e8e0ac70b13bb62366abed5515609afbc14f60cdb04ed8589c2b4e0a67310d980ec2d9ded558f67a2555caaad329505cb3ce5ab2a9ab97524795572a620cced2aaf65543eedc555858c9b86b0aab162758aa7e557e78a082edcaadafbcdd35d9558662962db32ab0c3b05c385d1c158ecfe4c4aaeff942f9ee154d8aafe824843672e2c8aac7b3d81f1e1558f0785d3d8f2a1e7904bc855e42dca08e50fa78753d9cabb65512388243d5129b6558ee7891c429ce090f041bae9543eee453755e26e9561892ec550b4e87b3d04120cdb05638589c2b4e9c554602a13a56b8a14fd04a782a4c2d2608fd166d6715748aa0992f62ac91c504120cdb0ba382b1c2b4e09930487a115548ab16cf6202af71308ab084d0f67a082419b60ac70ad38243c3c9e164f73caa13a56b8a14fd15558253c1526169305758218c2c4a0c630bd1829cc619657f905678582c2a9e08616ce279e57180a83c50b6771e563a9e1f4f6dca7ee56153a1ecf796876e56121ea394cdcac5bb57df1eb958f67b611466260b0b0f858322c14e615730fb9ac463472bc89541048336c170e16270ad3b3654119ded95843095b6b5b2bb805215173657f41272e3310da20542d9dd595854e87a4c3d9e1e19679ca82e58f0ab6b97b4ab12546de20c730b39825cc14e61e730ab9820ac2b56151b0b2d8752c3e16084b0b558216de92a0ad91f90a3255f809f695854e87b3c2be61df30bf987fcc14e61e7305b987dcc16161f8b055585e6c3b561e5b0b1587c6c15b2f4951f90bf01413861dbd0f8195523792b1ecf064187a45cc09ec958f27ba6642faae4f8c64ac76f56229f495854e87b3c3bba0bdd2ac0b28642bc9c4958f6787ac42d622cc1064885a443ea235a0d44ade4ec119dc895859aa8855322a1dcf0a73820dd6e2a08616f8aa13a5180a0c49466c77c5629fa2aab0af587dcc2ee629a14a8a85e5b6e2bd3150624bf4458e2a16ced38afa01519b1c7158f67ae014b0165aef0f4483224a2161f29240d877949f221739695274c563d9e8c054274853f455560acf0fbb82bac3dd60a730ab98582c3e1622c96ce28553df22a16ceca8ae0824edb2645d066d8569c49a5f9158af192ddd0411d9159b9d877db322b0a4d540ab28543b9e14e7688a87ddb622b448921ed74457bc2a08370f6785b3cb14617970f0cbd71581f1de15840087b3c2cc215610eb0820dc15020c7304b985dcc14e615730fb98546c10b615eb15558be8488f6b599066772857e42ac814c50ae17143d2df215c1048336c18761ced4c0a85b3b442b0b8d0ac6a082419b608db061d8589c29cef4154274853f54c61f415845aa9055fb325a3b5c0287d5b482b8c0557cc99eddb02a1ced0f1f7605639da9815f9f2ba0562c629310d40ac31258b89c815adbba0823102b169d301d87b8c2f4e09dd05ad832f4178e17b505e6832737fcbbee504308243c3a9ebbe5041773f96180214fd0e7685b3c109a0a1d0bea830b42f6a0aa10f608778377cb15b30f0785f3c3b9e93e545f272f962af2b9e4c5f2c5d3d49c9f3e58600a7515d002d458c9f2c2cd507ca1f4f40f2891c307cb1f4f40f28539c106ef9e50bcba97942e9ec5e50f0c8333c3d9eae8572f2fa614e6eda5e58aa2b17963eee63b706677e7962f2eb9e58f67876342e9ed3293fac82bac3dd615eb0539855cc3ee615f30f8585dcd47e181e5a4db885d50411bee58b4ea5b943e1e175d046e8293de78a0c8f0ba1a3f45041196e58f07b439511caaae50ba7a93942d2e15d71778a4e6509d1) (ReplayFast.packedGroup 6 0xee0ccb66c5a75759a0cdd063b87f7de61a1dfedd66e2b35559acc4d05d6820bb559bd30d066fab133159b09370e9b876dc3ceef34d0b9b78b36186e09cf041bacd34179e0837048782d3c97260b190fa787f3c29ce174f6da68783df09ab38d65a6820bc10e6b18d30678de8ca21e0cdb0563b8335419a5f5f0fbb858556069e0cd8624aa3d3419b0c012fff991248e1e0bc705ad823ec114efb4d0b0a82f9439dacfc16c8a82764143ae6857f00833048cfdfb4dedca85f9587c1db4d859ab2d34189e0bad460672d37589a092d78a67cd373a9a1eb6d9a6c5d3de78a0bcf061ba0d33469b17ad0af0bb833069b09cf0ee78783d5a9a4b92cea6c32b5e5f2ee0cd6a6c539c3f9ea44d04677d53639ce0c370fe782f3c2e9e4b930fa7b3fd42f5a1f76dca6c25d43b1ab68ccca6c7b3c121e387166267253610e60bad57067c537e49a0b356d26830dd8299e14d8e8c87eb50dc1c14d840085f243ffe1ecf7d26831c414e209370edb85edc18ee1e776b02a29154b1a85c54274874643badfa4da5c987f3df099da4d840087ffc2e021d670a8b8225d4099f24d8a73a4933649b0967797c8285b249b08370487b31343f9e0bcf061b87d3c3ffe082f4d468573b589b1f4f67fa731363ffe0bdf0acf87f7c3bbe1f37061fb8133489b1f4f47faa1136195a16cefc26e81342b3e1fdf0b0f8777c191e0be77026855e43aae0b1959c6a13a3c09bb38d47fa68137e78a8a4547c6bf6358cb20b9704b3a996411ae247155c663e362af214e70487b6e34183e095f05aface35971a84e90e8c85bdbb71b0bcf05a78273d571bb38d45c672e361892f18cc5c6e13a43c2ade74d9c6c24b5871a0a1f79e2abd042d3dc38ddec6855e56cd1fd8de7028567b7b1b08cf0f67bcf15ab1a1d175ac682cc4171ad0c8dac6f1c4415add58dc522a963429ce998cd2c6c20042f921ecf0638829c5142a94c0ccc6c20bc155a1fad168b87d5de31b1e19621a6c636169e082f0439aa3d41892a305581a858542f2e8c050b679ba6d372a0cdb061db9fd4953db68d8f67a3c34a7de0c37794682f3c39ceea8d0fbf8777d351b0bad67fa7aa37151afe0d0fe7bdfd3151b092d71867ca37f91a17e70fef830fc3bbe0a3f67fab74352e89fc8d8417a7c35611af48d0ebf87dfc2fee17ad67fa7d237a91a092d4e8675237fc1ad88d0407a44343d9e08610af0b4ca42dadd88d8f67bdfd5dc1a0a0f043085785a65209d6d846c7b3c2e521717054b85d9c2f5ace0d043085785a6521566cf86f743439ce1fcf05e7b3fd31e1b16b30ad982b9413ca082f061b87b3de61a17e76986824b43f5a3b0b0ad6b3ce5408a0b1947a07cc36175a1ce76986ff835821af274f186c7b3d3a1ac7856286b1c45edc2dd0d8aa2a24333a1b1ecf4a86820bde78a97457fcc85eb53022616eca86c7b3c175a7e371d85714363d9ec7855486826b4175a175768868575b521b1ecf3f1b8755b121b1ecf542c95724beb1d10d8aa2aa163221b0bcf67fabb834187dc10d8ebf87dfd9fe9fe0d8fff82c7c3e3e0a9f5a067b8363f9ece0cd706f2165bd71ce0d8ea785f3c3b9e1fff790687b95741a09e70af3854dd681a0b1edd06d2e4c186e1e0f0a7385d3c106e1ce7793a7c8363ffe9c0d0f3c823942b9e1ce705a7830dc2e9e1e0f0a73a71d3381b1ce756067b03618269e74d606c539c97268c0d861bb9035681b09370b878207d9fe9e40d8f0785d3c106eb7f4c206c7b3c2aca1f6505728aecccc02179b0fcd8216c14b60a730f39855cc3ee61cf30b0587bcc12e60c8b735a77fd63d261ecf04a987a8ca8b1cff584e7a3fd6169ef7f5f93aadfd777ea0c497dfa8233bcfebce1179f282f1c2c62420cfdfaf83d5a2e9bbf5a487a2fd4119ebaa50fbbacc14199d8bf584baaa3d4182608cf0fbbb3bd4108a1615048a82d143e8a154f04a7a37d42f2e489f7fd2637d62f921e930f678763549eaac29447c9fd6415d616eb0f75857ac14e61e730ab987dcc2be6082b0b2d85e2c2b961f0b042d85dcc6626a459245b8ea042bca09530be2b78e39debccf50ec6b5bd410c2cbe4eb7ac7b3d5192e4f50a7e9fd6415d61eeb0af5829cc2ae61f730af987c2c2ee63313245bb8ce51cca1e4f647abd6946c0217a705ad87aec2b0e0bc96e6c8772399eb1797244fb57a512aa17e53cada2d43c9ebbaf97702693d63d9e514f2ca787c946626c49544baa39954a09a8f5e8e8b79d391eb1ecf75248320c3d22bc95556cb0ce3c1eb1ecf05a78773c2f9e09cf793abb5d42f2e1e196dbaaddd43b1af4b96f3a6ddd63d9e0ccf7dc2b79d4182615457742bf6d51b6a6beeedbac21143c2a09155eba8333df70a60cf358d8336dfb6a16bb05c385d1c158eb4b504176f5d63d9e1d8d7a5cb5653daeb0b31058cbe5d4108a1615048ab834511f237810a7e8336cbe9e9e98fcbaf79d532eaf2f90b67665d62a8a8af90a7eb56d5bf49897585e2857959b4accd8e8bafb9d4108a08e50aa287d3c2f9e09cf05a7b79d6105e9e758439b84d3dceb1f4f573ac5f3c169e98750ee78273d38eaf275553a82c543c2a0b190bcba69d5a46a082ecd3afc695db0a0cced53aec9d50b32f1a55d527c9d62b66c5b4d93ace89c2f2e1e4f1bc090d6419b63601046d82e1cbc52eed0ce3ac59e412f215790f72a8c1511f214fd0bcb8793c2c9e378121aca4444be9e0cdb1b00a086330eb08617fda82cc4163249b71d138793c139e08db1136924ec19b63601383b7fed63d9e1dcf123885e5c139e1e197dda82c543c2a87b50609856cde34a0ccf72f2b6e130f6b875504177eed7fb6a082f0439a2ed412ea5877764a85b3b176b0ccf30679ac6c19b6621b0b5d82e1c2e8e0ac76a5a7f6d63d9e0c130ad9bc694199e60cf7d42a36d619b69954fadac7b3c148ab3c4eadac7454f66e5877066db3e938b6b1ecf0b59826cc2aca1f65057282794576666010bcd87e6c10b60c5b052d829cc3ce6157305b987dcc39e6160b0ad587dac2a361ef304b987bac3d560c8b535a820bbcd6bf935635a69ad6179e)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 5 0x8cec9b6c539c179e09cf0487830dc3ffe15cf66b68739c3f9e247151d6735b616620b190e7382d3c2e9e1fcf51d6859e43cf209790b72823943e9e17cf58b68233ddc1aa34d4f369227b62dbf3c57f36820bc122a0be50662b99b5a3a1fe6df9e2820bc10e6ce54cf36c5d3d80da08450b0a87854122a0be50487830ddccdb1ce7553682f3c97269a6d75d6855e411ad9a6d8fe7891c57b59aa6d85988273c97260bcf05a787d3df8da0b350fe7b0eb43cf2ae74fe36c233de78a1dcf0417823143f9e1ecf61d6879e412f216e504a78593c3c9eb5c5460285b3cd392c86d0bdd82d6c178ecbc4e436fc1b414622d62f836c30053a8a0851052882105ba6a1f28e036eeeb43cf20979048782f3c139e1fff0ae7830dc39ce87ad79e2820bc10e60b4f123887f3dd56987ad846787f3da2e9bbad848782f3d675aebad8fff8245c176e097f0fbfa8eb3675b1fcf061b92e4c39cefdacd1d6c273d875b1e0f0be7bf6b629cebdad8ee782d3d5e5a083752d685d3de78ad1d10fa7820bc3eee1fad7606696b61892174f0f67a3cb5e78a14fd155587bf415d616eb0f75827ac2bd60a730f39855cc16e61f730b0585b2c1056089b0ae587c2c10b60acb0bb988b24576624890fa7820bc10e6df2d6056824b43a5aeaad0598b2e33d55b0993518285b3d3e5a8c0505f285d14118a154f04a7ae555372a0cdb0b138569d495a15e56ffa87c9411a61e4f0fa9a03e42c3a71930b33692b62f921e9304c987b3c14ca17c50fe2824a412a615090519825243ea616f905d1832142cc61f12e056c7b3cb3eef5b5391da7cb3be5b08454f96c5b3c155aec0cd796c20dc2e9e834cc796c30043ffe1ecf0e73baf35fc5a1f810438859c43ce209710e9482ca43ace1fd70fdb829dc2aee1e810ec08265d2a5a1f374ca6bcf14171aedc55fcc82ddc196ed52d05eb87865081a90457200754b6198ae14cca96c2cd5729a0cb76096bb835425af54d06248778410760a3b05ad8576c118e0a270fc39886c9aee09b6d096f6e1416edc12d85d6acd3416edfe2d8f0782f3c972609cf041bb6f3429ceafcd059abcf14105e08730fe7be135f45a0b4f62da7e8b63d9edc2d0f2b82e345f56eb950657858bc3af2cb8d0e7b833143a32750705438276c2a3e0c273baf770b62f2e1ecf05c68beadd72abf994a16b2e35a3a2d82cca16c24bc2d5e1d7965c685bdc198a1d1970aa760b7ff9a1d1935f78ab0413ee0cdb053d85d1c158e15a704ed8299d7f0a1ced6c8a7ff378f2aefcd0a7b875e411edefcd8f67a9c535f9b169d04c9ab135989a16dd05118588c2ea609d75ca685cfd929ab34d0bff76f36125ab34d78a67af3616621ecf716685acc136615b30ab287d9415ca09e515d9998042f361f9b042d8316c14b60a730f39855cc16e61f730e798582c2b561f6b0a8d87bcc12e61eeb0f558322c186e81cd0f07b1c44125a4b9304178539c106e0b4f04e7a9ad3039b4b930f07a5b3413ce1de70f0b82c5c112e169705f382eb5649a) (ReplayFast.packedGroup 0 0x1e0f041b8753d26da1fff0ae785d3da6da235b7caa74db7089a))))))

private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check : (ReplayFast.runProg 8 (ReplayFast.evenMask 8) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = pos 20 ||| neg 32 ||| pos 43 ||| neg 56 ||| neg 77 ||| pos 84 ||| neg 96 ||| neg 103 ||| pos 104 ||| neg 110 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (pos 20 ||| neg 32 ||| pos 43 ||| neg 56 ||| neg 77 ||| pos 84 ||| neg 96 ||| neg 103 ||| pos 104 ||| neg 110) :=
  ReplayFast.finish_target 8 8 (ReplayFast.good4_fromStore2 (Replay.init h0)) pr check

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.pinC 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 4] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [2, 4] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [2, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [4, 8] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [8, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [1, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 8] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [2, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [2, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [8, 32] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))), (sz.lift (by decide) (m.sepC 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 9] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 9] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 3, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 3, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 17, 33] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))), (sz.lift (by decide) (m.sepC 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 10] (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 18] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 18] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 34] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide))), (sz.lift (by decide) (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 3 (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 7, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 7, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [7, 11, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))), ⟨(sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))), (sz.lift (by decide) (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 3 1 [2, 7, 11] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 7, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [2, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [1, 7, 11] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 7, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 1 [1, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [7, 11, 35] (by decide))), (sz.lift (by decide) (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))), (sz.lift (by decide) (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))), (sz.lift (by decide) (m.sepC 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 36] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 36] (by decide))), ⟨(sz.lift (by decide) (m.sepC 5 (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 1, 13] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 21] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 1, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [7, 13, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [7, 13, 37] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 21, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 0 [13, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))), (sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 1, 13] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 21] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 1, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [7, 13, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 13, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 21, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 1 [1, 13, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [1, 21, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 6 (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 14] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 2, 22] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 38] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 14, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [7, 14, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 22, 38] (by decide))), (sz.lift (by decide) (m.upC 6 0 [2, 14, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 0 [14, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))), (sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 2, 14] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 22] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 2, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 1 [7, 14, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [7, 14, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 22, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 1 [2, 14, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [2, 22, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [14, 22, 38] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 7 (by decide))), ⟨(sz.lift (by decide) (m.upC 7 0 [6, 5, 3] (by decide))), (sz.lift (by decide) (m.upC 7 0 [6, 3, 39] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 7 1 [6, 5, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 7 1 [6, 3, 23] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 8 (by decide))), (sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 40] (by decide))), ⟨(sz.lift (by decide) (m.sepC 9 (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 41] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 1, 25] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 0 [13, 25, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 13, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 1, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [13, 1, 25] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 9 1 [1, 25, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))), (sz.lift (by decide) (m.sepC 10 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 26] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 2, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [14, 2, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 2] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 26] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 26, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 1 [14, 2, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [14, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [2, 26, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))), (sz.lift (by decide) (m.sepC 11 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 11 0 [10, 9, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 11 0 [10, 9, 43] (by decide))), (sz.lift (by decide) (m.upC 11 0 [10, 15, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 11 1 [10, 9, 27] (by decide))), (sz.lift (by decide) (m.upC 11 1 [10, 9, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 11 1 [10, 3, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 11 1 [10, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.pinC 12 0 (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [13, 4] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [14, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [8, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide))), (sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [8, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [4, 44] (by decide))), (sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 13 (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 15, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 15, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 5] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 29] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 5, 45] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 29, 45] (by decide))), ⟨(sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 29] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 5, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 29, 45] (by decide))), (sz.lift (by decide) (m.sepC 14 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 0 [15, 12, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [15, 12, 6] (by decide))), (sz.lift (by decide) (m.upC 14 0 [15, 12, 46] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 30] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 46] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 46] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 30, 46] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 6] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 30] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 6, 30] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 6, 46] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [12, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))), (sz.lift (by decide) (m.sepC 15 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 15 0 [14, 11, 31] (by decide))), (sz.lift (by decide) (m.upC 15 0 [14, 7, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 0 [13, 11, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 0 [13, 7, 31] (by decide))), (sz.lift (by decide) (m.upC 15 0 [11, 7, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 15 1 [14, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [13, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 1 [11, 31, 47] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [7, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide))), (sz.lift (by decide) (m.sepC 17 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 0 [21, 25, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [25, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [21, 25, 1] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 17 1 [21, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [25, 1, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [22, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 18 0 [22, 26, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 0 [22, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [26, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [22, 26, 2] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))), ⟨(sz.lift (by decide) (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 0 [20, 29, 5] (by decide))), (sz.lift (by decide) (m.upC 21 0 [20, 29, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 21 0 [20, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 0 [29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.sepC 22 (by decide))), (sz.lift (by decide) (m.upC 22 0 [20, 30, 6] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 22 0 [20, 30, 54] (by decide))), (sz.lift (by decide) (m.upC 22 0 [20, 6, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 22 0 [30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 22 1 [23, 18, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 1 [18, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.sepC 23 (by decide))), (sz.lift (by decide) (m.upC 23 0 [22, 31, 55] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 23 0 [21, 31, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 0 [31, 7, 55] (by decide))), (sz.lift (by decide) (m.upC 23 1 [22, 21, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 23 1 [22, 31, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [21, 31, 7] (by decide))), (sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 25 (by decide))), ⟨(sz.lift (by decide) (m.upC 25 0 [24, 29, 9] (by decide))), (sz.lift (by decide) (m.upC 25 0 [24, 17, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 25 0 [29, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.upC 25 1 [24, 29, 9] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 25 1 [24, 17, 57] (by decide))), (sz.lift (by decide) (m.upC 25 1 [29, 9, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [24, 30, 58] (by decide))), (sz.lift (by decide) (m.upC 26 0 [30, 18, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 26 0 [30, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.upC 26 1 [30, 10, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 26 1 [18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 27 (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 25, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 0 [25, 31, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [31, 11, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 25, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [25, 31, 11] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [31, 11, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [24, 12, 60] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide))), (sz.lift (by decide) (m.sepC 29 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 13] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 21, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))), ⟨(sz.lift (by decide) (m.sepC 30 (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 14, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide))), (sz.lift (by decide) (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [30, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [29, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [29, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 63] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [27, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [23, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [23, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [15, 63] (by decide))), ⟨(sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [30, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 23] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [29, 27] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [27, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide))), ⟨(sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))), (sz.lift (by decide) (m.sepC 32 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [36, 48, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 32 1 [40, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.sepC 33 (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 37, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 1] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 41, 49] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 33 0 [35, 41, 1] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 49, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [37, 41, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 49] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 37, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [35, 41, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 41, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 49, 1] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 33 1 [37, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))), (sz.lift (by decide) (m.sepC 34 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 2] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 50, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 42] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 38, 50] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 42, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 50, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [38, 42, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 1 [38, 42, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [38, 50, 2] (by decide))), (sz.lift (by decide) (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 35 (by decide))), ⟨(sz.lift (by decide) (m.upC 35 0 [34, 33, 3] (by decide))), (sz.lift (by decide) (m.upC 35 0 [33, 39, 3] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 35 0 [39, 43, 51] (by decide))), (sz.lift (by decide) (m.upC 35 0 [39, 43, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 35 0 [39, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 35 1 [34, 33, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))), ⟨(sz.lift (by decide) (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 37 (by decide))), ⟨(sz.lift (by decide) (m.upC 37 0 [36, 33, 45] (by decide))), (sz.lift (by decide) (m.upC 37 0 [36, 33, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 37 0 [36, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 0 [39, 45, 53] (by decide))), (sz.lift (by decide) (m.upC 37 0 [33, 45, 53] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 37 0 [33, 45, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 0 [33, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 1 [36, 45, 53] (by decide))), (sz.lift (by decide) (m.upC 37 1 [36, 45, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 37 1 [33, 45, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))), (sz.lift (by decide) (m.upC 38 0 [36, 34, 46] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 38 0 [36, 34, 54] (by decide))), (sz.lift (by decide) (m.upC 38 0 [36, 54, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 1 [36, 34, 54] (by decide))), (sz.lift (by decide) (m.upC 38 1 [36, 34, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 38 1 [34, 46, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 0 [38, 37, 55] (by decide))), (sz.lift (by decide) (m.upC 39 0 [38, 35, 55] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 39 0 [38, 55, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 0 [37, 35, 55] (by decide))), (sz.lift (by decide) (m.upC 39 0 [37, 55, 7] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 39 0 [35, 55, 7] (by decide))), ⟨(sz.lift (by decide) (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))), (sz.lift (by decide) (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))), (sz.lift (by decide) (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 41 (by decide))), ⟨(sz.lift (by decide) (m.upC 41 0 [43, 45, 9] (by decide))), (sz.lift (by decide) (m.upC 41 0 [43, 33, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 41 0 [43, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 0 [45, 33, 9] (by decide))), (sz.lift (by decide) (m.upC 41 0 [33, 57, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 41 1 [40, 45, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 1 [40, 45, 9] (by decide))), (sz.lift (by decide) (m.upC 41 1 [45, 33, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 41 1 [45, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.upC 42 1 [43, 34, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 42 1 [46, 34, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 1 [46, 58, 10] (by decide))), (sz.lift (by decide) (m.upC 42 1 [34, 58, 10] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 43 (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [41, 35, 59] (by decide))), (sz.lift (by decide) (m.upC 43 0 [41, 35, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [41, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [35, 59, 11] (by decide))), (sz.lift (by decide) (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 43 1 [42, 41, 47] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 47, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [42, 47, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 47, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 59, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 1 [41, 47, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [41, 47, 59] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 47, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [47, 35, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [47, 35, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [47, 59, 11] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))), (sz.lift (by decide) (m.sepC 44 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [40, 60, 12] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 45 (by decide))), ⟨(sz.lift (by decide) (m.upC 45 0 [41, 37, 61] (by decide))), (sz.lift (by decide) (m.upC 45 0 [41, 61, 13] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 45 0 [37, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))), (sz.lift (by decide) (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 41, 37] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 45 1 [47, 41, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [47, 41, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 37, 61] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 45 1 [47, 37, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [47, 61, 13] (by decide))), (sz.lift (by decide) (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 46 (by decide))), ⟨(sz.lift (by decide) (m.upC 46 0 [38, 62, 14] (by decide))), (sz.lift (by decide) (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))), (sz.lift (by decide) (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 46 1 [47, 42, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [47, 42, 62] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 42, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 46 1 [47, 38, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [47, 38, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 62, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 46 1 [38, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 47 1 [46, 45, 43] (by decide))), (sz.lift (by decide) (m.upC 47 1 [46, 43, 15] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 47 1 [45, 43, 63] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.pinC 48 0 (by decide))), ⟨(sz.lift (by decide) (m.pinC 48 1 (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [49, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 56] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [49, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [50, 52] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 56] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [50, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [52, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [52, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [56, 16] (by decide))), ⟨(sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [49, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 32] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [50, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [52, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [52, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [56, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [56, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))), ⟨(sz.lift (by decide) (m.sepC 49 (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 33] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 17] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 57] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 53] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 57] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 57, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 17] (by decide))), ⟨(sz.lift (by decide) (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))), (sz.lift (by decide) (m.sepC 50 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 58] (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 34] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 18] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 34] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide))), ⟨(sz.lift (by decide) (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 34] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 34] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 54, 18] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 34] (by decide))), ⟨(sz.lift (by decide) (m.sepC 51 (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 55, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 59] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 55, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 0 [55, 59, 35] (by decide))), ⟨(sz.lift (by decide) (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 59, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [49, 59, 35] (by decide))), ⟨(sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))), (sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 52 (by decide))), (sz.lift (by decide) (m.upC 52 0 [53, 48, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 52 0 [54, 48, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 0 [48, 60, 36] (by decide))), (sz.lift (by decide) (m.upC 52 0 [48, 60, 20] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 20] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 49, 61] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 21] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 61, 37] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 53 0 [55, 61, 21] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 37, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [49, 37, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [61, 37, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))), ⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))), (sz.lift (by decide) (m.sepC 54 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 38] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 50, 22] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 54 0 [55, 62, 38] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 62, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 54 0 [55, 38, 22] (by decide))), ⟨(sz.lift (by decide) (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))), (sz.lift (by decide) (m.upC 54 1 [50, 62, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 54 1 [50, 62, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 1 [50, 38, 22] (by decide))), (sz.lift (by decide) (m.upC 54 1 [62, 38, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))), ⟨(sz.lift (by decide) (m.sepC 55 (by decide))), (sz.lift (by decide) (m.upC 55 0 [54, 53, 51] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 55 0 [54, 53, 63] (by decide))), (sz.lift (by decide) (m.upC 55 0 [51, 63, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 56 (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 40] (by decide))), (sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 40] (by decide))), (sz.lift (by decide) (m.upC 56 1 [60, 48, 24] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 57 (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 49] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 61, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 49, 41] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 49, 25] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 57 0 [59, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 0 [61, 49, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [61, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [49, 41, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 49, 41] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 41, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.sepC 58 (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 62, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 50, 26] (by decide))), (sz.lift (by decide) (m.upC 58 0 [62, 50, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 50, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [62, 50, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [62, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))), (sz.lift (by decide) (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))), (sz.lift (by decide) (m.sepC 59 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 59 0 [58, 57, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 59 0 [57, 51, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 59 1 [58, 51, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 59 1 [58, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.pinC 60 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pinC 60 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [61, 62] (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 56] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [61, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [62, 56] (by decide))), (sz.lift (by decide) (m.upC 60 0 [62, 52] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 60 0 [56, 52] (by decide))), (sz.lift (by decide) (m.upC 60 0 [56, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [56, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [52, 44] (by decide))), (sz.lift (by decide) (m.upC 60 0 [52, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [61, 62] (by decide))), (sz.lift (by decide) (m.upC 60 1 [56, 52] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [56, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [56, 28] (by decide))), (sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 61 (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 57, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 29] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 53, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 45, 29] (by decide))), (sz.lift (by decide) (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 45] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 57, 29] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 61 1 [60, 53, 45] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 45, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 62 (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 54] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 54, 46] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 54, 30] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 54] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 58, 46] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 62 1 [60, 54, 46] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 46, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))), ⟨(sz.lift (by decide) (m.sepC 63 (by decide))), (sz.lift (by decide) (m.upC 63 0 [62, 55, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 63 0 [61, 55, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 0 [59, 55, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [62, 59, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 63 1 [62, 47, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [61, 59, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [61, 47, 31] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 63 1 [59, 47, 31] (by decide))), (sz.lift (by decide) (m.bitC 0 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 1 (by decide))), (sz.lift (by decide) (m.conC 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 0 0 2 (by decide))), ⟨(sz.lift (by decide) (m.conC 2 (by decide))), (sz.lift (by decide) (m.bitC 0 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.conC 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 4 (by decide))), (sz.lift (by decide) (m.conC 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 1 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 3 0 0 (by decide))), (sz.lift (by decide) (m.bitC 5 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 5 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 6 0 0 (by decide))), (sz.lift (by decide) (m.bitC 6 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 6 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 0 0 (by decide))), (sz.lift (by decide) (m.bitC 7 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 7 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 0 3 (by decide))), (sz.lift (by decide) (m.bitC 7 0 4 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 9 0 0 (by decide))), (sz.lift (by decide) (m.bitC 9 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 10 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 0 (by decide))), (sz.lift (by decide) (m.bitC 11 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 11 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 3 (by decide))), (sz.lift (by decide) (m.bitC 11 0 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 12 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 1 (by decide))), (sz.lift (by decide) (m.bitC 12 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 12 0 3 (by decide))), (sz.lift (by decide) (m.bitC 12 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 13 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 0 1 (by decide))), (sz.lift (by decide) (m.bitC 14 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 14 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 0 0 (by decide))), (sz.lift (by decide) (m.bitC 17 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 18 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 0 1 (by decide))), (sz.lift (by decide) (m.bitC 20 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 20 0 2 (by decide))), (sz.lift (by decide) (m.bitC 20 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 20 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 0 0 (by decide))), (sz.lift (by decide) (m.bitC 21 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 21 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 0 0 (by decide))), (sz.lift (by decide) (m.bitC 22 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 22 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 0 4 (by decide))), (sz.lift (by decide) (m.bitC 24 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 24 0 1 (by decide))), (sz.lift (by decide) (m.bitC 24 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 24 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 0 0 (by decide))), (sz.lift (by decide) (m.bitC 25 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 26 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 0 1 (by decide))), (sz.lift (by decide) (m.bitC 26 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 29 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 29 0 1 (by decide))), (sz.lift (by decide) (m.bitC 30 0 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 31 0 0 (by decide))), (sz.lift (by decide) (m.bitC 31 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 3 (by decide))), (sz.lift (by decide) (m.bitC 33 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 33 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 34 0 0 (by decide))), (sz.lift (by decide) (m.bitC 34 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 34 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 0 (by decide))), (sz.lift (by decide) (m.bitC 35 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 35 0 2 (by decide))), (sz.lift (by decide) (m.bitC 35 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 36 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 0 2 (by decide))), (sz.lift (by decide) (m.bitC 36 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 36 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 0 0 (by decide))), (sz.lift (by decide) (m.bitC 37 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 37 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 0 0 (by decide))), (sz.lift (by decide) (m.bitC 38 0 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 38 0 4 (by decide))), (sz.lift (by decide) (m.bitC 39 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 39 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 39 0 4 (by decide))), (sz.lift (by decide) (m.bitC 40 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 40 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 0 3 (by decide))), (sz.lift (by decide) (m.bitC 41 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 41 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 43 0 0 (by decide))), (sz.lift (by decide) (m.bitC 45 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 45 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 46 0 0 (by decide))), (sz.lift (by decide) (m.bitC 46 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 1 (by decide))), (sz.lift (by decide) (m.bitC 48 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 4 (by decide))), (sz.lift (by decide) (m.bitC 49 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 49 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 50 0 0 (by decide))), (sz.lift (by decide) (m.bitC 51 0 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 53 0 0 (by decide))), (sz.lift (by decide) (m.bitC 53 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 53 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 54 0 0 (by decide))), (sz.lift (by decide) (m.bitC 54 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 54 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 0 0 (by decide))), (sz.lift (by decide) (m.bitC 55 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 55 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 0 3 (by decide))), (sz.lift (by decide) (m.bitC 55 0 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 57 0 0 (by decide))), (sz.lift (by decide) (m.bitC 57 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 58 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 58 0 1 (by decide))), (sz.lift (by decide) (m.bitC 59 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 59 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 2 (by decide))), (sz.lift (by decide) (m.bitC 59 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 59 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 0 (by decide))), (sz.lift (by decide) (m.bitC 60 0 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 60 0 2 (by decide))), (sz.lift (by decide) (m.bitC 60 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 0 0 (by decide))), (sz.lift (by decide) (m.bitC 61 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 62 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 0 1 (by decide))), (sz.lift (by decide) (m.bitC 0 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.conC 6 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 1 (by decide))), (sz.lift (by decide) (m.conC 7 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 0 1 2 (by decide))), (sz.lift (by decide) (m.conC 8 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 3 (by decide))), ⟨(sz.lift (by decide) (m.conC 9 (by decide))), (sz.lift (by decide) (m.bitC 0 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 10 (by decide))), ⟨(sz.lift (by decide) (m.conC 11 (by decide))), (sz.lift (by decide) (m.bitC 1 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 1 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 1 1 3 (by decide))), (sz.lift (by decide) (m.bitC 2 1 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 3 1 0 (by decide))), (sz.lift (by decide) (m.bitC 3 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 3 1 5 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 1 0 (by decide))), (sz.lift (by decide) (m.bitC 5 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 7 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 1 1 (by decide))), (sz.lift (by decide) (m.bitC 7 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 7 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 1 0 (by decide))), (sz.lift (by decide) (m.bitC 9 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 9 1 2 (by decide))), (sz.lift (by decide) (m.bitC 10 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 10 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 1 2 (by decide))), (sz.lift (by decide) (m.bitC 11 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 11 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 2 (by decide))), (sz.lift (by decide) (m.bitC 11 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 11 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 0 (by decide))), (sz.lift (by decide) (m.bitC 12 1 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 12 1 2 (by decide))), (sz.lift (by decide) (m.bitC 12 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 1 0 (by decide))), (sz.lift (by decide) (m.bitC 14 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 14 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 1 0 (by decide))), (sz.lift (by decide) (m.bitC 17 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 18 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 1 1 (by decide))), (sz.lift (by decide) (m.bitC 18 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 20 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 1 1 (by decide))), (sz.lift (by decide) (m.bitC 20 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 21 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 1 1 (by decide))), (sz.lift (by decide) (m.bitC 22 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 22 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 1 4 (by decide))), (sz.lift (by decide) (m.bitC 24 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 24 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 1 3 (by decide))), (sz.lift (by decide) (m.bitC 25 1 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 25 1 1 (by decide))), (sz.lift (by decide) (m.bitC 25 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 25 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 1 0 (by decide))), (sz.lift (by decide) (m.bitC 26 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 26 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 29 1 0 (by decide))), (sz.lift (by decide) (m.bitC 29 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 30 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 0 (by decide))), (sz.lift (by decide) (m.bitC 31 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 31 1 2 (by decide))), (sz.lift (by decide) (m.bitC 31 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 1 0 (by decide))), (sz.lift (by decide) (m.bitC 33 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 34 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 0 (by decide))), (sz.lift (by decide) (m.bitC 35 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 35 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 3 (by decide))), (sz.lift (by decide) (m.bitC 35 1 5 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 36 1 0 (by decide))), (sz.lift (by decide) (m.bitC 36 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 36 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 1 0 (by decide))), (sz.lift (by decide) (m.bitC 37 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 38 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 1 1 (by decide))), (sz.lift (by decide) (m.bitC 38 1 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 40 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 1 2 (by decide))), (sz.lift (by decide) (m.bitC 41 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 42 1 0 (by decide))), (sz.lift (by decide) (m.bitC 42 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 42 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 43 1 0 (by decide))), (sz.lift (by decide) (m.bitC 43 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 45 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 1 1 (by decide))), (sz.lift (by decide) (m.bitC 45 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 47 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 1 1 (by decide))), (sz.lift (by decide) (m.bitC 47 1 2 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 47 1 3 (by decide))), (sz.lift (by decide) (m.bitC 47 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 2 (by decide))), (sz.lift (by decide) (m.bitC 48 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 49 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 51 1 0 (by decide))), (sz.lift (by decide) (m.bitC 51 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 51 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 1 0 (by decide))), (sz.lift (by decide) (m.bitC 53 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 54 1 0 (by decide))), (sz.lift (by decide) (m.bitC 57 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 58 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 58 1 2 (by decide))), (sz.lift (by decide) (m.bitC 59 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 59 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 2 (by decide))), (sz.lift (by decide) (m.bitC 59 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 59 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 0 (by decide))), (sz.lift (by decide) (m.bitC 60 1 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 60 1 2 (by decide))), (sz.lift (by decide) (m.bitC 60 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 1 0 (by decide))), (sz.lift (by decide) (m.bitC 62 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 7 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 7 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 8 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 11 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 11 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 16 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 19 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 19 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 25 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 32 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 37 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 41 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 8 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 7 0 8 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 11 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 16 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 19 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 21 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 7 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 25 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 28 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 7 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 7 0 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 42 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 7 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 7 0 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 7 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 7 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 11 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 11 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 16 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 19 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 19 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 25 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 26 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 32 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 35 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 41 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 42 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 47 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 19 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 28 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 42 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 52 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 19 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 19 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 21 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 22 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 32 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 41 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 42 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 47 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 56 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 22 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 19 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 28 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 32 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 19 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 44 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 19 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 56 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 19 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 22 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 41 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 59 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 42 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 52 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 28 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 42 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 56 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 32 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 44 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 32 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 41 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 44 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 52 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 37 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 41 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 42 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 44 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 56 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 32 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 35 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 52 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 35 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 42 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 37 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 37 0 59 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 41 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 41 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 41 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 41 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 42 0 44 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 42 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 42 0 52 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 42 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 42 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 42 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 44 0 47 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 44 1 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 44 1 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 44 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 56 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 44 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 47 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 47 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 47 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 52 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 52 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 52 1 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 56 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 56 1 59 0 (by decide))), extraU1⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (pos 20 ||| neg 32 ||| pos 43 ||| neg 56 ||| neg 77 ||| pos 84 ||| neg 96 ||| neg 103 ||| pos 104 ||| neg 110)) (b20 : f 20 = false) (b32 : f 32 = true) (b43 : f 43 = false) (b56 : f 56 = true) (b77 : f 77 = true) (b84 : f 84 = false) (b96 : f 96 = true) (b103 : f 103 = true) (b104 : f 104 = false) (b110 : f 110 = true) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [40, 65, 86, 113, 155, 168, 193, 207, 208, 221] := by
    by_contra hno
    have : (pos 20 ||| neg 32 ||| pos 43 ||| neg 56 ||| neg 77 ||| pos 84 ||| neg 96 ||| neg 103 ||| pos 104 ||| neg 110).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 40 : Nat) ||| 2 ^ 65 ||| 2 ^ 86 ||| 2 ^ 113 ||| 2 ^ 155 ||| 2 ^ 168 ||| 2 ^ 193 ||| 2 ^ 207 ||| 2 ^ 208 ||| 2 ^ 221).testBit k = false
      have h40 : (2 ^ 40 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h65 : (2 ^ 65 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h86 : (2 ^ 86 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h113 : (2 ^ 113 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h155 : (2 ^ 155 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h168 : (2 ^ 168 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h193 : (2 ^ 193 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h207 : (2 ^ 207 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h208 : (2 ^ 208 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h221 : (2 ^ 221 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h40, h65, h86, h113, h155, h168, h193, h207, h208, h221]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 40/2=20 by decide, show 40%2=0 by decide] at ek; simp [b20] at ek
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 86/2=43 by decide, show 86%2=0 by decide] at ek; simp [b43] at ek
  · rw [show 113/2=56 by decide, show 113%2=1 by decide] at ek; simp [b56] at ek
  · rw [show 155/2=77 by decide, show 155%2=1 by decide] at ek; simp [b77] at ek
  · rw [show 168/2=84 by decide, show 168%2=0 by decide] at ek; simp [b84] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
  · rw [show 207/2=103 by decide, show 207%2=1 by decide] at ek; simp [b103] at ek
  · rw [show 208/2=104 by decide, show 208%2=0 by decide] at ek; simp [b104] at ek
  · rw [show 221/2=110 by decide, show 221%2=1 by decide] at ek; simp [b110] at ek

end Packed33Bank.L1Data

set_option maxHeartbeats 1500000 in
open Wedge Q7.OrbitH5 CertH5 in
theorem Packed33Bank.L1Proof : Packed33Bank.R2.H2 := by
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
  have b43 : CertH5.Sinz.extAssign p w 43 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (43 : Nat) = CertH5.slot 42 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (42, true, false) (by decide)).mp ⟨i, (coord (q i) 42 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b56 : CertH5.Sinz.extAssign p w 56 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (56 : Nat) = CertH5.slot 55 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (55, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 55 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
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
  have b104 : CertH5.Sinz.extAssign p w 104 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (104 : Nat) = CertH5.slot 39 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (39, false, false) (by decide)).mp ⟨i, (coord (q i) 39 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b110 : CertH5.Sinz.extAssign p w 110 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (110 : Nat) = CertH5.slot 45 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (45, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 45 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  exact Packed33Bank.L1Data.block (CertH5.Sinz.extAssign p w) result b20 b32 b43 b56 b77 b84 b96 b103 b104 b110


namespace Packed33Bank.L2Data
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def s0 : Replay.Store :=
  (leaf 154)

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
  (sz.lift (by decide) (m.pinC 12 1 (by decide)))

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

end Packed33Bank.L2Data

set_option maxHeartbeats 1500000 in
open Wedge Q7.OrbitH5 CertH5 in
theorem Packed33Bank.L2Proof : Packed33Bank.R1.H2 := by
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
  have b77 : CertH5.Sinz.extAssign p w 77 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (77 : Nat) = CertH5.slot 12 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (12, false, false) (by decide)).mp ⟨i, (coord (q i) 12 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  exact Packed33Bank.L2Data.block (CertH5.Sinz.extAssign p w) result b77


namespace Packed33Bank.L3Data
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def s0 : Replay.Store :=
  (leaf 64)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def code : Nat :=
  0x0

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem check : Replay.Compact.run s0 2 code 0 1 == pos 32 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (pos 32) := by
  have hr := Replay.Compact.run_sound f s0 2 code 0 1 h0
  rw [beq_iff_eq.mp check] at hr
  exact hr

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  (sz.lift (by decide) (m.pinC 31 0 (by decide)))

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

end Packed33Bank.L3Data

set_option maxHeartbeats 1500000 in
open Wedge Q7.OrbitH5 CertH5 in
theorem Packed33Bank.L3Proof : Packed33Bank.R0.H2 := by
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
  have b32 : CertH5.Sinz.extAssign p w 32 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (32 : Nat) = CertH5.slot 31 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (31, true, false) (by decide)).mp ⟨i, (coord (q i) 31 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  exact Packed33Bank.L3Data.block (CertH5.Sinz.extAssign p w) result b32


theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.H1 :=
  (Packed33Bank.R0.main (Packed33Bank.R1.main (Packed33Bank.R2.main Packed33Bank.L0Proof Packed33Bank.L1Proof) Packed33Bank.L2Proof) Packed33Bank.L3Proof)
