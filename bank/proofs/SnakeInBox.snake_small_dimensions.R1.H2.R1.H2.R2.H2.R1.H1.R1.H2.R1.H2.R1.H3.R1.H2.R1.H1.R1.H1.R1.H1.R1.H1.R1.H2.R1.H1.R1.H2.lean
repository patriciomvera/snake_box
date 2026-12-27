import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
  (∀ z ∈ ([(11,false,true),(11,true,false),(3,false,true),(35,true,false),(21,true,true),(42,false,true),(7,true,true),(38,false,true)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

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
  (∀ z ∈ ([(11,false,false),(11,true,false),(3,false,true),(35,true,false),(21,true,true),(42,false,true),(7,true,true),(38,false,true)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

theorem main : H1 → H2 → OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H2 := by
  intro A B s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 jall
  by_cases en : ∃ i, q i = (fun h : Fin 6 => (11 : Nat).testBit h.val) ∧ (s i == s 0) = false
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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (.fork (leaf 1275109379) (leaf 2348851203)))) (.fork (.fork (leaf 4496334851) (.fork (leaf 738254851) (leaf 1275125763))) (.fork (leaf 2348867587) (.fork (leaf 4496351235) (leaf 1275158531))))) (.fork (.fork (.fork (leaf 4496384003) (.fork (leaf 2348965891) (leaf 4496449539))) (.fork (leaf 4496580611) (.fork (leaf 638797008801739530532833755139) (leaf 9866092675)))) (.fork (.fork (leaf 13087318147) (.fork (leaf 9329238147) (leaf 9866109059))) (.fork (leaf 13087334531) (.fork (leaf 9866141827) (leaf 10939883651)))))) (.fork (.fork (.fork (.fork (leaf 13087367299) (.fork (leaf 10939949187) (leaf 13087432835))) (.fork (leaf 955748349207967563039883952259) (.fork (leaf 1089541) (leaf 20341569134595)))) (.fork (.fork (leaf 11545744547843) (.fork (leaf 37934023614467) (leaf 20342374440963))) (.fork (leaf 37934560485379) (.fork (leaf 37935634227203) (leaf 37935634358277))))) (.fork (.fork (.fork (leaf 78582687194285503361908741) (.fork (leaf 77524764762243) (leaf 81922811273347))) (.fork (leaf 90718904295555) (.fork (leaf 108311090339971) (leaf 81923079708803)))) (.fork (.fork (leaf 108311895646339) (.fork (leaf 1105927) (leaf 8246941245443))) (.fork (leaf 12644987756547) (.fork (leaf 39033266823171) (leaf 12645390409731))))))) (.fork (.fork (.fork (.fork (.fork (leaf 21441483431939) (leaf 39033669476355)) (.fork (leaf 21442020302851) (.fork (leaf 39034206347267) (leaf 39035280089091)))) (.fork (.fork (leaf 79187223900077411688054791) (.fork (leaf 78624276406403) (leaf 83022322917507))) (.fork (leaf 91818415939715) (.fork (leaf 109410601984131) (leaf 91818818592899))))) (.fork (.fork (.fork (leaf 91819355463811) (.fork (leaf 1122313) (leaf 22541129293831))) (.fork (leaf 22541129293829) (.fork (leaf 79791760605869319544422404) (leaf 110510650499207)))) (.fork (.fork (leaf 92919001325703) (.fork (leaf 110511187370119) (leaf 110512261111943))) (.fork (leaf 110510650499205) (.fork (leaf 92919001325701) (leaf 110511187370117)))))) (.fork (.fork (.fork (.fork (leaf 110512261111941) (.fork (leaf 92919001391241) (leaf 110511187435657))) (.fork (leaf 110512261243017) (.fork (leaf 118482109776547054372307076) (leaf 1138699)))) (.fork (.fork (leaf 14844279480323) (.fork (leaf 14844413698051) (leaf 23641312026627))) (.fork (leaf 85221614641283) (.fork (leaf 85221748859011) (leaf 94018647187587))))) (.fork (.fork (.fork (leaf 111610833232003) (.fork (leaf 1155085) (leaf 15944059559941))) (.fork (leaf 24740152582149) (.fork (leaf 42332338626565) (leaf 24740957921293)))) (.fork (.fork (leaf 42333143965709) (.fork (leaf 42334217707533) (leaf 24740957888517))) (.fork (leaf 42334217674757) (.fork (leaf 42334217805837) (leaf 112710479093893)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 112711552835717) (leaf 112711552966797)) (.fork (leaf 119690002524450360552145028) (.fork (leaf 119691183188128672001376388) (leaf 1171471)))) (.fork (.fork (leaf 17043571204103) (.fork (leaf 25839664226311) (leaf 43431850270727))) (.fork (leaf 25840603766799) (.fork (leaf 43432789811215) (leaf 43433863553039))))) (.fork (.fork (.fork (leaf 81605370723245044522893318) (.fork (leaf 113810124955783) (leaf 113811198828687))) (.fork (leaf 120294539230241169366663302) (.fork (leaf 1187857) (leaf 9346855575561)))) (.fork (.fork (leaf 44531361898509) (.fork (leaf 44531361898505) (leaf 44531361882121))) (.fork (leaf 82208726765350394861289480) (.fork (leaf 82209907429036952849072140) (leaf 82209907429036952849072136)))))) (.fork (.fork (.fork (.fork (leaf 82209907429036952849055752) (.fork (leaf 1204243) (leaf 14844816416771))) (.fork (leaf 45631544647683) (.fork (leaf 85222151577731) (leaf 85222285795459)))) (.fork (.fork (leaf 98416693764227) (.fork (leaf 116008879808643) (leaf 1220629))) (.fork (leaf 46731190509573) (.fork (leaf 46732801187861) (leaf 46732801122309))))) (.fork (.fork (.fork (leaf 83417800140907063963435012) (.fork (leaf 83418980732527781374738436) (leaf 83418980840616371656237074))) (.fork (leaf 83418980840614172431630340) (.fork (leaf 99516339658901) (leaf 117108525703317)))) (.fork (.fork (leaf 99516071190661) (.fork (leaf 117108257235077) (leaf 117110136316053))) (.fork (leaf 117110136348821) (.fork (leaf 1237015) (leaf 30238650327047))))))) (.fork (.fork (.fork (.fork (.fork (leaf 47830836371463) (leaf 47832447049751)) (.fork (leaf 47832446984199) (.fork (leaf 84022336846697872777953286) (leaf 84023517438318590189256710)))) (.fork (.fork (leaf 84023517546408279848181778) (.fork (leaf 84023517546404981246148614) (leaf 100615985504407))) (.fork (leaf 118208171548823) (.fork (leaf 118207768879239) (leaf 118209782161559))))) (.fork (.fork (.fork (leaf 118208171532423) (.fork (leaf 118209782210711) (leaf 84122774184073))) (.fork (leaf 88520954929289) (.fork (leaf 101715094462601) (leaf 119307280507017)))) (.fork (.fork (leaf 88520954912905) (.fork (leaf 101715094446217) (leaf 123318403422882320981606548))) (.fork (leaf 26) (.fork (leaf 154) (leaf 2080612379)))))) (.fork (.fork (.fork (.fork (leaf 2080595987) (.fork (leaf 1812094987) (leaf 3959644179))) (.fork (leaf 6107127827) (.fork (leaf 698225385127853240133640929290) (leaf 10537361555)))) (.fork (.fork (leaf 10537361547) (.fork (leaf 14698127515) (leaf 14698143899))) (.fork (leaf 10403078283) (.fork (leaf 12550627475) (leaf 14698111123))))) (.fork (.fork (.fork (leaf 12550627467) (.fork (leaf 14698111115) (leaf 1015176725534081272640691126410))) (.fork (leaf 1286173) (.fork (leaf 15944730714125) (leaf 51129237069845)))) (.fork (.fork (leaf 33537051025421) (.fork (leaf 51129237069837) (leaf 51131384569883))) (.fork (leaf 85837127663781805736230924) (.fork (leaf 86322065875085) (leaf 124527476834463938610626700))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1302559) (leaf 17044242358287)) (.fork (leaf 34636696870935) (.fork (leaf 52228882915351) (leaf 34636696870927)))) (.fork (.fork (leaf 52228882915343) (.fork (leaf 52231030431771) (leaf 86441664369572614550765582))) (.fork (leaf 88521357615255) (.fork (leaf 105014032031895) (leaf 105014032031887))))) (.fork (.fork (.fork (leaf 122606218076303) (.fork (leaf 122608365592731) (leaf 125132013540254747425161358))) (.fork (leaf 53330676293663) (.fork (leaf 53330676293661) (leaf 53330676293649)))) (.fork (.fork (leaf 106113677910169) (.fork (leaf 106113677893785) (leaf 1335331))) (.fork (leaf 54428308889603) (.fork (leaf 54428443107331) (leaf 54428711542787)))))) (.fork (.fork (.fork (.fork (leaf 124805644050563) (.fork (leaf 124805778268291) (leaf 124806046703747))) (.fork (leaf 124806583574659) (.fork (leaf 1351717) (leaf 29140078370853)))) (.fork (.fork (leaf 24741763391493) (.fork (leaf 55528357437477) (leaf 29139809902597))) (.fork (leaf 55528894308389) (.fork (leaf 55528088969221) (leaf 29140078338053))))) (.fork (.fork (.fork (leaf 55528894341157) (.fork (leaf 88255274414891845003001860) (leaf 125906229502117))) (.fork (leaf 126943852662114104741478532) (.fork (leaf 126945623549545180858433668) (leaf 126945623585573977877397636)))) (.fork (.fork (leaf 1368103) (.fork (leaf 30239724216359) (leaf 25841275035655))) (.fork (leaf 56628003282983) (.fork (leaf 30239321546759) (leaf 56628540153895))))))) (.fork (.fork (.fork (.fork (.fork (leaf 56627600613383) (leaf 88859811120685952352403462)) (.fork (leaf 100617059360903) (.fork (leaf 127005875364007) (leaf 127005875298439)))) (.fork (.fork (leaf 127548389367904913555996806) (.fork (leaf 127550160255335989672951942) (leaf 127550160291364786691915910))) (.fork (leaf 1384489) (.fork (leaf 22542605918217) (leaf 57727112241189))))) (.fork (.fork (.fork (leaf 89462576903014139050622984) (.fork (leaf 89464347826477860678582308) (leaf 89464347826477860678582280))) (.fork (leaf 89464347826477860678565896) (.fork (leaf 128104984289417) (leaf 128154696997159993552978084)))) (.fork (.fork (leaf 90068884532267569981440010) (.fork (leaf 128759233702948603344208010) (leaf 128759233702949702855835786))) (.fork (leaf 1417261) (.fork (leaf 33538124898341) (leaf 24741897609229)))))) (.fork (.fork (.fork (.fork (leaf 59926403964965) (.fork (leaf 33538124898317) (leaf 33538124849165))) (.fork (leaf 59926403915789) (.fork (leaf 90671650296583557193433100) (leaf 90673421238059478307651620)))) (.fork (.fork (leaf 90673421184014633310388236) (.fork (leaf 90673421238059478307651596) (leaf 90673421238059478307602444))) (.fork (leaf 130304812884139) (.fork (leaf 129363770408741611182047396) (leaf 129363770408741611182047372))))) (.fork (.fork (.fork (leaf 129363770408741611181998220) (.fork (leaf 1433647) (leaf 34637770743847))) (.fork (leaf 25841409253391) (.fork (leaf 61026049810471) (leaf 34637770743823)))) (.fork (.fork (leaf 61027123585067) (.fork (leaf 34637770711055) (leaf 61026049777679))) (.fork (leaf 91276186993368266130636814) (.fork (leaf 91277957943850287122169894) (leaf 91277957880799342247591950)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 91277957943850287122169870) (leaf 91277957943850287122137102)) (.fork (leaf 129966536164050399005032590) (.fork (leaf 129968307114532419996565670) (leaf 129968307051481475121987726)))) (.fork (.fork (leaf 129968307114532419996565646) (.fork (leaf 129968307114532419996532878) (leaf 1450033))) (.fork (leaf 35737416605737) (.fork (leaf 35737416605713) (leaf 35737416572945))))) (.fork (.fork (.fork (leaf 132504104607919) (.fork (leaf 132504104607917) (leaf 132504104607913))) (.fork (leaf 132504104607889) (.fork (leaf 92487031319405306755432466) (leaf 92487031319406406267060242)))) (.fork (.fork (leaf 131177380490087439629828242) (.fork (leaf 131177380490088539141456018) (leaf 1482805))) (.fork (leaf 64325524299827) (.fork (leaf 29140480991253) (leaf 64324987412517)))))) (.fork (.fork (.fork (.fork (leaf 33538661720085) (.fork (leaf 64325524299813) (leaf 64324987297813))) (.fork (leaf 93089501971846011145191444) (.fork (leaf 93091568025198314593337380) (leaf 93091568025198314593337364)))) (.fork (.fork (leaf 93091568007182266614972436) (.fork (leaf 93091568025198314593222676) (leaf 103915996995733))) (.fork (leaf 134702859460757) (.fork (leaf 131779851142528144019587220) (leaf 131781917195880447467733156))))) (.fork (.fork (.fork (leaf 131781917195880447467733140) (.fork (leaf 131781917177864399489368212) (leaf 131781917195880447467618452))) (.fork (leaf 1499191) (.fork (leaf 34638307680295) (leaf 65425170161715)))) (.fork (.fork (leaf 65424633258023) (.fork (leaf 65425170161703) (leaf 65424633159703))) (.fork (leaf 93694038668630720082395158) (.fork (leaf 93696104730989123407855654) (leaf 93696104730989123407855638))))))) (.fork (.fork (.fork (.fork (.fork (leaf 93696104703966975552176150) (.fork (leaf 135802505322675) (leaf 135801968320663))) (.fork (leaf 132384387839312852956790934) (.fork (leaf 132386453901671256282251430) (leaf 132386453901671256282251414)))) (.fork (.fork (leaf 132386453901671256282153110) (.fork (leaf 132386453901670706190794902) (leaf 1515577))) (.fork (leaf 35737953558569) (.fork (leaf 66524816023607) (leaf 35737953542185))))) (.fork (.fork (.fork (leaf 66524816023605) (.fork (leaf 66524816023593) (leaf 106115288719541))) (.fork (leaf 106115288719513) (.fork (leaf 136902151184567) (leaf 106115288703129)))) (.fork (.fork (leaf 136902151184565) (.fork (leaf 106115288604825) (leaf 136902151184553))) (.fork (leaf 136902151184537) (.fork (leaf 1531963) (leaf 67624059232283)))))) (.fork (.fork (.fork (.fork (leaf 67624193450011) (.fork (leaf 67623924883483) (leaf 138001394393243))) (.fork (leaf 138001528610971) (.fork (leaf 138001260109979) (leaf 138001260044443)))) (.fork (.fork (leaf 1548349) (.fork (leaf 35738221977645) (leaf 35738221977629))) (.fork (leaf 68723839311925) (.fork (leaf 35738221912093) (leaf 68723839311917))))) (.fork (.fork (.fork (leaf 68723839311901) (.fork (leaf 106115557138605) (leaf 106115557138589))) (.fork (leaf 139101174472885) (.fork (leaf 106115557073053) (leaf 139101174472877)))) (.fork (.fork (leaf 139101174472861) (.fork (leaf 134200063987519584241811612) (leaf 1564735))) (.fork (leaf 35738356211759) (.fork (leaf 35738356211743) (leaf 69823350956087)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 35738356146207) (leaf 69823350956079)) (.fork (leaf 69823350956063) (.fork (leaf 96114251522628260181950494) (leaf 106115691372719)))) (.fork (.fork (leaf 106115691372703) (.fork (leaf 140200686117047) (leaf 106115691307167))) (.fork (leaf 140200686117039) (.fork (leaf 140200686117023) (leaf 134804600693310393056346270))))) (.fork (.fork (.fork (leaf 64) (.fork (leaf 192) (leaf 4362592317))) (.fork (leaf 4362592313) (.fork (leaf 8657575999) (leaf 4362575929)))) (.fork (.fork (leaf 4362575921) (.fork (leaf 8657575997) (leaf 4362543153))) (.fork (leaf 4362543137) (.fork (leaf 8657575993) (leaf 8657575985)))))) (.fork (.fork (.fork (.fork (leaf 8657575969) (.fork (leaf 792320313167227029817276104736) (leaf 12953575613))) (.fork (leaf 12953575609) (.fork (leaf 12953575601) (leaf 12953575585)))) (.fork (.fork (leaf 17248559295) (.fork (leaf 12953559225) (leaf 12953559217))) (.fork (leaf 12953559201) (.fork (leaf 17248559293) (leaf 12953526449))))) (.fork (.fork (.fork (leaf 17248559289) (.fork (leaf 12953460897) (leaf 17248559281))) (.fork (leaf 17248559265) (.fork (leaf 1109271653573455062324326301856) (leaf 1597507)))) (.fork (.fork (leaf 54430456635395) (.fork (leaf 54430590853123) (leaf 54430859288579))) (.fork (leaf 54431396159491) (.fork (leaf 124807791796355) (leaf 124807926014083))))))) (.fork (.fork (.fork (.fork (.fork (leaf 124808194449539) (leaf 124808731320451)) (.fork (leaf 55530505150469) (.fork (leaf 97926681115943860034904130) (leaf 97926090784102505085681668)))) (.fork (.fork (leaf 97926681079912863791333380) (.fork (leaf 97926681115941660810297348) (leaf 117111747322053))) (.fork (leaf 125907840344261) (.fork (leaf 125908377215173) (leaf 125908377247941))))) (.fork (.fork (.fork (leaf 136617030286623793684693124) (.fork (leaf 56630151012359) (leaf 56630687883271))) (.fork (leaf 98531217821735768226848834) (.fork (leaf 98530627489893313900199942) (leaf 98531217785703672605851654)))) (.fork (.fork (leaf 98531217821732469624815622) (.fork (leaf 118211393167559) (leaf 127007486189767))) (.fork (leaf 127008023060679) (.fork (leaf 127008023109831) (leaf 118211393151111)))))) (.fork (.fork (.fork (.fork (leaf 127007486173319) (.fork (leaf 110514274869385) (leaf 114912455614601))) (.fork (leaf 128106595147913) (.fork (leaf 128106595131529) (leaf 128107132035209)))) (.fork (.fork (leaf 137826103698209809360273604) (.fork (leaf 99740291233317385788735498) (leaf 138430640403998419151503498))) (.fork (leaf 1679437) (.fork (leaf 59929625469003) (leaf 51132458688525))))) (.fork (.fork (.fork (leaf 59928820162629) (.fork (leaf 59929625468997) (leaf 100344827939109294114947140))) (.fork (leaf 100344237589254090412032012) (.fork (leaf 100344827885064449117683724) (leaf 100344827939109294114947084)))) (.fork (.fork (leaf 100344827939109294114897932) (.fork (leaf 130305886871749) (leaf 130306960629963))) (.fork (leaf 130305886871693) (.fork (leaf 130306155323589) (leaf 130306960662733)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 139035177109791426989342916) (leaf 139034586759936223286427788)) (.fork (leaf 139035177055746581992079500) (.fork (leaf 139035177109791426989342860) (leaf 139035177109791426989293708)))) (.fork (.fork (leaf 1695823) (.fork (leaf 52232104534087) (leaf 61029271330891))) (.fork (leaf 52232104534031) (.fork (leaf 52232104501263) (leaf 61028197523471))))) (.fork (.fork (.fork (leaf 61029271330831) (.fork (leaf 100949364644900102929465414) (leaf 100948774286038799349235726))) (.fork (leaf 100949364644900102929465358) (.fork (leaf 100949364644900102929432590) (leaf 122609573945487)))) (.fork (.fork (leaf 131405532717255) (.fork (leaf 131406606491851) (leaf 131405532717199))) (.fork (leaf 139639713815582235803861190) (.fork (leaf 139639123456720932223631502) (leaf 139639713752531290929283214)))))) (.fork (.fork (.fork (.fork (leaf 139639713815582235803861134) (.fork (leaf 139639713815582235803828366) (leaf 1712209))) (.fork (leaf 53331750412365) (.fork (leaf 53331750412305) (leaf 53331750395921)))) (.fork (.fork (leaf 114912858317001) (.fork (leaf 132505178595533) (leaf 132505178595529))) (.fork (leaf 132505178579145) (.fork (leaf 132505178579089) (leaf 102158438020455122562727954))))) (.fork (.fork (.fork (leaf 102158438020456222074355730) (.fork (leaf 140848787191137255437123730) (leaf 1744981))) (.fork (leaf 64327672045651) (.fork (leaf 51132995624981) (leaf 64327403610181)))) (.fork (.fork (leaf 48933972254741) (.fork (leaf 64327403610133) (leaf 102762974726248130400632900))) (.fork (leaf 102762089264516544363790356) (.fork (leaf 102762974726248130400632852) (leaf 102762974708232082422267924))))))) (.fork (.fork (.fork (.fork (.fork (leaf 102762974726248130400518164) (leaf 141453323896930263275028676)) (.fork (leaf 141452438435198677238186132) (.fork (leaf 141453323896930263275028628) (leaf 141453323878914215296663700)))) (.fork (.fork (leaf 141453323896930263274913940) (.fork (leaf 1761367) (leaf 65426915254295))) (.fork (leaf 65427317907539) (.fork (leaf 103367511432038939215151174) (leaf 103366625961301253300994070))))) (.fork (.fork (.fork (leaf 103367511405016791359471638) (.fork (leaf 103367511432038939215052822) (leaf 135804653084887))) (.fork (leaf 135804250415303) (.fork (leaf 118211661586583) (leaf 142057860602721072089546950)))) (.fork (.fork (leaf 142056975131983386175389846) (.fork (leaf 142057860602721072089546902) (leaf 142057860575698924233867414))) (.fork (leaf 142057860602721072089448598) (.fork (leaf 1777753) (leaf 53332287348821)))))) (.fork (.fork (.fork (.fork (leaf 66526963769431) (.fork (leaf 66526963769429) (leaf 103972048106303450790821912))) (.fork (leaf 119311441764553) (.fork (leaf 136903762043093) (leaf 119311441764505)))) (.fork (.fork (leaf 136903762043081) (.fork (leaf 119311441666201) (leaf 136903762043033))) (.fork (leaf 136903762026697) (.fork (leaf 119311307448473) (leaf 136903762026649))))) (.fork (.fork (.fork (leaf 136903761928345) (.fork (leaf 1794139) (leaf 67626206978075))) (.fork (leaf 67626341195803) (.fork (leaf 138003542139035) (leaf 138003676356763)))) (.fork (.fork (leaf 138003407855771) (.fork (leaf 138003407790235) (leaf 1810525))) (.fork (leaf 53332555767885) (.fork (leaf 68725987057749) (leaf 53332555767837))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 68725987057741) (leaf 53332555702301)) (.fork (leaf 68725987057693) (.fork (leaf 105181121517887267174711324) (leaf 139103053717709)))) (.fork (.fork (leaf 121510330736797) (.fork (leaf 139103053717661) (leaf 139103053652125))) (.fork (leaf 143871470702081848601378972) (.fork (leaf 143871470702081848601313436) (leaf 1826911))))) (.fork (.fork (.fork (leaf 53332690001999) (.fork (leaf 69825498701911) (leaf 53332690001951))) (.fork (leaf 69825498701903) (.fork (leaf 53332689936415) (leaf 69825498701855)))) (.fork (.fork (leaf 105785658223678075989245982) (.fork (leaf 140202699579599) (leaf 122609976598687))) (.fork (leaf 140202699579551) (.fork (leaf 140202699514015) (leaf 1843297)))))) (.fork (.fork (.fork (.fork (leaf 53332690051161) (.fork (leaf 53332690051153) (leaf 53332690018385))) (.fork (leaf 53332555800657) (.fork (leaf 70925010280529) (leaf 106389051217826615441096736)))) (.fork (.fork (leaf 106390194929471084095537184) (.fork (leaf 106390194929471084095471648) (leaf 106390194929471083827036192))) (.fork (leaf 106390194929469984315408416) (.fork (leaf 98) (leaf 226))))) (.fork (.fork (.fork (leaf 6913040483) (.fork (leaf 7718346851) (leaf 6778806339))) (.fork (leaf 6778806307) (.fork (leaf 7181492323) (leaf 7718363235)))) (.fork (.fork (leaf 6913024067) (.fork (leaf 6913024035) (leaf 7718396003))) (.fork (leaf 7181459523) (.fork (leaf 7718330435) (leaf 7718330403))))))) (.fork (.fork (.fork (.fork (.fork (leaf 876496006111077417330701516834) (leaf 15504023779)) (.fork (leaf 15772459235) (.fork (leaf 16309330147) (leaf 15369789635)))) (.fork (.fork (leaf 15369789603) (.fork (leaf 16309346531) (leaf 15504007363))) (.fork (leaf 15772442819) (.fork (leaf 15772442787) (leaf 16309313731))))) (.fork (.fork (.fork (leaf 16309313699) (.fork (leaf 15235309731) (leaf 1193447346517305449837751713954))) (.fork (leaf 1876069) (.fork (leaf 59930430972003) (leaf 64328477483107)))) (.fork (.fork (leaf 57731139264581) (.fork (leaf 57731139264549) (leaf 59930162520133))) (.fork (leaf 59930162520101) (.fork (leaf 64328209031237) (leaf 64328209031205)))))) (.fork (.fork (.fork (.fork (leaf 55531981545509) (.fork (leaf 107598678076773038304034852) (leaf 128108474425509))) (.fork (leaf 134706081079523) (.fork (leaf 130307497681093) (leaf 134705544192165)))) (.fork (.fork (leaf 146289027247455171178430628) (.fork (leaf 1892455) (leaf 61029942616163))) (.fork (leaf 65427989127267) (.fork (leaf 57731273482311) (leaf 57731273482279))))) (.fork (.fork (.fork (leaf 65428391780451) (.fork (leaf 61029808365639) (leaf 61029808365607))) (.fork (leaf 65427854876743) (.fork (leaf 65427854876711) (leaf 56631493189671)))) (.fork (.fork (leaf 65427854647335) (.fork (leaf 108203214782563847118569510) (leaf 131407277777123))) (.fork (leaf 135805324288227) (.fork (leaf 128108608643239) (leaf 135805726941411)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 131407143526599) (leaf 146893563953245979992965286)) (.fork (leaf 1908841) (.fork (leaf 66527500754985) (leaf 66527500738601)))) (.fork (.fork (leaf 108807751488355205487820872) (.fork (leaf 136905372803303) (leaf 132506789404873))) (.fork (leaf 132506789404841) (.fork (leaf 136904835915977) (leaf 128108608430249))))) (.fork (.fork (.fork (leaf 136905372803301) (.fork (leaf 132506789388489) (leaf 132506789388457))) (.fork (leaf 136904835899593) (.fork (leaf 128108474212521) (leaf 136905372803273)))) (.fork (.fork (leaf 136905372803241) (.fork (leaf 132506789159081) (leaf 136904835670185))) (.fork (leaf 147498100627510491568734376) (.fork (leaf 1925227) (leaf 67627280851043)))))) (.fork (.fork (.fork (.fork (leaf 67627415068771) (.fork (leaf 67627146567755) (leaf 67627146567723))) (.fork (leaf 138004616012003) (.fork (leaf 138004750229731) (leaf 138004481728715)))) (.fork (.fork (leaf 138004481728683) (.fork (leaf 1941613) (leaf 68726792429645))) (.fork (leaf 68726792429613) (.fork (leaf 59930162339885) (leaf 68726792233005))))) (.fork (.fork (.fork (leaf 110016824881924623630630988) (.fork (leaf 139104396091621) (leaf 132507057823949))) (.fork (leaf 132507057823917) (.fork (leaf 139104396091597) (leaf 139104396091565)))) (.fork (.fork (leaf 132507057627309) (.fork (leaf 148707174039094307952623788) (leaf 1957999))) (.fork (leaf 69826438291535) (.fork (leaf 69826438291503) (leaf 69826438094895))))))) (.fork (.fork (.fork (.fork (.fork (leaf 110621361578709332567834702) (.fork (leaf 110620845065368920025317422) (leaf 140203907735783))) (.fork (leaf 132507192058063) (.fork (leaf 132507192058031) (leaf 140203907735759)))) (.fork (.fork (leaf 140203907735727) (.fork (leaf 132507191861423) (leaf 140203773255855))) (.fork (leaf 132507192107241) (.fork (leaf 141303419363565) (leaf 132507192107185))))) (.fork (.fork (.fork (leaf 132507191877809) (.fork (leaf 132507057856689) (leaf 132506789224625))) (.fork (leaf 149916247450678124873580752) (.fork (leaf 149916247450678124873580720) (leaf 149915694034844014924660912)))) (.fork (.fork (leaf 149916247450678124873384112) (.fork (leaf 149916247450678124604948656) (leaf 149916247450677025093320880))) (.fork (leaf 1990771) (.fork (leaf 67627817787491) (leaf 67627952005219)))))) (.fork (.fork (.fork (.fork (leaf 67627683438675) (.fork (leaf 67627683438643) (leaf 138005152948451))) (.fork (leaf 138005287166179) (.fork (leaf 138005018599635) (leaf 138005018599603)))) (.fork (.fork (leaf 2007157) (.fork (leaf 68727597867109) (leaf 68727597867093))) (.fork (leaf 68727597867061) (.fork (leaf 66528306045013) (leaf 66528306044981))))) (.fork (.fork (.fork (leaf 66528305913909) (.fork (leaf 68727329169461) (leaf 64328208916533))) (.fork (leaf 112434676543674628493180980) (.fork (leaf 139104933028069) (leaf 139104933028053)))) (.fork (.fork (leaf 139104933028021) (.fork (leaf 136905641205973) (leaf 136905641205941))) (.fork (leaf 136905641074869) (.fork (leaf 139104664461525) (leaf 139104664461493))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 139104664330421) (leaf 134705544077493)) (.fork (leaf 151125025727869210456785108) (.fork (leaf 151125025727869210456785076) (leaf 151125025714356761367576756)))) (.fork (.fork (leaf 2023543) (.fork (leaf 69827109511271) (leaf 69827109511255))) (.fork (leaf 69827109511223) (.fork (leaf 66528440279127) (leaf 66528440279095))))) (.fork (.fork (.fork (leaf 69826975031351) (.fork (leaf 65427854778423) (leaf 113039213253971786519593014))) (.fork (leaf 113039213253971786519461942) (.fork (leaf 113039213249465437307715638) (leaf 140204444672231)))) (.fork (.fork (leaf 140204444672215) (.fork (leaf 140204444672183) (leaf 136905775440087))) (.fork (leaf 136905775440055) (.fork (leaf 136905775308983) (leaf 140204310323415)))))) (.fork (.fork (.fork (.fork (leaf 140204310323383) (.fork (leaf 140204310192311) (leaf 135805189939383))) (.fork (leaf 151729562424653919393988790) (.fork (leaf 2039929) (leaf 66528440393833)))) (.fork (.fork (leaf 66528440393817) (.fork (leaf 66528440295513) (leaf 66528306077785))) (.fork (leaf 113643749955258445950943288) (.fork (leaf 113643749955258445950812216) (leaf 113643749955258445145505848))))) (.fork (.fork (.fork (leaf 113643749955257345633878072) (.fork (leaf 152334099125940578825339096) (leaf 152334099125940578825339064))) (.fork (leaf 152334099125940578825207992) (.fork (leaf 152334099125940578019901624) (leaf 152334099125939478508273848)))) (.fork (.fork (leaf 122) (.fork (leaf 250) (leaf 8523849851))) (.fork (leaf 8389615731) (.fork (leaf 8523833459) (leaf 8523833451))))))) (.fork (.fork (.fork (.fork (.fork (leaf 8523833403) (leaf 8255332459)) (.fork (leaf 8255332443) (.fork (leaf 8255332411) (leaf 935920755438411884356153589818)))) (.fork (.fork (leaf 16980599027) (.fork (leaf 16980599003) (leaf 16980598971))) (.fork (leaf 17114816731) (.fork (leaf 16846315739) (leaf 16846315707))))) (.fork (.fork (.fork (leaf 16846250203) (.fork (leaf 16846250171) (leaf 16846119099))) (.fork (leaf 1252872095844639916863203786938) (.fork (leaf 2072701) (leaf 68727732084845)))) (.fork (.fork (leaf 68727732084829) (.fork (leaf 68727732084797) (leaf 68727732019293))) (.fork (leaf 68727732019261) (.fork (leaf 68727731888189) (leaf 114852675792886373586534460)))))) (.fork (.fork (.fork (.fork (leaf 139105067245805) (.fork (leaf 139105067245789) (leaf 139105067245757))) (.fork (leaf 139105067180253) (.fork (leaf 139105067180221) (leaf 153543024963568506460930236)))) (.fork (.fork (leaf 2089087) (.fork (leaf 69827243729007) (leaf 69827243728991))) (.fork (leaf 69827243728959) (.fork (leaf 69827243663423) (leaf 69827243532351))))) (.fork (.fork (.fork (leaf 115457138711701987074490430) (.fork (leaf 140204578889967) (leaf 140204578889951))) (.fork (leaf 140204578889919) (.fork (leaf 140204578824415) (leaf 140204578824383)))) (.fork (.fork (leaf 140204578693311) (.fork (leaf 154147487882384119948886206) (leaf 2105473))) (.fork (leaf 70927023611969) (.fork (leaf 70926889394241) (leaf 70926620958785)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 141304358969537) (leaf 141304358904001)) (.fork (leaf 141304224751809) (.fork (leaf 141304224686273) (leaf 141303956250817)))) (.fork (.fork (leaf 4210947) (.fork (leaf 4235779) (leaf 4243715))) (.fork (leaf 4268551) (.fork (leaf 4276483) (leaf 4301323))))) (.fork (.fork (.fork (leaf 4309251) (.fork (leaf 4334095) (leaf 4342019))) (.fork (leaf 4366867) (.fork (leaf 4227333) (leaf 4243717)))) (.fork (.fork (leaf 4276485) (.fork (leaf 4210951) (leaf 4260103))) (.fork (leaf 4227337) (.fork (leaf 4276489) (leaf 4210959)))))) (.fork (.fork (.fork (.fork (leaf 4260111) (.fork (leaf 4227345) (leaf 4260113))) (.fork (leaf 4292881) (.fork (leaf 4309265) (leaf 4227349)))) (.fork (.fork (leaf 4243733) (.fork (leaf 4276501) (leaf 4210967))) (.fork (leaf 4260119) (.fork (leaf 4210971) (leaf 4243739))))) (.fork (.fork (.fork (leaf 4292891) (.fork (leaf 4342043) (leaf 4227357))) (.fork (leaf 4243741) (.fork (leaf 4292893) (leaf 4325661)))) (.fork (.fork (leaf 4342045) (.fork (leaf 4210975) (leaf 4260127))) (.fork (leaf 4292895) (.fork (leaf 4243749) (leaf 4210983))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4260135) (leaf 4227369)) (.fork (leaf 4260137) (.fork (leaf 4276521) (leaf 4309289)))) (.fork (.fork (leaf 4210987) (.fork (leaf 4292907) (leaf 4309291))) (.fork (leaf 4227373) (.fork (leaf 4243757) (leaf 4292909))))) (.fork (.fork (.fork (leaf 4358445) (.fork (leaf 4210991) (leaf 4260143))) (.fork (leaf 4292911) (.fork (leaf 4309295) (leaf 4210995)))) (.fork (.fork (leaf 4243763) (.fork (leaf 4276531) (leaf 4325683))) (.fork (leaf 4227381) (.fork (leaf 4243765) (leaf 4276533)))))) (.fork (.fork (.fork (.fork (leaf 4210999) (.fork (leaf 4260151) (leaf 4211007))) (.fork (leaf 4260159) (.fork (leaf 4292927) (leaf 4227393)))) (.fork (.fork (leaf 4260161) (.fork (leaf 4292929) (leaf 4325697))) (.fork (leaf 4358465) (.fork (leaf 4227397) (leaf 4243781))))) (.fork (.fork (.fork (leaf 4276549) (.fork (leaf 4211015) (leaf 4260167))) (.fork (leaf 4211019) (.fork (leaf 4292939) (leaf 4227405)))) (.fork (.fork (leaf 4243789) (.fork (leaf 4309325) (leaf 4342093))) (.fork (leaf 4211023) (.fork (leaf 4260175) (leaf 4211027))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4325715) (leaf 4227413)) (.fork (leaf 4243797) (.fork (leaf 4276565) (leaf 4211031)))) (.fork (.fork (leaf 4260183) (.fork (leaf 4276567) (leaf 4227417))) (.fork (leaf 4276569) (.fork (leaf 4227421) (leaf 4243805))))) (.fork (.fork (.fork (leaf 4292957) (.fork (leaf 4211039) (leaf 4260191))) (.fork (leaf 4227425) (.fork (leaf 4260193) (leaf 4292961)))) (.fork (.fork (leaf 4325729) (.fork (leaf 4342113) (leaf 4211043))) (.fork (leaf 4243811) (.fork (leaf 4276579) (leaf 4309347)))))) (.fork (.fork (.fork (.fork (leaf 4358499) (.fork (leaf 4243813) (leaf 4260199))) (.fork (leaf 4227433) (.fork (leaf 4227437) (leaf 4243821)))) (.fork (.fork (leaf 4292973) (.fork (leaf 4211055) (leaf 4292975))) (.fork (leaf 4227445) (.fork (leaf 4243829) (leaf 4276597))))) (.fork (.fork (.fork (leaf 4211063) (.fork (leaf 4260215) (leaf 4227449))) (.fork (leaf 4260217) (.fork (leaf 4276601) (leaf 4325753)))) (.fork (.fork (leaf 4211067) (.fork (leaf 4243835) (leaf 4292987))) (.fork (leaf 4325755) (.fork (leaf 4358523) (leaf 4227453))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4243837) (leaf 4292989)) (.fork (leaf 4325757) (.fork (leaf 4358525) (leaf 4211071)))) (.fork (.fork (leaf 4260223) (.fork (leaf 4292991) (leaf 4325759))) (.fork (leaf 4407683) (.fork (leaf 4432411) (leaf 4440451))))) (.fork (.fork (.fork (leaf 4465183) (.fork (leaf 4473219) (leaf 4497955))) (.fork (leaf 4505987) (.fork (leaf 4530727) (leaf 4538755)))) (.fork (.fork (leaf 4563499) (.fork (leaf 4424073) (leaf 4505993))) (.fork (leaf 4424077) (.fork (leaf 4440461) (leaf 4456847)))))) (.fork (.fork (.fork (.fork (leaf 4424089) (.fork (leaf 4456857) (leaf 4473241))) (.fork (leaf 4522393) (.fork (leaf 4538777) (leaf 4407707)))) (.fork (.fork (leaf 4440475) (.fork (leaf 4489627) (leaf 4522395))) (.fork (leaf 4538779) (.fork (leaf 4424093) (leaf 4440477))))) (.fork (.fork (.fork (leaf 4407711) (.fork (leaf 4456863) (leaf 4424101))) (.fork (leaf 4440485) (.fork (leaf 4407719) (leaf 4456871)))) (.fork (.fork (leaf 4424105) (.fork (leaf 4456873) (leaf 4473257))) (.fork (leaf 4506025) (.fork (leaf 4407723) (leaf 4489643)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4506027) (leaf 4424109)) (.fork (leaf 4440493) (.fork (leaf 4407727) (leaf 4456879)))) (.fork (.fork (leaf 4407731) (.fork (leaf 4473267) (leaf 4522419))) (.fork (leaf 4424117) (.fork (leaf 4440501) (leaf 4473269))))) (.fork (.fork (.fork (leaf 4407735) (.fork (leaf 4456887) (leaf 4424125))) (.fork (leaf 4407743) (.fork (leaf 4456895) (leaf 4424129)))) (.fork (.fork (leaf 4456897) (.fork (leaf 4489665) (leaf 4522433))) (.fork (leaf 4440517) (.fork (leaf 4424137) (leaf 4456905)))))) (.fork (.fork (.fork (.fork (leaf 4473289) (.fork (leaf 4506057) (leaf 4489675))) (.fork (leaf 4424141) (.fork (leaf 4440525) (leaf 4407759)))) (.fork (.fork (leaf 4456911) (.fork (leaf 4506063) (leaf 4407763))) (.fork (leaf 4522451) (.fork (leaf 4424149) (leaf 4440533))))) (.fork (.fork (.fork (leaf 4473301) (.fork (leaf 4407767) (leaf 4456919))) (.fork (leaf 4473303) (.fork (leaf 4424157) (leaf 4440541)))) (.fork (.fork (leaf 4407779) (.fork (leaf 4440547) (leaf 4473315))) (.fork (leaf 4506083) (.fork (leaf 4555235) (leaf 4424165))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4440549) (.fork (leaf 4407783) (leaf 4456935))) (.fork (leaf 4424169) (.fork (leaf 4424173) (leaf 4440557)))) (.fork (.fork (leaf 4424177) (.fork (leaf 4456945) (leaf 4489713))) (.fork (leaf 4506097) (.fork (leaf 4424181) (leaf 4440565))))) (.fork (.fork (.fork (leaf 4456951) (.fork (leaf 4424185) (leaf 4456953))) (.fork (leaf 4473337) (.fork (leaf 4522489) (leaf 4555257)))) (.fork (.fork (leaf 4407803) (.fork (leaf 4440571) (leaf 4489723))) (.fork (leaf 4522491) (.fork (leaf 4555259) (leaf 4424189)))))) (.fork (.fork (.fork (.fork (leaf 4440573) (.fork (leaf 4489725) (leaf 4407807))) (.fork (leaf 4456959) (.fork (leaf 4489727) (leaf 4522495)))) (.fork (.fork (leaf 1204235) (.fork (leaf 1138707) (leaf 286731))) (.fork (leaf 1335307) (.fork (leaf 1138723) (leaf 1335435))))) (.fork (.fork (.fork (leaf 11274616843) (.fork (leaf 11275427880) (leaf 11677319179))) (.fork (leaf 11678081070) (.fork (leaf 12080734260) (leaf 12214951990)))) (.fork (.fork (leaf 483339) (.fork (leaf 1531915) (leaf 1138747))) (.fork (leaf 1532043) (.fork (leaf 548875) (leaf 1597451)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1138755) (leaf 1597579)) (.fork (leaf 13422362635) (.fork (leaf 13422911560) (leaf 13690830859)))) (.fork (.fork (leaf 13691347020) (.fork (leaf 14227767307) (leaf 14228217940))) (.fork (leaf 745483) (.fork (leaf 1794059) (leaf 1138779))))) (.fork (.fork (.fork (leaf 1794187) (.fork (leaf 876555) (leaf 1925131))) (.fork (leaf 1138795) (.fork (leaf 1925259) (leaf 16107044875)))) (.fork (.fork (leaf 16107266160) (.fork (leaf 942091) (leaf 1990667))) (.fork (leaf 1138803) (.fork (leaf 1990795) (leaf 16643981323)))))) (.fork (.fork (.fork (.fork (leaf 16644137080) (.fork (leaf 286739) (leaf 1335315))) (.fork (leaf 1204259) (.fork (leaf 1335443) (leaf 11274616851)))) (.fork (.fork (leaf 11275493416) (.fork (leaf 11677319187) (leaf 11678146606))) (.fork (leaf 12080021523) (.fork (leaf 12080799796) (leaf 12214255635))))) (.fork (.fork (.fork (leaf 12215017526) (.fork (leaf 483347) (leaf 1531923))) (.fork (leaf 1204283) (.fork (leaf 1532051) (leaf 548883)))) (.fork (.fork (leaf 1597459) (.fork (leaf 1204291) (leaf 1597587))) (.fork (leaf 13422362643) (.fork (leaf 13422977096) (leaf 13690830867))))))) (.fork (.fork (.fork (.fork (.fork (leaf 13691412556) (leaf 14227767315)) (.fork (leaf 14228283476) (.fork (leaf 745491) (leaf 1794067)))) (.fork (.fork (leaf 1204315) (.fork (leaf 1794195) (leaf 876563))) (.fork (leaf 1925139) (.fork (leaf 1204331) (leaf 1925267))))) (.fork (.fork (.fork (leaf 16107044883) (.fork (leaf 16107331696) (leaf 942099))) (.fork (leaf 1990675) (.fork (leaf 1204339) (leaf 1990803)))) (.fork (.fork (leaf 16643981331) (.fork (leaf 16644202616) (leaf 11274616867))) (.fork (leaf 11275624488) (.fork (leaf 11677319203) (leaf 11678277678)))))) (.fork (.fork (.fork (.fork (leaf 12080930868) (.fork (leaf 12215148598) (leaf 483363))) (.fork (leaf 1531939) (.fork (leaf 1335355) (leaf 1532067)))) (.fork (.fork (leaf 1597475) (.fork (leaf 1335363) (leaf 13422362659))) (.fork (leaf 13423108168) (.fork (leaf 13690830883) (leaf 13691543628))))) (.fork (.fork (.fork (leaf 14227767331) (.fork (leaf 14228414548) (leaf 745507))) (.fork (leaf 1794083) (.fork (leaf 1335387) (leaf 1794211)))) (.fork (.fork (leaf 876579) (.fork (leaf 1925155) (leaf 1335403))) (.fork (leaf 1925283) (.fork (leaf 16107044899) (leaf 16107462768)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 942115) (leaf 1990691)) (.fork (leaf 1335411) (.fork (leaf 1990819) (leaf 16643981347)))) (.fork (.fork (leaf 16644333688) (.fork (leaf 95668786282536) (leaf 98967321215016))) (.fork (leaf 100066832859176) (.fork (leaf 11274772520) (leaf 12550733864))))) (.fork (.fork (.fork (leaf 11274838056) (.fork (leaf 13087604776) (leaf 109962437656616))) (.fork (leaf 112161460944936) (.fork (leaf 116559507521576) (leaf 11275034664)))) (.fork (.fork (leaf 14698217512) (.fork (leaf 11275165736) (leaf 15771959336))) (.fork (leaf 131952670539816) (.fork (leaf 11275231272) (leaf 16308830248)))))) (.fork (.fork (.fork (.fork (leaf 136350717116456) (.fork (leaf 98967723868206) (leaf 11677425710))) (.fork (leaf 12550783022) (.fork (leaf 11677491246) (leaf 13087653934)))) (.fork (.fork (leaf 109962840309806) (.fork (leaf 112161863598126) (leaf 116559910174766))) (.fork (leaf 14698266670) (.fork (leaf 11677818926) (leaf 15772008494))))) (.fork (.fork (.fork (leaf 131953073193006) (.fork (leaf 11677884462) (leaf 16308879406))) (.fork (leaf 136351119769646) (.fork (leaf 100067638165556) (leaf 12080078900)))) (.fork (.fork (leaf 12550832180) (.fork (leaf 12080144436) (leaf 13087703092))) (.fork (leaf 109963242962996) (.fork (leaf 14698315828) (leaf 12080472116))))))) (.fork (.fork (.fork (.fork (.fork (leaf 15772057652) (.fork (leaf 131953475846196) (leaf 12080537652))) (.fork (leaf 16308928564) (.fork (leaf 136351522422836) (leaf 12550848566)))) (.fork (.fork (leaf 12214362166) (.fork (leaf 13087719478) (leaf 109963377180726))) (.fork (leaf 14698332214) (.fork (leaf 12214689846) (leaf 131953610063926))))) (.fork (.fork (.fork (leaf 136351656640566) (.fork (leaf 548923) (leaf 1597499))) (.fork (leaf 1531971) (.fork (leaf 1597627) (leaf 13422362683)))) (.fork (.fork (leaf 13423304776) (.fork (leaf 13690830907) (leaf 13691740236))) (.fork (leaf 14227767355) (.fork (leaf 14228611156) (leaf 1794107)))))) (.fork (.fork (.fork (.fork (leaf 1531995) (.fork (leaf 876603) (leaf 1925179))) (.fork (leaf 1532011) (.fork (leaf 1925307) (leaf 16107044923)))) (.fork (.fork (leaf 16107659376) (.fork (leaf 942139) (leaf 1990715))) (.fork (leaf 1532019) (.fork (leaf 1990843) (leaf 16643981371))))) (.fork (.fork (.fork (leaf 16644530296) (.fork (leaf 13422362691) (leaf 13423370312))) (.fork (leaf 13690830915) (.fork (leaf 13691805772) (leaf 14227767363)))) (.fork (.fork (leaf 14228676692) (.fork (leaf 745539) (leaf 1794115))) (.fork (leaf 1597531) (.fork (leaf 1794243) (leaf 876611))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1925187) (leaf 1597547)) (.fork (leaf 1925315) (.fork (leaf 16107044931) (leaf 16107724912)))) (.fork (.fork (leaf 942147) (.fork (leaf 1990723) (leaf 1597555))) (.fork (leaf 1990851) (.fork (leaf 16643981379) (leaf 16644595832))))) (.fork (.fork (.fork (leaf 112163608428616) (.fork (leaf 116561655005256) (leaf 13422518344))) (.fork (leaf 14698479688) (.fork (leaf 13422649416) (leaf 15772221512)))) (.fork (.fork (leaf 131954818023496) (.fork (leaf 13422714952) (leaf 16309092424))) (.fork (leaf 136352864600136) (.fork (leaf 116561923440716) (leaf 14698512460)))))) (.fork (.fork (.fork (.fork (leaf 13691084876) (.fork (leaf 15772254284) (leaf 131955086458956))) (.fork (leaf 13691150412) (.fork (leaf 16309125196) (leaf 136353133035596)))) (.fork (.fork (leaf 14227824724) (.fork (leaf 14698578004) (leaf 14227955796))) (.fork (leaf 15772319828) (.fork (leaf 131955623329876) (leaf 14228021332))))) (.fork (.fork (.fork (leaf 16309190740) (.fork (leaf 136353669906516) (leaf 876635))) (.fork (leaf 1925211) (.fork (leaf 1794155) (leaf 1925339)))) (.fork (.fork (leaf 16107044955) (.fork (leaf 16107921520) (leaf 942171))) (.fork (leaf 1990747) (.fork (leaf 1794163) (leaf 1990875))))))) (.fork (.fork (.fork (.fork (.fork (leaf 16643981403) (leaf 16644792440)) (.fork (leaf 16107044971) (.fork (leaf 16108052592) (leaf 1990763)))) (.fork (.fork (leaf 1925235) (.fork (leaf 16643981419) (leaf 16644923512))) (.fork (leaf 16107069552) (.fork (leaf 16309420144) (leaf 136355548954736))))) (.fork (.fork (.fork (leaf 16643981427) (.fork (leaf 16644989048) (leaf 38119047188))) (.fork (leaf 38387613732) (.fork (leaf 38521847846) (leaf 38656098346)))) (.fork (.fork (leaf 38790381618) (.fork (leaf 39058980934) (leaf 39327498320))) (.fork (leaf 5210681) (.fork (leaf 5292669) (leaf 5374599)))))) (.fork (.fork (.fork (.fork (leaf 44162933309) (.fork (leaf 44834103871) (leaf 5472915))) (.fork (leaf 45639508545) (.fork (leaf 46444913219) (leaf 5751477)))) (.fork (.fork (leaf 47921488455) (.fork (leaf 5931723) (leaf 5939787))) (.fork (leaf 113) (.fork (leaf 96) (leaf 738238467))))) (.fork (.fork (.fork (leaf 9060786307) (.fork (leaf 10939834499) (leaf 20341837570051))) (.fork (leaf 110512261177481) (.fork (leaf 118480929112868742923075716) (leaf 41233498071043)))) (.fork (.fork (leaf 112711552868493) (.fork (leaf 113811198713999) (leaf 113811198697607))) (.fork (leaf 82209907356971112272592904) (.fork (leaf 120900256599719085723467916) (leaf 99516339626117)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 117110136283269) (leaf 122109329903209914249134212)) (.fork (leaf 118209782145159) (.fork (leaf 10671595675) (leaf 12550643867)))) (.fork (.fork (leaf 10671579283) (.fork (leaf 12550660251) (leaf 121506840682651))) (.fork (leaf 121506572230805) (.fork (leaf 121506572230797) (leaf 121508719730843))))) (.fork (.fork (.fork (leaf 88521357615247) (.fork (leaf 122606352326811) (leaf 125736550106432867944038544))) (.fork (leaf 99517413531813) (.fork (leaf 99517413499013) (leaf 125905692565637)))) (.fork (.fork (leaf 127005338427527) (.fork (leaf 35737416622125) (leaf 134702322458773))) (.fork (leaf 131781917195878797998850196) (.fork (leaf 35737953558581) (leaf 106115288703145)))))) (.fork (.fork (.fork (.fork (leaf 12953526433) (.fork (leaf 1613893) (leaf 112713432342661))) (.fork (leaf 113812943986823) (.fork (leaf 118210990497927) (leaf 127007083520135)))) (.fork (.fork (leaf 119310502125705) (.fork (leaf 119310502109321) (leaf 121509793849541))) (.fork (leaf 122609439695047) (.fork (leaf 132505178546321) (leaf 51133264076821))))) (.fork (.fork (.fork (leaf 134705007239381) (.fork (leaf 121510599237781) (leaf 142057860602720521998090390))) (.fork (leaf 67626072629275) (.fork (leaf 134705812644067) (leaf 125909316706469)))) (.fork (.fork (leaf 135805190037703) (.fork (leaf 141303419363561) (leaf 141303419347177))) (.fork (leaf 141303419314385) (.fork (leaf 136905775554745) (leaf 16980599019))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4211047) (.fork (leaf 4473225) (leaf 4407695))) (.fork (leaf 4538769) (.fork (leaf 4424085) (leaf 4440469)))) (.fork (.fork (leaf 4424097) (.fork (leaf 4489633) (leaf 4522401))) (.fork (leaf 4473253) (.fork (leaf 4440491) (leaf 4489645))))) (.fork (.fork (.fork (leaf 4555181) (.fork (leaf 4407755) (leaf 4506059))) (.fork (leaf 4489677) (.fork (leaf 4538829) (leaf 4473299)))) (.fork (.fork (leaf 4456937) (.fork (leaf 4555249) (leaf 10200743947))) (.fork (leaf 10201686040) (.fork (leaf 10200743955) (leaf 10201751576)))))) (.fork (.fork (.fork (.fork (leaf 10200834072) (.fork (leaf 10939990040) (leaf 92369177608216))) (.fork (leaf 95667712540696) (.fork (leaf 98966247473176) (leaf 100065759117336)))) (.fork (.fork (leaf 10201030680) (.fork (leaf 12550602776) (leaf 10201096216))) (.fork (leaf 13087473688) (.fork (leaf 109961363914776) (leaf 112160387203096))))) (.fork (.fork (.fork (leaf 116558433779736) (.fork (leaf 10201292824) (leaf 14698086424))) (.fork (leaf 10201423896) (.fork (leaf 15771828248) (leaf 131951596797976)))) (.fork (.fork (leaf 10201489432) (.fork (leaf 16308699160) (leaf 136349643374616))) (.fork (leaf 116560312827956) (.fork (leaf 12214755382) (leaf 13690953804))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem bankLink {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (neg 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) bank :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.pinC 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 8] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [2, 4] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 8] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [2, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [2, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 8] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [8, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [16, 32] (by decide))), ⟨(sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [1, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [2, 4] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 8] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [2, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [4, 8] (by decide))), (sz.lift (by decide) (m.upC 0 1 [4, 16] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [4, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [8, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [8, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))), ⟨(sz.lift (by decide) (m.sepC 1 (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 33] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide))), (sz.lift (by decide) (m.upC 1 0 [9, 17, 33] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 5] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 3, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 33] (by decide))), ⟨(sz.lift (by decide) (m.sepC 2 (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 34] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 6] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 18] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide))), ⟨(sz.lift (by decide) (m.sepC 3 (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 7, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 19] (by decide))), ⟨(sz.lift (by decide) (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 7, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 1 [2, 11, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [2, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 19, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [1, 7, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [1, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 11, 35] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 3 1 [1, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [7, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 1 [7, 11, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [11, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))), (sz.lift (by decide) (m.sepC 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 1 [0, 12, 20] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 36] (by decide))), ⟨(sz.lift (by decide) (m.sepC 5 (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 1, 13] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 37] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 13, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 0 [7, 13, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [7, 21, 37] (by decide))), (sz.lift (by decide) (m.upC 5 0 [1, 13, 21] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [1, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [13, 21, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [1, 13, 37] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 5 1 [1, 21, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [13, 21, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))), ⟨(sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))), (sz.lift (by decide) (m.sepC 6 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 22] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 2, 38] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [7, 14, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 14, 38] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 22, 38] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [2, 14, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [14, 22, 38] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))), ⟨(sz.lift (by decide) (m.sepC 7 (by decide))), (sz.lift (by decide) (m.upC 7 0 [6, 5, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 7 0 [6, 5, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 7 0 [6, 3, 39] (by decide))), (sz.lift (by decide) (m.upC 7 0 [5, 3, 39] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.sepC 8 (by decide))), (sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 40] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 24] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 40] (by decide))), (sz.lift (by decide) (m.sepC 9 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [13, 1, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [13, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 0 [1, 25, 41] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 25] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 13, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 25, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [13, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.sepC 10 (by decide))), (sz.lift (by decide) (m.upC 10 0 [14, 2, 26] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 10 0 [14, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 10 0 [14, 26, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [2, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))), (sz.lift (by decide) (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 26, 42] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 10 1 [14, 2, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [14, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 11 1 [10, 9, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 11 1 [10, 15, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 11 1 [10, 3, 27] (by decide))), (sz.lift (by decide) (m.upC 11 1 [10, 3, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 11 1 [9, 15, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 11 1 [9, 3, 27] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pinC 12 0 (by decide))), ⟨(sz.lift (by decide) (m.pinC 12 1 (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [14, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [8, 4] (by decide))), (sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [8, 44] (by decide))), ⟨(sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 1 [13, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [13, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [14, 44] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [8, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [8, 44] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 12 1 [4, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [4, 44] (by decide))), (sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 13 (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 5] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 45] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 29, 45] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide))), (sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 14 (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 46] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 6, 30] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 30, 46] (by decide))), (sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [15, 12, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 30] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 6, 30] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 14 1 [12, 6, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 30, 46] (by decide))), (sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 15 0 [14, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 0 [13, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 0 [7, 31, 47] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 15 1 [14, 11, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [13, 11, 31] (by decide))), (sz.lift (by decide) (m.sepC 16 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.sepC 17 (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 21, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 25, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [21, 25, 1] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 17 0 [21, 25, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [21, 25, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 18 (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 26] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 26, 50] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [22, 26, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [22, 26, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [26, 2, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 19 (by decide))), ⟨(sz.lift (by decide) (m.upC 19 0 [18, 17, 3] (by decide))), (sz.lift (by decide) (m.upC 19 0 [18, 17, 51] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 19 1 [23, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))), ⟨(sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 21 (by decide))), ⟨(sz.lift (by decide) (m.upC 21 0 [20, 17, 29] (by decide))), (sz.lift (by decide) (m.upC 21 0 [20, 17, 5] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 21 0 [20, 17, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 0 [20, 29, 5] (by decide))), (sz.lift (by decide) (m.upC 21 0 [17, 29, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 21 0 [17, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 21 1 [20, 29, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.sepC 22 (by decide))), (sz.lift (by decide) (m.upC 22 0 [20, 18, 30] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 22 0 [20, 18, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 0 [20, 18, 54] (by decide))), (sz.lift (by decide) (m.upC 22 0 [20, 30, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 22 0 [20, 30, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 0 [18, 30, 6] (by decide))), (sz.lift (by decide) (m.upC 22 0 [18, 6, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.sepC 23 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 23 0 [21, 19, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 0 [21, 31, 7] (by decide))), (sz.lift (by decide) (m.upC 23 0 [19, 31, 7] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 23 1 [22, 31, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [21, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 1 [19, 31, 55] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 23 1 [31, 7, 55] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.sepC 25 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 25 0 [24, 29, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 0 [24, 17, 9] (by decide))), (sz.lift (by decide) (m.upC 25 0 [24, 17, 57] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 25 0 [29, 17, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 0 [29, 17, 57] (by decide))), (sz.lift (by decide) (m.upC 25 0 [17, 9, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.upC 25 1 [24, 29, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 25 1 [29, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 26 (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [24, 30, 18] (by decide))), (sz.lift (by decide) (m.upC 26 0 [24, 30, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 26 0 [24, 18, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [30, 18, 58] (by decide))), (sz.lift (by decide) (m.upC 26 0 [18, 10, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 1 [24, 30, 58] (by decide))), (sz.lift (by decide) (m.upC 26 1 [18, 10, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.sepC 27 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 0 [25, 31, 19] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 25, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [25, 31, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [31, 19, 11] (by decide))), (sz.lift (by decide) (m.upC 27 1 [31, 19, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [31, 11, 59] (by decide))), ⟨(sz.lift (by decide) (m.sepC 28 (by decide))), (sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [20, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 1 [24, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [20, 12, 60] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 29 (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 21] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 13] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 21, 61] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 13, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 13, 61] (by decide))), ⟨(sz.lift (by decide) (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))), (sz.lift (by decide) (m.sepC 30 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 14, 62] (by decide))), ⟨(sz.lift (by decide) (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide))), (sz.lift (by decide) (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pinC 31 0 (by decide))), ⟨(sz.lift (by decide) (m.pinC 31 1 (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [29, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [29, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [27, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [23, 63] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [15, 63] (by decide))), ⟨(sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [30, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 23] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [29, 27] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 23] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [29, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [27, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide))), ⟨(sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))), (sz.lift (by decide) (m.sepC 32 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [36, 48, 0] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 32 0 [40, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 32 1 [36, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [40, 48, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [37, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))), (sz.lift (by decide) (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 37, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 41, 49] (by decide))), (sz.lift (by decide) (m.upC 33 1 [37, 41, 49] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [38, 50, 2] (by decide))), (sz.lift (by decide) (m.upC 34 0 [42, 50, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))), (sz.lift (by decide) (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 42] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 38, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [38, 42, 50] (by decide))), (sz.lift (by decide) (m.upC 34 1 [38, 42, 2] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 34 1 [38, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 1 [34, 33, 3] (by decide))), (sz.lift (by decide) (m.upC 35 1 [34, 39, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 35 1 [34, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 1 [33, 51, 3] (by decide))), (sz.lift (by decide) (m.upC 35 1 [39, 51, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 37 (by decide))), ⟨(sz.lift (by decide) (m.upC 37 0 [36, 45, 53] (by decide))), (sz.lift (by decide) (m.upC 37 0 [36, 45, 5] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 37 0 [39, 33, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 0 [33, 45, 53] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 1 [36, 33, 53] (by decide))), (sz.lift (by decide) (m.upC 37 1 [36, 45, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 37 1 [36, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 1 [39, 33, 53] (by decide))), (sz.lift (by decide) (m.upC 37 1 [39, 45, 53] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 38 (by decide))), ⟨(sz.lift (by decide) (m.upC 38 0 [36, 34, 46] (by decide))), (sz.lift (by decide) (m.upC 38 0 [36, 46, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 38 0 [36, 46, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 0 [34, 46, 6] (by decide))), (sz.lift (by decide) (m.upC 38 0 [34, 54, 6] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 38 0 [46, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.upC 38 1 [39, 46, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 38 1 [36, 34, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 1 [36, 46, 54] (by decide))), (sz.lift (by decide) (m.upC 38 1 [36, 54, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.sepC 39 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 39 0 [38, 37, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 0 [38, 47, 7] (by decide))), (sz.lift (by decide) (m.upC 39 0 [37, 47, 7] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 39 1 [38, 37, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [38, 37, 55] (by decide))), (sz.lift (by decide) (m.upC 39 1 [38, 35, 55] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 39 1 [37, 35, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [37, 55, 7] (by decide))), (sz.lift (by decide) (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))), ⟨(sz.lift (by decide) (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))), (sz.lift (by decide) (m.sepC 41 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 41 0 [40, 45, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 0 [40, 45, 9] (by decide))), (sz.lift (by decide) (m.upC 41 0 [43, 33, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 41 0 [43, 33, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 0 [43, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.sepC 42 (by decide))), (sz.lift (by decide) (m.upC 42 0 [43, 58, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 42 0 [40, 46, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.upC 42 1 [43, 46, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 42 1 [43, 34, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 1 [40, 34, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.sepC 43 (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 41, 47] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 43 0 [42, 47, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [41, 47, 59] (by decide))), (sz.lift (by decide) (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [42, 41, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 41, 59] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 41, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 1 [42, 35, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 35, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 59, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [41, 35, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [41, 35, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 59, 11] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 43 1 [35, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.sepC 44 (by decide))), (sz.lift (by decide) (m.upC 44 0 [45, 60, 12] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 44 0 [46, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 44 1 [40, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 1 [36, 60, 12] (by decide))), (sz.lift (by decide) (m.sepC 45 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 45 0 [47, 41, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 0 [47, 41, 61] (by decide))), (sz.lift (by decide) (m.upC 45 0 [47, 41, 13] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 45 0 [47, 37, 61] (by decide))), (sz.lift (by decide) (m.upC 45 0 [47, 37, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 0 [47, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [41, 37, 61] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 45 1 [41, 37, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [41, 61, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [37, 61, 13] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))), (sz.lift (by decide) (m.sepC 46 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 46 0 [47, 42, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 0 [47, 42, 62] (by decide))), (sz.lift (by decide) (m.upC 46 0 [47, 42, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 46 0 [47, 38, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 0 [47, 38, 14] (by decide))), (sz.lift (by decide) (m.upC 46 0 [47, 62, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [42, 38, 62] (by decide))), (sz.lift (by decide) (m.upC 46 1 [42, 38, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 46 1 [42, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [38, 62, 14] (by decide))), (sz.lift (by decide) (m.sepC 47 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 47 0 [46, 45, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 47 0 [46, 45, 39] (by decide))), (sz.lift (by decide) (m.upC 47 0 [46, 43, 39] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 47 0 [45, 43, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 47 0 [43, 39, 63] (by decide))), (sz.lift (by decide) (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.pinC 48 0 (by decide))), (sz.lift (by decide) (m.pinC 48 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 56] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [49, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [50, 52] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 56] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [50, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [50, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [52, 56] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [52, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [56, 16] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [49, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 56] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [49, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [50, 56] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [52, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [52, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [56, 32] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [56, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [32, 16] (by decide))), (sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 49 (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 53] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 17] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 33] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide))), ⟨(sz.lift (by decide) (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 33] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 57, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))), ⟨(sz.lift (by decide) (m.sepC 50 (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 34] (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 18] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 34] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 0 [58, 34, 18] (by decide))), ⟨(sz.lift (by decide) (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 54, 58] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 34] (by decide))), (sz.lift (by decide) (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 51 (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [50, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 59, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [50, 55, 59] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 55, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [50, 55, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [50, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 35, 19] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 51 1 [49, 55, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [49, 55, 35] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 55, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [49, 59, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [49, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [55, 59, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 1 [55, 59, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [55, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [59, 35, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.sepC 52 (by decide))), (sz.lift (by decide) (m.upC 52 0 [53, 48, 60] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 52 0 [54, 48, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 0 [48, 60, 36] (by decide))), (sz.lift (by decide) (m.upC 52 0 [48, 60, 20] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 52 1 [53, 48, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 1 [48, 60, 36] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 20] (by decide))), ⟨(sz.lift (by decide) (m.sepC 53 (by decide))), (sz.lift (by decide) (m.upC 53 0 [49, 61, 37] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 53 0 [49, 61, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [49, 37, 21] (by decide))), (sz.lift (by decide) (m.upC 53 0 [61, 37, 21] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [55, 49, 61] (by decide))), (sz.lift (by decide) (m.upC 53 1 [55, 49, 37] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 53 1 [55, 49, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [55, 61, 37] (by decide))), (sz.lift (by decide) (m.upC 53 1 [55, 61, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 53 1 [55, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))), (sz.lift (by decide) (m.sepC 54 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 54 0 [50, 62, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [50, 62, 22] (by decide))), (sz.lift (by decide) (m.upC 54 0 [62, 38, 22] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))), ⟨(sz.lift (by decide) (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))), (sz.lift (by decide) (m.upC 54 1 [55, 50, 62] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 54 1 [55, 50, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 1 [55, 50, 22] (by decide))), (sz.lift (by decide) (m.upC 54 1 [55, 62, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 54 1 [55, 62, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 1 [55, 38, 22] (by decide))), (sz.lift (by decide) (m.upC 54 1 [62, 38, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 55 1 [54, 53, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 1 [54, 53, 63] (by decide))), (sz.lift (by decide) (m.upC 55 1 [54, 53, 23] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 55 1 [54, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 1 [53, 51, 23] (by decide))), (sz.lift (by decide) (m.upC 55 1 [51, 39, 23] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 56 (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 40] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 24] (by decide))), (sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 40] (by decide))), (sz.lift (by decide) (m.upC 56 1 [60, 48, 24] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 57 (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 49] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 61, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 49, 41] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 49, 25] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 57 0 [59, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [61, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 0 [49, 41, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 41] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 49, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [59, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [61, 49, 41] (by decide))), (sz.lift (by decide) (m.upC 57 1 [61, 49, 25] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 57 1 [61, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [49, 41, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 58 (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 50] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 62, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 50, 42] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 50, 26] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 58 0 [62, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [50, 42, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 50, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [62, 50, 42] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 58 1 [62, 50, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [62, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [50, 42, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))), ⟨(sz.lift (by decide) (m.sepC 59 (by decide))), (sz.lift (by decide) (m.upC 59 0 [58, 57, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 59 0 [58, 57, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 59 0 [58, 51, 43] (by decide))), (sz.lift (by decide) (m.upC 59 0 [57, 51, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pinC 60 0 (by decide))), ⟨(sz.lift (by decide) (m.pinC 60 1 (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 62] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [61, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [62, 56] (by decide))), (sz.lift (by decide) (m.upC 60 0 [62, 52] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 60 0 [62, 28] (by decide))), (sz.lift (by decide) (m.upC 60 0 [56, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [56, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [56, 28] (by decide))), (sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 1 [61, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [61, 44] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [62, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [56, 44] (by decide))), (sz.lift (by decide) (m.upC 60 1 [56, 28] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 60 1 [52, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [52, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [44, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide))), ⟨(sz.lift (by decide) (m.sepC 61 (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 57, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 29] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 53, 45] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 45, 29] (by decide))), (sz.lift (by decide) (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 45] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 57, 29] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 53, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 53, 29] (by decide))), (sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 62 (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 54] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 46] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 54, 30] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 46, 30] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 54] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 58, 46] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 54, 46] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 54, 30] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 1 [60, 46, 30] (by decide))), ⟨(sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))), (sz.lift (by decide) (m.sepC 63 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 63 0 [62, 47, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 0 [61, 47, 31] (by decide))), (sz.lift (by decide) (m.upC 63 0 [59, 47, 31] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 63 1 [62, 59, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [62, 55, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 63 1 [61, 59, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [61, 55, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [59, 55, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 0 0 0 (by decide))), ⟨(sz.lift (by decide) (m.conC 0 (by decide))), (sz.lift (by decide) (m.bitC 0 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.conC 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 2 (by decide))), (sz.lift (by decide) (m.conC 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 0 0 3 (by decide))), ⟨(sz.lift (by decide) (m.conC 3 (by decide))), (sz.lift (by decide) (m.bitC 0 0 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.conC 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 1 0 0 (by decide))), (sz.lift (by decide) (m.bitC 1 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 1 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 2 0 0 (by decide))), (sz.lift (by decide) (m.bitC 2 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 3 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 3 0 2 (by decide))), (sz.lift (by decide) (m.bitC 6 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 6 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 0 0 (by decide))), (sz.lift (by decide) (m.bitC 7 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 7 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 0 3 (by decide))), (sz.lift (by decide) (m.bitC 9 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 9 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 0 2 (by decide))), (sz.lift (by decide) (m.bitC 10 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 10 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 0 (by decide))), (sz.lift (by decide) (m.bitC 12 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 12 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 4 (by decide))), (sz.lift (by decide) (m.bitC 13 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 13 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 0 2 (by decide))), (sz.lift (by decide) (m.bitC 13 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 13 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 0 0 (by decide))), (sz.lift (by decide) (m.bitC 14 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 14 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 0 1 (by decide))), (sz.lift (by decide) (m.bitC 18 0 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 18 0 1 (by decide))), (sz.lift (by decide) (m.bitC 19 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 19 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 2 (by decide))), (sz.lift (by decide) (m.bitC 19 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 20 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 0 2 (by decide))), (sz.lift (by decide) (m.bitC 20 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 21 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 0 1 (by decide))), (sz.lift (by decide) (m.bitC 21 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 21 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 0 0 (by decide))), (sz.lift (by decide) (m.bitC 22 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 22 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 0 3 (by decide))), (sz.lift (by decide) (m.bitC 24 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 24 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 0 2 (by decide))), (sz.lift (by decide) (m.bitC 24 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 25 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 0 1 (by decide))), (sz.lift (by decide) (m.bitC 25 0 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 26 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 0 1 (by decide))), (sz.lift (by decide) (m.bitC 30 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 30 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 30 0 2 (by decide))), (sz.lift (by decide) (m.bitC 31 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 31 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 2 (by decide))), (sz.lift (by decide) (m.bitC 31 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 31 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 0 0 (by decide))), (sz.lift (by decide) (m.bitC 33 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 33 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 34 0 0 (by decide))), (sz.lift (by decide) (m.bitC 34 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 36 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 0 2 (by decide))), (sz.lift (by decide) (m.bitC 37 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 37 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 0 3 (by decide))), (sz.lift (by decide) (m.bitC 37 0 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 38 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 0 1 (by decide))), (sz.lift (by decide) (m.bitC 40 0 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 40 0 3 (by decide))), (sz.lift (by decide) (m.bitC 41 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 41 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 0 2 (by decide))), (sz.lift (by decide) (m.bitC 42 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 42 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 0 2 (by decide))), (sz.lift (by decide) (m.bitC 43 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 43 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 0 0 (by decide))), (sz.lift (by decide) (m.bitC 45 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 45 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 46 0 0 (by decide))), (sz.lift (by decide) (m.bitC 46 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 47 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 0 1 (by decide))), (sz.lift (by decide) (m.bitC 47 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 47 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 0 4 (by decide))), (sz.lift (by decide) (m.bitC 48 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 2 (by decide))), (sz.lift (by decide) (m.bitC 48 0 3 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 48 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 49 0 1 (by decide))), (sz.lift (by decide) (m.bitC 50 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 51 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 0 0 (by decide))), (sz.lift (by decide) (m.bitC 53 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 53 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 54 0 0 (by decide))), (sz.lift (by decide) (m.bitC 54 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 57 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 0 1 (by decide))), (sz.lift (by decide) (m.bitC 57 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 58 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 58 0 1 (by decide))), (sz.lift (by decide) (m.bitC 59 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 59 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 2 (by decide))), (sz.lift (by decide) (m.bitC 59 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 60 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 1 (by decide))), (sz.lift (by decide) (m.bitC 60 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 60 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 4 (by decide))), (sz.lift (by decide) (m.bitC 61 0 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 61 0 1 (by decide))), (sz.lift (by decide) (m.bitC 61 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 61 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 0 4 (by decide))), (sz.lift (by decide) (m.bitC 62 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 62 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 0 2 (by decide))), (sz.lift (by decide) (m.bitC 62 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 0 (by decide))), ⟨(sz.lift (by decide) (m.conC 6 (by decide))), (sz.lift (by decide) (m.bitC 0 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.conC 7 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 2 (by decide))), (sz.lift (by decide) (m.conC 8 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 3 (by decide))), ⟨(sz.lift (by decide) (m.conC 9 (by decide))), (sz.lift (by decide) (m.bitC 0 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 10 (by decide))), ⟨(sz.lift (by decide) (m.bitC 3 1 0 (by decide))), (sz.lift (by decide) (m.bitC 3 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 5 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 1 1 (by decide))), (sz.lift (by decide) (m.bitC 6 1 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 11 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 1 (by decide))), (sz.lift (by decide) (m.bitC 11 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 11 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 4 (by decide))), (sz.lift (by decide) (m.bitC 12 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 12 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 2 (by decide))), (sz.lift (by decide) (m.bitC 12 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 1 0 (by decide))), (sz.lift (by decide) (m.bitC 13 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 14 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 1 1 (by decide))), (sz.lift (by decide) (m.bitC 17 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 17 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 1 0 (by decide))), (sz.lift (by decide) (m.bitC 18 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 19 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 1 (by decide))), (sz.lift (by decide) (m.bitC 19 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 19 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 1 0 (by decide))), (sz.lift (by decide) (m.bitC 20 1 2 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 20 1 3 (by decide))), (sz.lift (by decide) (m.bitC 21 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 21 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 1 0 (by decide))), (sz.lift (by decide) (m.bitC 22 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 24 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 1 2 (by decide))), (sz.lift (by decide) (m.bitC 24 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 25 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 1 1 (by decide))), (sz.lift (by decide) (m.bitC 25 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 26 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 1 1 (by decide))), (sz.lift (by decide) (m.bitC 29 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 30 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 30 1 1 (by decide))), (sz.lift (by decide) (m.bitC 31 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 31 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 2 (by decide))), (sz.lift (by decide) (m.bitC 31 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 33 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 0 (by decide))), (sz.lift (by decide) (m.bitC 35 1 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 35 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 3 (by decide))), (sz.lift (by decide) (m.bitC 36 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 37 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 1 1 (by decide))), (sz.lift (by decide) (m.bitC 38 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 38 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 1 3 (by decide))), (sz.lift (by decide) (m.bitC 40 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 40 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 1 0 (by decide))), (sz.lift (by decide) (m.bitC 41 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 41 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 1 0 (by decide))), (sz.lift (by decide) (m.bitC 42 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 42 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 1 0 (by decide))), (sz.lift (by decide) (m.bitC 45 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 1 (by decide))), (sz.lift (by decide) (m.bitC 48 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 48 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 4 (by decide))), (sz.lift (by decide) (m.bitC 49 1 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 49 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 50 1 0 (by decide))), (sz.lift (by decide) (m.bitC 50 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 51 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 1 0 (by decide))), (sz.lift (by decide) (m.bitC 53 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 55 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 1 1 (by decide))), (sz.lift (by decide) (m.bitC 55 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 55 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 1 0 (by decide))), (sz.lift (by decide) (m.bitC 57 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 58 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 0 (by decide))), (sz.lift (by decide) (m.bitC 59 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 59 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 3 (by decide))), (sz.lift (by decide) (m.bitC 59 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 60 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 1 (by decide))), (sz.lift (by decide) (m.bitC 60 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 4 (by decide))), (sz.lift (by decide) (m.bitC 61 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 61 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 1 2 (by decide))), (sz.lift (by decide) (m.bitC 62 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 62 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 1 2 (by decide))), (sz.lift (by decide) (m.bitC 62 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 8 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 8 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 16 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 16 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 16 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 19 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 19 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 22 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 25 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 26 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 28 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 32 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 41 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 44 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 55 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 59 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 16 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 16 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 19 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 19 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 22 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 25 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 26 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 28 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 32 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 37 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 41 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 52 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 19 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 19 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 22 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 26 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 28 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 28 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 37 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 41 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 44 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 55 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 25 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 28 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 19 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 44 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 19 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 56 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 19 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 28 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 41 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 52 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 28 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 32 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 52 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 28 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 55 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 32 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 37 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 41 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 44 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 55 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 59 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 41 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 52 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 55 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 59 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 35 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 44 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 35 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 44 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 37 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 37 0 55 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 37 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 41 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 41 0 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 41 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 41 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 44 0 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 44 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 44 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 44 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 44 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 56 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 44 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 52 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 52 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 52 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 52 1 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 55 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 55 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 55 0 59 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 56 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 56 1 59 0 (by decide))), (sz.holeEC 3 (by decide))⟩⟩, ⟨(sz.holeEC 5 (by decide)), ⟨(sz.holeEC 6 (by decide)), (sz.holeEC 7 (by decide))⟩⟩⟩, ⟨⟨(sz.holeEC 8 (by decide)), ⟨(sz.holeEC 10 (by decide)), (sz.holeEC 12 (by decide))⟩⟩, ⟨(sz.scStep1C 3 (by decide)), ⟨(sz.scPropC 4 0 (by decide)), (sz.scPropC 5 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.scIncC 5 1 (by decide)), ⟨(sz.scIncC 6 1 (by decide)), (sz.scPropC 6 1 (by decide))⟩⟩, ⟨(sz.scIncC 7 2 (by decide)), ⟨(sz.scIncC 8 3 (by decide)), (sz.scPropC 9 3 (by decide))⟩⟩⟩, ⟨⟨(sz.scIncC 10 4 (by decide)), ⟨(sz.scPropC 11 4 (by decide)), (sz.scCapC 12 (by decide))⟩⟩, ⟨extraU0, ⟨extraU1, (sz.lift (by decide) (m.upC 0 0 [1, 4] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 16] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [7, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 4 0 [0, 12, 36] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 1 [7, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [7, 22, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [2, 22, 38] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.upC 9 1 [13, 1, 25] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 9 1 [1, 25, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [2, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 1 [14, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [14, 28] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 15, 45] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 5, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 29, 45] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 14 1 [15, 12, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [15, 12, 46] (by decide))), (sz.lift (by decide) (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [21, 25, 1] (by decide))), (sz.lift (by decide) (m.upC 17 1 [21, 1, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 1 [22, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 0 [22, 21, 31] (by decide))), (sz.lift (by decide) (m.upC 25 1 [17, 9, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [26, 25, 31] (by decide))), (sz.lift (by decide) (m.upC 27 1 [25, 31, 19] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide))), ⟨(sz.lift (by decide) (m.sepC 33 (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 37, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 50, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 35 1 [34, 43, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 1 [33, 43, 3] (by decide))), (sz.lift (by decide) (m.upC 37 1 [36, 33, 45] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 38 1 [36, 34, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [35, 55, 7] (by decide))), (sz.lift (by decide) (m.upC 41 0 [43, 45, 9] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 41 1 [43, 45, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 1 [43, 45, 9] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 44 0 [36, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 57] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 33, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 1 [54, 51, 63] (by decide))), (sz.lift (by decide) (m.upC 55 1 [53, 51, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 55 1 [51, 63, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 59 1 [58, 57, 27] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 52] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 50 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 3 1 2 (by decide))), (sz.lift (by decide) (m.bitC 6 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 7 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 1 0 (by decide))), (sz.lift (by decide) (m.bitC 9 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 15 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 15 1 2 (by decide))), (sz.lift (by decide) (m.bitC 15 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 17 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 1 1 (by decide))), (sz.lift (by decide) (m.bitC 21 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 21 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 1 0 (by decide))), (sz.lift (by decide) (m.bitC 36 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 37 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 1 4 (by decide))), (sz.lift (by decide) (m.bitC 40 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 51 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 1 4 (by decide))), (sz.lift (by decide) (m.pairC 4 0 11 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 11 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 11 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 11 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 19 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 26 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 32 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 37 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 55 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 44 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
end Packed32Bank.Shared0


namespace Packed32Bank.L0Data
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def s0 : Replay.Store :=
  C5SharedInput.rootMap (Replay.get Packed32Bank.Shared0.bank) (C5SharedInput.unpackIndex 32 0x76e036e86b7415b805ba1cdd83370137431ba08dc00ddc3eb81eba075d0dae05ae80d761d5c0d5d02ae8657025778057079741cba065c1a5d052ec04b838ba0c5d022e042ee005c1f9d07ce81e706e74173b01ce0ece836740b38333be099c019d0f4e83a701a74353b054e014e872741938093b862702274013a1f1c0f1d038ec3638163a031d0e8e068ef028e0c8e8247402383c3a0e1d818706874143a021c1c1dc1838083a081d000e0ff683fb607ec1bed05f680fb077b7e0dec05ed0cf6827b007b43ddb0776037686bb415d805db873b033b409da18ec08ed0076c3ed81eda076d0db605b6f01b60eb6835b40ad832da096d805b079b41cda066c1a6dc14d804da1c6d06360236861b6086c006d0fd683eb01eb7c3758175a03ad0ed606d6816b619ac09ad00d687ab03ab703560d5682ab40558395a0cad812b062b4115a00ac1f2de0f2c072d0d9682cb00cb43a5b06960296864b41258025b878b038b40c5a1a2c0a2d0116c3858185a042d04160016fe1fcc0fcd03e686f302f34079b0ee606e6817343398139b807307b341d9a06cc1acd0566c0598399a0ccd02660c66f0466006687d341e980e9a1b4d82d300d343a9a0d4c054dc3298129a014d0f260726819361a4c0a4d0126871303137c0898109a004d0fc607c681e361b8c0b8d01c687630363702c60cc68263403183d1a0e8d81a306a34151a028c1c8de0c8c048d0c468223002343e1b0786038686c341618061b8743034340a1a190c090d0086c3c181c1a060d0d060506fc0418381a0c0d02060406800361ff40ff503fa86fd02fd701fa0efa837d40be833ea09f5807d07bd41dea06f41af5e0af402f50e7a833d013d431eb047a007a87dd41ee80eeb86dd02dd406ea1d740d7502bac32e812ea01750f3a073af819d069d414ea02741c75063ac08e830ea0875003a0fdae0fb407b50dda82ed00ed43b6b06da02da866d41368036bc3d681d6a06b50d5a055a80ad61cb40cb5025a862d022d7005a0f9a83cd40e68366b059a019a874d41a680a6bfc3268126a01350f1a071a818d61a340a35011a870d030d7021a041a800d43fa81faa07d586f502f5407aa1dd40dd5e05d419d504ea807507b541dab036a0d6a82b5405a839ab83350135431aa08d400d50faac1ea80eaa1b5505aa01aaf8755035540aaa1954095500aac3ca81caa06550d2a052ae02541c55062a81150215400ab0fca07ca81e543728172bc07283b2a0d9502ca0cca8265601941e95074a81a506a57054a014a872541928092a18958225002543e2a0f140715f86c502c54062a1d140d15028ac3228122a01150f0a070ae06141a15050a808507054182b020a040a800543fc81fcbc0fc837ca0be501f20ef28379605e419e504f2807907b970772037286b9415c805ca1ce583390139431ca08e400e5f0fb207b281d9436c816ca03658759035940aca19640965c02c83cca0e6503320d328299602641c650632811902197801907e941f4a07a41ba505d2c07483b4a0da502d20cd2e09a401a50f5283a901a961aa40aa50152872903297f02520c528229401483e4a0f2581c906c94164a03241d25c1a480a4a192504920092878960e2406250d12828900897870903094084a082400250fe2c1f880f8a1bc505e201e2e1dc40dc502e2867102714038b0f62076281b143588158be02c41cc50662813106314118b00620fa283d140e88368b82d100d143a8a0d4405450ca2c1288028a1e4507220322f0d220522809143888188a04458211001143f0a0f840785c3708170a03850ec206c2816161984098500c287a103a17e06841a85054280a107214190b02420c428221401083e0b83c101c14360a0b0403050e82c1a080a0a190504820082f0f020702818143408140a0205870103014080a08040005c3ff01ff207f90dfc05fc80fe61df80df902fc867e027e7c03f03df20ef9037c0d7c82be602f81cf9067c813e063e7047c007c87de41ef00ef21b7982de00de43af20d780579e1978097900bc879e039e40cf30d3c053c809e438f018f3811e061e410f200781fb983ee01ee437720bb803b9ff0edc06dc816e43370137201b987ae03ae40d721ab80ab9c057039720cb9025c0c5c822e600b81f39079c81ce06ce782ce00ce43a720d3805390c9cc127002721e39071c031ce1a380a39011c870e030e40873041c001c87f641fb00fb3e1bd80bd901ec8776037640bb30cec04ec807643db01db381b606b6415b202d81cd9066cc09b031b208d9006c0facf07ac03ac86d6416b006b21d5983560156432b209580159c3cb01cb206590d2c052c809661c580c59022c821600167e1f980f9903cc86e602e6407330ecc06cc8166433301333806607a641d3206981a99054cc053039320c99024c0c4cf044c004c87c641e300e321b1982c600c643a320d180519c3230123201190f0c070c818661a180a19010c870603067c0830103200190ff407f481fa61be80be901f4877a037a702f40cf4827a403d03dd20ee981ba06ba415d202e81ce9e0ce804e90c74823a003a43ed307b403b486da416d006d3875a035a40ad219680969805a079a41cd206681a69fc14d004d21c6906340234821a600681fa907d481ea06ea705d401d4876a41b500b5219a9826a006a43d520ea806a9e1aa80aa90154872a032a409530c540454802a43e501e5381ca06ca4165203281d290694c0a503252092900940f14f838a018a434520a2802290e14c18500852082900140fe4e0fc807c90de482f200f243b9306e402e48672413900393c3d901d9206c90d64056480b261cc80cc9026486320232700640fa483d240e9036920b4980d2075241a9205481949f8252005243c920e4806490d24c149004921c4906240224e084800490fc483e201e24371305c401c4876241b100b13c3310131201890f44074481a261a880a89014487220322702440c448222401103e120f0981c206c24161203081d09f0684028486424121002121e0983820182434120a080209c3810181204090404000487fc60ff007f10df882fc00fc7877c037c40be219f009f100f8c3de01de206f10d780578e02f01cf10678813c063c608f000f10fb883dc01dc7f86dc02dc406e21d700d7102b8c32e012e201710f380738e06701a710538809c071c418e302380c38821c400e03f63c1f600f621bb105d801d8876c60db005b10cd8826c006c70f58075881ac43560156202b1872c032c4096218b008b1f00580f9883cc40e6036620b3180cc074c41a6205301931c126002621e3107180318868c60a3002310e18830c010c7820c000c43fa20fd007d10de8c17a007a21dd106e802e8e19d009d100e887b403b440da30d68056880b4439a019a3f02680c688234401a03ea20f5181d406d4416a203501d51c1aa00aa2195104a800a8879460e5006510d2882940094787140314408a2085000510fc8c1f200f221b9105c801c8e1d900d9102c886640264403230f48074881a4435201523e02901c910648812406244112300480f8883c440e20362382c400c443a220d1005110c88c122002221e1107080308f0d080508808443820182204118204000443fc20fe007e1c37c017c203e10ef006f0c0bc033c209e100f00f70fe0ee006e10d7082b800b8439c3067002708638411c001c387d803d840ec21b600b6101b0c3ac01ac205610cb004b0f00b00f30839840cc034c20a6180980718418c204600861c00c03f420fa103d00dd082e8603a01da106d0816806687c134003421ea10750035086a860aa002a10e508328012870c500450802843e401e42072186c802c8406421d200d21e0520192104908048078841c4303100d108288404403843830801084104200201fc107e0c0f8037820bc101e00ee0fc1b800b8219c104e000e087b060ec006c10d6082b000b070e600660813043180118200c187d003d040e821b400b41e03401d4106a0815006504128300a00f20839040c80348382900090438820c4004410420c00803f020f8103c00dc0f82e000e043b020d8005810cc0c130003021e8107400340e1a800a81014087200320409030c400440802043e001e03c0e0036020b0101800e80834060500190104808040078070700030086804140004030e0006008100410000003ff).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2ce9854785ef412bd24e9840082db42ffe0a650b32825942dce09e7066b85b5c12ee1daf0b0f8547c3a3e1f1f064f82a7c13da2da898b4c30047a020a610bd08a0026cd316d91334c5f242c713a698f7887f343b253269856d8576c3fb62c698b6d8776c10761dc70f9387d1c780228889fd4c2b6c2bb61fdb0b6d8776c10761dc70f9387d1c6d012da98600857143b8a1fff16788f2a4156609b304cf820143bde08610f3082ef43a9a3bb09e54c8e447e5228a90ef7492a62d7a173d054e4a2a618023d010f308a0027e5327291094829343bdd27298ee287694174a26a09994c2b6c2bb61fdb0b6d8776c10761dc70f9387d1c5111212986008a8a4103e27711e008a4843bdd2a29860082dc42b8a1dc50fff8928412820adb0f6d8576c3fb616db04ed8776c1076153b04dd8771c2c4e0bbb055d87c9c3e8e38211e008b684133e1def05b08223c16b216f915a4855b413d60beb0639875cc3f6a368106858202c2eb21d5105a88253c4e931e911da4c20443de12b4985b885dc43b8a17ff0fff874b453120c711024831cc1a1608cb0f8d85ec42e5e1db10b04878243de20cad055682e241a061fb51b408bc047b2120498bb8877143ffe0bf304f582d443ada1de10f6687ed46d021ea5054489082731308ad1f784a6262ee21dc50eb8858c42a6216090be785a2461120d0b063982fcc3aa2089104a48229451131fb51b404c22616e215c50fff87bc4190a21090eb682fac2fd61d730bb98202c2e561d51059282244148a09489084c571416261fff1ff887f3417e6080b0639875cc3f360b2b0ec9878cc164938098eb68a0267fe2156c9804c7f6c4c0227f09ff8c2dc43aa22df105a849fc615b615db0b6d8776c2c4e1f2716d04b7c6171217090f78497c62db639f18b138544a53e31fff0f9685cb47de30b71058987ffc2f9a0bcd1578c7bc43b261f0b0bb98596a59e315c505a487ffa49e3153b0f9d85b6c10760b270e938b6825ee317531bb8c30cc3b25277184ba891c276e30bd306224adc62db61dc699b8c7ce442a209d90671876b4196525718ee385f1c2db61ddb0aa382c9c124e2fc09b38c2b6c2bb61fdb0b6d8776c107616270f9387d1c5f8124718600857143ffe31b104d98267c3bde08610f308eec612822bb1856d8576c3fb616db0eed820ec2c4e1f270fa38994263630c010ae287ffc3bde086105b08798412820b49056d87b6c2bb60bdb0fed85b6c13b61ddb0bed820ec160e1dc7063d8291c2d8e1f2705c387d1c3cea323117688c4c43f6a09429898c5db469a20b830bf787c0c4c630915054e85794132932318ee285db42e2608fd13a885fbc630208750bfe877f43c861553054e85d6411c61d150f1e8dd4415193dd18ee6857346ba31ef112e8c2ab43b2539d185b8857143ffe15490ea487bc25da308431a6885ed42fdd3ad1858987ffc3f561f9b051a8b346115a1d929a68c57143ffe0b490fff8273414221d6d11a8859526ea317b1043449d463ffe09cd0eb68295446a325810af54f5463b262d51863987e6a6aa317130a9985ccc191929518eb985e6a62a309730ef548546180217710f18828c4444126518bb68bc442e252a518f468ac8468a22c509e28c5b6c164d2c5184d08ce4268a31dc50bd28e08411760abb0f5d85b6c3bb6083b0ee382d1c194e272099c8ca644472308610ef74f6462eb2094e96c8c77143d8a15ad04a44e6467d42176c94c8c30042eda17130fff88c44103e1d8d04cf877bc3cc20941056d8576c3fb616db0eed820ec2c4e1f270fa38bc463a2615130ab182d8c2aa61623054e48c46180215c50ee285c4c3ffe26a104ac85d6411b20cd90f528253c111e0b4913b0877bc3cc20941056d87b6c2bb61fdb0b6d8276c3bb6083b0b1d826ec160e1dc704c382aec190e1f270fa387ed461c208431d708554c122a1ead04ca87cd413ca1d949d70c5dc42eda3a410afe85ff42c120a9d0eca826b43a2a1f349870c5db4122a1f0304ca8779415392761860085dc42b8a16270f138749c2db609db041d82b6c11760afb0add857ec3e7609410f608570412621d710bd8876c42e5e09d90b0487de419521739054485f3c145a17c90bf7855a414220a4b05a8825cc3fe52da18bb685c4c3a2615130f118548c434326410aa94fa863a2615130a918fd024d430c011e5087d1c10761fdb1a504f286180228a11a50c250449431e610ef74e2866f8217129450c2b6c2bb616db0eed8771c3e4e27219b408ec863f6a1dee9590c300478021f270eed877bc2bb62521843087984128129218f3087c9c684209409f10c5db43a2615130a918950274430ac506324a886164a32218aa287bc24443160904a082aec68431ddb0aed490863b6216089c10c5dc43b8a17490fa4858227f83378104b64bf06768217129be0c771c2f8e16db0eed82c9c124e1d130a898788c418125c18b898551c168e16db0eed8771c2c4e1f2706218744c2a261e2319a048b062e261dc70be385b6c3bb6154705938249c728120c18ab18554a7e830b63054e4bd063bfa0a9c9ba0c2ba414b127418b18858227683151311a08cd062a66155291a0c5db43a2615130b1189506147a0a9c9ca0c744c5283214118a0c7b4c2aa521418bb68744c2a261e5d1320c258c15393a418ee285c4c3ffe08450bfe8774c3da61ffd0f888744c1512099f0b1887634103d37818be687bc24f030b130fff855ac3f360a0d0b968764a5b0309ad04a44d60617fa0a9c92c0c59cc3b5539818f8182a72530316db0a9d4c6062eda17130efe85ff45c01368184a18f2043c853a818ad8858225503173b1940c5f6c110d228185188582279031f030bb685c4c153a15fd06418554a61030c830bfe8554a7e031f630a894bc062b8a1645065487e62760315c5044285f243c312301844182a727a03176d0f5e87cf4153925018bb685c4c12861e4305fe87ff45c030a9d0b818554a4c03083b0fa34e80613022a018f78879cc440309730b854f0063b8a17130ed985ecc2aa53801854e8a006128230018fa3820ec3fb5) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x16d90b1c499d6100215c50b228bcd42b421da117ec826044fd20873143ac2c9460eb0c730495481d613023fb58639821ca5f6b1d130a898788c776b1d630aa94aed63aa2156911dac7fcc12e60a4a96dac7e6c76b20c730ff082fcc4a2a1d5090dac2c9c3e4e16db0eed8589c168e3c14955ac7ab465c932b58ec98b54413d53cb58ae2854e4179617cb0639859cc3f36152b161a4fcd62f6a2c18979ac571419521645109a4ecd62b8a0b1305f98202c18e61d730fcd82cac4fd21d9304a282c92426b15c5044285f242ad2263584258292c18e609730fcd874ac586b27e905924d0d63bb60b3a921ac5ffc406a178f05de82a3a406b17ff0bde821f414bd37d58402877e43a5d3bd58eed82d1a57ab379504934cf563b8a08050bfc8313a5bab17710b8982414160a2e6494eac5b6c188d31d585b882c4c3ffe09cd04b6832b4115a1ef10ec989f143dfa27550eb982eac2aaa177505ba822242da61e8b0bb982d6a4eab168b0ead89ee4111133558fbc8591416493d558fff832b43f1135558ae2832a42c8a17b894aac26041552159890aac7ffc2ada0cad13ca4d9562e26154705a3897042db61ddb0b1387c9c2a261d130ab18c50250ab1d3d1be24c15613b61d3a902ac20742a7a0b6897cac2cec6f2b1ddb0be349e563ffe1d6d1cc4855b2672b1fff0ac889de474b228950ad08754417e617f30639859cc3c16098b046587e6c762a0a0b064582d2c2f5a0cad04568f71450f1289584008ef94762a0c7305f9875443b4234f89d8ac262c11960aab0fd587e6c2eb627e917124945610020b710f4882a44130208730f39831cc12e60bf30b8582d4418221ef09e0ac5db42a2637e50e89490562ce6085a9c0acd604188528159f108790a602b0b710ae28d7943ffd2fe58fda8790a6fcb15230bb182a7277cb1fff0bd6822b4195a3dc517ec8a6926bcb1ef118f285f342d66096c98f2c2dc43ffe1ef11f788304412da3b5913f44ab9611621f889972c5c4c18861ffd0aa98d39612c60cb29272c771c2f8e16db0eed82c9c124e2da097b2c22ec3d7616db041d8589c194e265091b2c250c7acb1e430efe8e6026acb17710b8983334159a1f0c98b2c21a43c7921658fc8822d27ccb17db0a934b996179e36658591854c43a2608b90f138899613b615fa9e32c2db41626155105f985fcc18e61673046587aac3fd61dab0aca8595412aa0b9d0f7e820743b2616a90f01878cc3f3129a585b882db416261fff0ac889de42aa23a5905f985fcc18e6167304c58232c15561fab0bad8322c169608ab0ed58256c5c4a17ad0456832b44f8a1d930f78822243dfa16d30f0c855543eea1f9d1bdc4b89616e20b130fff825b42f9a0bcd14a287bc43b261f890481824cc3f320935040682f7415521e149be2c54f4103927c585b885714162616850f428abc27b8b080105b88571416da0b130488878443de20d0b058585c2c3e160c730b39825cc2ee61f2b0ad58796c12361e73060d8596c13021d93055487a143dfa24190b698f4643baa0bd50ef185f8c2fba081c9ca2c228c2fa529458ae2855143a8a3ef09f22c200416e215c5058987a44152235d91ec2831cc17e6092b184c8768413020a730f39859cc12e61eeb0b8585ab43de21e3311c2c5a1416493d85840082dc42b8a0b1304398342c2dd609810f7885ab43b4216850f198c264164a080b0eb982caa590b169104c88941449b20c7304398342c3c9609810f78833a43b421fc90b4288c16613208191682c5fcc6a0b167305a54941610020b130fff85eb4115a0c350fea85f54700a1d931d688316c18e6097305f9879cc50b230989c02c57143d0a1efd04aa856ac2f560c730bb98792c3e9633f986748586247f315c505b682c4c2cfa1e7d0abe828442aa20bf30bf9831cc2ce608cb05a585e64178a1618917cc78d42c6a16dd0f0a4d3e613020a730f39859cc12e6090b0ac58332c18b6363893bcc200413d60beb0639875cc10e6080b0aa8875443fc215a104c04c5e616e215c50589828142c0a0b24933cc571416261fff0bd6822b43b261e850f7e8f4643dca1554943cc2dc42b8a0b13179c87ffa5f730829040e4dee63f921ee493dcc7dd42da53bb985838221c2db617db05938549c4ca135b985938269c2d4e17c71f5c4c6e63ffe1db5056f4fae62eda17131a5c8210c3e060c83054e88ae62aa61723061685f4a6973176d0b89877f42ffa0a9d0aa987ab46a312f399b1c85eb4195a08ad0f788764c2d0a08890f7e8786476021fc906184a4e62c5a17d2989cc22a42ad121398fe4826027c7316850408858626c730b710ae282c4c3ffe096d05e685f343b261ef10ea28240c3f321f89178082aa413612fd984008316c76b209730bf0879cc130123d9858982b4c11a61e189aecc200416e21fff0f4882a4449b20c7304398342c13021ef10ed085f346132096d166cc202c3ae60bea926cc200416e21fff05f9827ac16a2096d0ed085f3474013b59840087e6c18b60c7304b982fcc3ce6155105a882a4450b1315985838221c2db617db05938549c5b413a5984008342c2e160c7304b982fcc3ce61d511c2cc568450b31da104c04c16616e215c5058987ffc2f5a0cad045687bc43b260985044487bf47a321e190aaa85b4c15820c390a944fa662ac60cb2974ccca042a4d36998600829842f420940954cc24541329329992908300245331e430b5a8b26651321dc69a4cc2dc416263e190fff4a2662db61e86984cc571414221d5905a84bc66100215c504c085a4478312b19846085b9266331d15054e48c6618220b509e8cc33f4138616d29a8cc238c2e060cb29c8cc26142da52919840082db42aca16749f0cc57343b9a2af09b0cc2c1c3e0e16db0eed82c9c2f8e2c189e0cc75643aa12c1984a18c6043c85241985b687bf42da60955052a8570c3f3a1e110f7249fa62b8a0b130fff85acc3d661d929ef4c300412c20c6104a0497a62e261d131b388a504188521e98f268c0227dd3080105a8875441682162104c04aba616da0b130b7687bb43b25) (ReplayFast.packedGroup 6 0xc730eb98342c3f360b2b05f58764c164a1e3305a28ff0254c70c010bb682f9c2bae0bef0ebb8317c3cbe0a8f045e826f42cc2380097d1c200416a208210aa84ee8e1002392304108f68a47471ffd0aa94f68e2baa39a296d1c2fd42bea09d30b514e68e16e215c5058987ffc142208850aa882fcc2fe6080b1566831cc2ce61d7304948342c3c961eab0fcd82d2c11561dab0595833a42b2a35ad0f7282c942caa1d930be682d143de1392385b68d10c3eda30229091c5db415b615db0fed85b6c3bb6083b0ee387c9c3e8e3c011c0a4d08e15f60bfb0f6c879e250470b610ac74c08e2b8a1fff10a18ab0c14220885184c82fcc2fe60c730b3987b2c3d560a0b0be5822ac3b5616d90aca87b943c7216550be687f42558715c50fff85a443fca1d5105f985fcc10160c730b39875cc3c961fab0fcd82d2c11561dab04ad82fac19d20a110442899e42c32096d0bca858d2428715c50fff82214613217f31d9a859cc179a1efd04ad85b4a58870c910f784d10e50860c7305f98c26250870b7105b687ffc1a16098b0f6587aac3f561feb0fcd820744d0616910648856543de217cd060882d442fe616730ed58f40a4d070b6d0fff875442fe61ff30405859cc12e61d73050585f2c3b56095b05cd82cac17d628030aca8d40c2f9a0c111e81c5954173a09549a81c2dc43de21fd1150185b64125209389f01c5b6c11f52e0384ed85fea6c0717ff0bc782d8414bd2a038ae282c4c3ffe1e450b9882c943f120a8512e84a00e16e20b130fff8dbf43fc625fd0f78832b412da0bcd0ec9820cc174616d910be497f62b8a0b130fff85f34190a096d1e8c8b3426dfb0b6d0fff876743d3a159d14be82dc42b8a1fff0f7887f44195a09390a9c85b64178a17310fc449df63f1e0b610b2f4adf61002098105d0821cc18e61ef29abec57142cd216f9126e4a5f62f9a0c110aaa485f610020b710ae287ffc3de21fd10656878e4126a0bc50e908f55268fb080105b882db43c420c910f788342c2e160c7304b98212c1836205499dec200416da2f3d0ea8892f413020873053982dcc18e616730bb98302c10960bcb0acd87e2c2c361fd1136688cf4103924bd85b88a8b41922084b0f788fcf618e60d0a979ec2fcc3fe60c7304b98b0b4149625ec919ec2db43eda0a290e9e85f0c3ad209390ff1856e43b513e3d840082db416a20bf30bf987fcc18e6167304b9821cc3d561feb0ed582a6c14960b9b0aca8c3745bba081d0a9e82da42b5209810614897725bbb0b6d0bce8abd24bbb080105b682c4c3ffe16290660820742a7a0b690aee87f8c14460b5305e68555259bb08010ff08927249bb385d1ace8e7b45eb930dd85b68b7b47ebb26cd10364bd763b8a17ff05088a6742c5e152f0f1785edc179e0b6704ab8293c185e082f0fda85a0c2eb23299043082b6c2bb628a90b6d8776c3b8e1f271e008790a70bb15c505b682c4c3a861f4304978da34142208851566858e461320bcb16cecfed44c59359d8fe78284473da299d85b885714110a17c915668c2642aa215a11316829cc57ea16730ec4877cc3b21249d86088b0745e3a169104c0892344e992f1d840082dc416261fff13bc8e9643aa21ef105f9832b418e6096d04398262c3f561f9b0fca82f3413021e350b1a8764c3a4216331eaa4b07616e20b6d0fff856844c5a0c51053989de474b216730f7885aac10d60cad04b687e5445f12ded85a888ed42ed125ed8e9e85da273db080105b88571416da0b130fff82844465a27791d2c8554417e617f30ff98202c18e6167304b9875cc10e61e0b0f2587eac3fd61f9b04798282c16960a4b0595898b419d235ad0ec9822b412da17cd0f7882d14701a0b250442820c47f5a16b904d8874842a42093505b48580c40db1d3d040e4feb610020b6d14d68573c2c061731040e8260411ca08290b604d6b62b8a1efd0f4285862535b15c5058987ffc465a27790aa882fcc2fe60c730b398792c3f561f9b0bad82d2c19d21d930456878d412da17951d80858642b9e0bc505d1824ca465b080105b88b2142b89352d840082fcc559a0c730f148a632425b17130e898544c124620c09316ce16410013a2d84ec822e2545b08010ad0855a4785b1e210ea84b0b610020b7105b6821cc1a161feb04c087bc4103a15a10648856a457692bcd9fa685c4a679b0a830aa948f363ffe1e8f0ec68313a6b9b1fff0feb876343d6d29cd8b898744c2a26162310604bb3618e61feb040e49b36619a0b6c9d66c224410b12acd85f985fcc18e616730f2582d2c519924cd8fcd8764a719b0a1111824a33619d208189866c5da419ba15689fa6c54cc2e661f0c9ba6c316c4fd1274d840082dc416a21d510ff08304413223a009aa6c30043e420ca10f2c4a5363d5a1f3498a6c27945531214d8b6d82c1c55312e4d8b6d8551a6c9b0b071e288f002749b1d95065a4a93610020b7104f582fac18e61d7304398342c101609810f7882f8416a12f8d84a185a1c13b60bc69dc6c554c1906164299c6c2d4459b2156c9ec6cf1442c4d2d8d8b6d82c1a6b1b0b510ea887f844a29298d843982602631b168317f2486363f120b450ec94ba362f92082e9b46c7e3c2f92092e9d46c5dc43b8a0849062483192791b31510eb64b236613209811246cfed417e5388d8bb685c4c2a461e2317004fc362e261d130a898f8843c46153305a388c362aa63d0d8eed87c9a5a1b1d590ae24d43659b230989286c31cc1795390d868587bc2521b0b710ae282c4c3ce609730b858316c3de21d9306428251457e93c0d8bb885c4c119a0acd04fa4e03616e20d0b04c58f5543de13ff584058ecd43ae61eb3059582c9257eb15c50439879cc18e6097304958316c586939f584018546253eb152305fe8744c57aa0c42977ac30042cb216a1062c4ebd62f6a1e42957ac31743ca932f5840085f2476021d4b05a5831cc2ce608730625826042b421ea90ab44ddd63b8e17c70b6d8776c2a8e237584938e6427aeb15c5044285f242ad2397584258312c18e616730f6585f2c6ceb))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x36551cc88a3ee69360bfa987dc8c6c2b8920fb85ac857127ef717ff04258546c2ad20b69051482cf266f7170b0f7848dee50a60c009ebdc2dc42ee21fff0f6685f3415121ef110bdc5a242c113e7b8ffe82a74556a1552933dc7ab419653a7b860085dc43b8a08a11aa6875c4158a2740923dc30042cc22052943dc30043b8a176d0b8988b043c86263b0b138789c124e1d270b6d8276c3bb6083b056d822ec10f6157b047d8269c2b7615c70f0387cec7042379b04a08d76c2cc209c10f6082ba43ae2353b0b9282f4c18b216590aa98300c2a6a0c1d0659859e414d1353b8bb8877142e260c651d4685b142c1215530ee982a224c77176d0b8988f6c57b615470ea382d1c3cba1ed30b6d8276c3bb60a0704e3833ec15760c031c108d76a57b71dc504028744a47b71dc50b8982014728135db8bb8877142e261ffd0aa985b1418ca1785048c858242f221658956dc2844533932db85088f8f245b71fff0eda85a3a59b73e030ee34d36e62b62154926dc576c71b73d0d1e004a36e2fe6258104aa4836e2c4e1f270fa389d6a6eb709911e5549d6e3b8a1ff912f44ad6e4fe6329899adc551c168e16db0eed8589c3e4e212c9cadc79741539295b9fcd8771262b7080105b8827ac17d60c730eb9821cc1a16080b05a8875443fc20c1104c885a443de2087704d7826027f37329904028aec26f370c010ee285c4c19421f211aa6829642d8a23a305744966e10020b710ff58306c2c360c7304b985dcc17e6170b05b9875443de20c9104c04b26e188e349b8b6d8589a49371ea904c04e26e1096151b136682cf42ed13f1b8ad682a0c7d31371b840e82cf43fd60c730a8d4cc6e2ce617ca918dc221418313d1b85148e46c2ad21eb90b6c4e46e16da0a290b1c826742ed13e1b840082dc416261d9315fa87e6c2cb60981063985dcc17e61f0b16218754250370b6d1fae85da240370bf30bf9831cc2ce61e4b05a58afae19d20c1899f5c5e1c104e16a30bfa4b7ae197616bb04ed85f6c19f60b7b1ba0487ae2d2209809f75c200416da0ac913b549bae2eda09f50afa879742a6216a29e75c57143b860a850b69493ae2b8a0b5904c74a3ae2b8a0b5904db483ae13020c290ab44bdae2fd617730b9549dae10020b6d0664855a4136d236b8bb8877143bf215310632875c43b0a242098b5c33542daa0a2d0b884b9ae5b561d67066787b3c3a9e0875194c82b6c2bb61fdb0b6d8776c10761dc70f9387d1c78022c189bd5c5db4164e1f270b6d8776c160e0b4711054b6ae3b8a284b055282e943b6617b3151588cac59563f2b0f2f821d413ca32ab994c8853415b53cab8b488a9325957176d0b8982df418be0875194c8dfcc14853f2b8b898554c164e16db0ee38acae2d0617b5052148cae180217710b8985b842bc217170f4b82f9c2aa6087504f282c9c4c5716d50b6d82a1a54570c010bb885db42e261d7d0401877f42b062bcb0f70827843d2e16590aa989f2e19f609db0b934af2e180215c50bb685c4c5e9615530b9387c9c114e09db0eed85f6c19f615db05a382dec6a9a3299054e82ba41282082f0b2f831642cc20af90bd48924c151d2f4b8bb685c4c11860cc3056185b0c2a3a1e5f05b08279410c23299056d87b6c2bb616db04ed8776c2f0e0c7b067d85fec3af60bf50574831c418b2157905344a12e2ee21dc50bb685c4c491608c3056187a5c17261e5f194c821d413ca0adb0aed85b6c3bb61ffb050385e1c3b8e0abb05fa8250c704215710b188200c2c120c451d104922e180217710bb685c4c681616e10af085c5c17ce087504f28b02c3bfa17fd1f058790c150608831485c554c153a3bd50f934f82e2eda1dc70be385b6c3bb615470f838882e153a1d1504ca4b02e5f1a16d49a05c5db42e263bf30ebe82df418be0c4317f9cca646fe71dc713f9c5b6c15b53bf38ee285c4c6ca616db056d822ec10f6157b047d8551c164e09a71c108abcc2ffa15530b628d2e255e70c010bb8877142eda34331eb98770417ca255304a082a743e4a0ac505d88220c2c120c430b188a74a46e734350eb84f5ce180217710ee285c4c59661f250bfc827e42ae23bb30616828b42aa616090541856b41886354d1a8c82f1c12820a6904ed857043d820c590fbd82c6415d13bb386008a6cc178e09db0b438cb4c3d8209410b418d5325367176d0b898310c150608830aa982a74682617231959c7a9c2fea1ddb04234b2ce2e2626330aa9830b47e6a0c010bb887714178e17c70fe38276c3bb617db0b4382cec120e0c65056285ed42c1209d50b188f8ce3d822e338eb882284128126338ee282a0c2d8a0c43063287f1c2fb609069a19c30042ee21dc50b8985a942e4a255317a98250412621ec118e9830b4145a15530b0482a0c3b620c4314e9cbe543ae131d38b8988b4c2aa60a83062182f1c13b616871969c5ed413a922d38bb8877142e2608450ae9858242fea1db10fc38c1543ae12f538600877142e260ca10f908d53410b20a83057487e142aa52553860085db43b820be504a082a741106354c9b29c57143ff60a070bc38771c104e3f1304178597c15f23f931d714a14e19421f21042c4814e3f4209409fc9c30043b8a176d0401877f42ffa16a31c498776c2bb60b47054e8220c3c8608d50faa85fd42ae209310b18825c412820c450fd083194151e1f451249cf44c115d38938b8987c9c2aa60a831d7a4fc4e2e260875194c8790c128615db054185ff446193d138ae2823f42f9208851f09876842fc22acd05a84f84e16e215c5197a82044677a0c5113168e96457ea1e450f784d04e2e261dfd062182a0c45713013851682a22402716db0aa38d8625fc70ae9062c4df8e160e16db0aa382c9c7802361891f1c57146afa39e3057c89df463c539e38e8782d84105d31e384008938c14021fe104d08ab8c16a13ae38b418310a55c715c504428d4b245c70a9d1e71c7d1c10761fdb194c4938e10023f6315be8b23261c70a8f1071c7e8454c53f639dd18770c16e215c5058987ffc1422088517d182fcc1016) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x179b0509499be16da0b691acb85774510d226f85898212c2c960c730eb987e6c2f361d930ad18304a7f5f1dc505b682c4c2ffe31370ef6829f42cfa1e7d04be855f4162e15370efb82dbc163e0a3f065f85afc15260a2f0efc8c83c18e608730af98342c3d96082b0515855ac3d360ad919878ccbc451e17b505af4acbe19060cb29997c2004451e0b5f1ae7826045c5e3c010f938776c2bb63299042f4b8be16e217710ee28993c10be2f4f10e7829145f9e1ef10f04820442c120951056282a44119d2fcf85b8877143ee23817046787d14155e1ea90b9885ee26b9f1fc90bf085da41432350506254873e2ee21dc5154787c143b0a217b05b887bc41022161904a882d2c2ce60c4b0a95857ac16d23fb713a74bd3e11762b7114a749d3e10020b710fff87bc43b9a08110eb6825442b6a1e210ec84a53e15761ebb0eed820ec168e0ca71b5b4993e100215c50ee287ffc3fe6080b04b9875cc14960b9b059582fac2ed20b6906098284c3f92098105908548415521ea9046782abc3cc61f45042f8aa3c3e0a0b250ba287cb43cda15750b064aa3e7a0e3d011c4748a3e3ffe09cd0508876d451b63b0e9c47c99dc704208bb0f5d85b6c10761dc71387c329c58313b0f8fff876d46131330f8ae2877142eb208cf1c0b85a141022161905a5859cc2fe60c4b0a958254416d21e9905924c83e10020b710ae28771417e6084b0ea5824ac2b36176905b48304c14260bc90fe4822a413461ec319db8260414e61e730b39825cc3f160ccb0b858217c59ee175904678e5dc178a168515db85e6259ef0b710bb88571472ee1f050b4285fa43de209510b44822443d2208cf19bbc5a0c5bd61609051882ae456b609fa9cbbc2dc42b8a0b250b0c876e4102232210ed4499de3b8a3d0706328f404140e09070b6d85f6c164e1fc7160c4a1de2ee208bb1d408e09a7f6f0b710ae287a64164a168515dbc7a443de133b78ee282aa43d5208cf055787d1410be29b78bd8875e4436f17fb04ed87b6c653136b79e808b0624d6f157b047d8bf8a556f0c010ee28569478020b270f9385b6c3bb609fb0aed82ae47e6f1e3104a04bcde16e21fff0f3687cb43de2081104a848cde15b61fdb0b6d820ec3b8e1f471e808250a626f080105b88571416da0b130fff8a15c2ed20b690fe48cb5c18e6092b04f58566c4a4e0c130509820742b86081b060d8586c2ce609730bb98562c2e160c5b05b98764c13020a330619854843c420b250f3687e243e121ef0996bc200416da0b130439855ac2dd61feb04c082074164215210ea182d0c2e860c931293878343b360b9b0b39825cc141608ab0f35877ac58ae16e505b887ffc139a1d6d0f3688d9c136a1f710b564b15e3ffe08f50b7a877342fa1285785b68212c2c960c730eb987fac2f362527040e4ae5e1786082905098da9c2ed12d978f428764a6b2f319704004965e2c3609810bb982dca632f176905b487f242b5209809b4bc2db42ade0cef18bc824ac3a563c978639825cc3fd60a4b05cd8207416d215dd06094fc5e3cda081d1ba3827aa4e2f0b6d0bff8dc6a562f1ff304a84cc5e19960b98918bc2dc42b8a0a730f39859cc12e60ccb0b8587bc43d2215450fcc4d85e2eda17d30f918e602542f17b506418210a442f26270bb64f05e2cba1728960bcc61c3cd9341785b889f9c2b89381785b8857141a1608cb0f78855143d22179893f3c342c64422be7858987e6c2eb609330ec94b79e180217710bb68ca642da208b90b9c855742e512ee7848787adc653126e78adb8315c65312ae78ea28764a65cf0801167382db279cf17ff1c4d4b39e3cca156504d78287c4f0128e78b418296261cf09510f48876a27ecf0899050c4bd9e10e60b73063985dcc1096161b143348d9e2b361d9b0639859cc18d60a0b0f358bc9c2fa20af49f33c771413f61dc7041387ce412861fb30bd982a8a78cf176d0b898230c2d8608b89c33ca3ac7dd528678ae282d6450352067856d8ca627f4f0a9d0b1e826526f4f0c01055082652774f1f2715d3c776c2bb6329891d3c5db42e260c830f818a42a4b4f176d0f8185a0c2dd20a9d0e94854625d4f08c50b044da9e52a2164a9353c5ed43e060a429553c2c44602532a78e8c8f00478a2177a9653c56c42af134a78ee385b6c15b6247a9453c30b4114632b31ca24fc9e185a39449793c2db4162617430b3a4ec9e3f1a36549593c2f843de133278fff87fcc3bd628089693c75b4424e156c9293c2db416261d4305a18204a424f1fff0ee685734630d36278a91875724c4f0a9d1d13c551c168e16db0eed8771c3e4e3c010b214909e5c0617269c13c771415f60bfb0ebc82de43df21ed89be3c2db4163e169f040e4af1e18020adb0abd823ec12820ae9177a4971e2af608fb057485962638f3b4706004871e2eda0c7d054e8b9343d8d26c7857d82fec3db209789963c57142ab217c913664b31e2c1208450aa94931e2c1215530ab1856b4196520c7843d82fec18d21d789ba3c31cc3fd527478b6c828e2768f0ca106344ad1e3b861d9299a3c31cc109523478ee285c4c164e09a71e008554c19061ead0662832ca7c8f17131e008ee326c8f1fff0acd88e1c17352a4786098284c448f15a30ae18764a588f3c011b404d11e2eda17130ebe82df414853047856d8576c3fb616db0eed820ec3b8e1f270fa389402470f0c7304b9877ac3ada156d0be682f34630f0b71058987ffc1a161f9b1ae849a1e6a1a1d6c9d43c2dc416a21d51060882e243de12c878581824ca690f1fff0eb68a7c42ad928878609821cc18e6159a9f83c7ffc10e61e730639825cc17e609eb0b858e0227a0f1dc50aa382d1c2db61ddb050382aec420f382106324f81e2eda17130f2e87b4c15453a0785938329c2db6083b0a9d87aec7ff53407847d833ec2db609db0a9d832ec7ff738210eb84bfee16e20b130fff87fac18360c7304b9827ac2e160c5b12fdc75b42ada17cd05e68d74243f71dc50afc8f3ec6caa39910f6c8589c2db60afa917dc76d43ffd3cfb8ee2857e412f2) (ReplayFast.packedGroup 6 0x16970b7782cfc3f7e1dc53b08c201443d23298b308c5dc44fd21f9b052d831cc3ae60bf30ea58552ce0220c0905048565c98231e4d21f095046d9c21e431f868589c2db6154705938da02e023080105b897f8411c20ce104a857f86fbc21dc521f08783c3bf209f919ea874bc3d5e3299119b823f42f922f3515f550f86100a1dc4bef0dfb8479c649e10af78ca6415b615db0b6d8776c3b8e1f271b40527863c9a61e12b708790ac3c317c70eed88dd2fdc308bf0f268ddd43c863ce32b70cf884cdc32b5b0b1351b862eda09e50efe8fe9ad5c31ffd05fe88e9ae5c317fd0efe88e9ac5c317fd1f9350b863b8e7ce18b6d82b6c7bd16ce19160893944ae23a26aa70c2db419522f350ab482b643b3a1fb90fae82072a1c3176d059387c9c2db61ddb0ee382d1c5e820942abb0c57141626152b0ecd9c20416496b61a2b085c3a96c30b6d0fcd8316c18e6097304258306cc0c20b690bb48559ccac316a917dc515863ece317930309a58612e61d2aa4b0c20a42ed17161b0309518412e61e2b0e958316c613d6e6185b682c4c3ffe175304e18fc5a8cc30b6d05898212c2c960c730eb987fac3f36179b0ec98284c182609c30bd182072a8c3176904148200416da176905b487f242d520aa92ed0581863ce60a4b060d85da410527aa0a7d0c2db416260afd05a9820743f461fe2add0c200416da176905b487f24105209a90f54976864b2e081cb6d0c2a0c18b14da1931a85712eb4315c504429868418e6084b064d8566c2ed20a1304148288ac3430b130fff87fac3f3631870ec9879b4d5421d9b285082e6af5430b6d1acb82072d5430b6d06098284c2b4644a106768288c1536169b0b39825cc2fe60aeb2f905128616da081d041485da418960a4b2850c59cc12e60ceb0ff997c86761e082cb790ce60419694f2194ea82a32ee4317bb04fd85ca415714721840082dc42b8a0b6d058985ffc3ffe1ee915cb8dfbc90420cc90b648219c3b2e17011f758212c18960a4b0b25831cc2ce609730eb98782c1a16098b0fcd82d2c16361d2b0ef585e6c18260a130ae18764c3b460ba30519830cc13620b250f36855b42d0a09cd0f78827f43f120a51050c5208610020b710ae282db43ffe79810b4085d443ea208d1067887e9c172e1757056b830dc126e08b70b0082c0411e255813aa09cb0418e615f3051587fac3f36175b040e8c5bc2ed20b690aee826a43dba16a9060982e6c12e61ff30e9582c94613e17e90499822b43b220950b960c57143b8a0b6d058987ffc1096092b0acd85da416d20b2506098284c179217c9045487c143d0a09a30aee87b0c3cae081d1677877e4183609cd04b98775c18b61d9305d1830cc2aae156d0bd887ad413ae17711d5f87712ea830b6d058982914ac820c7304258566c16d20c13050985774146615c32f20c20743b260c1b04b98316aac831dc505b682c4c3ffe0a2b0ff58207462de32c70bb482da43cae0bc9045485774135216a906098555c2e8a0a570ecd87be43c6617590b39879b42ada08ab0f35827343d6a1dd70b728275c2dea16830f6189adc2db61dc72ec08aa3c10c22ab6aec0c77142b4a1e433ac0c21845151558185b6827ac792e1deabcc0c200416da0b130fff89a7c14ca16650ab285b9c13ce16d704bb876bc2c3e1d1f054f824043e0209ed16cf87b0c2b861fc30be78affcf80255012840879b413d61deb0639825cc3f360b9b0ec99c20614660c12a840c2dc416261e330ec987e6c10b6165b0639859cc2ee60bf30425859ac2b361f8b0f8582da419ea0c130f78876e412121da93a80c7a6412a155018ae282c4c3ffe46010f369f80418260c330ec989f1450ea1f9abf00c57142b360b9b0639825cc630e1d2b11c25180616e215c504f585fac18e61773068585cac840323850f785f00616e21fff0fb89200418e631870f36857ac2ce60a0b0f359400290030c0b0b35940062fa20cf4b000c2dc42b8a0b130fff85e24168a32b50f364affe2b8a1dc5058987ffc3b9a09cd0bf78e9fc3b2634990fcd8216c2d120c730b3982fcc1096092b0acd8562c3f16176905b48304c179208a90ef7877e476fe1db913bfc55143b513b7f8ae287ffc164a1f050bf4895fc3f5a0b5092bfc5dc43b8a30e7065482ee4129e1f890bac8224466ed3a7f85b885dc42b8a1dc5058987ffc6ebe0c1304d1830cc14661da305d185cbc3df234bf0f788342c18e6084b0495827ac2ed20b690592855b4179208a90f82877bc3d6a17b11d5fca6dc149a08a5065282a94118a26de9a5fc57143b8a1fff0b448d0fc16d2084b0525831cc12e61e0b04c5874ac3bd60b250ab687c143d6a09b10ef785ec43f120a4d0f488253c2eb21f4514db8aa3c17523c0110a88e81a687f08a9101f85da410960c73166f480fe2ee215c50ee287ffc17922cdf0639824ac13d60b250ab687c143bde1eb50bd882934536e08a5065282a944dbf2f4f0b04828c415721d71182a857ea59bf1e0b04c585e2c2eb61da904d88be7c11321f8897afc5ff42fa5375f85b8857142b360b9b0bcd831cc12e61d730f058342c1316178b0f65820ac2eb621270ff9874ac2c961ef1056c85da416d20b450592827a42fd22f9f05d1821e43d12095097cfc2c4c3b522b9f04198e05a573f32e70499826c413321f8896cfc284c3b36179b0b39875cc14161e6b0b2585da42f922c56934fc200416e20b6d138f8c5bc16d2266f0aee8238419c225ef06094c27e2b8a0b130ec985d143d0a0b24938fc200416e20b6d05898a15c103a176905b487fac10360c1b0be4831cc2ce609730acd87e2c19960c5b06098284c2b861d930519820cc17463137067082b841a0217990ed44dfbe16da17ed0ff68325c3e6e1eed142b85da42f92313692f7c2e6c12e62b1694f7c5b943fb216f490f7c2dc42b8a1fff0ee685734424e1ef1157482d1457cd3cef9e008dada59df0b6d058987ffc18260a1305e18570c103a1feb060d831cc12e609eb062d8ddc43cd93d6f85b687ba47f5e16ed0f76899bc62df164b1137875cc2b86)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa9d0b5e877f412855fc9a7288212adf931ef104169772415a60b24b3e4c5db4c06216bd054e56f262b8a0b13064287744164a15390f198208c55d15dc98ae2879144efd4dc985b8834242e1216c0b2e4c2dc42b8a0b130fff87eb43b9a15cd10c687bc2c39315c505898764c105a0945064282c92ed930b130ba98234c14b946c98f789eb263b1209890b905ab26723215c4a564c2dc4171215890b9058b2616e215c505898764c105a0a330f8482c92a9930b710ae282c4c3ffe084b06258292c2c960c730b39825cc3ae61f9b0675874ac3bd6179b05098304c13861d930619828cc3cda0b250f84820b286930b710ae282c4c3ffe084b05258592c50ae0c7304b9875cc44de16eb0e9585e6c3e260a132330979263ea617530592879b42f1216acb324c59343ec617b10b469a92659361512a524c5534f56172498bd8875c2a4931dc504028784a84931d73040588c62b893081105a85b126549a1d6ca624c2dc417e62f190ea8879cc1322097319bd5a126fd121dc4a424c5934d9a26a892df88b062809333470ff55fe263ffe08730f39831cc12e609eb33c4c316c3ada68890ab656e263bd65d88b5c4c7ffc3fd60c1b0639825cc13d60c5b2ec4c75b42ada4d8985b882c4c3ffe172d0f968e9a2f31325f11c13566263a261df50f139c62613b61f86a8c4c2014f91161898be48c3ea83131683114c5fa26100a5e08af44c2dc410e61e730639825cc17e6170b05a889d243aa16a898ee385f1c2db61ddb059390a26124e7c898b2689942b9130b7105a88754417c24530aa44c2dc416261fff13f4897eab11309731ba65a22616e20b131ee887ffaa1130aad0f785822650f60c42a044ccc9c3ad97f09a6d085da2be131fff060885f3412a9770985b8857143b8a0b130602828142c0a1e05067382d5c3eae087704d7879bc2ade1d6f067782bbc2d266871290485de42df20cf904f78773c3f666e090bd75f8262fc20b50af04c55349fe16e098ea68ca6415b615db0fed85b6c3bb6083b0b1387c9c3e8e6f90a904c7714f3e253f104f787ecc816217aea604c200416da092b0a95874ac18e6167304b98232c16960a4b2a98974c41302271705549ecc29fe36ce136688790c8e622c18a3f8c3134ebe25bf18593943842db60b631cf854fc62b8a1fff04d9921c4164a30750ff5537c640260b06baf8c3134d9a2265115ea8dadaf3e31dc505b69b9c4cae209ef0fd990f842f5e087528789f3c410e60b73063985dcc1096161b05b4820742d52164f0bac955c2c5e31fdb1300944c2f9e355710400877142eb2164f3030825cc2e960acb2a988260415520a910acc543c63b8a0b6d0bff87ffc3eda6d7126b8831cc11961f1b2ab885d642c9e15b53030820a41a0609730bcc85d2c14a20818b6b8dd9c4aae14d7184258752cba615571862690b42cae315c50fff826cc164a092b0e95831cc12e61feb052582e6ce0e2281ab738c7a3498e217aebb38c20043b8a17590b2798184a8c20973042587fcc2e960c730ea8954c410e66c7185488260298e31dc52238827bc3f66295aa238c57143ffe09b335b05a1c6ef62086ea438ca15416d9707185b68da5c10ba0a12a038d724416d97fb18ae287ffc164a2f6b0eb65dec62b8a1dc50fff876d499621779049285be413de1fb3335885ebc3a9a573104e689a1a9b6317710ee287d8c2f62164d0a898589c124e1d270b6d8776c107608bb0f0387cec70421d710632828c45d4d66b18f468a56c2f5d7ab18fb185ec42a6215130b138749c2db6083b045d87cec7ff56cb1aa9882602996317af3258952c6774e3c00b258cec3c2b8a1fff0405875cc16560b2504d9827bc81630c4d14ad5fcc610020bf3042593cc63aa21e2105b455cc614de3009194c51cc67b1a3f0cbd98c5d743b315b318bb68771c178e16db04ed8551c198e5931054e574c616da08290bb487a74183155318fe485f841031453184c887bc2f2630aa904c0564c62bca1dfd0e91998c2e26317e10f0c544c615b615db0b6d8776c3b8e1f27160c538c62a8e16db2b18c771cc06166318b4e8757417923ce6ad18c77149ba262313e18820142d6d62318ee282014132d7c31b61890f8413dd6c318ee29ff443c1e1ff93f28590c62eda17130efe85ff4153a1ea30aa98258c2c2560318f219cb8412857fd18ee28201467aa1df904fc87efc137e1d2f0f579368457ea27e9224887e6c14b60c730eb98752c2a964b90a6e8d0b442b2e1fdf04f78265c2bde1eb70b5b87efc137e27e90fcd8596c18e6177305f9827ac3e16171321a882b7c774e72d13568c790c61020942b968c771c2db60adb177350b468ca2565126a89b346c8a21712a668d7d44e9a309430ee385f1c4ae216db0eed8e89c164e092737c854346164e0927132850346564e0980bfa8d5d44bea322c10efe85ff4474e1e42aba8c250c58161dc712b8822542db61e87065a5cd4616a217e104088f86a86a31fff04e6876d4750e166ca6a8da5442c4e09270b6d8776c164e17c714445a5463a2615133b288771c2db60b2713285f94613ee080f26d08fbaa9ca30c7304155d94698a2176cab28c2b9c11ae3298a328c5db415b61fdb119b85b6c10761dc70b1387d1c3c861d132a288544a98a31e4304a195146147a395ab228c551c168e16db0eed8771c2c4e1f272828c790c12861d130a8987b4c66816f918bb685c4c3a2615130e918248c43417b918a9c87aa4d7230bd104c052e4616da17c9179a8f39c19d21e9d187d576463b8a17ff2cc88225c2e6e08ef049f9d8442f7d599185b882c4c99220c050f02879bc13de1e4d04d090f84d9c21e4304a18fc3411fa16270b6d8551c164e2c19043782844761e2d050b0c572463eba0cdd0fdc53246c1220b6f051f93044137d4491840082da42ed21ea9061482602e1231e4335708250ac12309a1060085dc43b8a6111066887b443fe2080904f887adc3c9a08052588c5c4c3ffe0bad36708790c12863f0d0b138789c2db609db0aa382c9c3f0e0947160c8e2343bea1dd30a9658446cc22) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x54058ae287a143dfa16d2bc02c5ddc41f6700524bc875dae00b15c50fff82d24bdf248f905b88571416da0b130fff95be44c5a08730539879cc16e60c730b39825cc2ee6092b04f58566c2c560c5b0b0d8284c1826081d0ad187e8c3b26309f0fa985d4c164a17890f3657be690e2161b0bb982dcc4c5956f9a47c82db44c5a1da10439879cc16e60c7304b985dcc1816088b0acd8316c2c360a130609993e6c6f2081ca27cc2db416261feb0fcd9516291f3262d387cc2c4c3ffe08730f39831cc12e6092b0475827ac2b360c5b05098304c13860bc30ec998b2418661e6cb1bcc2db4162616a90ad182b7455d223170fa98570c3b86175304089a5e618620888a4bcc200416e215c50ee287ffc90f209590bac82edc16927cb92fac9236412e648710a9e87fcc2e16174b0b0d8a15c2ee60b73321c85a143de21e9104a885fa42fc279310ab45a1e611225118a43cc57142ab27cb904b985c2c1296174b0e958e744beb247b9246c9dce28f731dc5049e921c42a7a161b142b85dcc16e659b9395c82194704208bb0f5d85b6c10761dc7065392d62b373080105b8857143b8a1df904fc85edc3f6e08850be48bcd4164a15690674879143d5208190f7885844130172b9bf1c82edc2d067f39365c5f2e61836487130305b2e63b8a5f593b9c824f490e2318d060d8771c12e616db0b85823ecedb21725062c5fce63b8a0aa51e0089f2c18b1773985b88571416da0b1330309560486925ba1134f825cc4cde1e2b0e9582bac18b6081d352c87fac10360b250639859cc2b36576105098764c613e178937305f8e691b2093d243887fac18360a1b0b0d831cc12e61d730bb982fcc3a960bcb047585c2c18b61dcb05b98e744c8721f05281c590e6100253f13854960e610220951054882a64d96150398ee2937642f663c01059385b6c13f60b0704139af6411ee09e504a68aa62d7b315c504ba82a8c3e7217b7044285f243f862f351b3a537662b8a1dc53b6c85b6c13f60a070ee38209c18ca0943052294fc4110a6a590bdb825d47c0e1f38bb6cc2dc42ee215c50ee2822ec164e4b5905e387f1c13b617db0afd8241c18ca0a4529f885a14110a1ef10bdb85a2445021738b46cd02243ffd48d9b030825cc2e1639d12fac9fd66fed25460afacc74f4572e7fa8a7acc300412f215790f50831a28eb30c8335ac9396452996b598641899ea96b36ad10b895cd66120e51290bed85cf43f8e6030aeacc57042e516d59845d832ec157616db04ed8776c3b8e15a705a38d2e42c8571598ae287ffc3d0a168504168b05abcb32b710b215b9663b867458a72cc2e9c2fb61586ab2cc77142ffa5f68a32cc7714170a0923045c5a9662b8a0b130f4285a143b26082d29545f1663b0a3a80ae2cc77143f6617bd0f095d1662f8654598ec98568c103944598fd88b602f0b30b710ae28566c17360c7304b98342c3a5639d1151057e66150e41990b4353e66180215110f1682a242f8232d2bdccc5e8c18255b998bb885c4c11661e4904e254e662ee20c890b8850e663fb63fa9041d87d1c9b33176d045e98a62ab330c010bb887c9c194e1ddb041d8576c3d76094105c885822833316db04ed82f1c8d316e999e0090a64114e16e90bed82dea8d33154705938f004d533176d0b218250c3fba629984de82a7285331dc50ad28ca9ab9330b1304258592c18e61d730fcd85e6c14260c1305d187e8c3b2609c3142b582663b8a65690b895fc662d52081caf8cc577410396f198afd8248c3e7177198ee28f19c197215850b945ec66ef520842ad8cc5dc42e2608bb059393464e2521608a18cc7ffc175a092d0b88827529a33171305938269c2aa61d6315975e4667e7a09eaac8cc2dc4162646190fff5c466ec320b70a88cc56c49251611985038241c2db617db059387f1c7c8d761986858262c3f121ef0a30cc5cb43e5a2af0ad0cc5dc43b8a176d289499ba4c43317710ee285db42e26603128708771c178e17c70b6d8276c3bb615470b538249c153a1d230f098758c2aa60b852e948ba9c18c957e98ee285db42ffa1dfd11d3937a4ef520a9d06628758c3a8e3d0704ed8569cd9d14de98ee285c4c2e7a176330188771c3f8e16db0bed82c9c134e09070aa983314d9d20c64b774c22ec8c5216db0b9e958c2cdd316bd054e9d4a42a8e0b850b6d83194154e08c52174d74a42c117ce98ee38590ab9d31ec305095b3a62ee21dc50b928761419661dad0b045e3a611761ebb0b6d820ec3b8e0aa706538fc9c7c8d7f69aac090d22bed30b851f935bda6fa521608a7b4c2dc42b8a0b130fff87f342e121d93040c92da63a8a0ce8b9b4c22141649536985b887ffc3cda1f2d0b9687bc44f8a15d10b0882222cad30bb30ad98554af2d32b973f348f5bad2d309a90631831e2e2d31dc50632822e414f209d8bf34c2dc42b8a0b6d0fff82214c0c217c904b985da42e161d8b0e95877ac18b6084b062593684d0d20c730b3987bc43fd617cb0ee682074b7921e6cb434c2dc43ffe09890ec485e24cb921e6cbfd4d532492c15fa98bb682a74438e4e30bbd4c5db42e261dfd0bfe8a42af7530b71058998184a8c2522904b98212c189639750ba5831cc2ce60b530f0c87b2c2f96090913a3566a62ee208bb057d82fec2c121ed91653506a62e2617fd0aa982c9c2e4e1f270b6d8276c3bb609bb04c38576c146264a9054454aa616e21fff0ff58306c18e6097304f585c2ca1121e6cb254c30042a22175504a087c543e420cb4b854c2dc42b8a1feb060d831cc12e6092b0b858a882ee5317130aa987a8c12c61e12bd94c5dc43b8a17130ec282e142c1215532194c76b469c97d298aa9974a62ffa09230f1685f4aea5323a7110b554a63b8a171305c28748c2aa615630f09524a63b5a0948b894c76b42aa5512985038241c2db617db0aa387f1ccf914e29863d85fec638e1e78b314c773411114629845d82aec2db61ddb0ee382d1ccf91522985b8857141626606125b0825cc3b26170b0e9587514840144298bb682b6c3fb616db041d8771c3e8e) (ReplayFast.packedGroup 6 0x8fb057d82fec134e1e070be38b11c3d6a09a10ee2990d43e0a09a52e1a8753c5e6a53a50457570d6918a0ae9376a94e94ab2a08aeb21ac7714912a0c64bc1ac57143f1a38a11b2a8e644c28a71150b138789c124e1eb50b6d8276c3bb6087b057d82fec134e15fb0f039b354105e1ed9067c8b3c413424ad50b8c85a0c188651d5047e8971c2f92088504488806c3aa151d58bb685c4c53ea3e7b062157b562f6a1d9eb76ac5db49b42213524b28cb1c11522717062c85a7446014ad58ea7953545e6a21350457822a43ec621fab66ace084b6894cd58ffe8969c188554d585b885dc42b8a1d4f3daa859142a8a0b5d05b1822bc43f615790454821c47ef6160906398782472194755bad285712f6ab15c50ea79dc94eca94b558ae287714148a17252512820bc19f208853f12535563b8a3d0728aa8b6848aab0b27065385b6c10760a070f5d8841aa2ab1dc50b138249c2db61ddb045d8781c420d76558b22822baacab1dc50b8987fd4b4ca0b9f2b729c454d12a1f0504d285c948c2a0a8f302a8551c168e335b0b6d8776c104e16270f938744c539a15d30f51581562b8a6a8917b29da542c4e09270b6d8776c15f60bfb0ec38311c164e09a70f0394e943cea45c50457820bcf44a0b593bf2956562b8a176d0fe285914ae4a1d4f246285f24658e5ba10ab489c5c1152169d118089adaed2b15c50bb68744c2a2645150fb182d8c105e7a25045782a743cba0c4305ac9d2542c8a5894ba4ad368457ea66250ea897f94b12b16830ea75a256812a48958ee28329470423d0717b2502563b8a47151e8383194140e1e070b6d8776ca1a1471585229245466b62f65228a8589c3c4e16db04ed82b6c15f608070ec38311c2bf61e752db2514562eda1d130a898748c7e814915a70a820bae22b153b0f9d85b6c1076154705938749c4ca14e158ae291854151e0b59210a5185648f60adb0aed87f6c2db61ddb041d8771c41b542158ae2833e42b8a08850be49df949b4208af0bb489b342f6227170eb88308c13a23cb4b00ac30042b821ec1058c57f9610020ca90548883aaefcb08010ae2822142f924da115fa99894545a7e0904c054f96100215c50aa382d1c2db61ddb04138589c3e4e29cd0e898544c3d861ea30fb18754c115e08850be49368457ea3cb51d9a8a8b4d72156e58ae287714127a243534d28551c3a8e0b470ba387d1c2db609db0eed85f6c1076153b04fd8281c2ff60c0705238569c15761f270f7d82e1c3fb638210f3a82d64e2ca0a450b9296d94105e0cf93cb256d96180217710ee29b594128208a139e2875c4158a2280b6b2c3004138215c10eb885ce42f6209d8bcb2c5714105e088524b2c5f24fe1171658ae28f41c3e0a53a522e29e894115e082f233287f14ae4a5ba0a332d368457ea4490ad32c571412ea49a505c682a3c2ed61f6b0639825cc3fe60b5905a887544a34a1d4f054887a44ca8968658ee2854c43b0a67a534d28551c168e16db0eed854ec140e0abb11b559e962ee2365512788bd9448421d70a5d2c7d8c2f621578a9d2c7d8c2f6215790eb8874e43db16da58aa9936962ac66b58bad2c2fcc10160c730eb987e6c16562c34b4d2c92a42ed949a58bde8c02448f551a58bb6992942d7a173d054e8551c3a8e0b470fa385b6c13b61ddb041d854ec13760a070553831ec19f615a7055d875ec3e4e1fdb1c1098892c94b36551cc89aa242c4e16db05939a514868950a584b987fcc814b080105a88754415224f258bf082602ee4b1f6327ac55c962b8a09450f229cc92f64b0b7304d485dcc2c36081cb992c2dc43ffe084b0525831cc12e60d0b0b7587fcc3bd61ef10ea882d442e12654504b685a442d5951258408875443b121ef0bf12c200457ea4da10bb482da418527930b312c57147fea1ffebd12c57143ef20cf90ae7528961646153138b48244ac44b17710ee285c4cb04a0c650b6282b142aa616090b169e0962c626dc4ac12c30043b8a172517a98250413821d710bb8877142e267cc50ed885ec415d21609053482114d78b6da10aa952f162f624e28b9e2c300417620aa1044682a343ec65b98b6e2c30047c660a88bae2c5714110a4da12dd0517162ee21dc50b8985c943b0a0b8527a2858242aa61db11aa857b16180215c1059453b16185a1e2317af55b162ee21dc50b89831949b6216c50562827642aa61609051891962f98b17710ee285c4c918a17250b6282b142aa616090f1187ff4527148c58bb8877142e260c650bc287e142c123f1b0aa953d162ee21dc50b89831943b0a0b85126356d163b8a0b2311b5854c4949217251d1650d162d066088bea2c2b6c2bb616db0eed8589c3e4e2650b2a2c200416e20873068590342d28b17b530189c516d9a26a88a8a2c905418556145a0c2821442ee2171339c282334159a16cd0bc987ba43f3e6c451bba8250c3c8663850b6d85e1c138e658506015b116180209e53bc285b6c2a8e7f8505e38276c3c7616870fc382b542bea1ec129cc5fe1612861e4323708ba647c417785860082c1c150e17871bd382b542bea0bc104a05ce16a82232990fd758e162eda0c470aa38e6443c4e09db0fc396614cb0b176d0f2e8257478195985854e828f42c7a3564b8c2c572c3f963674b0c2c5a0c3c854185856d87f6c2db6083b0ee38589c3e8e2814b342cedc42e254685860085dc42da2366504ab52a162ee21713046682b34185e0b232cc4572161802176d0eb282d943f9e099505918221c7cca1d12b442c326414314885ba80855a2e10b15c505b682214426a570526d085aa4a8c2099d040e55c162b8a2f350be4822142db20b250b1c8cc6c2a555305ae8282fac3ae6080b3c82574163ffe55050eda8b6d4a91155058685831cc17e67905917d8d632b20b0beb2a445a4163ffe1db52d025c41618360b9b25025841611760abb0f5d85b6c3bb6083b0ee382d1c194e2c46a302c576c71b63fa8ad02cd91c5ff64a05a4388284ae40b15db1c6d8c11ac40b15c50bff85664e80a0b98b602c300444421770ba02c75141a05))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x81d04d49c582ff3b0b6d0ad48bee2df3b0b710ae282c4c3ffe1feb040d8306c2c360c730b39825cc2ee60bf306058222c3a96092b04f58796c2de616ab0b858252c18b60b7304b69aa743de2771d0ec982614164a0801394e855a4993a09810b0882064b53b1f1906745aa7616e20b890ea85ca7610022139040082804993a0b690a9e9d272993b3c2d04005d27616e21fff05b485f8ce13a1ef10656830549591709d8ae282c4cee3a1d9304c285b4c3fd217c934bc5dc7616e215c50589878cc164a0b0905a85ac7610020b710ae282c4c2ffe1fff0bd69bdb4883a0a01260e9487416d248710e9e87fac18360c7304b98752c12561d1b04a58316c943a259b0f8485c243f9a0b250ec9827f43a8a33f8a50ec7ffc2f9a259aa90ec2db42b52096917dc87fac18e67f30a60eca06c3fd60c7305f98a8b2883b080105b8857143ffe7ced0ff58206c1836161b0639859cc12e617730fb98302c3a96092b0f95823ac3f161f5b04a58316c16e609810fe4855a42ed226cd0e9e82f8c93da17cd3f7687bc4bb927368a4f6c2dc42b8a0b13067293724df917eed85b88571416261fff0be682f343de208310ec982d1412661e110b608315414320c9906745f3b610024871140d82da43f9209810439831cc1936159b041482db41626081d0aee87f8c2ea617c905115bdb62e1609733e5c5ddb63b8a09e30402959528edb1dc50fff905b41a16170b0639825cc109609eb0acd8306c3ada156d3b568257c100a7c0d1a4387cb42e5a1d9f1a4c85ed4d0920b9ea0b6c7ffcecda0c7305f9827ac7011766d8400877143ffe087305798782c1316178b0f65820ac14560c6b0ab587fac3e361f9b2a86825cc19e6160b052587f2c1956096b05cd9dab412be08053e06986b4851a6f0d050090eb43ada0beb0eb98202c7dd20b6d31168207410522a2ca1d6c200416e21fff26c4834242ada1ef10fe882fac3e621d750eb985834101609210ea8586b6100262cd045785b64ff9a4aad04c05dab616da4871140d9c41418260b69042e97c62955b080105b682c4c3ffe09e33e0699cb42ad217691366854843c420b21040e826742b3a0939041792924173e1ef526c4857343b9a090d0ec9828cce231672d840082db43ffe592d26c4855b417d61d7304059e4b49a5a081d0ece93cc29a5b0b6d0ad48205416d21f5d04865e4b69c5a0800ac96c200416da1fff0eb682fac3ae6080b231682074c45a4e2d8b1087542ec5b15c5048885a141111462d85b68217418ba0a290f7a820bc94920b9eb116c2dc42b8a0b6d058987ffc2b52081505b485c843eba090d0f9685cb43de21d9304c29fec415221744bfe6c200414027acd04af9f034839a1fc905b88571416da0b130fff855a42ed226cd0ed482074133a159d049c820bc94920b9f0f7a8849c2b9a1dcd0ec987bc4168a1e910fc45073616e21fff055887cb43d12156d05f5875cc10161d50bd66c2db490e2281b060982da42c525f18b166c20043ffe7d8d04c09c3343ada156d2a448849c3b3e0b9f0bda9a124f972095eb866c77142bd617eb0b3985dcc12b6172b2da68257c100a734d3e06822c454995b4da4388a06c2c525580b9a6c771416da09e304029f034b09a0ad91aaa8753cf29a162934b482072f29b0b710ae282db4162617691366820743d3a099d0ace96934178a09450f228764c3de24dc90b69569362b8a1dc5058985c4c164a08790f828218c3b261d5305698554c3dea16c505cf855349aa9584d85b88571416da17ff0614914342ad226cd065482074133a1539049c82f14190a0a850adc87bc4630e2be704868ab94106a0b02bec6c200416e21dc505b687ffc14021ea90ab482da43b3a4871040e8257c11ba1f5d04029f03419621e0d0486831e414ea4d89256482b642fb21d6d0f7887bd417d642490b7250a363b8a1fff39868257c100a7c0d3786832c43d52688d32868292ad11b0b6d0ab482da43b3a081d0fae831e417b20ad8b786c20043ffe098105a09ec343e5a338cbd86c2dc43ffe1ef106849b122e61b08012438972642ed20b690fa08926ada1b0c7304b98342caa1b1deb346c5943612e65b88a286c2db42ed20b692248828a4f649710d8ae2877142e267c0d0b12833e43ef24c750417822bc2e4a164d0fb1833149b62155334d28248c2a8e349b04895f0363b8a20fb263a829142e4a0ca538fa9a694d01a164d17b25a036dbea600d0f038776c8511600dabfa8753c2c9a56552982977d490921d9eabfac77143e8a08af3e448589c3c4e16db04ed9df9415f615fb2b62820babbeb53052f6a5b7d63d6a4f34a6fac2a7416da0b5d05b187c0c162a27170f1e87674627171f58aa38751c168e17470fa385b6c13b61ddb0bed820ec2a7609bb04fd8281c3b8e16270553831ec19f60c0704c38569c15761d7b064387bec3fb646750f5a92dd42ee2171336688250c3c861f330aa985ff43da61d950f0987d8c161a0d0d045a85a0c149209c4a5bac24f4e6eb1fff0eda8767cdcea084b26d0831cc1a161f9b2abac2dc42ee215c5058985c4c110a1e850b42820bc3b261ef10fe985a24ded16e758ee2939d6b7425461045787d143a9d4675b13a824f42e7a164d2b729889496aa1d4eb13acec9c173e164d19ad94f94105d4c75a43a822ec157616db0eed8589c168e69a53e44521d6a96a093d0b9e9a6942a8e1d4705a385d1c2db609db0eed85f6c2a760a07063d833ec2ff60a470ad3875ec3df60b87167882684dd6a0b9f0fc68e0847a0e53a53432946943e0a09d904179e8943a9e7b553f1257ad69d8a6da4b75ac25d43cea164d1c108f41ca74a45c50f82822bc13b2082f3d1291994f6aa48c517a982ba414d274b58b4183162a96b15c50fff9e0d416926b3504d09bcd43d6a164d1c109c45466b6773510965bcd6ce6a4f35b5448b11aee6b51550f8298152ce6b164d19ad51cd63ffe1db530188767ad66b15c50417833e42c9a1713388a9a4d42a8e16db05038209c2c4e29cd0e8987a8c2ba66434b49ac99442c4e09270b6d8776c2af6) (ReplayFast.packedGroup 6 0x90705f38575c704274230b2f85714151e5b3d0bbc85be419f21f7904af820bc115e62190f8185d8c9bd2092329245a18e2ee27aa323d1828242d2e4df13178980c48a861dc70b6d8551c164e6aa2a3d1c5dc42e2641a3066685b34167e69a305b08563ceb461ff304b99dab4a34575a38ea89029411221f4f0b419108c631969a38ae29468c2df22822a8d1c22fcf0463298a0d1d8bc465317ea38acd9b43417356ea38bf482c929d4761c30f785da8e10021d5105a885a449e497aa3865b91c8ab547178d18a65aa8e18021771194c85b843dc215e128518565c89460c1705b08259cfe464622a251c5db4129a09e504ca8b02c2a2a2f40a851c7714100a1d4d3fa85fc8e2b8a17790b7c833e42b2e0b670ea69be428e470c010bb8833443da2080930189150c3b8e0bc70b6d8276c2a8e0b270fc387ffc16c20c573d119388c129a09e53424857d417ea1eb70f6687b0c791a7104a711c77143fae51890f5b9188e90e24720bd11c57142ef216f9067c87adc12ae1d4d26685088ec5e23de8be11ddf0ca0455c239bad9dd0ad84732990ea691942e847085f0fd787e7cd7854423964c82ad2f0470adb221485b6c3e061dc70f215408e3aa208912fe1902943c9d5fc38b418596459b61e42bbe1c7ffc17e6080b0639875cc17d62d26b5e1d67f42cbe43c329e1c7ed4c78743991ef450f0ef5061d9f0bda90e6448f54dc38eb69830c2ad955c38be5859cc3b3545c38ff58306c18e6097304f585c2cd1b151c3b3618233ac3873e390ae25070e16e20b511da4820043aa20b51064893c92cd8715c52f449029417e617f30639859cc702e0b4b1f1c50b0e12e61ff30ea85730e10966d0d05255330e2e2615470ea382d1c2db609db0eed82a9c2b4e1f272f5a5430e2a761d70b061c8424f8f940c38fff875b42ada15cd0ee696462ee871fff0eb6855b4115a5342bda1c79cc44027f88b5a1c76742c714b438b6d8231ae68709230e8954d0e195a3498b1a1d7564180143438fff8342c3e160c730bb9827ac2cb627e90ab65150e2c4e09272ca1c5b6c3bb60b270be392d62a2871713062382c9c579a1552af21c789c44ca0ab8a721c57142ab21568ab21c212c14960c7304b98342c3f361deb2a445c90e2f861dc3227c5890e10e61e730639825cc13d6170b062d95222a8871edb0aed8276c3bb60cfb0ebd8bf8a90871713056d8576c2db61ddb055387c9c2aa61dc505c28e512af070ca304518300a8f0717710ee285c4c2e4a0ca50662823142aa616090bfe93e62bb0717b10f3c5b60e2ee21dc50b899a60c684626c70ad88338c598d69838ee285c4c170a1d850aa98338c50ed7e838ae287ffc2d661eb30fe282894124a7d3ca341c55348c297a83984c96a0e17e6080b0639875cc1a161f9b2c8250a0e143e24e8be41c77143e8a237ab641c77f46c4d4c8385f98202c18e61d73068587e6c17d617b52a448767ae107081104445420e3e8e083b0fed891eafe071fff0abb877bcb3fa697d05cf9c5f42b1a0b710ee282c4c2e261fff04d08558448f61fa10b3082b6c3db615db0fed85b6c13b61ddb041d858ec2a7609bb0bbd8281c3b8e15a7055d875ec3e4e1f471c108b4348bfa0b9528fe87b34179a17cd0bd69800c81fa1f112cbe82fcc18e60d0b0fcd87bc43b2616890fe99b0142aa6163104228f5eac0070b710ae282c4c2e261f0505e2965f417e60c73068587e6c3de21d930b4487f4cd80a15530b1882a243ae21f11059893354e2321e9111f1517f63b3e17b52898567f6780269fd8f938776c2bb6247aa8fed55f412ea08010fff9185412be597d050882fcc2fe6080b0639859cc3ae60d0b0f5587e6c19160b8b05a5822ac3b56095b05f5825b460b21595120c825542caa617d0b7e87b9411820888a07ec77142e267b7d0b9287e142aa60c830f568d46442457b7d8ae2877142e260c651d87829148eaa08f9057c822bc105e0cc5266a8554aaafb517d0ae2965f43d0a617cacbec26846131697d8fff87634e2fb461504af545f62d0a15c4b0bec7ffc17e6080b0639875cc630e0beb04b6559f616e21fff05f98202c8eaa0c730eb98342c17d61ef10bc4825b2f8fb0b710fff82fcc101647550639875cc1a160beb0f7885e242ad9487d8f469ddb2e0fb0b4104c0541f616e215c50ee285c4c3ffe16692d9e822943d4a1da50bac8753cbd1240a505f987fcc10160c7304b9875cc1a161ecb0ff587e6c149660613e5c82fac4fd2095f395e8754c3d0a155323aa855142c8a1ef10457878243f9a1d630eb687a342a2616270b6d96c62e57b15c50bb682c4c2e261fff0ec987f4c3a8a155323aa9c2142d0a082f18c38248c2ada096d0f4687b343a2616270f1385b6c13b61547056385a9c2fa615fd26fa56cf62b8a1fff2e9e85acc3d661fc505129f4f68eaa7350ae9ec57143ffe476d0f469ddb412be158d0ec682e7cacba084b06258292c2c960c730b39825cc3ae6087305798342c3c961ecb0ff587e6c169617cb0455833ac3c360a9b04ad87fcc3a561deb0bcd921c495ba3b0f29ee9ff743b860a850ff1858e472ea09b926d05ff7616e215c5058987ffc3b2673dd04b698724105a16d9064283424147173ddbb8e8c61aa7bb0b710ae282c4c8bba6f5d0f8987a149b421d510ec49cc928bbb0b71058987ffcddba096d354e87bc4ee3a1d9304e182bf4d5916edd84009eb74105a23d93b6485d0415c97add85b887c249ed24da0a56ec2dc42b8a0b130fff93d74e1ba0a29246e85f34179a1ef10ec9913e4168a1fe3041c82c9291bb60dd0fff5c3763ffe40dd306ecea1c12d940dd8fff82f3410526f5da27c925729ebb080105b882db416261fff0ecf905743f920981264e9c5741052081d34ae87f3415a617530f78936843fc609890ec4827742e41695db1649257614461fe2b8aec57643aa20a9117355057616e21fff04b69aa743de2771d39925597610020b710fff9ac74df3a4871140d82da43f927f9d04c0821cc3ce60c7304b982fcc125609eb0b85825b4d53a1ef13b8e820a416da)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xac537b45ed2e10020c010ae282db42f9208851963884d42ed22bf5138b82674796a0bd104c087f043d52094123c1822ba92971dc53b45980c43b8e16db0abd823ec8c9615f905fc822bce3e6082ea325c841c3b897a4b8ee285a942e4a768b22a1980c43b8e0bc70b6d8276c2af608fb0aa382c9c134e0c2705749a62c3a9e54610bb69362cb716082f38f985f24658e08af0ab489c5c1152169d36c182a72b71717710ee285c4c170a1d850aa985824190643292a948885a9b17176d1e40877f42ffa0a9d3d9497824ee51698b8bb8877142d0625c73a5a85e44115216092721876145d19768b849e9a69416d254610ea382d1c11524df30ea75ca2e3b8a084b06258292c87c20c730b39825cc10e60d0b04c58792c3f360c8b05a587fcc3a561deb13f49882c127a69a50b9e8551c3a8e0b470b6d8276c3bb61dc70553831ec19f61d7b0f9382ba4704241c3250587c142e4a4da12f058753c19d21683062c8bbd4744e0a69047e95fa4c312082eaf05c2dc42b8a0b130ea2855143b261ef10ea999dcc11fa3e46a505c771418ca0a4539ba5882e3b8a1fff30188771c178e16db04ed855ec164e16a705749f034a0fa3821342482e7c131a4ff30632955d4148a4da0a7f9c200416e21dc50fff87c142e4a4da1343487bc43b9a2f3729b48224413025fc305488753a9be709db0eed833ec3af60ae93a5a5e7ce16da176905b4828a4fe3171f3857485f245e6a4e430ea7822a4e9696ef38fff9e1cc3b3d76f392138554aade70b6d0ece974c4b53a1568ad79c2ddc10ea1576a579cfc1cb9867ea3260958bce14ca09e70b6b825dc3b5e0a1f0b0f8747c153e3b210ef79d604a9621dc525b98229449d21fff0eda9ddcc2fdd6f738aa985ff410857773852682454e1a567738ae285a14102261c322b982c9296e724e90fff876d4834617eea1b9c7714100a6c22aeb9ddc4c2fdd6d738ae282fcc12563ce73751825428ae70a9904a85e5ce13ca59739bf19a5ce2f1a2a98a4b9c7ea43c79717384008260415526c72a0b9c7ffc2b6a7742af39c2db4162608730f3982dcc18e609730bb98566c18b6161b24388284c18260bc30ae195162b8e70bc3040e5b1ce2ad215990af4827a48eaa0950a239c7ffcf0e73b0f0eda96a0ad0e7168f0ec787e3c10ae22db3d41501ce13ca0915296982652df6742c33e5c53ece3b8a4df10ed29354acf671dc505fc82c8cc28a1d130f529790ae76708730ab98afd418e61d73042582f2c79ce1dcb1e8d556ce2a6e0c570b2b8255c5e6a1d56b4d9c77148e6617790ed282e94e56643e1365991814653215c50fff854dc3d6e09b322e19730cfd465f62b959c77143d1a08053659937c48c0a7152b659c5dc43b8a1713066685b34147e0b3f0ac7822fceb460bf30ff9831cc12e609f90efc87fac14960caf0617921c48a1947338bb8877142e261fff2b6982334199a0acd0b66858dc147e0b3f05f885e4c10a6158f271982acc3f6608bf3f1987a343b1a1edf048a9374afc6745c32e619fa8caa254e338ae287ffccfa66233045f826ccb46745c32e619fa8cea2609732e09588ce2b8a1dc50fff8278ca34617590fa790294fd06091505f985fcc101677c33324831cc2ce61d7306578342c19d60beb0fbc9c5649b8567d38f4694f4a8fa71e61056d85b6c2c760a870b8882b52a7a71fff048a9274c117e1d8d0f6f9374e13ca09950b838276c2d0e1f8706139a74e4dd60cd4a4e9c7714653208610f6d9194413b61759049d8261c42c976d395ad82c1aada71dc52d2987a34c2a659530bd282294a6a674d2a969c2c1c2e0e1f070b6d8276c3bb615471adc5d34e18021771048a9c34c19a20ad128a98aa043ae170d38bb68ee9c65320adb0f6d87f6c2db609db041d82c1c3b8e15a70fa382654697215e51cc08210aa6a70c010bb89dc4c19a20ad136a9dc4543ae14d5385838b93462b15553848a82654160e2e4d1ddc5654e8c0a4df123f89c54e6532515398a68d732c2a70c010bb88771410ca3c01059385b6c2a763ba72329c334415a21d70ad29c57143ffe68530559826cc3f8a0a2504929d14cf0a657930ee25d14e88a67e83065b9dc4a88a71fbf3f415e14ebb220a4d2d185a14e8b865cc33f519d44c12e61dc532c99b64cbb26479333c995e4e2eb24192b3c9d1814653147938ee29b24c16a21de121c99a18c3b6617b33f0950e4e3b8a1fa538c95764e8ac615c4b6c9c54dc196e0c572e0987adacb271dc50fd99dc4c2a6e0cb73d519c64e114a1ea50bac9da4a83270b6d0589859f43cfa157d28e15da4ee5260c570b2b9704c814a1eb73be19024c3fad7293bb899b24cb9265c1320528273ab92740a50a875b24eef8678932e0987a3c13ca094d19555e24e3fbe09e504a6824545dce099516c682b6a812709e50f268245499863bb904ca5dc4edc121d4d1dd38ca6415b61fdb10f48d9c42db6083b0ee38209c2c4e1f4732188210a9a271515065a5d44e2e16550caa89d444c3fe6097305b09084c117e5c130ac75c44e8c0a3de8a889c2d443bc20b613f09c5c4ccc267c130ae2822fcd2c6158eb309cad6c2ee2171305439084c119a16cd0f6f8279415a942138b899f04e774e1552ae09c57142df276aca609c5dc42eda171325f1834142e0a167705d785bbc3dde1faf043a9f08c2cde09e5048a85e34132a0b070f8385b6c3bb615470be388d9297c717b50bb685c4cb5c61f1d044e8550c11860ac30f4b82adc3cbe1fff33718202cef861d730bef82fac2f1a09e5048a875b4132a1ecd0b839c62413e966e397f98c634814a1ecead71c30042eda5f6304e4857243dee0a0f0ebb9138cef8608f70bc682794122a5362a271c7544112240a505db8c63459b628e6a871c77142ff208e8a071c29ecb2861e7aafb1c30042eda49630eb282d94123e169f05f79f58cef860c1f0bc694d8e132a636385839650c3e0d7d638ea882244838640a521a18553c3a5a4188a2b1c7e3c3f7e16f912935a58e2df24622a4b1da18c3f3e610530189150c3b8e1fc70b6d85f6c164e) (ReplayFast.packedGroup 6 0x490725035cc1e3a2a32990bb682b6c3fb616db041d822542a7617870fa3875c4153a170d065182fd2920f7c0705b08ca6410c21e61056d88cdc515216db31789c814160e09c72bc1826543bca7720a503c5ffc157e7c0722fd5881e11460c2d0bfa5f01e3b8a176d0b898ca6410c20b610f4a8325415b61edb0aed82f6c3fb616db04ed8776c2fb6083b0a9d827ec140e0c7b0b6382aec3e4e1efb0fa3875c446d617b104ec822e411460ca30aa982a742d8a1f3305998c5928bf717710ee285db42e26329904308758416c20adb0f6d8576c17b61fdb0b6d8276c3bb617db041d854ec137617bb04fd8281c12760987055d8321c3e4e1efb0fa3875c446d61db10bd88582413b21739045c8228c19461553054e98d0c2d8a1f330e8a8aa9c3f223a4ca3bdcb374faf6262d04399890c18e6339505f988cb42aa17d7b9a6d8ce54465a6fb2a6bdc5dc42eda32990f3082d8415b615db05ed85b6c3bb617db0a9d826ec2f7609fb058382aec3df61d7104ca876c42f62160904ec8aa9c782e1738a93dcca6410c228a923025f1ee2ffe0a5eae3dc7f4c5b2d6c7b8ae285ffc3ffe15b50eda8317c151e1def0abb8217c2f5e179f0ef38275c14be095f0b2f8767c41f616f93d2d59eee78ca096ca3ddc5c4c3ae23a070a9d8554c2db60ae32cd458eee3aa25c8910f55f6ee11760abb0f5d85b6c3bb6083b0ee382d1c4e1d79bb8b89854ec3a7616db04ed85a9cacb2781aa0ddc5dc43b8a15a505d28219478020b270b9387c9c194e16db04ed8776c1076153b04dd82eec130e0a4705138576c3d764f3b256d89084740d78bb85b885714110a60610be4825cc2ed22ded0ff985c2ca24a4da0a79dc30042ee21dc50b18824c418e2160904a0826b43e421715222c85ad45b22168d046287c0c3dc5753b8b6d9430aaa770bef0aeb8797c3f3e4c3b0ecf877149c76095f0fd9978ea82770c910ff082602bc7722fb243e9ea0a9c7715c50fff826cc847648710ff5831cc17e61db5118c82d443fc2259aa11dd44acb8757c3baf2c822eab8771fff0eda8cb6a987717710ee282e542f6a7a5b055982a942b4a0ba5043287ecc3b663c0104af82c9c2e4e1f2704538329c2db609db0eed85f6c1076153b04dd85dec13f61dc705dd833ec2bb616fb05bd87aecbab60ae93e5c825cc3fe6170b04a585d2c159672db2895927ac173e1e8d256d858243b6209ad1d038252412625598a56dc28b4f04972db8bb8824f490e21feb0b0d831cc2ee6084b05b99ed6c3a9e0ce90b418acac18b21659047e9dea41152179130c485ea49c86160904178276417920a310b9c5ed6e16e215c5321c82f142d0a1ef10f48825442fc27172aeadc30042ee2080322ad824f45656765aa2add44ac173e5e5b0ea785a0ca2b5715baa649fda2a2b70c0104268e9ecc02a0940af2dc30042ee217193b2ddba6416221d113a2d85822f4b715c50ee287ffcef9609e304d99a6accdd61f050b52826943dd2645aba2dc2504ab324458b22dc5714f97209730ff985c2c1296174b0e958316c2ab60b25340d824f4a25649eb05cf87a34db360cbb055d87aec13b61ddb041d8569c168e0ca71a5c9d46adb3715c50bb687ffce1360b270b9387c9c2db609db0eed854ec3ff60a070ee385bec46d61ed9041785f242ed22f6704259070c18e60c6d04369b26c2c8616830fee8753c978a7654b64dc2c4c11fa66851e75986243c121d93067485a6414663416b84dc5db42e26751b0efe85ff4bf521553058a820f43d5a475935ac8755416aa09a70ed385b6c3bb6153b05038591c46d6168d06388cfaaea3715c505899846c2db61dc70b218f91c2d061d5315738753ac2370c010bb6821ec2af608fb05749f06c3a9e1683062c8bbd4578e1643061e829a4138217c70bd888dcaf83715c5058985c4c2c8a1d4504578764c3aa6781b8aa982b8c468d681b85b885714c20a460530188771c2f8e1fc70b6d8776c2fb6157b047d8551c164e09a7059d8241c15d251eb289582e7c93d61e8d1a5c88dac6866082f0ea785f24f3d716450aa29eea43de149eba46c97d64ee7151eba43887fac2c360c730bb98212c16e6698b321c8753acdd71dc50f749f2e412e61ff30b858252c2e961d2b062d93dacc20a60311c108771c3f8e16db0bed855ec11f609070632877e413f2746b0417822bc90e2404938f953dae3b8a176d049e944ac173e746b37358260c3bfa17fd2fd4830f48aaa15c50ee282c4c2e2615530fe98764c3d0a0b2536ac8e08418ca0a07048385b6c2fb626b70fe3931aadcd715c50ee294eac18ca3821045d87aecf1d216db041d820bc3b8e0ca704428590c164a16832635d782c3a9d746b85b8857143b8a0b130efc827e4105e08af044285f245e6a75c52dd0833a43c8a094506258c3ec10321ef10ec9859cc16a609090be5854e2a757176d0b038241cc23209db0bed830b42d4e1fc70be98590c2e461fdd2fd45a6ae3b8a0a450b9287c94194a0b710ae282c4c2e267cb904b985c2c3a561deb062d82c94110a16850f42820bc3de21d930b4487f4cc15608bb0f5d984142db6083b049e82a9c194e512b0aa998b84173d60ab8bb88582482566e7504258312c2c960c730b39875cc1536179b289582e7ceb426f5d0e98828b43d1a169d2fd487c0c835248430b2182f1c2f8e09db0eed856ec16766dc4a895c7ffc3b1a4720a095c30042e261fff049e921c48c0a60310ff58771c178e0c730b6d8276c2b360ac70593856ec2d0e16a70aa9959642ffa1e2d05cf93e642fa61d8d04a087b0c3e4608132fd48268c17461f030f8a925cc115d77cb8ee28257cddd273590f749ca2cf496494b052287c94fb96093d273a5f72e8c0a60310ee382f1c2db609db057d8551c164e1e3b0add857ec1a0e168704a385a9c2eda0851342482e7cf696082f27a58753ca8c26ccb04579132c19521dfd272182a7410520b5d138b5b32e2ee21dc50b8983314118a6f68a265c22bc13b20ca9272182f242e721f390f18828c412461d230bf290c629e9717710ee285c4c2d8a))))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x17710ee285c4c2ffe40b7046683334159a16cd048b858dc3dee091f0b1f824fc2e7e1df105f885e4c117e1fb304029cecc91ce1f9f0fda87ffc10a270b70eda8757ccfa66de70f6f827948fa63298b85bd199c812e4e330eaf502de3b8a17ff2c9b82b9c11ae167705d785dbc11de1eef0af787ecc100a48e70fd7875343f6a79370ee285d643c9e2f3522eb87b0c8a6f66e115ed5e4de8ca23298ac9bc5ffccc6e0bbf044b85cdc3fee089f055f85efc14be1d4d14ad958de774e6098b31bc5db4a46e0b1d0b8e85c5c946f0c5f391bc7ed4974d52378600877142eda63573a2b827242b921dc90b078243c3f66080539d99239c3aee1d4d0fda820043ffe78d70eda85ddc93ae45430e8987b0c8bae2f3505db8c6343b8e16db047d9d2d451ce0a450448884d48eaa3cb504a887aa4e0f945d7b8c28e5d412e632c7326b5275e3b8a1713045287a942eb20bb7179a9ff9c3f6e08f72e6b87b0c57b616270f1385b6c13b60bfb059385a9c12f24ec51dda5735ee30a3d751cba825cc2d5264d78bb494b9c4e2d78d78ee29e2ec8cce40970bbb9fd5c2eb2556705db5fd5e8a8644e30e8985fcc3fe647550f61859cc12e617cb05259c614a14e5726a9abdb91c974963578600877142eda1d6505b287a7c2b3e1fb304029315c3b8a171339d99239c17de1d4d04ca82c1c3e0e08870b6d8776c2fb60b270be38549c3a2642570aa785d6412861e430f698cf3284af2f353ff387cbc828e0c1ea62bc7ed417dd7457ac2b87ad43f6a0be7233390d9ab0af1dc50bb685c4cf72e08c3066187a5c156e087f0fd9949242c4e16db056d8ca643cbd7b97860085dc43b8a1fff354b8334415a21ed10bf8827c43d6e1fb304029cecc91ce15d70ea69b99c3b6a0bd7234b85e942eb21d710b2b854ec5e6a16db3ff38551c49e21fd6a34bd654c96226de70feb5aa5e180217710ee29e45c2dc21ee10af08565c3f66080539d99239c17ce1d4d0fff9225c2b6a4666a44bc7ffcfe2e1fe70eda9025efa8e56a6bf8bc77142eda7f510bac8759c5e6a7fe70bb38305c9f6621b504f29051c132a16270f13854542db609db0aa387eec198e0a9d2f629b20af22f1fff34739cecc91ce1db50ada9f85ccf26553abf0bc77142f4a1fa5045287a943b4a1759300b8257c3b3e1d4f179a9ff9c115e0b9f0aa68c024436a41470b138789c3a4e16db04ed820ec2b7616a70f9d92b6c9d8a5b18b00bd7f9ceee631b8bff3db39c9dcd5fe7bef393b9cdbce084b0625831cc2ce61ecb0be598f9c2db239750fba828e2c7cf2f353b8982d3afbcf7f273b898557adbcf0b7127738212c18960a4b26d0831cc2ce6097306858262c3f360c8b0ef59a1a43de20811205353b9e10021569196385da44e2e0c232973825cc3f967b9138c254b9e2b8a094b0ba5874acade60b24b673c57141626084b26d08e5d418e61d45041189332d1cf466731b35239e2b8a1fc513f4936843f360c5b052d8cb1c2ed20c7304b9875cc4e2e1d4b05e58572c2a96391b25c885b62c6cf5e6721b3c7714f176553b0bac9cecc3a9e5567a05282fcc2fe61ff323aa831cc2ce609730f2582d2c149656f327235799efd066e6784289a69c149a75a725d39e19a8ccf15c5044285f24f17673b33b5182fcc2fe61ff323aa831cc2ce609730f6585f2c149632c733d35e19e3b8a4fa705eb87adcd3661fb304028fc1cb2a617592f448595a9f4f54b123d38a56c15bd67a79e8d89c5a8f4f15c5044285f24e76669b2a5d3c77142eda17130ebe82df43a6e15bf0fd98bfcc108575a78be49f2e45ece09730ff985c2c838569a7bea385754ad4d71a7b8a29c242a34f1fff0ac6876347c7a1fe106088966c90e26f26ab53d329c2b8a08850be48ec3c55b60a111c6691d54153215451d2c89de478ca3014a653c2c4c3ffe0bcd25a35929e14223e451e325e29e2b8a08850be495c9ca7e250a78f5c855a2c14f09d10eb85029e3ba25646bf93c77143f667610b793cd5f4f20a23b53cf955c9e2b8a0885133451c9e127a1ebd05de829342eda17132f138230c19860ac3055b821fca25665270bef5549e122a0a8cb293cca642d2a0a95056d87b6c2db609db0bc38291c17ea0c7105465789e180217710b899709c19a21ed10e9b87adc7a02512b0aa387f5c2db61787041385a545b455c278ee285db42e261fff3ac0875f416fa177d0fbe87afc2b7e512b0aef9b71c3f6a32990b4a875843cc20adb0b6d858ec2f76177b05438771c3e5216430ad285464f1761db518b585d7adb8f15c50ee282c4c2eb20ccf25b0822142f922f352a309f8943a8a2b471cba5071e2ffe0a6504f385b5c12ee1daf0b0f8747c3e3e0a9f317987a34564262c73ac0877bac58f1def0fff93d1c133e1d8d040f87714b18e2a510ed29e31e3f6a6792ac63c7ad43b8a1fff0eda85fbc13ca76470bd297d1e114a1da53a6953d1e3b8a1fff0fd982ef4100a2a510f5a876d4bae54b478ec985714110a2adb3d238ec3afa8f080105b887e6c18b6165b0639825cc2ee60bf30f3987c2c3aa2231905a8904ec3de1414797da85c4afc8f0a2d058882752dc8f28fb0a895391e658e2716bb23d8d8cd2e556478ae287ffc190a6628bd23c75148ea95a478aea954ead48f1713047d82c9cd7895247840082dc43ffe3a870f78825b41922207504f55511e3b8a0b2305fc8744af08f17c30b1c5611e14421614b423c7ffc3b6a6242b823c299ca785504785b682c4c3b4617a30ec98270c10394f87848a8a532ef0f17130aa988e9c5299478785b69b96416255b879bf182652d70f6d870ae252e1e2eda0abd0ede82a72c70f0b130fff875b45ee2156cb6c3c2d648ef54d878ae285c3c16b27708b2c3c2e6cb82545878bb8857142ffe1fff39838ca6415b615db05ed85b6c3bb617db04d082d842a7609bb0bdd827ec15761f270f7d875c4960e1db10bd882acc780260990b04827642d5e1dbf0f8b82cdc2fee1f6f0f8f878fc197e17bf0bc785ce4117208f905a482d6419466343155387d7cb60f1db523bd8cb6a960f) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x15c50ee287ffcc8de08410f7082784181217170f4b82d9c17ce0bbd0ea6933dc83de5d5f0fe2828944fd27e830536936843f36085b062d87ad418e6167304b99e14c3a960ccb303085d648d1e1d66aeafd427ccabe3b0f0ff3821d499a1655f840082dc42b8a1dc505b682c4c17e617f30ff98202c18e6167304b9875cc15e60d0b04c58792c11961ecb041587fac3f36175b05058322c1696095b0525981841656759f059285a143d0a1ef10ec98c61cfb3e641f0f4896c3ca9c20ca50fc4822a42d520aa904b485d9c16627989138b8260413461e9d0bf09a21412657d9f8eb387ed4db3f74d111608c632eb3f080105b88571416da0bc52b79820744d9a0cdd0bae823743f920981234f833a48d9261c3047e87ed4e9a1469f85b88571416261fff0aa28751415221ef10ec982e6410221fcd0ef4822242da60c310f6187dd457b653050fda9150c3fcd509f840082dc42b8a1dc505b682c4c3ffe17a50bac8759cc83e0bc50aa287514943e0bf30bf987fcc18e6167304b982bcc1a161e4b0ff587e6c19160b4b0525981843de21d93304795bcc10221fcd0ab48207411121fc9046e8274413021d71054882cc42e414a1f840082dc4a83e084b0625831cc2ce60d0b05a5960e43de1541fa4a795182c83f15c53ea785a143d0a4fef240fd007c18e6084b326795182803f080105b88342c1196762ea7f7c200416e20b6d05f985fcc3fe60c730b39825cc1a1608cb18c3823cc149660610f7896c3c3d2216a90554825a4e232271704c082cc42b3a17e1305385b0283df0b710ae28771416261fff0439829cc3ce6157305b9831cc2ce609730eb985dcc17e6084b0ea5824ac2b160ccb061585c2c18b61dcb0b0d8ec3c4fd21fe7043a9a5bc57ea16850f4287bc43b260aad0fe99edbc3ace175926685edbe3b8a5461298787a44a9c208a90fc4825442ece0b3105f4933442f3208a505019e6242ec65b313d8c5a5be16e215c5058985c4c148a0bc53a378759ca8c215450ea294b9c4e2e1ef10ec982d74cee61d532d98823f410862a1711d38554cb2624b4305935d1be3b8a17592fe1591be2ee217132127824141a0a0b05046b85dbc3dde0bcf0fd782ef43a9a2dd50b37857143b8a6d2f0f2785d64b65e6caf05e287f1416e20b6d058987ffce15e0bf30bf987fcc10160c730b39825cc3ae60d0b0f2585bac3f360b4b303082facade627170fae85d7443de7b2f0637876d4142277c32b3e825b463aa098d0fb8878cc2d596caf8fff9e2bcb15e7e83053687ad49ba178afb457821cab15f50af3457c31cc17e670af9d879dcbaa15f15c506859f4bc8eaa16850f4295cbcee5f7b2f063755cbe3ffe09cd0eda985f2f65f08753c9b56cbe10960a4b0639825cc10e60d0b0ff99f4be83861eb53c9b5b4be10020b710ae285c64de9e0a2505e285a143d0a5a2f04258292c18e6097304398342c11961ff33b17c7bc43d2209510bf082fa452a95a2f85b882c4c3ffe546137e7821cc14e61e730639859cc12e6530f0ac585c2c18b608a9065487bc43b260b2f0f4882ab43f120b3110db879e2df9f080105b882db4e59e0bf30bf9831cc2ce60d0b04c58232c3d96082b0ff58c61c11e61ef12d87953843d2208a90b5482aa412d20b2f0fc489c5c13020b310ace855042fc216c10f3c8274417f617fb0b6d8276c2f7609fb0f6d8b79ae59f080105b89933c18e60d0b046587bc4b61e1e9105549c23ac99f080105b68752ca61e16a90554825a44e2e09810f4e85f847ece0950b7a7c5714869e1fc52ba7c9fa49b422bf50fcd8216c96c20c730b398752c1996468ea1a7de53cfa9f15c505929368457ea092b2a30831cc1196748ebca7c57142c8a694fb12782cba929f080105b882db4e49e0981054882aa412a215690408820a42bd21ef1138b82c2c2eba1673198b5c93e3f9217e124425893e3ec65356a127c2dc42ee215c50ee285c4cdbee082f0f2f8317c2bae668f049e9a694c0c215470ea382d1c12e616db04ed8776c3fe6170b062d82a9c17760abb0f9389fa470426e8f045287a942eb21d4f1d87951843b3e557526d0859142a8a08af0f78948a43c1208110ea98582412a268790aa95ba3eaa761fff0ada921f4ea25668f8b269f83a8d1f080105b696c3c2d520aa904b489c5c13021e9d38985f23e3e621f88ae47c2004a6d26c71179b5d23e100215c5059296c3c8eaa4c09055482264e11f09810bf082542c11f16a90f8c974c44e2d5f0f85b88212c18960c730b398342c191670830f7856c3e10026c730ab482a444271530fae87855a41522082936b95743e100215c505b68212c125654610ab482c9410521fc90b4289c5c1302175d118b5043e3d221f98bf07d33dc10a25bf73d078767aec1f16270b6d82c9cb81d460f8ae08b8caf41f1dc50fff9cfdca0fa15b52a9d9883e2f4a08a50f529703e180217710b898cd6c8a2a2f650b138789c2a4e16db04ed85f6c3b760afb04d3857ec2d4e0a3b36b2936942ec215530f909116485d15bf78fff876d4a0fa73f7859387c9c2db61ddb0b1382d1c8a296df785de87534e46e45f7055b995da8bef0c010bb8857143b8a1fff14ad8334415a20957267b875c4134a17a5234287f5ce5ee1fc505129fa0c14da1eb53c295cbde3ffe1fb5347b9d3443b6a22c1301882f5a99ef153b0f9d85b6c1076154705938749cdf2168f78ee2903dc17ae4cd10bd29b54a81ef1dc50fff8ec3cfa8e0a1104e682fcc101677c30639875cc131a0d0b05f59c45466b631d504b6875c4d51264a70bd28c6342cad65778bb685c4c11864536acbbc5ffc177e089738bbc5cdc3fee08ef044f824fcbcef0abf0bdf8297c3a9a5637333bca56c79c6176d065e856f415394a778ae285db42ffe15d9067c822142f9279b7049e981842ed2097326d085c2c3f8a57b705df8225c2e6e1ff7044f82afc2f7e0a5f065e856f445c557b7bddb8243c177a1d76bddbc7714ab6e0c5f0fd782f9cdb6e17592a9d87ffc2b6a78bab6dbc2dc42b8a79eb0ea7556de177a159f0acb91c9af36f) (ReplayFast.packedGroup 6 0x15313924668863cea1f630bd882a343a2a20c6f910c5db4d9a274d111608790c3e060a9d04ae9554bf8430c010bb8857143b8a16d104048255d4842fe410652a39043ef2624f0eab690863a9a15d6e210c30042edacfc10eb282d94123e1fcf44108753417dd88218ae285c4d1c820bef0fbc826543e5e0b07044385b6c2fb60b270a938544db1021d12e7e0c5dc42b8a171351e083334159a8e410fcf87de43a9afbc1e9e0832bb7783176d0ea68819c2db616270a898744c2ec61d23117174f063ec617b13524832334783ccc13704ac70488e61d9f4660859352b81edc18ee298414e6b26219063287c0c170a4de8cae0c771499ee4cd1045287a951381f9c18a898744c3ac6176304918748c474ea540c4e0ccd6cec1e4514d8e0c77143d1a4cf7776083294134a17a51e8394554e9a273f711ed7bb06180215c50ee287ffdb9820b9f04c6a3904e7ee1f7910969c434115e1527045287d8c2f6217db3cc4875c414760ca10f1885d8325831f630bd88cd6cf3121d713ea2832847e6ddcc186008c0242a62460f33d9733068162082ec660c77142f4a7dbb1c1075306e7ee620f26687930610020b710ae2877142ffe1fff0acf822fc2b2e1d2f0bdf857bc2b7e1eb7043fa390412be09250be282095a28217a50fd2822942eb209cf4aa0876d4761e0a113ea394c14149a0bf30bf98202c534a0c730b39875cc1a161eab0645876ac17d615956ea087a444a2a35d90f7885eb4111208c10b2a775063ffed54104e685eb42f9a1fdf388c854c4fbbdd541b3dd87ffb2a830adf72a0c21d56281a5418bb682a74ef52154715b88210bb2831713056d8576c2db61ddb0ee387c9cdee5b141bac09ddcba2831fb5293d645066faa1dc4f0a0c77142ffe1ff70fd98243bfc830c010bb8859043c820cd10568933dc3ae18e418600877142eda5977528087b24139215c90ee48599c3f2e16770f7b82fdc2c1e091d0bdb8243c3aee1df90fd982ef43a9acc410652826942f4a382128aa87aec10768300e620c77142e269f81052285c94114a3665047bbf4042eee08755020a8e0411761ebb0b6d820ec3b8e3e6706538790c2ffa1f330aa9681063b8a1689056282edcb0feeb01754067e062b8a91814c40b8e05b302bd810fdb87f14144a27e926d087e6c10b60c5b052d96e8418e6167304b9875cc3a960c2b0ae58306c2a96f500f1c0f4c05470317710ee2858243b0af480dec0c57142d12d9810fdbb56042db66a47584085914176dd5818ee2854ec140e162706328744c16721db10eb8766063b8a15b1464082fec2db6153b05038589d11021d70c8c0c57143b8a17130f5285d64176e587f6980bd2042d12b2810b6d854ec13f616270b9c87ce42a260c710491baa042c8a1fb70f3c8758cede5ea8185b885714fa9e641f0b428a803650315c50b8982fec164e8c810fdb85914fa9e212d13e28789c3fa609db378c8554b190315b10f3c7d2062ee21609051885ce413f615fb0b6d8276c164e1e2710967620612463bb4cc40c7714170a092328aa8af6b11030c65059c8744b61030b710ae2823edde021ef10b42820448eaa7d4f04a88eb34176def018ae28342c2e160c7304b982fcc1096092b0f3998184164a64cf0f8282edca2aa734335237ac062a761f3b0b6d820ec164e1d27109674c0611761ebb0b6d820ec2c4e83018653884b3fa0315c50fff8ec3c3b6a47553f4185a143d0a572efa80c2b6480e254e1138b833a4ba61a5018600877142eda44ff0eb282d942eca15e70f6b82ebc123e171f0f4f876043c3a159f0fe782fbc100a1fb305de875342e26ca011d8787fbc10ea099505838221c2db617db0f4382c9c2a4e15130e898248c2aa61d330a9987cd39403080105b885dc416da0bf30bf987fcc18e6167304b9821cc15e60d0b0f2587b2c10561feb0fcd8322c16960a4b303082b644fd25dff23aa95bcc6f8e26cd066e87d742eba08dd0fe482604fbfe1ef10f04820443f6a5c8504ca8307c160e088710f785b6c2fb60889045d85cec13a238210b04875c42b620b31063c87cbafbff7ac905b8577fe16e217710ae282c4c2e261f050b4287a143de21d930b4487f4c95fe16270f1385b6c13b608bb059387eec2bf616090aa985ca414620923055c52bfe2e261d132a238248c183e15532b9782c9c3fde16db043a82c1c132944ff8ee29c1fc117e15970e97857bc2b7e1eb7043f8257c3bf254b13ac091dfc66522ee6b3bfc21d4c5e1477f8400857143b8a0b6d0bd2822942eb209cf2c3f949fc178a15450b22991fc17e617f30ff9831cc2ce60973043982bcc3c161e4b0ff582d2c149660612b799823c103a1569046e87f2413020a910b9087fd43d61527f977382b6c2db6153b323f82fcc18e6087305269907ac8ff3b0f056f821d4eee5587f8ae287f14144a574eb83fc5dc43b8a1713040287ecc95be08cd0b668254c122e16370b1f85cfc3be20c2f0fcf82ef43a9a75df0f6f8571410a275bf0fe29177aeb7f0b710ae2877142eda0b130fff964fc10e60a730f39855cc16e60c730b39825cc3ae6177305f98212c3a96092b0ac5830ac2e160c5b0ee58586c761e1d5f043a9acfc57ea16850f4287bc43b260aad2d9f87d3ca8c2530f0f489538411521f8936b9832bc1662169d3c9b82294f3121763117156cfed5be1dc4b59fc7714b5be0b710ae2855143de26773047e8798465320adb0b6d858ec150e17110f6a564fe2b8a563f3f1f87d3cdc7e0bc50aa29287afc7f1dc50bac9577adc7f15c53ea785a14903d563f8ee282fcc2fe61ff30639859cc12e60af306858792c3fd60c8b05a58292cc0c24ddf0bd285d643e9e483f320f8ad6c2a75483f840082dc42b8a0b6d05e295bcc2a8a1d453047820743de234990ab48237410221fc904448260413a20a910b909f77e65320b313a9d82b6a9bbf1fb53c9b5d77e2a624a84aaefcec3cf65e1d5ea2efc57143b8a0a2513f49fa0c57ea4da10fcd8216c18b61eb50639859cc12e61d4b0665981848d1e5adf8fa79ab7e2eb27936a56fc30042ee2))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xf3518b6d8276c3b8e1727162378d4614ce179714ad70d46146e295ac1a8ef54416c20c56dea8e9b8452b5dd51fb28be5433aa315c50589822159b2217c956c8854e4128a0ce90ec982d4cc311c55185f9971249891f951c8a8877143f5e2ce90f2f8575c17ce1f9f05cf82a3c11b24682c8a8c59a410be17af0abb877bc2f3e1de704eb8597c134215c505ac87ba555c1f6518f2fb2e442f7a173d34d282d1c3bb60abb0f9385ebc2cbe1f9f04eb8779c10be2d0d0547877143ffe8c5104c6877bc3f5e15d705f3855dc2f3e080504d09c4343eb2aae0c628c5e7c3b8a08050ef787ebc2bae0be70abb857143ffeeb9167c8a22444c5ac0510fe282894124a47553e06954ec165a4343694870146ef860b510ea8a0c4470421d9f2e1185ed54f21cf918fff87ad42b6a1db50ecf8e0841342a7918ae2954ec19f21f790417a0c84115d9b9195fa898b3d7231dc50facbb64397231dc57ac8825643eb208d90ef7855dc10be17af0bcf8779c13ae165f0547bb646134286e0d6c8ccd542b89cd918ae2833e4e6d1f591e64887a343f3e1def0fd78575c17ce1577042f85ebc2f3e1de704eb8597c1342d1910f5a9d08dee21d1918ae28771595220a8f05ac82015ee2215c50fff856d43b6a6105239a954ec3b3e38210ee382f1c19f21f790b6d8276c105e08af059385a9df5c26ccb76e072a463ffe74230edab8a443b3dd291b1dd8200325233d65354c78a462f6a62f1123d70a46162617ff0ea582f2c3a3630fb0b1c82d4c13f9cc918bcfa12443d6a1dc50fd787e7c100a6cd1354491cd30923165f04ebb22442bae1f9f05f387ebc8c29c89184d0ac24311231e732c449ed0b61239f110ef787ebc2bae0be70fcf855dc10be17af0ef3921f33e231def042f87ebc3bce4d877b88c20042b8a0a8f05f3855dc16b2cb110fe282894124a27e915fa91d555a22553ae588ded0cef865cc322e19fa8c3aa20b51418892f8c3b3d83118fff8273446321fe10eb69e464a48dad118ea88596c2d22177304c087c2cb91195118bffae845f222e9110fda82afbf22317ff121a8313c3f7a17bef488c5ffda2221fb505df87fdc127ee110e888c5ffc3f6a089ef088c5ffddc221fb5044b85cdc11de17bf7c0885e3bdc2317ff4308a58443f6a08eefb08c5ffc2f1e08753439658462ffe1fb5044b85cdc816186118bff87ed42f7dba118ee285ffd7822090f0acf822fc2b2e0c4f0bdf857bc2b7e1eb7043fb084611b28211b1e1bf04770223c00de08c77142ffe2435540882efc112e17370ffb823bc113e093f055f85e3c3ff2e8117c08d826570231f270eed8576c7bd1e8118626b1b8350230c010ee285db43f669be10f64827242cee1ef705fb8583c123a15b7046c87fe411d2167b0f3d825ec13b61ddb0bed8571c2f8e152704a19038c2e260c030f69b978337c30c010ee285db54bc21d6505b282ebc123e171f0f4f8323c11b21ff97ef0c31342e260995058387c1c110e16db0eed85f6c164e17c70a9394143cbc30c4d0e89697862eda171364f0875f416fa17170e9b82e3c85c20842e4f0c77142eda17136f708230c19861e97055b8213c3ff25c593e708589bbdc3a6e10ee2b5b8411b21f0f062b8563c8161b6e185b087c3badc30b61062b90dcbcdc30b61137369b8616c20966e370caec47bd186e18b34aab83f5c31dc50f52826942e4aedc0f570df23ce11daae1860085db42ffe4a7748a0a13843b9216670fcb859dc3dee1ff70bdb8243dc2821d770ae287534177a8e410fbc87edc3b8a624f0b92822949b6184e18ee285db42ffee4c1707087c743d2e0ab705df87ecc3cbe1d4d05de995dbc1c359770ee287ecd14c21de15ab082fbdc6c2173d0fcf8317cd34a15470ea382d1c2db609db0eed830ec2a760c7b067d85fec15761d7b0f9387ebc2bae164d0428ade842e32f320f1b0c214414221f9f0b2697b5418be1faf0aeb87714105e0be70ecf933dda981b5618ae282ef43a9a8e410fbcba98552c209170b1b858fc185ebbc106576a5862ee21713050887ed5c2c20d050582b2283c2c39aa1060085dc43b8a176d5330902c43dc215e10af882d9c2ece1fe72668be704114a1ea56890699863b8a09570eabbf90417ae17a522a1be703d4c30a110ff7821d519418a61c23087ad43f6a0bef0fcf87ebc16a2164d062f8575c180215c50ee2a3904105e0be7264187de4acaa08af0bd2822943f064cf7496061187094208516f5082fbc3f3e0c5f060087ebdcb42173d0b5e9a6942a8e1d4705a385b6c13b61ddb061d854ec138e0cfb055d875ed2742cb215bd0c2f9c70420ae90bb8857143b8a8e410ea7820bc3ef2175904579f20c2ec21f450f188f41cf8b21d70c9d0c57143b8aa42147208753c105e0be70fbc85d64704208af0fa285a0c7a0e221705c295fa41805e5a18ae287715c3421e8d5210a39043a9e082f05f387de42eb208af0fa2984147042edc1377978686105e1dc50ea785d64e9a222c130c277a862ee215c50b8982ef43a9a8e410fbca32858d42daa1068282c14d29dc6a18bb885c4c199a0acd7de076a87d5429aa18b8b92e9bd5430c010bb88771505429ca10f70827843ace17670bac87d14bf8582a18ee28255c2cae175936cf672863b8a4373370485d64149d8ca1860085db43aca0b6505d78247c2e3e88210fe7612862ee217130b8ca42841a0a0b050fd7b22862b8a0bbd0ea6a39043ef2694ec850c5db57e420b1d0b8b8317c177a4ba6df90c5db55a420bbd0b9e85af417de0a9d0aa38751c168e16db04ed8776c18760c7b0bfd87c9c3f3e0c010428bcc85964315810bc085d83e6430be70ae2a39043ef208af18e387fd5fa418321abf496863fa431dc5388687d8c2f6208a50ebc6b486180217710428bf08588420a41050482e0416cef9210ea682f9bf2434cf705f3857143b8a8e410fbc85d9de44217a50452b9883a24316270f1385b6c13b61e870aa385a1c128e4073671085794112a6f20e710c5c4c3ffe0bad056a85b543ba6092cf310cfc042c4e16db0ec38311d3442) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x178f056d8576c3fb628a91634734263cbe0b6104277d4263b8a153111b585c948b0de5098ae282d659411c5098ee282565e4120cd9046c85d651212f10965048213b1213ca0905477c42610c23299145482b6c3db615db0fed85b6c13b61ddb041d82c1c12760987064387d1c3b2aca0911e6a58262ee2176d048a87ed4d2e61de5054e87c0c196a1f350b2487e43941315c5610487ffbe41315c50bff87ffc14be0b610bc7b082616925b06c104c5ffc3c5e51a71316821cc18e6092b0ad5a30262b8a15d94e1888f8c2a8acd90f204c7714170a08a3045c610263d6ae008fc04c7714151e30e30bfc9fc0bd01315c578048743c15f20c4ef804c57142df20cf90e97640273fa215bef004c571500120b596ff8600262ffe0bb56f9887d7bbfe31fff0ec6b6fc55be1aff18edc875a39fe30b1305d1afec43b25b7f18ae282c4c1256159b059287f8c128a17c354388764bb7e315c5044285f242b8a26753ad3898b43b42087305b98afd47c260c730bb9879142b36161b1486921c49f41adf18ae282db4110a17c93ad3898b43b4208730f39855cc16e60c7304b9875cc2ee60c0b04258752c1796092b04a58316c3b96161b701885b6490e21fd13c23875a41022081d0b548a3339de31fff04d091c9cdcce1db53cb982f5bcde36847131669bc73fa21596e378f4bc575e29030fd78c2684b48dbaf1e6c8aabc412560c7339216abc62b8a08850be4b3644d2c27184e978c571416260a4505e2828cdaee21ec30589a13c43bc61dc339218764c18e60c5b04258566c12e61e73060db13c64c5a5c12c278c30043b8a176d6078877243f6e090f70a0827e412f20bfb0b6d8589c12261d4d0ebb703c62ffeef7105df8225c2e6e089f2f3b7bdc73fa215970f5b87abc2b3ebd717d9875dc616dadd710faeacdc414c61e9b04cd831cc2ce60bcb04e58206c2db26b43040e7cdc7fae21ffed9b8d21c43fd60a1b0639875cc17961dcb1b347f5c62b9acd70deb8e79c43b89dd71f738b25c33ae39fd1043f7b5c63a9aad71ab1baff439ae3080105b687ffc3e56166b04f58796c81861e6d0b698303411ea0af5046082e7410aa16e4e4b8c7fd416da16630f4d8266c18e616730425829cc1036ae710aee898b416d19e7184fc8a6dbdce3f6714d386b9c63cc6d471128687a6bece31fff0ff58206c18e6167304258566c13360a130ac6b61c43cc59a71ce38831cc3d961e9b0b6cb49c5b8e2d870e938c2db43ffe081d0f31828a42b1a16392ae18284bb8e317c91cba671c63ffe084b05e58566c1426158d6c38b51c616da081d0f31828a4133616390b398272c2db1d87185b6857742f921d68d438c2db43f360c5b0639825cc12561e73060db32c340e31dd9041c87ee4bf921d68dfd8f2ec418b5dfb18ae287714174a1f250efc827e42f6e1fb705ac82c4c3f6aebb105f182e8c3f461de34f58a06c5e361ebb1d9d8b66c5976309730f39898b50b61b3b185b8857143ffe1d530ee182a15396209730b85874ac2ab60b2556c887914176e1ef1352385a0c3f9a6ac90b6d823f4f9d185b185258306c90e24490ecd8c571416261d2b062d8764c128acd90f8d8c2c4c17c60ba30fd18778d3d62bdd12286606c63b260c5b04b9879cc4c599eb18ae282db4150a86b104b98292c3f960c1b040e828a4f08e15b90eb461ac616e215c505b687ffc2e16094b0e958556c164aad910f22826e419d21ef10fe69ab24a80a0afd0be48bb3585219cb1860d82e6c90e21fe2e658e4f44100215c50589875a43a8217d9041c82604164a0c2104a2831e4a28a1d92f458f22c5d062d0b0e458c57143ffe09b34f986c2c618369930e858c57143ffe15d54f988278c2df278055f98c76d5be636847519867cc75462090ef798c2db4162617a30ed197903ee631fff04e68570d1a6197318ae287ffdb66209b30ebbbecc62ffefd31052f76cc63ffe1db50bffbccc414bdcb318bffab8c43e2df3318ebb8779c13ae62437e98a8cc62b8a0b591316968cbfa639fd104af6f4c66c8e5a051a438304c13d62d512823634c61626a9310ec987ffc3b46172d0f36827ac3bd60c7304b987fad32630b9b24388304b52631f9b062d831cc12e6159b060da84c490e27b98d098c2db418365c7338827f8c612a246231ba382fcb3c6316f96718857135c639fd104cb738c616b2155105f987fcc10160c7304b9875cc3fd61f9b05cd9c41417d648717518d8e1c1825aa3184f1b28c62b8a1fff05a4a7f4411920c6705cb829dc12ee16f70efb8283d50621d76ce18c2dc42b8a0b131316879cc12e6170b04d58316c3de21595064297c2418222bf50f7e8ab9c5339e8318fda875db506390316418c2d842b6d883185a4a7f43e0632cf14fe86c0c613ca0bb534b9640c61342a030f018f00c42b89a031c7688571380639d51044285f244e8dbfd18bff999dc14bd9fd18600877142eda1fb34ee8829943aca0b650f7382b5c3cee15af05d78787c123e0b1f0b8f85a7c3d3ed3d104ac82365bba20c8ee9e8d315dc7a193d184d482073c7a31dc57ee882015fbc20beefee8c2ef417ddbdd19ea88212bbba309a17d68677471ba21717251b82ef418bd8dd18ee2b7544177af6d105a68585c122e0c370b1b82bdc3cde161f051f82cfc2e7e08050ea6877149bbe09590fac82365db22158ee0e8c2dc43ffe0a110eda855446bb21e910bd69d8b43de18ed185acbeb43eda3176d0b89aeb4411861e97055b875348a6d86d18eda8775bf5a31ee943706eb46189accd106028239c15ce1757046b831dc3b5e096f05b785bbc134215c50ee2820143ab2ecd14370a5443d9a31dc50fac9377b99a31dc541a8a834412b21f59746887d843f4e0a6706738279c3c2e0b170b4bbb643d1a3295b0ba885e9c2f2e1f570b6b828dc2a6e0cb776c868347c6a2bf5104f385b5c52b5bf51a1f0add443ec21fa706738785c162e16976da86dd472ea2175114ad65d474ea20cb714ad69d4786a29b5114ad85e9c2a6edb5184d0bad4336a31f5714ad7ad462b8a0b59437087ed4e34d) (ReplayFast.packedGroup 6 0xb710ee287ffdecd28e6904ac85d64119e1db511fc99b0c3d22262d0439879cc18e609730ea585c2c9d458e69e8a08217becd31d8f5b34c2d8410bdd6698bffaa6a594d208c9063382e5c14ee09770b7b87fdc141e9c694f98729a62ffeec695c348301411ce1757063b876bc12de08ef0b77a71a5b8d39fd10af7671a708d21ffef634c5ffc3ffe1f610fd38299c19ce09e70f0b8225c2d2ea6f14234c278df0d3158d66a46e1a62ffe9069059b85cdc3c7e093f055fb41a5659217bee834c278d355190698ae287ffd2b5209e30b7c82be411f2158d6f94baea5ef520b4d0f0fb4ea3ef5387a969d48585c186e0af70f3782cfd359187a98f7382b5c3cee15af0b4fa6b23d75317510bd385e5c3eae0a37065ba6b23a753fda90e8b824dc2bee1d6f061fb6aa3fb539da904c782d842f3d9da9dad482d8413ae17af0ef38597dcd11b5a98b8787e3d479195a9fd64a3ca56152cb315d64a7f442d6e099f0f5bb2b251991a9a9840082dc42ffeeea9054085a0415e216f105cb82cdc3e6edea95f54e7f442d6ddea984f188bed7451eea98ae285ffdf5520a17067b85bdc143e1e3f7d6485be4131e0b617b647eaa63ffe1db5415476aa63d7ecb48cd54c5ffc3b7e1f17044b85cdc2fee1ff70fb7823bc3e3e089f049fb2d230553d0a94f64a3ca5615298a95c54a52a418ce0977050796a0dcde23b0eca54f2cc575929fd131218267df153262d50186e2a62ffe0bbf38bb662a62ffec8a90b9ba332391539f314fe887add1991b0a98bffbfb23a15315c504f185be50a5280a8e054e5ca43eed80a9f794b7ca44efaba28ef94c77bc16c2088ef794c5c3c16c217aee794e7f44133d8f298bff823242fee9fd10f0765ca610020b6d0bff8232419920ac90b648219c14ce1797063b879dc15ee15f70bfb8303c3c0217010ae287ffc139a1d6d04f5857ac3bd617eb0639859cc12e61773068582d2c13e6172b7c9485be50a53ce2904db7e4a62b8a8e296f14a44a4184a1577689482e843ad2093d3c63744a79c523eeac894c2dc42b8a2d0d0592980043de20c11040c778a62b860a13049e9e31c2aedce2985b0855db1c5315c50ee2825642eb21db70508820642aa20bc50f48918037453ca29063382e5c3aeecbc96418728a62ffebc290f8b8225c166e173704778227c127ecbc97e14f6d242f1dbc29e61487d843f4e0be765e4a9b8398531dc50bb685c4daf9208d94fe4b60a43e3a0c53052982a5c156edb48ec14fa0a530530b610aeb7a0a62eda1713481482c742ca61e530e8bb6d232053a02905b082fbb405380296014c2d843f3d8029dfe4bff2616c21faedfe4f07243bcedb48cfe4c5d442eae0ad7061b824dc116eeb4904eb75f276b928bc975e4bc725979217510bab82b5c186e09376ae47af26152e08b765e4efa25ce918bc9862b82e3c2b1e084f0f878323dab91a3c98ae285de42df20af9047c8799c10ae0c5705c78563c3e1e0c8f5b446d7272e620a8eeae4fc7243fea9ac9042bb450412b209a11d8782fcc3fe60c7304b987fac14966586f8e4c200416e215c50470833853c621e66e0e4c771411b2eb48ff64c29dc3ede9fd104f767b26180217ff0620a9bc4112d8ec984ebbdb263fea165f0bcf85ebd3591e6c98fffb9d242b1a22fb5f447eb273fa21f3edd64e7f443f7ddac9cfe8826fb359315c50fff826cdce91cac98ae287ffc16929030d964c57142ffe1fff05df8225c113e164d05a4af3277fa260990f938776c2bb632997d98633262ffed4c95a64e7cc43fedd4c98bffa2324177e089704778227c127e0abf0bdf85e3c2c9abfd134fe982631193df491678a7f453ae2a6f167a4856fc2b3e15ef04afbe4456711df498ae287ffdde938831045f6bd273fa208bee7a4c77153fa208d906276dd262f7ebfd106269f1ebce9309e366a4adc238e93158f0f878323d9b11bb49db7087ebbb693ad490ee266d274e120966f5a4c7ef43f6a7112e5a4c5de59b118b49952382c4be69315531e008d5443c859349858985c2c3e1609730bb9ac2c4e20aa1310b2d8891bda931f471e806b5262ff2cd88e6a4c7ffc3d1a1d8d0edaa56242b8a1fff05a4830042b8a176d0bffbe1243d9209c90ae4877243fee08f70ebb82d842b6e16f90fda875fc17fe1dff0ae2b4e2416b26b871316856843b4208730539879cc2ae609150639859cc12e61d7305f98302c1116092b0ad585aac2e16094b0ee58285518120ad90abf85edc1862097f0aff854c418fe09ff05bf87bfc2efe1f7f4a2485bfddb119449857f833fc11fe167f0f34829fbf093a84905f7ba12530930b6106477a1261342d388d424c77142ffeef89044b85cdc11de093f66c485de42ff21df90bc78571416b26b8741047be263b8a09a151c482d852712cb8975c4b1e259b121da543c471e27a712158ec3c4f36242ef29b8972848213b3713758179c47ae262b8af989062b72e262b8af98904b37ce27a712b3899934b9b83a713f9890ae264e262b8af9890f8768e262b8a0be70aeb87ebc3f3e1e5f7cc4bea23db131e7f60e8833a39b131fff4f44ba62573121d8d4ac4c317c2b8a09a105b082e3df31316f972846e62618be0b61538482e3bd3131fff0ac68317c3b6a8188f8c4c7ffc139af73146989c41412e6155b2a02606277d120b6105c76fa262b8a16f9664467a262b8a8f090f1285be415f208f95b44f9a243ffe09a13c3979a263ffe1e8d0ec6876d5b511fa898ee285ffd9511da898ee285ffd9a12b2896544c297c151e08d97c046ca263b8a329905b082b6c3a1e0b0f0f4785b6d461215310bd8854ec2f4a1d70e644e022473a2a088fa44e022490e20b710ae282c4c3ffe1feb060d831cc12e609eb0acd8316c3cda1f2d0b9687bc43b2609850ae1bcdc41025a089b5c4921c57a6180898b8587c2c12e61773060d9c4156162165b282363c263feafb095b84c57143ffe09a105a49e1cb4e1315c50fff82d257e61fb098ae285ffc3ffe1e8d0ec6826858a12e5096684a8c2414be0b490edabe023461317ff05b0821846532)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x99b0ee5829acb70e29190af2b90e4153a0957056c87c0c3bf29a3948ec8755c3b8e16e32790668e62b8a0b130bff87ffd387215c30af18764c128a08790fdc87aa4195216b1058182ab412659c39840082c4c3ffe081305d18764c2b9a08f5158c82bd3c8731fc304098268cf14e15c505898798d8de20a33045482c942ad20c2914f76c0e63fb6b769041dbb523c07317710b8983334159a16cd048b858dc10a61f9f194c87b6c13b6098705238289df5b209150526b6f646ac987d98ae282d644c5a512aedecc22342f621ee2f5ecea4c42b8a1fff05ac898b4a25646230a9e874f5e9121feb040da57643f5a15cd0639859cdde62159b0b55875ac1026161563cc6576616e215c50fff82d644c5a512b2311bd22410361fad0ee6859cc3de2347d0ac59a1a4f91d91d98ee28290c3c8615a51e0082c9c2db609fb04138f81c1171aed98bb885c4d29b208cd0b668245c2c6e1df10f6f87e7c13cabad8fd6cc5455d5d1bad98bb685e3579b2369918b482b6c3fb616db041d82c1c150e17870fa38265419aa6585198c6f3661802b4d9066a82b5410061ec10b888ad6c2c75b4d995ad82a1ba9b3093d24f565367f6b2d0d96c6c82a3c2baef8d9cd0cae3668c0a247aec6ce23643d1e0c5704f29d604b2e588d98fde8df8dddd2f768e86cc30042ee216e10f708578412ce0c1705f3827943f7a87590efe85ff42edac89911d382a742a2a0cb553acc7a1de6a20986c3acd7e642da9fb598b34acd64127acb58cdacc554c151a1d33044672d662b8a0b5940acbb96366b315c51bf1bf56417ce0b5940aca7964aa75fd59dbb4a95637ab317130aa38751c168e16db04ed8776c2f0e1dc7052387c9cc40ef348d2acc30042ee21dc50bb6af9642dc215e1060b82794129a0995644c8545489460a9d0ed985ecc3bfa232ac0acc7ffc2b6ac498df2ccca6560621fd6cf2cff6644c59ee59fecc898b493d5ce59917d8557b1cb315c505ac8c5e4a7e2657116ce824ab4cb39fd10f5b719662eda089d4eb87e966123aa898dd2ce4a442ed9da5984f5877ac18e609730ff587e6c1736a1312438a2d2324b3fd99794c7896610020b6d0589aa1643b26c459040e8206c1836161b0b39825cc2ee616ab0eb582dcc141a584743cc7116616da1e0304998236d9f3209730eeeb8ba350b30b7105b68216c18b6165b0b39825cc2ee60ccb0eb58306c3e160a0d040e87bc42dba1ddd208773e6616e21f5b066d859cc3ae60b0b0b659043c3de1c7998aba828330f33080105b887ffc3fe6170b05458762c3bd60c5b2e4787eb43b9a1ef1343487a45d5c1c399f94c8753b0733f2990ba77f66616e215c505b682c4c3ffe08730539879cc16e65e730639859cc12e617730495827ac1936159b0f758316c2c364871387c8284c1826081d282391e1c2b465e490511706662b8a0b6d0fff87c3c3c9e16f90eda856d5e53208730f3982dcc18e609730bb98302c1116159b062d8586c90e249eb387c8284c18261da1327c7ca664c5a49eb2fac9f2e490e2153d142b825cc3fe6170b0ba582b2cf6b5ec998ae28771411b2f89905c785be54131d4998ee282194f8763820d24cc7ef45955c4998ae285be54e31f8998ee28236546620b8ecc4cf15a4151de8999d039e6eb5133e8b10adb722662a8e0b470b6d8776c3b8e1f271e00980c3413308730f3982dcc18e609730bb9827ac2b36f318d78cc7ffc3bd66788c78cc59a535d1f71985caae8a46c8e56432d41b02a34e3315c505acb95a5466208730f3982dcc18e609730bb9827ade6330c5b0b0d921c546d19319dd148775bc6330cd7050fa6ba3863309a15c8c60c662ffe17510bab830dc126e0b37045bbd4643f7a09d6fa8cf5da413adb519853d879ec2db61ddb059385f1c780217b525ac6e4663b8a0b130bffb04642a8609930ac98325c2d2e0cb70f5f876fc11b2fae8e08cc5ffde4321f69770c87dbc3f7a17aef70cc5ffd4c320bbf044b85cdc157e7c7b1ef48c004970da6198fde82f9dd43217a70e8b82a5d3433508326cc7a8662bae1e5f0bcfa1ba5f5d1f2198ee285ffd5bd2c3e9580cb70643eae1f6f0577823650031dc19da0c85e9c2f2e16d7051b854ddb5d20bd6da0cc77142ff20b6155f48779c2f3e42835bf482365003216bf0bff8303c3a7e0bbf5e148337b60330c050473831dc3b5e096f05b7aeba300331dc50bfc82d8557d2c7e921418779c2f3eb7e9062fa6fa36fd317ff0bfb824fc197ecd890faf71fa63ece087704d7855bd1d92086ecdf4c779c2f3e9ae8d5f4c7ffc2b1a1def0bcf8779c2f5e085f0abba6b243b3dc3e98fb08299c19ce09e70f0b82c5db5d21fe6d6f4fff243b8a17ff5cf487d842f4e16170e8b87c5c152e08d97bb48779b73d336030ee2823651dd2e1e95f7482d343c2e0a370e9fbdda42f3de1e9867387d5c3cde0aef7bb485ebb7dd39ee905b082f9b3dd30b6157747bba6b5461fd6d774c575c3cbefae8c774c5c5c3a6ec6e9056d85b6c3b8e17b51a2371ba67bd20c5ec374c7ef418bdfae9ffe4a6ba375d30c6f6d74e71a574519ae9e014b2ba3d5d31f030f9a6aba778521d5ee574c771585d21def0fdea8ba42ff22a50f174c2dac1419a2e984d0893a385d3f8e90f46ad9a599d215c50ee287ffc2ff28d68e674c7ef42b8a1fff5274826cc16c2165f7c04693a6f18efb30e274c21d4a9624222fc74c57143ffe87696474826cc16c2fb30e474fc3a5199188e98bbcb59a3e1d309e37074855ddf8227046f074c2db41626cf690b3e879f42afa085f5cb487ef5aed20b5ee7b4e5da4172abc28fbb4cf7a56ed324db33bf75da610ea7112cbb4e9da5ced30b610ecf69da7f6d20875410861da7d692165efdb4c57143b8a17f92cfeb75a43ab2ed690abbb0da3e6d30b130bff8286410320cd304fe68da7d4620a12e1b4c26843f422a6322e192bcbbad315c57ab487ffbdad315c50fff87a351ad3b5697ab4c26cdf661b56998718597cfe059569843ab15a3cad3159b16ce9fa8b8ad332993ac0952c4c5e1b9698ae287ffc1692) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xd8c4d262e4c657e8a16696c62821d413add8c5d8628571416b209a12895824f4cf2609d6d862c771412b21fa5045282684a256093d3bb98275b7e8b1dc5042b823650631ef458ee282db4162617ff6d3cbd9142fda1fed0f498325c2d2e0cb7050785bbc2d3e0b3f0f5f823b411261dbf5d648949c2b361d9b05cd831cc2ce60973043982d2c16361ff30e95ae5152a8ab545046cb55136a8b8f196aa2c98b43f1d9545fca2a3c643f1e15c505ac9d44bf28b09593f516e5162b8a1dc50bff87ad55c8a1f8f1316af91412b217591d8785b3c13fa67733c2c82f14803dbe458fff876d411be95690b2f6b9163b8a08d941088597bec8b08010ee282db42ffe1fff65c287a0411920cc9056485b2410ce0a670bcb831dc3cee0af704fb857dc2fee0aed0af6a3ca413c6cc4504db8236535d21db564dc82ddb988b16694222bdc6416ee09a12d79ae6e412b25cc30ab4611163d6aef850ae2877143ffe0b590eda856d470ce0b775cdc8212c189617590639859cc3b6eeb8505a582c6c14a2f368f7c2c57143b8a1fff05ac876d42b6a16510f2882ddd737217590edbbae1418e61d4b0e8dbcda3d70b08cb0f8d98813970b17ff44c2a7b25bb0a17370ffb823bc113e093f055f85efddae2fb30eec2e7cc5b8d2af497d9887ed5ab098d85e7a4beba4189db5858633b2cc3ab0b9f316d64a402596629fd16794a99642b3ee98548188313bd30b1dc5046ca0845f661898585b682c4c2ffe09e35b8282fb414fa167d0f3e855f42a2e0b170a9b877dc16de0b1f051f832fd72d20b5f0ee2bdc143f4a08a572a08217bf50b176d0f308218465320adb0f6d8576c17b61fdb0b6d8276c3bb617db041d858ec2f7609fb058382a1c3c8e1dc7041382a9c177615a7055d87c9c3df61f4754428f81c3b061dfd6ca082a742e5233713b906a2162ee2176d0b898210c542e1f030aa982a742bca36170f16858242e22ce210e9a85cd4166a09950f3882523ee0b9569042f6dc1610020b710bffa2c14190208e1067087c5c13421de70ae282d843cce0b597f1862c162ffe93050f8f82684c5e593058bffb8014112e17370ffb823bc113e093f468282e553592f1897e14634166c065e7349a485ffc14be15c50ee285ffd8932815905ac898b4f2d2153d2438874f450aea1310ff58206c143609730639859cc3ae61d2b044d8316c11b60bcb0f95859ac2b36090b06158266c3b960a6b4a028a464149a0915721c878bc15b21df94d1c85abc2f620861194c82b6c3db615db05ed85b6c13b61ddb0bed854ec148e0abb05c38e0843cea1d710446826b442a1940585b885714162617ff0fffbd2243f5a1dcd0ae687bc5de621d9305a28204c12661575712c82c0bc00b9f79447ca53e575f2dff90b8fbf3e3bff3cef963fc8757c18de1fe705eb85a3cbce6faf90ecfa1f64127a6792e3fcc5ed42ee2171350dc82414160a0ae7046b87e4c3e1e5e730ae2877142eda09a1624c82d650fb21faf2311824f465321feb060d82b6c3fb609150526831cc12e616db041d8752c129617bb04fd82c1c3b8e08270fa3826542bca0aa3054e87c0c4d4e1e43047e8200c174ac19931a185c643e720ce930c482f3b9df3176d0b89875f42e2e1d370baf82e3cbce687d9049e8b2abf5f31eb5624c6ebe62cd2eaf94d7cc2d8418bdeaf98bb8bf3e5a5f2dcf90604b92e43fcdd2f98f5a85ed43abe0c6f0ff382f5d95d1fcf985d7b33e43fdddcf9c67c85dc43fe20bd7667cc5ed573718cf9fd7487ad5ff92e4b973b4653e61802176d0f64827242cee1ef705fb85ddde1f2c8f90fde875db91f3b5192871623e788f21ffef87cc30042eda1ec904e4857243b9216670fcb859dc3dee0bf77d2c67de63b8a1fff04ac87e94114a1da5046c85d65e6f2c4797dbc856ddacf20bb6fdbce6de4191e096751bc66de6bce68b7951bcb8de43acd8b79f1bc8553be6f30c570b2b979cd4e12e379c0acbca6346f3ed795ebc82d3dacf2168edebce6b258e92f73134827b5e63ffe0b9572bcbb264171e0ccf0adaa59e32af308750547795e61342ce792f39a4d25b4b246232895854f43a7aba790ff58206c1836093d142b821d418e6167304b982fcc3a960ccb578cb0665ccf27b5b0fa7739e6151ef6110f878563d6281d679c0aca59e6bce6f298f33cf19e4eee60a8ee33cd79cdb4b277735d3cd05cd8731da798bb685c4c2ffe1f1d044e8550c11860cc3056185b0c18a60a53054b87a5c156e0c0f054f85afc2c3a0bbf4eb8be6e4109ee47905ca85ed508f1e479866fbc6253591c4798edabdc6308f315c504d0be6e4109e1e5f194c8798415b61edb0b6d8276d02b20b592d1985eec13f60a477ecca0ee48c46512b49a4b6965d7b21feb040d8286c2a7a1d3d0639859cc3ae628570526824541796092b0f95859ac2b36099b053582a34523216710638b90e4ee32152ec1dcc5f7c2b8a1e5f04f28253465320adb0b6d82d64160e178705fa854c42a5e472734b9716e62b8a16f966847e6e616c21e5edcdce26e414ce17970f3b82bdd937395690abb626e743720a6504f385b5c2c3e95690ef7686e61802176d495c8759416ca091f0aea82fbc2b8a09a105b08323c16b216f97eccb6ae50fb2093d0526826546c9a5362ed5cc307c129ab2b9059385b6c160ed4d904ca6cae67802d4d93b2364ae62b8ae4b90b7cad2e580520c010bb8a32e42dc21ee10af0a5ce417cd8cb9cc14a0845d171b4b984b38315c2b1e9898f25cebb6412ea09a1701cac2e417ce15d77c6caa2e3d17320e35c6c6a2e6151e15c50aea82d64aa75b0b9860085dc42edab039759c85b843dc215e14b9c8259cbce687d90526824f59132a7594d9c8df8c4c6197398bb687ef59132a7594d9c82a743bfa15e543ac66ce63e064d12f59cc30042ee23299066882b442da21ed105b0857143b8a176d062b979cd2692da5940aca1f6416b2c499049e854f43a7a487175ecb226450aea1310ff58206c143609730639859cc3ae609150526874ac11360c5b046d82f2c3e56166b0acd8242c1856) (ReplayFast.packedGroup 6 0x9874acad3e1c2aa5e5958ae282c4c2ffe1fff4ab2826cc2f92088566c885da41096164b0639875cc3fd6179b4f4a8e5d42f861dc304fe8764c96d230facf4ac571416261fff4ab2826cd5b22094506748764c9f4230fad34ac590c19aa0c2d28a17ea572aca87a90ff776a563b8a094d68a087e94114a1ea5066c85d64eb020861194c82b6c3db615db0fed85b6c13b61ddb041d82c1c12760987064387d1c3f6a40737ff2792562b8a1dc555328214416b2d09505cf8557c10ea88950fd2b15a3112b1dc54ab4822956281d09585b8857143b8a0b130fffa5595682a1de70ecfb5455ea2ae5150f5a831b51982ad150452876942eb21d4f04d09f2e412e61ff30b8585d2c15961d2b062db4c54a8c2ba15042574c562b8a1fff4ab2826cc90e21feb0b0d831cc2ee6084b05b99ed6b5a2b956504f182684d8f5f5158ee287e95f5e1d515849ea2455ca2bd9157d78694572aca7cb904b987fcc2e1696e4ec8ac77142eb21d4f04d0adf952ac9891585b8857143b8a0b130fffa559413c61eb50ada831b48376f4150bd2822943b4a17590ea782684f972546125b0825cc10961ff30b85874ad742b0c730439b7054178a1d450aa285914be1e1d930f78822bc13a21d530f0485ec48f76e8990eb8770562b8a1fff4ab2826cc164a1685200f7d0561342553ada0aeff943d6ae7e50ee285f9db9ca17593ac08ca6410c20adb0f6d8576c3fb616db04ed8776c10760b07049d8261c190e1f477ff2c76552c11bfe58ee2a55952fca17e76f7285d64169e09a15bf2df2e4bd1250a4cbf2c21d5cfcb75812a58a330483461dc54ab28278cbe8d9be58ee285ffd54ca17510fd382e5c2eae0ad7061b824dc166e08b70beba079410aebee504ac85d6414ae09d73ac08268465320adb0b6d82c1d0bcab0310eeb617963ffe1db5050882db52aca3b0f05f987fcc18e609730ff58292c90e230dd32b082da383cb0b954572607963b8a08d95f72f450413addee5f77282684838deee5e772825bda281cee5fb7285bbda281f6e5dd729d604eda6b030cb72c7ffc2b6ad2912e44821cc18e6c550dd72c7ed459e2dce55172a2b9416c2168ec572c57143ffe956504f1826cc3b6aba28d172c57143ffe956504d9a9c2519c9dce58ae287ffd2aca09b34e34a339618de527afa72c571416da95650fd1b3fc4103a0a850514abfc5d4c9b8e58bb8857142e261fff553282d34119a0acd0b668585c122e0c370b1b82bdc3dee1e6f0b0f8247c147e0b3f0b9f85e4c3dbe0b490ae287ffd2aca09e304d987e7c129a0b610ac7a2d943d6a08755574be1a43abd8b65c1b28279456b6956504f182a1c2f0e082734e960d962b8a1fff4ab2826cdcd921d5ef6b2c57143ffeaa654ab2826cc172a0875576c655962b8a1fff663285ffd54ca816505df8225c2e6e1ff704778227c127e0abf0eef85efc2a9a2cf15e6468596180246530bb8605962b8a1fff4f98bbd242b8a1fff7818827bc10fe1f3f0fdf85adc137e15bf04cf857bc2b3e1eb70acb8783c1692efc4f532e6e448cc9aa658fff825d5274a1e8d0ec6bb19578caca310bff85fdc3ede0cbf7a326f19613de09bf0f07bd193d8cb15c50fffb319618ce0b4965987d1962ffea86505328279c2dae09770ed78587c3a3e1f1f054f8267c9e8e1deed432c5ffd7f4a0bbf044b85cdc3fee08ef044f824fc157e17bf56b88297b7f4b15c50fffa7cc59f4a0b495f5473e962b8a1fff05a4a7b258cb2fac957a4a9965759290096e34a7f45f662159f69d2b2b24479a8d857c88b13a46371d3a5c818b3d23274b15c50bff87ffdf94a0ab304d987f14144a09250a92874953d928f295ac2ac2a5699217ff6552a1695b5920cbec2d2f7a95c34ac6595f54a7f45f592a6595d64b3ca51122159f46c2898b488a5e1a58bff82efc2e6e08ef044f824fd6e91dea58bff87ad54d4a1dbf05df82cdc2e6e08ef0f8f8227c127ef2a4d352f19657d529fd157a4a99657592cf296e348567da549caa58bffa4024157df2a58bffadd25a54b9fd17d648afd5f1520c4f7f928257bf94b0b710ae282c4c2ffe1fff5b9283014140a16050fb38339c16ae1f57043b829dc135e15af0f37855bc3ade1f6f067782bbd9e4a09e305a4afc943d6a17af7f9285c3c2df28e58ff92f08443b89bf25cf92a39655e499f258ae285be55e4bc3190b8773c962b8a1fff05a4ac2a36e4b0b71058985ffd924a0b4d0ba687d34142e1e17041b828dc19ee16f704b78287c3c3e083f061f878fc2a7e1d3f0fff8268459e2fac90f368278c13d61deb0639825cc10e61feb052582e6d0a4ae9250b34b04630a4b1dc50f5aba49411b282110bcf7a496131e24eb6278724962b8a17ff636285de43c4afe25044bae2a42b8a81258b7c8d80bfc4b176d7712822758b729d70f712c57143b8a171349128254c2c2e0917061b858dc3dee091f051f858fc167eaf4954128278c2df21d5f0ac782365f5d21eb55cdc648962b8a1dc55518bdb15c84a0a7d0a8b82c5c3c6e153705b782c7c137e16f90ec782365878afae8f212ea095084a16b76412610962b8a16f9641287e9c15aebf450eeb6a096172a88e8e412c571410a290256e3485be576919025fbe287efd3d928f295ac2856fc133e159f0f5bbbf1720620c4f46c287ad5d309f7c58ae28771416da16f965e285fb4192e1697065b85a7c3d7e1f8f046cb0f1585d1cbc58ee2a0f143ec21ee769e2c745c3cce08d9618cb0f163d6a8cb8c1e2ef71535f20b8edee2c7715d38a1eb55ae282364111ef7194abc85a3b6b8bc5c505328279c2daee319044771717ee3217b561f487fbc2d1e0bd74bb47a7163b8aeec50bd287e94114a1ea5046c87d65d0120c8f062b8259c151e09a13ac0bea14d0e5eec5c762b59a5ced2168ec762c2e557371f6c58ae28243c2df215b705b0875db4d8bd6690bbb71b162b8a1fff05a4820042ffe1fff77a282a042d0217510fd382e5c2eae0ad7061b878dc126e0b370f9b822dd7d5209e3526287ad50da21dc572628215c11b2821104eb793162cd2))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x15c50ee285ffc3ffeaa654ab28278c1366bad555fa8225c2e6e08ef049f82afc3bbe0a5f5906825643d4a1da5790685e3d6fd20b9504d08ca6415b681590b6dbf66413f60b075818824f4e2b6176905e4857142ffe1fff4ab2826ccbeb27aa10be487fac3c5e0c730a9882ae42b365ce8f906c59a46c05b20d8bffaebd42b8a17ff0bc78253537ea0b9504f287ba42ab215c5058985c4c2ffe1fff5532a55941366bad504d08ca64f9725f59056d8576c12e681590b6d8776c1296174b0e9585c6c18b60b070bc387c9d77ea1e2f0a989881c2aa61fd30ec987a14164a0a455818824f4e2b60b693fac822a4159e1e832a216efd7cb2a093d581866fd62ffec1e50faf6afd62e26b8e569fa8794c2e2eecf4e9faf87d42cd215c50ee287ffd54ca956504d9aeb55cbeaecf5046b859bc3f5ef6e505aca9c642eb2c198f2fac5dc43b8abad5060482f9d13ea0b9576b2825642eb2de350eb3627d62b8a1fff4ab2826cd36921fe6f0fac5dc43b8abad5737a823659dea0c0905f3bb59583ca1fe6e77aea99575aaecf5046b859bdedca1faef37aea99575aa0a8f04b387c3dc5e9baf5e0f287d7d75aa3de9056d87f6c2db6083b058387d1c970eb030f17ac315db52a1e8ee17ac5c4c2ffe0c53052987a5c177eecf58600857142eda1fff5532a55941366e7b50f64827242b921dc90fcb82fdc2c1e091d047ba23d5906a1776c47ac2e543aee094d043a82795d8ea0b610ae287ffd2aca09b30adbba2c42df20b596fd8826852aca0915713a9f2e412e6094b0ba5874ac2e360c5b64baa8dd4164e16db04fd82c1cd2e6093d72ca85edc2a621738d1bac57143b8a0b130b8987ffd2aca09b31e0094d8c127ae5950bdb854c42e7215fb0efd8276c3bb616070f5383194acb20a450aa9971ec1649c9758bb8857143b8a1fff4ab2826cc3e0a15a50b9282c94a6c6093d72ca85edc2a620b850ec2be9d42db608bb05fd9a91c2c120bb74640ab6443f6dfa758ae2854ec140e1d7111b585ec419761fb704ed8591419f674b505db789d63b8a0ca504d2825c414e234073a5aae1d4176dec758ae2877152aca0959045287a943b4a08d90bac856dc176e16f904d0ae1d62b8a95653e5c825cc3fe6170b04a585d2c15961d2b0b8d8316da62ae5952a3085edc10961531063985ce410e6dc1504fd859142db61fb705fd9760bcf6b176d0b89aa995686af5b504618330c158617df4eda8797c129a09e55d6a8ca6415b61edb0b6d8276c2f0e0a4705fa831c4aa4d9db58ae287ffd2aca09b3641a8337beb6b15c50bb685c4c3ffeaa654ab2826cd7e6a1d7d05be85df43efa0a1d0aefa52d5636ac8350baf6c6d618be15c54ab2aeb54129aa499043a8279459560b8f6a4c824f42df215c50ee287ffd2aca09e304d9aeb5410a20b594d5a877e42c5e09a12e1366ad62ee21dc55d6a87984653298b5056d8576c2db61ddb0a9d85eec2ef60a870ee382aecfc8e16430b04856943b6239f50eb8854c43e5194b58ee28769419b21f59062fb42d410ea09e54c5aeeb543cc23299056d85b6c2c760a8718b5742d62b8a1fff4ab28278c1366bad566c485d7b7e6be3350ae287ffd54ca956504f1826cd75aaa7356da48557db52a1d9ed39ae5595766aabe95ae48767b766b15c50fffaa9952aca09e304d9aeb55b52a155f4e34b39659451e3358ae2877143ffeaa654ab2826cd75aa0b954c9ab6a5410eab9350f4785be416b2f93540acbb595fb32175941cc7e4d775aafc34dc9ac771575aac210cc9ac77151c6a0959046c833642eb20a8f0ae2aa9952acabad50b7c82e7c3a9ef2356f1ac57143ffe956504d9a056524b18e358ae2a5595786a16690b7c857143ffeaa654ab2826cd75aa0b9f591a87ad418eaa71905acbc8d63d1ad094d91ac57143ffe956504f1826cd75aa8ec57e1ac7a35c929bc35dd6a82a3d1e321eb52cfe8c38ca10634a75d2c6d0d61802177155328334415a216d10f68874dc156e15810feba20d530520c56e41ae71a515c988358ae2877152acabad50b3485be416b215d704a6b9b5410ea09e551ea85e94114a1ea50ed287d642eb2a1650a9d874ec2db609db056d82fec3f7615fb0fc382fd43d8609a116f3956cc12ae16b90f3c822a47ae9a3d58ee285c4dddaac1d50efca859410ca09a564eab902411720ca36cea8751c168ebd5904ed8776c152a0a470f93a6d63b3abbad51e808deac7c162c18e4eaeeb5413f615fb0b6d8276c2a8e0b2705e38dadb83ab15c50fffa55941366bad567788255bddabbad50a9d82cec2db61ddb0aa382c9c2f8e3ceef36ac57143ffe956504d9b9b2417adbad5860085db42ffeaa6505328759416ca17650fb2832743dce15e7056b87b5c3cee15af05d78787c123e0b1f0b8f8227c2d3e1e9f0ec087e043a3a0c1f1678857143b8a95656caa825642f4a1fa50f528769411b20cd90fac85d64191e154f0b7c82fbc129aa55505ca821d5faaa093d0bc1826842b8a17134ab29f2e496c2546104b98212c3fe6094b0ba5874ac2e360c7372ca821cdb82a1fcf0b22854c4514e1f2f0bd8bc954740e1552feaac5c4c132a0b070b8385b6c13b61e870593878ec2d0e316b0bfe8760d2b29a5558ae287ffd2aca09b3736487fbbb2ab0bef54aa82535e2a9a9558ae2a55942df29848f8aae61242b8a1fff4ab28278c13660b595f2aa9c25f9f1be558fffa55942b1afa9505ca821d413428a5504ca82c1c2e0e1f070b6d8276c3bb60b270b4385f1c7802a6950f2185ff4a2858a55849eb0953e4ab1dc50bd882b8c198a1d7114c08831b84ab15c50ee282db4162617ff0fffaa9952aca09b33e5ca945412e61ff30b858252c2e961d2b0b8d8226c18b608db72ca87f3c3bf2153171ca87cbcb742084b06258592c18e616730eb9821cc3fd60a9b0bcd9070c10dac79505e287a15b82a1d9337ae82e8c3eda2c86e3cac2dc42b8a0b130fffa559413660b2556c8825143c8a0ce90ec987bc49f4261c2f1cac77142e2617b11d038f004f3761d7104d28e084197678e904ed85ff41306) (ReplayFast.packedGroup 5 0x3299056d85b6c160e0bb543e6878bd9f9b7cb904b996a8c1296174b0e9585c6c18b6093d72ca61f3775aaa44d0f46b31342a62730726bd6af362b8a17ff0fffa5594136684090f1764f371d9addcd5ee687e9c13ce16976d666f7372b9aadcceee6c5d5c3b5e16ef6d666b7378b9ad9cd063382e5c12ee0a0f4d26657362a8608b7054fad5338b9b1d17049b8747c3d7e9a4cece6ea99575aacc4d5f66a47356a9a16d7040fb6a543bdd91cdd532aeb55989a0cb705efb6a542cbdbecdd532aeb55989a17510bebb6a5413ad8ecdd532aeb55989a0a7d058b854dc3bee0b6f0b5f8277db52a085eed66c30042ee215c50fffaa995989ab54d062087d842dc215e106048785c2e2e1e97060b82f9c1692cccd05b0b9bd3999b15c54ab285be416b2ab4d4ab2aeb55489a1e8d6626826858e9a1fe704f2821d4f9720973048a8252c2e961d2b0b8d8316cb70e093d1e8087af5cb2a15470ea382d1c16ce16db04ed8776c2a62178704c387c9cc40e7786e3a6c57143ffeaa654ab2826cd489a158d69c46ad363b8a09590fd2822943d4a17590eb38268575aaa44d0f46b31350bca1fe70fda8279480e63d010bc1898ac2a8db54d8ae2877143ffeaa654ab2aeb55989ab64d04738235c2cee176f0f77859bc3f5edee504ac823642eb20b490f878793c2df209a1194c9d6050bca0adb063787ed42db60b072d516d93754cabad56626a69342f4e0c670e8b82a5c102eda950ef366937989aca4d0b7bb6a33949bcc4d4926a89343a7e2cf173da64937989a2cf17a2668937049a2cf156266093754cabad56626830fc2dbeda950bcf6b137d9eacc4d8bffae394127df44d8bff828dd686a1736ca26c5ffd54caf84cd226c5ffd54cad04d7c26c232414ce1797063b82bdc2bee17f7060787dddc61a1576e826c5ffd54ca8f8d04f385b5c12ee1daf0b0f8747c3e3e0a9f040fb8c343bdd8f8d8bffaa995571a0c05067387d5c14ee1e6f43c6c75bc3ede0aef0537aeb55b52a17aed5c6c57142ffe956551c6876fc3c7e0cbf4092a9c33471baa655c72bd63414fa0b170a9b877dc16de16bf04efb8c3410bdf58dd532b66342a861697065b8283c2dde1ebf05efb8c342cbdd98dd532b86343c2e0a370b7b825bc187e1d3f0b6fb8c342f3de18dcd46857143b8aaa654ab2a1a3411ce1757046b859dc2ede1eef0b37a9c342df21f0f046caeb55bdca1faec346f2a34152e08b76d46cb3c5d9e99a8d8bb8830243d2eca8d8600857143b8a1fff4ab28278c1366a70d0bbc878942df2a8254a46831043ec21fa70b8b8259c3fce08d90bdaa86e3291b08010ae2877143ffe956504f1826cd75aa908d644682205a789c88ddd6abb3d42ea2093740f28215b211b0c010ae285db43ffeaa654ab2826cc3d9209c90ae48772418ce0b970fcb82fdc123a08f7447aa9b134e1b2cf10bffaa99537caa30d0fb085e9c18ce08e70b0b8745c3e2e0a97040b8779dc61bbad56d4a68c362ffec2f576868599c2cee1ef7767a87fdbda1b)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x1f1f0f1f832fc157e1ddf052fb8cb46c0615c50fffa55942df20b495216a74b3c65b15c50bff87ffd2aca09b35226a71a43ebd9d2d8ee285ffc172a09e54b16877e413f21e2f55e685abc2b8abad505acaa4b465320adb0b6d82c1d7859a92d8ae282db43ffe956504d9898b410e60b73063985dcc1096159b0b0d921c5e9ca1fe30ee185f0d6fe2081d05e2826a540e1962d8ae2aeb55989a0b596d168e084574e0abaed16c5ffd75aa09a1194c82b6c2bb616db0eed854ec140e0b07055d82ed5b85a1e2f5e16f3f352ac9dc2d8ee287ffd54ca95655d6aa91343d1a158d6626a1f342b4af508d216c57143b8a1fff4ab28278c1366bad504ac85e943d4a1da55bf482e5413ca17ff4ab2aeb541342) (ReplayFast.packedGroup 1 0x5ffd54cacc4d6f968301419ce1f57053ba1e33be5b17ff5532a5135279a1dbf05df87c5c112e0b370b9b87fdc11de))))))

private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check : (ReplayFast.runProg 8 (ReplayFast.evenMask 8) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = neg 8 ||| pos 12 ||| neg 22 ||| pos 36 ||| neg 68 ||| neg 76 ||| neg 103 ||| neg 107 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 8 ||| pos 12 ||| neg 22 ||| pos 36 ||| neg 68 ||| neg 76 ||| neg 103 ||| neg 107) :=
  ReplayFast.finish_target 8 8 (ReplayFast.good4_fromStore2 (Replay.init h0)) pr check

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (neg 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  C5SharedInput.rootMap_claims (Replay.init (Packed32Bank.Shared0.bankLink m sz extraU0 extraU1)) _

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 8 ||| pos 12 ||| neg 22 ||| pos 36 ||| neg 68 ||| neg 76 ||| neg 103 ||| neg 107)) (b8 : f 8 = true) (b12 : f 12 = false) (b22 : f 22 = true) (b36 : f 36 = false) (b68 : f 68 = true) (b76 : f 76 = true) (b103 : f 103 = true) (b107 : f 107 = true) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [17, 24, 45, 72, 137, 153, 207, 215] := by
    by_contra hno
    have : (neg 8 ||| pos 12 ||| neg 22 ||| pos 36 ||| neg 68 ||| neg 76 ||| neg 103 ||| neg 107).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 17 : Nat) ||| 2 ^ 24 ||| 2 ^ 45 ||| 2 ^ 72 ||| 2 ^ 137 ||| 2 ^ 153 ||| 2 ^ 207 ||| 2 ^ 215).testBit k = false
      have h17 : (2 ^ 17 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h24 : (2 ^ 24 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h45 : (2 ^ 45 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h72 : (2 ^ 72 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h137 : (2 ^ 137 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h153 : (2 ^ 153 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h207 : (2 ^ 207 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h215 : (2 ^ 215 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h17, h24, h45, h72, h137, h153, h207, h215]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 17/2=8 by decide, show 17%2=1 by decide] at ek; simp [b8] at ek
  · rw [show 24/2=12 by decide, show 24%2=0 by decide] at ek; simp [b12] at ek
  · rw [show 45/2=22 by decide, show 45%2=1 by decide] at ek; simp [b22] at ek
  · rw [show 72/2=36 by decide, show 72%2=0 by decide] at ek; simp [b36] at ek
  · rw [show 137/2=68 by decide, show 137%2=1 by decide] at ek; simp [b68] at ek
  · rw [show 153/2=76 by decide, show 153%2=1 by decide] at ek; simp [b76] at ek
  · rw [show 207/2=103 by decide, show 207%2=1 by decide] at ek; simp [b103] at ek
  · rw [show 215/2=107 by decide, show 215%2=1 by decide] at ek; simp [b107] at ek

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
  have b12 : CertH5.Sinz.extAssign p w 12 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (12 : Nat) = CertH5.slot 11 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (11, true, false) (by decide)).mp ⟨i, (coord (q i) 11 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b22 : CertH5.Sinz.extAssign p w 22 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (22 : Nat) = CertH5.slot 21 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (21, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 21 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b36 : CertH5.Sinz.extAssign p w 36 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (36 : Nat) = CertH5.slot 35 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (35, true, false) (by decide)).mp ⟨i, (coord (q i) 35 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b68 : CertH5.Sinz.extAssign p w 68 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (68 : Nat) = CertH5.slot 3 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (3, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 3 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b76 : CertH5.Sinz.extAssign p w 76 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (76 : Nat) = CertH5.slot 11 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (11, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 11 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b103 : CertH5.Sinz.extAssign p w 103 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (103 : Nat) = CertH5.slot 38 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (38, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 38 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b107 : CertH5.Sinz.extAssign p w 107 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (107 : Nat) = CertH5.slot 42 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (42, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 42 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  exact Packed32Bank.L0Data.block (CertH5.Sinz.extAssign p w) result b8 b12 b22 b36 b68 b76 b103 b107


namespace Packed32Bank.L1Data
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def s0 : Replay.Store :=
  C5SharedInput.rootMap (Replay.get Packed32Bank.Shared0.bank) (C5SharedInput.unpackIndex 32 0x76e036e8257402b83cbb072e032e869702977012e0e2e831701176085c005d0fce03cef0dce05ce80e743b380b3b0cce0f4e86a702a77014e064e8627022761ffc071d0d8e058ef80c7074741a3a051c191d8047078741c380c3b8687070741838083b040e07f681fb02fb780fb037b433da01ec1eed83bb01bb435d815db80bb073b409d831db0476007687db03db7e076c1b6d01b6875b035b6196c096d07fe0c36e0fac07fd02d604d6c3d581d5a0aac02ade1cac04ad005687cb03cb6072c1b2d05960196e1d2c052d0c960496c02583c5a0e2c022df0e160616810b41058005b0fe607e681f306f3705e601e687730373619cc09cd07660366f0d66056680b3073360ccc04cd0c660fa6e0f4c074d0da60dfec17f807fa1dfc0dfdfc0bf833fa09fd00fe0f7ec1df80dfa1afc0afdc05f839fa0cfc04fd863f023f401f8169bc06983a9a0d4d02a60ca6c1298029a1e4c0e4dc0c98149a024c1c4d83130113400983f1be0f8c078d0dc682e300e36058c198d04c60746e028c1c8d02460c46c11183efa0f7c008de1f0c0f0d038682c300c361d0c0d0d02860c86e010c1e0d03060d06c0418381a0c0c000df87fd06fd407ea19f409f5807d03bd40de835eb81df06df415e805eb027a0c7a803d07dd783dd01dd436ea0b740375835d015d432e812eb879d039d416f80ceb0d3a053a809d071d7c18e806fa1875043a003ac1f68376a0bb403b5c3b681b6a19b409b587ad03ad43af8356bc0568396a0d7c057d832d012d432f8316b825f022d401683e6b079a0d9a82cd00cd7f874d024d43c6a0e340635828d008d43868186b805f079f40868106b001a0fea839f03f5781f506f5417aa03d41dd58375019f40ba833ab869f029f404f813ab00ea0f6a81b507357c38f818fa047d0faa0c3ec1ea810fa0b540355c3aa81aaa195409558055039540ca814abc38a818aa0455002a0fcac1f280f2a1b940b95c07283b2a0d94059586650265403281d2bf034a0d4a82a543928192b024a0c4a801f002570f8a078a81c506c5603141d15028a0c8af048a008a878541c280c2b010a0e0a810502057000a0ff283f901f961be40be501f20ef2f81790679413ca1ee40ee586b902b9405c839cb83390239401c83ecb07b203b286d902d9780d9075940ac832cb04b200b287990399703320d328299009961c640c6502320432fe006407a50dd282e900e961da405a50cd204d2e01a41ea507520352c3548054a1ca40ca5e04a418a504528029074960524192504920092e1e240e2503120d12c1448044a1c240c25f02120412800943f881f8b03e20de282f10771702e20ce28271007161ec40ec503620d62f0562016287310231600c41f4503a205a2e03441d4506a202a2c0288148a1fbc1c45f83e106e14170a03841d8583610661413081f7b806107a141d080d0b0d420142872103217822107c141e0a07041b0582c100c143a081a0b8141064141c080c0b0d020502808107017c0808100a00050ffc07fcc37f017f203f81df9c1bf00bf219f801f987be03be40df035f3c15f005f21cf80cf9813e063e411f001f387de03de40ef036f305bc01bc875e035e7fc0af00f7a1bbd05de073cc14f004f21c780c79c08f030f20878007987ee03ee40f703773c177007721db906dc02dcc3370137201b81eb9c0d7035720ab802b9872e032e409703173e00b81f39079c81ce06ce60b3803390e9c069ce19380939009c0f1cc0c7034720a380239e1c380c39021c820e00ef600381fd907ec0dece0bd803d906ec04ecc03b03db206d81ad9f82b600b643b7a1cd80cd98136063641b7801b387d603d640eb036b305ac01ac87560356781560656402b206580a5980960316410b000b387e603e6417303b3306cc02cc87a603a67c0d3035320a99014c044cc01303e320f181b19c163006321d180d1981460646412303c33c0c30343202181c1983060206400303fd383fa01fa437d017d301f40ef4837a016f7f02f40cf4827a40dd005d306740274863a023a700740fb483da066f61b6803690eb40cb4f00b40734819a434d014d302340434826f006f700340fd483ea06ea60ba803a90ed40f5ef816a066a4135201a80ebd81aa06aa415500553872a032a40950315304540f9481ca02ca780ca01af41a500a530c940494804a038a703140d14828a008a61c28042904140014fc357807921dc906e402e4c339003921ec806c9c3590159202c80abd813200af411903e93c3978197a04bd0da405a4c06903a920d480949c1c90317a06481a4982920092411780093e1f880f8903c48762036260588198900c4005ee1e881a8905440144c3910191204880889e00881f0907840384c16103a120d081909c121002120e08060986820282404103813fc18100812080900040ff8c0fe03be205f009f1c03e03de20ef01af182bc00bc439e009e3c31e001e21f7107b80db8c06e03e7a0d701971c12e03ce206700f3d869c009c43f601f63e0db019b1039e806c07ac60eb01b3d05580658e0b301d3106980298c3260126201301e31e0e300631059e868c028c602301c3106180418e00301fd103e80ee8c0ba033a201d01ed1f83b406b4415a202d01cd183340634411a03ea383d401d4436a016a301a80ea883540154786540254402a21e500651869400944067818a38214001443f201f2303c80dc882e400e47c3b201b221d3d0cc8069ec0a781d2206901a91c152005221c900c9186240224401203e23c1e200e221b10193d8744034440a2032238244038441278027b03080d08828400847f0e080208800443fc03c7b071e031e83f8068f703f00df082f800f8605e019e10f70051ef011e0e1e87384187819c302700c7087d803d8703b0021e8058029861c600061041e001ef87f70168403421ea00ea181a800a841940114383f7002843e401e4303ee039086c802c8780c8074841a400a430dee049082f7004870f1007108188068860a2002210e100210fc104000421fc101ee07e0c0f80178203c01dc1c1b800b8209c001c187b003b040d803bbbc3580158202c10e6006eec0bb8018207401b41c3a800a82194009418790039040c803483e0a401c4106208110001060b801d8106c002c0e1980098100c00740c0d0033ba0c800481e1f0007010d800180c13b83a0201dc0d01c0a00320209000601828007b7410000003ff).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x30690659828ac2fca0a35061a83dc4152609f3075985e6a60d30ef305cd894c41ee12fa98fff82534141127a98440828a41a312ba98fff85f34129a22a89ed4c2f8c118e0ac716a08296c1ab608a705d383b8c13c60aa312c049aa63f3a39089d54c22b42f3a1fa89954c356c1c4d22a98fff87f344f4217cc9a54c7ffc1e222ab119c88b8a41a420d5105d985ecc1c660d330739837cc1d160f1b1e14829cc15e6088b0766825341c9a360915984b8a610023bc91e14838cc17660d5105908e6c278530df3074582f2c12560f1b0fcd8df844911202996608380a7f930f3105828d7243ffd27c9856a8380a77931fff076683934129a36091aa8889226b9309b118e482a341da60bcc98e4c3cc43ffe09b1155083384179a24511bf04ab26184e0e27052d8356c134e0aa718e04932612060e03075e8da02619308b105f1828341c1a0c749ba4c20b41bc6095105d985ecc1c660d33074587f2c12d60c2b05b28279417ca096d045e822b410260e29053e8394c113122498798820b41bc61fff07888aac412a2339105d985ecc1c660d3306f983a2c1796092b0fcd82bcc11160dcb06158366c49120ecd0726825345212081304d883dc4117a0a930bf485f941c6a0b6d1a98492261e620de30fff82f34151a0c8d1178826c410260a09073e8254c11320d9506da82c7414520ea49c84c5e7411592909879882c141bc60d7905bc8d2826c130801079882c14105a0de304f083b8413620d7305b983dcc11e60e33069983ccc1d6609cb04158266c15d60b3305b583a6c11020813051482de4117a3411054989c441a2a0b1505318398c1e3a08ac9978c2f0c1b2522f18582837e417f22aa09a78c2444162239711b28838cc14660d7304858220413620e69059082d241af23d71984883ba42f660d3304454e5c610020de30fff83b341c9a0c95044a83c5450e2081314108326c1c660f3305d982ccc432230909438c2c1416f208bd05f2820ac1c560e3307598242c151623b1873482fa27b630c6706c94b6c6132a0e95048e83a9273630881049982ccc1a660f3304b982fcc13160c9b12684aac610020c6b0735838cc19660a330439825441aa20f610690822027e630f3105828378c177217b904224acc61e620b0506f18e7443ffd2d3187a4822b26a630b490712494c61c6a0a929c98c7ffc1bee08f50487484c61c0e0b07052d82d6c134e0ea71de04a8c6134e0a6706338389c48612c318fff83d5413ed2431861682f8c57a21ffd07be833f42f5a091304e1826341b252bd1861682f8c1d7a0dbd0bd68244c1e9a2b109ce8c93441d9a094d0726826c410260d7907b8822f42fd22b0105a485f4279a30b4904404b3461af208e105f4493461e620b0506f187ffc179a0c8d05468204c13620bf9073e82264141237010514824c26aa30801064d891441e660b610599822027ca308730659839aa6ca30801079887ffc17660c6b05a882f3416420a8d15004914610020f1b064d838cc1e660bb305998254416a20e1110c84ae461b4a17ac99c8c20041ae60f73071983ccc17660b3306a88c6461a4221918590822027d232c8107534ba4647c20e769b48c300419420f2104204aa46134a0d649948c380c1caa289106134b2461e620de31a8887ffa71230e5b06bd4a24614b60b869848c2c1415c21f9905a84bc461c820a249b88c338416a12711859e83e0c15252b118bd182df419a523118400820b4178a0dd49a88c3c34111a34a09c88c381c1a0e0a5b06ad8269c1c4e3c109b08c381c1a0e0a5b06ad8269c1c4e22809e08c240c4d020e029a08c20b4117a0a9305f283b9410860b6d0770838926fc30b0506f187ffc1da609d3040948f8618020aa10450821026bc308b1078282f8c3ffe0acd0fdc821e42f62087104c48271275c30df511d04ab86105a0de30716824b410252ce186008b40419420f2114004a38616b230e186a48236241c30c0104208268418b60a5b066d4ed8618020f0504208316c14b60cdb06138fc8413413961862d8256c1eb60a5b06ad8236c184e0ba707638b00477413261862d8256c1eb60a5b06ad8236c184e0ba7076388a0240c30d5d062e85eb25f430d111bd0c2384136127a187268aa8277430ad511404ae863f9a33a196d085f3247430f5b1d008e6825b430f3106a88da8416a139a1862d8256c14b60d5b045382e9c638136a18404835c413613aa1845383b8a55430f3106f187ffc151a0c8d1a50c26c4102608f3075983a6a61430b05074487ffa7e430e5911404bc861e260853040949c8614b60c269d90c309c1c4e0a5b06ad8231c134e0aa710604948618b6095b07ad8296c1ab608db045382e9c1d8e3bc09d10c22341e1a322184d88353410253c21879882c143ffe0c890544826c250430de30fff824ac1e360a9507268204a4f830cb3058d4ef06185a3dc105f14cf0614b609a691e0cab0418593dc184f183b8c154609a3048983d0c2f5931c1861682f8c13c60ee3046182b0c7d0209129560c278c1dc60ac310204f3067e820be29660c30b413c60ee305618f602518308451860c37e4136120c197c082f8a7e830c2707138296c1ab609a705538278c1dc608c314204b50617c608c705638296c1ab60c27045382e9c100609e307718230c4f012a4185f18309c1c4e0a5b06ad8231c134e0aa716c04a106154609129820c268c1b39204184d185eb27f030ebd0bd64be061dc63b8113c0c354c12253b8186168278c1dc60f431ec0c2a742f592d8184f18e6044b030e9304894e606185a09e3077183bb47d030ca30bd64ba06119a08889b40c3df42f592681861682f8c1d7a0dbd1b0048a061206348107014b20616b60b069a40c3df4185a0be30bd682af419fa09129f80c33f41b7a09129b80c2c141df20c29044c4ac06160a0e7906a485fa27a0308fd0bd64b406185a0b5d052e85eb272030c2d05f18240c1c0609bd05de8d8062f5a0b7d04894e80611b60ec69500c220413620b331e00c3ccc1ee52c01878282f8c2fa6083304894a0061082300187638236c1eb5) (ReplayFast.packedGroup 6 0xef51ed44f0d63ffe1fb305358ce82486b1fcd17ea85f32506b082d06f182c0c1e060d6297eac7ffc111a0f0d1fca4ef5667aa17ac95eac2724183133d5846382b1c14b60d5b061382e9c58020a0294eac27242fc20c1890eac3a4410813ed586f085ef4183136d586008316c10f608fb042088b5612d224189e6ac21ec11f60969074c493561ad208189c6ac2c142f320d49143c483561c66096a9faac2c141e720e769baac2f8c580234589daac7ffc1c362c55068d48d5616c60f6316aac288c1086081292aacb00445013955861682f8c187a0a3d06014f95618b6095b07ad8296c1ab608db061382e9c1d8e3900962ac38cc1e660a6b0fe685f34151a0c8d1fcac3cc41bc61fff06b983c6c64412b9585b1828cc1c660e1a9ecac7ffc14660b33071983ccc17660c6b07b98ae827d2b3091057089c526d2b0f3106f187ffc12d60b6b071983ccc18d60f73064d8e2563f9a17cd05468323464413f1587aa87ffa5e2b3aa505824dc561e9a0cd2938ac2ecc2f660e3306998242c111623b0968ac2b845209351585708c1124a2b1fff07aa838fa522b2e4506134c456160a1fff1f0ac374c121d2e159a728aea26c2b0c2d04d382e9c14b60d5b061382b1c7a020e029a0ac256c482b309916004e056160a1fff12f283b4c13a60c850742836146fc20f1b071982ecc16a23c2506708bc924bcb1fff0fe6831ac72ca2ab107198284470b136e59262822024dcb08c705638296c1ab608a705d38e9e259cb0eed0bd64d39610020f310635839ac1c660cb30519835cc10e60b5106a883d8419c20b110488826c4191e0aef04404e5961e620c6b0735838cc19660d73043982d4419c20f7704d84c99610020f3105d0821841dce0a1705a885ecc3f660d3307998372c18560a0b06f28ae96554a082c99d2c2b54552123a587718c1044b4a08a69ad2c98941ced25a5852d8371a734b080b07758a1e410ba08689f52c22b410ba096b071983baa754b0e7904f44aa967c4a0e249952c3324514a0ba90fec82d62694b0f0504dc8eb8447c128a584168332411b20c6d04344bc9610020f3106f18204c74320f1b074d822041c660eb305d9823cc6a8a0d509892c20b44a0a08689f12c23b414da08689b12cb09416092625858282ce41aed2a258400820b41f123fc49e12c3d8413ed2c25879c8243a684b0b05042c83cba704b0b05042c8343a604b0881046482ea27f8b0801041682e2417520d0e9de2c3bf419aa0c0299e2c244c2f5a336905d34b71664b20a149ae2c3bf472b125c5878282bf4120a080304e28249c16b60a069b62c33541c2926c5852d8231c72212ac584b483262658b0e07052d8231c134e2c011c8849316105a0de30fff824441aa20bb30719824ac12d60f1b04568204c114a0e4d063e836526a8b0a1104d8495162ffe0e77077b83b74181d2145852d8371c1b392e45852d823ea6c8b08010798820b413820a1104d8835cc1ee60e3307998202c16d63aa89822c2004105a0b5105d985ecc3f660e33069983ccc14661fcb04b5830ac10360a0b068d82d945a0a2285045685e743f520b29044082324590922858416835b460312c858400820b41bc61fff056482504115a179d0fd48347412c60b430589832342fc92305840083d8448092d0584168b5e44a0b287912bc4e41653d23c789482c3cc4160a0e7906a48c1e46122095106908f1e412663a19069987fc41b6608909202c338459f22ff90488822045d322b5897fcc20041e620de30fff8aac467220d5104d882ecc129a0e3305e6828cc1be6092b078d83394191a088104ca83a5410260bc105298bea259f30f31041687ffc1a423c7905c8824cc556233910699826c42f960d2b04a682f3419ca2db096bcc2d4463d2086892bcc7e74115939798582822f416f20be890bcc20041e6234f105824d9e6135e25991a3c4e9e617c609e307718330c50813c7998c88200258f30f5906ec4d1e612de3f190614833ba50f333b904164c1e6176617b30719834cc1216088b15dc4eee615c23d7095dcc39a41dd133b984348287417513db9864d8df825b730c01056a8269454720bbd04de89ce4580209fd04d38369c174e17a7052d8396c1ab60b5b070383e1c12b60c8706b283d9419820a550fe0821024e730c2d05f18c4e4122609a705d38296c1ab60c2705638da041c053139867e8380c184e0a5b078382e1c1eca2158951cc30041e0a0c2d05f188b6412060c2705138389c14b60e5b06ad8316c10f60f0705c38231c134e0d7b068383d941aca0cc1042087f0414aa0f7d067e83bf42f5a091306b482fb415f21fe8916cc3c14185a0c3316008e4c4134e0ba7052d8356c1c0e0c270563835946b320c0295acc20041e620b5106a883d8419c20b1115004e56618021fc106108266242b30f4d062a4f96672622e5984928aa426cb30a5b04634996667822c009d2cc26d419e92a59870a8c96612060e87072d8289a58b317a506b24d16612260cfd05014e16610021fff051983c6c110237e107b087f347ca20b5095cccee84678208a691ccc3bf44f913d99850485fe41025359987928da024b3309af06a4823ba533308b1078283824161209c4974cca7a417653699845883c1411e209f104e24ca6617c609e307718b30411860d5305638244c61330d5b05d3482663f320b049f8cc2c14105a0de3058183c0c1906096f0677823bc1df20939073c820e411b20d4b108cc38cc14953e19845882f8c181a0e0d055a4e866160a0a330599838cc1e6608cb064d8c3a248330c01074c838841931301984768379240330c2707138296c1ab608c7055388f0257d3080b0605838cc1a660b8b0725897a616b208d89cf4c38cc119529e98719828ca63d31fb307998282a7dd30d9304894bba6160a0c29077c82c141cf20d4905d48f3a610160a0b071983ccc1e360acb1874cdf84108920e98bff89da41d5e0cdd069749da62ffe0add04ee87f7a66d30d5b056348da665520aa69eb4c296c128d2d6987988378c3ffe0b0d05e6825341c9a09b104098a424117a)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xd0905384898e17c61fff056682854102a1fe11dd14a18e1e0a09c51cc682e9475192fa385f187ffc159a3ba384c983e3257470c2d05f187ffc159a0e3d049e8384c1826395505138396c1af60e8707a382064102a1fe107c64ca8e180208b1061682f8c2faa362306d6828f41c7a093d0709832dc72aa0c2705138296c1cb60c5b041d82e1c1af608190bf087f8410820a7105d282a4414a936238600830b471fa0de10bf087f8469fa20c30fe28209411be0b811e618df0c1c0e21f506834df0e1aca3ec3052d8269c5802213505138389c1cb60d5b06fd83a1c15b626c290e1c3b242fb13ec3866d827ec150e26c384d0820541d9208b5065a85f6279870f05066282ae4426a0e2706ad82b6c134120c38600822c41e0a0c2d05f18aa0c118a0cc5062282ae4426a0c2705138389c14b60e5b06ad8316c10760e3b04638371c134e09c7063382b6c626a3af517c183a0c130617b704208f47414e12f838600830b417c609130bd68f60c47070d8104d04f60e180208b10420829c418020be305be87e9410421fc106108222416a60d9c9541c383c180208b105f18e7f4184e0a2704938296c1cb60b5b062d820ec1d76087b05c38231c1b8e09a706bd837ec18ce0f3b05038b004626a09131d018210414e22eed1c864e80e180208b1061687ffc159a0cd10568836043f620ed906e483b242f5a0b7d04c48eff24ffb0da506b24eff61e0a0be304e2897141ea60a050554836941b3939fd909a8300c580209a705d385e9c14b60d5b05ad825ec158e0e7b1a7a4f3f62f5a0e9d06b24d3f614be0c7f17064e3f611620f0505f18cdf4181a0b37052f831fc6c6a0cc51b0e4cdf6180208b11b1e8acf419a20ad10bdb82a041b023ebd113e8b9f612f60d7b133ec296c1cb609a7051389bd244fb0c1906e48fef414b609fb06138376418060bc3197a4fef6185a087b04638269c469a17ad16008300c5c6a391105138396c1b4a0dfb06b2822d41bb13ebd878282314198a0ab9109a8309c144e0e2706938296c1cb60d5b046d821ec1af60adb05ed820641ad209a1064883d42567b0c01078288b74587a0cc5109a8309c144e0a5b072d8316c1af62bd504204d8f618020c2d04128237c716a2dc5132c82a1a587b0c011dee8306413920841062d8256c14b60d5b0613829ec6d593bdd8600830b417c6097b06bd82dec14b60e5b06ad8316c134e0a2705fd82104426a083104e48b004150617d8916ec300417023c5d1cae89fd4426a0a271c4883c14184e0a5b062d820ec10f60b8704638269c14ce2c011bd68391445d9395d878283314188a21351f2a8309c144e0a5b072d821ec118e0d7b1af64f1761e0a0c2d05f182a0c1b06359d066283114426a0c2705138296c1cb6087b047d835ec7b3b08191ae2835a26b3b389d1a4e8296c10f6229d06ec8dab41af60f7b072d8236c120e0d87198e48a7617f636ad06ad82dea693b09fb1d8e83762713b0a2707138396c1ab60dfb07438341c663a0dd89d8ec381c150e331d90b6832d41c293d1d857a85e941a62216d073a8f5a41c0d311d8719832cc12d60e0b18924d8761e0a2e0d173683b141c8a21351f2a8309c144e0e27052d8396c1ab6083b043d82e1c118e09a70533835ec1a0e26ed05b7897b46bdb234d147a497b6180208b10bf087f8410820a711776c24241a122aec9376c24944ada22ec9576cd3d4174a0e549176c300411620c2d05f18206418322e3506b4826341b1a0913053883bf4199a0909072a889d4174a17ad05e4821024adb0c010bf08210415ea216d8600828841ac92e6d86008e2b416de092519d6884d47caa0c2707138296c1ab609a706838deb42fc20841057a8b1626f5b0be3171a8fad4131a091299d6cb004134e0ba7052d8356c12f60e0706138256c158e0c03057a89ab26d5b3f35040c49ab618020c2d06b2828841d3a08410bd685f8417920c189c56cf5344c5a092513fa8300417c621351f2a8309c144e0e27052d8396c1ab609a706338341c626a0d650489828847d6a17e10420498b618020f0513fa884d47caa0c2705138249c14b60e5b05ad820ec10f60afb04238251c118e09a70fed828ec1af60dfb07a38319c140e0bd504e28ba3411623acd05388ae343fa2338c9d66c300411620f05061682f8c1a0a299907848381412260d6906c9820643fd20ded0bf085eb410821fa5053a48d366a9a0c2c9ea6ce4344fea314c9aa6c206418320d6906e48f402629b0f05109a8f954184e0a2704938296c1cb60b5b041d821ec15f60b8704638269c3fb60d7b06fd83a1c1e8e0a0704e28259463192b8d8ff0837c2671b0be3061887f8418323eb5056c8fba2731b3d0d06188c232631b0c0105328ea345d1b3d0d184683d0418613a8d8600822c46d8a17e10ff08210414e234f5054883c241ca9308d845883c1417c61fff05668f43414e20f8d06028264c58f13d0d85f187f84171a3eb504894e43611620f0505f189fd47f6a21349706c22c417c60c0d0486822fc1ede09251e06c2054150e0e8706c38296c1cb608db043d8231c144e0f7b18fa49fd6580209a705d385e9c14b60d5b05ad825ec184e0ac7073d8c7d669ea0c0290fac296c1ab609a7071389bd6580221349d7ac37242f8617ec997ac30b417c60cfd07be8cf1269eb0c2d07be83bf450e928f58600820641832277506b48272443a927758600830b410060c2705138296c1cb60c5b043d823ec118e0d7b040c830641ad20dc904e4826642f5a0ca90420489d611620c2d0484834241caa099d06694a1d61ad217ad06e487fa27f6b0c2705138249c14b60e5b05ad820ec134e0c6705038c4d4138a091306828fad43fc20a709f5ac9714556a0e5b063d835ec49a92ab5878282f8c100e0a2704e28234c100524b593e08382a716b0c01061685f14104a0a149f9acef141ad12f35866a83df4180527358600822c419a20ad1063885edc11ae2c01076c8269c14b609fa989ac263465e121358bde83b5412052e35876a8d8d6124a17bd152c4e8d6105a0de3044183752446b) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa5b046d8309c1d8e2d0104814ea1e10020f310582820b41bc61fff13bd821a43f520b491c03838cc11960c6b070d8a0d416c60f6304568210c1ad60b6b0475834cc1e660eb305f983dcc19360ab304098220418a6085306e082704108a0dcd050482dc4136138078400820b41bc60a33055587eac12d60881045685f041b820b0307818220c3fc628350fda8246c1a360d330799829cc1b960cab0535883ec144a0f310fff82c343f9a0dcd1ff98355419620b4c907dc7ffc126a0b35044682f424ef7082d04058382c1c660cb304b582c6c506a08ac92bdc290c1e920f63125a821a242f7267b04004f9ee11d60881075982aca4cf708690fd482d2416520880913dc20b41c3e089f1f988232c1596287b871983ccc12d60a0b068d822b43f520d1d05b14aeee1b9a08ad106a831aa7b77082d0bff8fa926b771fb30528496ee1e620b05049982ccc1a660f3304c583dcc13620d1106fc8226265772df316b548aee1e0a0ad3061982514198a0ac50762820cc5a16213b061682f8c150e0987052d8356c134e0abb05fd8b00415060d83055685f2413b1213b966d85ff41bfa223b05ae829741c1e323b9dea830b244770c2d13ed82bb42f9208bb065d8296c1cb609a70be38b004135a0ddc93edc30b417c6273510ed82a0c1b060aad04d6827641bba0dfb072d85f1a43b70c2d16008269c14b617db04fd82c9c415617d9067687f0a59b70e0f06008b004134e0da705d387e9c14b60e5b06ad8236c2fb608bb04fd82d1c184e093b0bfd8351c12b60efb062382b1c1876376b05ea8210441560ec1104c839dc10ca0c7710cd825242fb20ed905c183d64121e08010600833dc16ce0c5705a482cc418420881051c828cc18460e33070d8358a43370c2d066a8bcd4778a0c031c7585eb410fa08550fd687fdc5e35349b879882c141ae60e8b04d8837e41a220f18978dc3ddc141e0f31045882c14105a341b066f87edc14fe1f9706b78c2ac70260e330538835cc1d16096b0738826c4115a0df90688838a41131341b840083004116238130410829c412ea0e710611833dc1bee0bf705b38315c12ee34cb044082d845dd6084306b18386c623a0b1a9775c3cc4160a2ecb0719835cc7f2a30c106f183c6c3f36095304094e3ae11621fff056682054142a0ef107c64ddae180208b106168334415a2273513d5837625ad7090306138289c1c4e0a5b072d8356c18b6083b05c38211c128e08c706e38269c1db61fdb065d837ec1d0e0f4706338341c1aca0921048a8ceaa4f570ded0be44eeae161e0f5717484ceae180208b10616829dc71e632ab066882b4417620dd9076c8be8c1bda0e150be483a84102132ab860082f54108223e107608208418421fc117954c2ae2ffe39a49055ca8cc11613f2b877e82a625e570801045882c14105a0be304da827d4536622b304898344c171a09930618829c42fb208cd04a485f241caa09750fd6821f41dfa0c2316858243c12ee0e77063b833dc141e1ff705b38315c173234cb044082d845d960e3305e5825ac19d60ca5045685e741c520f1c9765c5ffc1766080b0785827ac14a20ba9065e838641bd134cb851982acc1c660eb30405823ac7fc53f4b860082a041d020c411aa58240c144e0e5b07438e3cc7c95354b878283314580209a7052d82a1c4b153e4b860083c1417c6258b04818309c144e0927052d8396c16b60afb04d3837ec1e8e0a071b1982d041e8236c5076c85f641eb22fa304c98da64140a091292c5c30041e0a0ad30619820cc5802393104d382e9c14b60d5b04fd82d1c184e095b06018d8cc47c20b4107a08cbd42fb236c504da87eb417062fa30686839c44a162d0b9b128fd54175d250b84168243c18ee0cf706fb8283c3fee0bf7062b8ffcc1ac60f63060e822b412d60e3306398272c11560bd1051283cd27fe70e1b048d838cc1a660b2b0539832ac746a0bd1069a4b7ce1802090306138289c14b60e5b062d8231c1bf63af305d28210275e70c010458830b419a20ad1076c837641bda2b909c79c3c14118a0cc50622822e415720eb904818309c144e0e27052d8396c1ab60c5b04ed820ec1c760ebb043d823ec15f60b8704638371c134e0dfb074383d1c1e4e0c670683825a414ae20729839c3bf41d312073860083d64796617a506b2830843f8229b3045882f8c702622b3053882e34122529b3861682f8c4566091306c98370c2f5a0f7d06ce821d41ca922b3867e8c4ca79670c010420884cc61660be117d1898ca616708b1061682f8c6d8a2fa304c98da441b6209130fe1833f4195a0ea9064c82644134a313387a68395242670c011b1983d0417b136338460830024c670c0105a08385254670c31067882bc46d893c33860083c14185a0a59047c8ef4c18920e4906a78333c2f9e2e7d0ff44ef4e11620be319518ae8c53a60c0d04868297c18fe3c0c94e9c3004185a2b1313298209417ae08df04c08d8f479260de10ff08f30c6aa60a5b04d38b004426a0a2707138396c1ab61fdb074383d1c15b6226304d0830c443853553878287ffc159a0a8705a38309c102a2135041983e324ca70c0104588d24c19a20ad10bdb82a0417623c9310298faf41bc23cc29029c3c141bb20ed906e483b244b260a5b061382c9c426a0c33041987f0a4b2709a71600884d4144e0e27072d8356c1d0e0f47056d8be8c1c2a0de104d04f24e13f6267d06fd4d24e51262135070789fd251270c0106138289c14b60e5b062d835ec53aa08409589c30041e0a0d8105c0832046fc608c5066283114426a0c2705138296c1cb6083b071d821ec11f60d7b1a0987f847b3934138458829c470270c01041087f045d0120139c128a8927fc70b05042c8c4926fc70f0514f1884d41d8a0e0f16008269c14b60e0705d28f5341ac929e38458830b417c60c2705138249c14b60e5b05ad8316c1076087b057d82e1c118e09a70fed835ec1bf60e8707a38281c6ac60a8306c18376418621fe10578838526ac70c0107828b00450c60e4505d287f04116234f513ba839543fc2) (ReplayFast.packedGroup 6 0x2e7707b14c47e160a17ff068c82c6417f2097c930fcd7bc11593a1f84168378c12d60f1b14574f07e1bc61fff051982ccc1c660f330465836ac18d60e1b064d83d8c16c60f8305218204c689e085306e64d7be105a0de307148288c1c3a2ae112dd8224c10860c430789823842fa20f709177c2acc60de0d7904d88344414a20ae905b08a1dc17513f6f85b58b9dc7bcd376f879882c14105a0de31ef38a89c491e3e67121383ccc688e0f4b056585eac193608ad1357825ac1ad608450719834cc1c362c9707b18204c678e0c091c8b4c1be10023cf718678238414a20e11048c8c9da575f2ef70fff4cebe7bce0f3307b98f084735e27cf100b4e6be3f3a257b1f674c6be19fa371490d7ca4dc17c53eaf86218e2ba5d5f0f0506de8ef3a4d5f0b0506f182de41af2081307468ab3a595f0f05061982b7415c538af87218a2be10260a230456482be1dfa0c911e6a4bcbe150e392f074349cbe1a460b629d97c22c419e208109997c3d6c64c208db0763830b41cba322e9c97c296c1cb60a2704638269c58020c2d05018240c113a322f87ae85eb2445f0c9118394f0be1e0a23cf05f14d0be1a3a08ac9217c334c1225382f87988378c5f9e1ffe9017c3cf43fda08ac97e7c3134149a34a093e7ca89c491d3bcf867c8c4d2579f2dcf05d44cf3e1cf2084491e7c7f4c17a6091296e7c2524183135cf879887ffc2fe21ff106048d93c1b993ecf97c78945a5d9f0c2d05f183af41b7a33c49567c3cc43ffe096b05b5838cc1e660c6b07b98fbdc1b9930cf879882c1412d60b6b071983ccc11960f7314604cd3e65ea323a91a7c22341ee13d4f86168316c1eb60a5b046d8309c1d8e17ad06ae83af41205364f879882c141bc61fff04e6822341e1a3d9904d84d13e1e620b0506f18204c1d1a0c5305b8821125f1f0f3105828378c3ffe080b06058282c1c160e33069983ccc19660f1b05d582b2c14d60b1b07b182d8c1f06081304298314c1b9a084505b883a32491f0f3105828378c3ffe080b05058382c4ef60e330799832cc608e1fab056582c6c2fc60f63170b8a43e11260f1304228373418120b4c9b07c34cc185609e49d07c7ffc14660b33071983ccc18d60c9b0fe68a7dc2f99280f86a48bc52601f0efd19484803e1e620a330599838cc1e660bb307b982d445f420d509efbc3cc41bc61fff1bf08e25273ef0f331edc4a7de1e620de31d1087ffa7def0d4d04d84bbde786a1fcc9b7bc27d441ee09a7174b8296c13463aa09e7bc2c143ffe0dd3173b8211473d2096a987bc9b141c0d20f784fa8b8dc7782236916c349dde1eb63a011fdb4adde160a1fff06e98211411960acb071983ccc12d60a0b068d8d9dc62492e779354820b26cef082d113d83db41ec52a7799eb8da4264ef24770440489de105a0f490434821b413d1247785a482d841dd1287785148220260ef09f50487481de16c217e89fdbc316c12b60a5b06ad8309c174e3c1099dbce4dc16ce0c5707bb83c14636e1fcf04dc8df5a636f1ff707828243c197209b9075c82ddc141e34671d0c8df841e360a9b0719832cc1e160b0b073b835dc76ae25569b9bc30b417c60ebd06de85eb41046091306518338a6a6f0e0316cb8240a726f213704874a4de1c063f010481484de11ee2a37171bcab5c17c5363785a882d8411c22f24951bce0dc114e0aa7052d8356c134e0e271dd04e0de13c60ee315eb8309c14b609a71de04df5e169e09cf1a338a89257af36d706164cf5e185a0c5b07ad8a61c14b608db06138229c1d8e0e0304f18eb5c1dc536d787018240c75af0a9d16724ab5e118e0ac7052d8356c184e08a705d38e35e1c06090304f183b8c1d26278097abc336412520dd104404ed5e105a0d4917748c2ac1cd2086d178a4d55e2ffe0c0e92abc20043f52086904948232411013e57870188e5c1205365798cb8380c653208a7052d8231c134e2280962bc380c598208a705538296c1ab609a7059d8301c6d2235e111404ee5e185a0925075e8f3f2472f0bbd04de8cbd25b2f0dbd075e8cbd24b2f0c271ccbc296c18b623e098cbca90455923b2119ea4ba5e185a09a705d38296c1ab60c2705638fe0412052c9785828378c1996091b161382112612f082d078d8326c1c660f33040582dac7bce1fa904348379c1c522d309a8bc3ccc1595251787a4821a2722f082d06f187ffc1e260f8315dd4b85e105a0de304058382c1c660cb304b583c6c1636081307b182d8c1f060d2304564805e10d20f490400820b410d21fa905a4838a414523c669ef3c2ccc14160b6b043483d2448cd29e7861682f8c51ce091316c382bf4198e0ac707018396c1ab60c9d04dd833ec14f622d507544a39e174e0d5b05638b40412060ebd1b0a49d9e15fa3587052d8309c1c062d01066382b1c1cb60d5b067d829ec12d22c669f33c2004105a08690fd482d241e920d2904948f19e7cf608ac9633c2bf4193134679e7482c1248cf082d10bd822b250cf0801079882c14105a0de30bff87ffc4af635471f1382e24109208e7072b82404544a080b06058282c1c160e33069983ccc19660e7306b9837cc1e36088b06f582b2c14d60b1b05b183d8c1086081307118248c18a608530498821141b9a17cd06bc82c3413620cbd050483e441bd13e27862b8f09a5c4f08ad040982dac1e660c9a9513c20b418d6287b05354f09e19ee24269613c314c16c5342786de8364a484f08010798820b44b8e2a470fd48d11c1a3a0ba10bd08991c16c533c785828378c10261ff905bc821124b8f08010798820b41bc6277b0456821a43f52096b06b582dac1a920e33069983ccc1c361ff304c58326c16c60f6304218204c18a60f9304918ea1c2f421fa1070083c641e513547841682cb41e5a0d9704db824b44ef6086906a48ea1a4c8f0d1b07998d6ea548f0e0b1823832cc10860b1b07b14d11e105a1fa910bd834745729304786f18202c1c160e33065983c6c16360813051182d8a470f1fff07aa8c2425b0f2d011e084d61e10f608fb15624e61e11c20a5094c3c316c1eb6)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb2506929b0441ece0a5735705b046180208b10782830b46a6e36f706138289c1c4e0c4506a2826e419720eb9052d8396c1ab60ebb047d8231c1b8e0cbb06bd82b6c2f5a1fc907be8c10418420aa904d08fb54445e0e6110575d7861e0a432106b283d1461ed79e187828e4c47cb20e0704838341c61ee0a5b072d8356c148a0b4535905db861e0a6ae122108b47c137236913cd05ab861e0a0d9907a28396418b2252118509dd84118e0ac7052d8356c114e0ba7077182fdc1cee3a7905d1824846b4a367907bb87fdc12ee35df06bb5dd8618020c2d219082c941a4a0c65042085eb418420f7d04d188e9286c30f05365083d14198a0c4506a295684a2c217f7187b8b47c622a5101220090102a2c30f05338083ae42fee30f71a9b8f3fc184e0a27052d8396c170e08c706e38269c14ce09c707938319c14ae09f50600830b417c656a11b9b95e841aca0b250692821042f5a1fc1061083df414aa0d9d0ff28238c19463ee8abd0c3004185a0be306d283194174a17ad107082d0411822dc50bf682e541f2a0f430471890baab430d753e5085fdcf3430c01187b8d4dc184e0e27052d8356c118e0dc704d382b6ccd420a8111c155a86124a33a4b350c3004185a09a506b282c941a4a3b610bd6830841efa3040be50c5fdc61ee3e58b650c5fdcf1414ca1a88091004a08262c107999f302f1430f052010835d43fee5821221082914168a0c5925908e4c47cb2772187038241c1a0e0a5b072d8356cd64308c7151852c8614ae6bc12e9082494864309a52a1083592ba4308010582820b4185a0e7704d2950841aca0c2505928349441c20ec10440837dce5820a0f05b082d24176617b30719834cc12d609b3044583504106a0dd10768835dc737e26e505bc85eb4405e17e8aa10c381c6cb22130a210cc3dc6dee3e58ac10c3c1418662c0104d38296c1c0e3e58a010c2c143ffe53c105698374c190a0e8506c29af04e78279c107825af06141e217ea5e0c37fc42fd73c1983b8cedaa7830f05288091004a08262c1079987fdc141e76c12ce0830ccd98179c1862c98702b3830f05056282914168a0c59276058706105a0de30bee87f74107a4e00a760d9b04ed830e773e608243acd8372c1368091a041bee0df52c00884c2e5832bdf04bb54b061b4a0a54b160c3dcc527d42c1968f88f82f9830b05079c89cfad98308b1061682f8cd6820879063c8263c13de0a9f074f82fbc1daa7701040f82494134a0af506b28381c1a0e0a5b06ad8231c1c4e24c8b5a0c335496830e0f0600830b4dc820a4907248353c179e084f34a09b404149e0af5049282694c481694186a88304457be088f11cc8a4547e557e4186dd8d3fc2f756e418600830b4f08217c50fe28297c1ebe0b9f2e209b4043f3e0af53120c35941c0e34ff0683571061aa20c112b008af7c7dfe1faf04268c03af0830ef70bfb8c3dc4eee0f672020541061c36353f068d501069f026f81045b88f82df030a57264053e06141e1ff71a9b8309c144e0a5b072d823ec1af608012cc08b42c121e0e7723408b9dc7fc60d5105a887ea4148209c10440566066dee0f05071c831141a8a0cb9075c82ddc1aee0e7723408354416a20d61354051a06da020df72d40c2bd45cb16a8186088b0fc12ee0efd04cc8f354105217bd15e75b2065cee2866a640d5c0411620be33c80821e418f20ad53b808207c810217ef123f92c0281030925057a826941aca399707035dc06da024b00ab80c2a7cb2016701862d8f53c14b60f7d06138380a96030d51060890c0457be17aea180c3bf41d32291507015b4063ffe0bb30439838cc19660e6b121a5e4061dee5901856a9a406665e23e0a480c392c1a66091aa880c25ac16d60e330799831ac1ee62baea700dc80414dd7601966882c12ac030f3105a88de8410020d5105a8828445bbd720185828803c57be0bb30bd9838cc1a66349b04458b342a8030f330fd9835428803080b1a9f8282ab0030be304638331c158e0a5b072d8356c10ce0e6705d3898fa4fff1fff0fe685f341e1a088d1c174f7fe3ffe1fcd0be68393443fd39ff85998f004741d31ff87368236243ff094d16484fbfe3ffe0d730479838cc1d660c6b074d8df842f993cff845382a9c69ff0a5b06ad8269c1c4e21ae987fc390c18863a1e9fbfc2c14117a0b7904f449dfe14660b33071983ccc18d60f73064d8f7da6aff209905a882b841dbd297f862b82fdc64fd217f858287ffc1da609d3064283a141b0a30be993fc7fdc141e0b6704fb8c24448ff0bb30439838cc19660d73078d8ec7a5f7f09b106088e61a4f7f0bb30439838cc19660d73078d839ac19aa3df7076f4e6fe3ffe0bb30439838cc19663f95073582f324d7f0f310fff82ecc10e63a3f0719832cc1ae60e6b04d883024179930bf9d1f8d8da417f0b511b8883d845e49373f850c839a24e7f082d173b8c494463e0b630fd483db4685d353f871983ccc1ae6293f85358aeba627f082d043487ea44aae0cc912ef498fe43be383e9d1fcc0fc16092a3f86168278c1dc60ec310204b0fe10020c2907088c092707f091305518c6ba607f0bb30439838cc19660f1b07658c3a277bf206106164af7e10020b5106a8838445bbf0b6104404d77e5dd20b7692efc2acc1a520eb30475822b243bf098d04618d09a5dbf249f06c8822c417c6205f060683834121a0a1305b48377c56be201904818380c4b3e0a5b052387f1c4d3e1fbc95afc3004124a225f052d8231c4cbe0a27072d83b6c1d0e0e47060a83ad416823b2e932fc240c1c063b971f488b30244bf0c01070382a1c148e216d060a83ad415820840902fcd95c17de2d9f052d8231c58ae092705ad83cec140e35e096cfc34ec3ff635e092cfc30b4128e08c711e08329c1cb60e47194f89a7e185a0eed04f68f862653f17ad054e83a7461912c9f84258252c4bd1249f862d83d6c14b608db06138229c1d8e20289b8fc3c1412b22a769d8fc39ac7bed2b1f8fff83d544a3d231f85b58346c523d2d1f84ad8905464c1251f9daa8da54523f) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x9f7187b9fec2ca5317f7052b85ffce49246c906078383c101e7c49053b83bdccf920af7251482b54d42209f711c387ecc1e6609ab2b64528a61e620b0506f187ffc1bee0b752438827dc1eaa2387393882b848f120b0d10bf82ecc10e608850719832cc4d7e0d730fd5839ac19622d6934c482f32cf930b050fff83614150a0af7056a9a84413ee0f5511c39c9c415c20bb30bd987ecc1c660d330799828cc12161fcb0445830ac1356604905b295b241bee0b0d21908309413c956c98bea8e962cd930d49248451b262ffe0c0f053b83d9c15ee0e0f04079f124160a474906c28d6941a720ef705bb92924d1920955076a8a5fad1931fff2b2483d5413ee5c49045383a9c14b60b5b04638371c134e0b07232451d263ffe0ef7252492f44d492564907aa827dc18020b0504d290c84124a0d250660837dc41c20c2130a4835dc1cf20d49308892222c2930c2d13728a8fc2f5a08a704d183df442895649b2f88239452fd46498fff83d54cd4209f6b524d49241e094a4984ea8dc7ae49309f5077b549269b120c593ec4825daf8930cdd077b571261dc609e307518368c19860ec3197a96122f093088d06e656126185a17ad17678231c4e421ffcb024c2004105a224907348fa5460f23979123b835b46dc94789858287ffc470e0f551d1f885fc1af20b7924c450e261daa2776bec4c2c14190a0e85274453626160a0c8507429cf02cb1308010798835cc1d166188b4c4c394c169949898fff82c341eaa39beb0c4c26c41a220a5105b0833a44f514e899bf08d19c74320f1b044d8c25c1c660d3307858262c1002082d2244838a414520da91edd8220410da2076b244c28c41411448984009954417520e111e68522261e62730904058302c141634670719834cc1e660d7306f983c6c15e60a6b1ae7826c411c25370b984c2004175238d504348f6ec1a86650907998252c5eae2c9eb284c2c141a160c8b056591f44108949098582832146fc23467078d8326c153638d50434838cc1e660cb31edd83c2c1496084b05858a29476ae0b58b104c2c141bc62ee928048202c181634670719834cc13f2090b078d8222c1cd23f7f04095402610020b0504168c4fc175238d504948f6ec1102086d077085fa41e16088b0645838cc1a660f3305c58332c129632a50422537c61b226cf12f78997c614ae080f04fb9c7c410c65a9120585c7c61e0a090f061990d84edc23d94af78c3c141aea44011eca94404a08262c107999f304101e09f70487933c418666d0125a083164e5816cf1b938953c299e3090f06fa837daa9e309153bb882c141cf20d4911c38b45415c23bb91d1f824641bf2339115588dd247f91777186f187ffc191a4670a3b8c2c141cf20d4931b88f3dc3fb20ba8a9b8c2744e0e163718582839e461c17d718582839e41a923de7043483ccc68ce1fb307b98342c19160acb064d990c41cd20977140783bf41a7a323aa738c3c14f5a2432107a297cc28ce308130582839e45a2a407111c35c9c610020f31078d8326c1d360e33079983acc17660b330479835446e220b512318826c290e30ed535085c1c6160a1fff04bc88d3a80e30bf91d1f5fec618020efd11cc8309c14b60ebb047d8db546b0e35c5066089ff41d5173b1840083cc4160a0da105d085e8410c20a011a52839441dce17b30fd9821641a660f3319328372c18560a0b069e8ae9413ca0d0d078282b54be6209a53d688bb7c12060f2506a28289c4e720e5b04618f6c2b9633cc1111a8ae64478174b1856a96a42a9631fff07aa89dfa8963082d06f18388c1a46081307c1822b2a163082d1f578378a81630b05042c9dcc2be630e071b2c8d8429e6332c506b25dcc6c58250412200944041e6676c0ad98c30b412ba08dd0bd65ccc61bc61fff0fe68bc842f997d3185ae934c2ba630b5d0bfe934c61bfa0bfd052e8c8eaca630f551a8a88c14bc623c79051989dfc1c6634a905d9885e412a15e31970a8d2a442f25110bb18c5ffc3fbd5631878283ae41aed4631850883d8411015a31879882c1460de088506bc826c41a220a5105b09cb42d86333af1cd78ddbae8631fff047a8a19ac8630f3105828378c17f20df90409826c41a265dd1069e8dd52ffa309a705d38296c1ab60c2705638ef7c7cad47d18416839b444ee373f05d452f4612aa63d0b9e8c313c1daa0f8eb1e8c2b5419aa27bf1abf57746160a0d7904709d804108a091905285174618020f0505f18cd3c65ea09131159885641eca17bd1b4887f041322090518d789d9c3f4629e6bd68c2bd455215ad1867e83d343f460cd2b968c200411020a2932a850b463ffe0b551eff573468c222c0105d38356c12b63690b268c3c141b320ac5052282d141cb20c5918508b42c16ce7d50bfa8c20b41bc60a33059982acc1c660f3307598386c193608eb173b83d8c16c60a4304218a2bafaa30f77063b82fdcaaa20e76baa8c290c11595551867b92542caa30ba9068c823a41ed23a3f05285254610020b05041687ffcd0a20b2106908315c3fee0a0f0487825dc11020dd3051982ccc15667191071983ccc1d6608e50639833cc1c360c9b04758b9dc1ec60b631e0f8987ad0a30b050fff9e64411ca0c571f0a85fdc121e1ff7050791e4415ea08f7334851e4610020f310582837dc12ee6c8114338e6bc7ede08eb0bce83ccc1d66277b0fd983dcc191622eebcc8c7ffcad2209f6b4c8c8e1c1eaa247eb8c8c7ffc13ee0f553b48839dc78f21ff7050789dfaed231fff2b48c3d5452fd6691849282694ee420d64ad48c3c141aea3931063b82fdc19ee0b67052b85f542fee08f72c4883664158a0e592988839dab123489105b49c2429123582135085c246160a0f050fcc8b47c47c20e772988820cc580209a7052d8381c3f8e09a5116c835941e4a1fbca988cd894922209f7048782c143ffe0dd3062b87fdc141e091504908c28458623514a488c23dc2fee6a10a888d50047edd61118519822cc74320e3306598202c149630ab06258ca928c230f0504ac89ddc6d216a11bcf082694ebc2) (ReplayFast.packedGroup 6 0x4a05840083cc42ffe5805068082c0415620eb104ab82adc136e78052202d01643f6d78059f8a917e2b00b0bf70fff83d54c7f24df929fc983e46aae47f9067382e3c179e247f24dc88e1a8ff35f59327c901644efe0cdf39fccf1e4c0b153f98bff98be2c7f30c7707bb833dc141e45f8b6fcd016419bd4df98bff83624159e40590fe7517e614ee79f98bff8303cd3f30f67277c8383c14ae080f057b85fdc11ee72f9077b53be6cdf209b5062b9e3e2cdf30801079882c14174217a1272c83b9ae5f30f05072c995e2c5f30e8f058f90164133d5cf9860085ffc1f0271b904cb553e680b20a7eb27cd01641bfd44f9a02c823faf1f30b050fff8374ceaf148f9858287ffc1d125058b07cc5ffcbef27f79aa6c83b3abef3355729bc8c28480b2563938dc975e419fe0adf06cf828fcf5d26a78a9bcc2c143ffe6859073f5f5e680b20e7eaebcc3c1480b20e5905d75d5e610c64e793edc595e61dba4579856a90b02f2f3235506f1565e61bc60f73047983ccc1d6674d9118f945641d362d54b73cc3b1c5a014e798fff823d4101e0a77057b85ffc94f20c0eb53cce584f5514a7987b383bdc1c1e0921363c839dc5a1675b8b63cc3b74e9614c79bddc8b9dc1e620b0506f187ffc12d60b6b071983ccc18d60e1b064d83734149a0c4d04d88204c1ef20843249c8358af7730f73047983ccc1d660b6b118f9d3641d3644b0bedcc2c143ffe092107449a642eb730b05042c82c143ffe0e893298566e659c24610b4dcd016419fd49b9aa588f1e2e3734059042b546e6f5725059277493ae411960e33187f53ae6160a0e7906a493ba46a2e2c9ebd5cc2c141bc60885062994ce414ee17ff365c99364c9720c0eb65cc5ffcbe720c0f225c992e680b2090ea25cc378c14c60c43187f8204c1c660c9b04058386c1e664b38af9cc24cc16660ab3069983ccc1d660a1b064d823aca1620f22a59cc2dace6733c793e6054ce6105a7639060e9c4e416460c1b050d838cc1a660a4b07c5835ac16b231ff0456524e69c721ffeb89ccb9dc12d60f6b0719832cc14960c4b1470538e61e1a6638bb1cd3f64c8715639a02c82ffacc730801041687ffc139608ab06358266c4ffe0dcd054982ed4126a0d350720825b415ca0a24b21cc26d4105a0f23060d8286c1c660d330405824cc1ad677d9068e8f1e43f514fd9a3ec9b762efb308a32d6c88464183547d98fff825ac1ad60e3306998202c1c360a1b07b183dd4b9b208a2b6ecdbb641c660b8b060d82d64b3b25ed92e6c56766105a1fff04568228c19920f75046c924041ec55ed986a48afa2ddb31fff04058292c1c360f6307ba97364b5b3082d04568228c19920a1b046c834cc1f160b58ae6cc20b41a3a0d490bd45d36616d64d58aa6cd5164105d64d987218310cf1b3082d06f18348c1c462e26b86cc7ffc161a084323ac503662ffe67590fef57d662ffe5659074b53d66160a08591e3c93282ceb34059051f51d661bc65559040987ffc1c460c4d06e6831ac14d60e330799825ac9ab30d1b173b82d8aaab30f1b064d838cc1e660e1b05b5945645cee272ea8acc20b416d67551118f5f96614a26c81106a82eca9cb30f39332c82c12acb340590fcb5996610b2095105d987ecc10e60e330799832cc12d60f1b068d88c7c1cd62e773a2cdccc416c55459843199166160a1fff0744829dc80b1685987449016290b30925046a9eb42a0b30921302cd6e64160940598782830cc15ee5798b7ccc20b42ffe081d06be55e66101e0ef7066e85fdcd7315b99842c92e62d7330e0f39cc52e6616d242a8b9ccc27d411ee0f052ef4826a4e3320a5907bb8248418ae0b6705fb833dc18ee0a0f0ffb97ba2e3330c77067b9b0641c720c57049083ddc8e327299071f83b54180209a52798833041a4a6c10b94cd426412aa0b6704fb8c3dc141e0f670ffb8295cbdd24611109a8309c14b67fd104638371c8c91509985b3827dc1daa0a0f07b382c141b2208590ffb9c3a4cbe1471984728283c3ffe4e19228c958641eaa0b05328c83d9cac621ff7042c957a415aa4df0b28cc259ce761451987988378c2fea080d079f8945415aa4e71061288e1c15c2360f0bd9538662faa0bf72b0cc2d9c1bee1fff058687fdc3ffe0f55058283d9c14ae5ee916dc8216470296c19a0f483d9c18ae0a0f05fb83ddce0320967045b824848031701985b387fdc12427fe8a00cc295cffd30b050fff827dcbdd2085907aa9c9c46fc26be92e58837dad7d31fff05868b6e44bc953e9852d8396c184e0da712aa577a6a3d20a5707b39fba41ced55e9858287ffc1da609d3064283a14170a3a3f105f547a61e0a0a592374507a61daa36f6bf74c2b5495515ee9858285e6485514ee9858282ce4679d56e985998e7dc73fd46e9b97494ba2f5d317ff107482ebc1dba09feb974c2b546aad52e9878285ffc81d2082f056f839fc10ae0baf04ff8367c19fe087705ff9a3a61cb248e9b0749a402e1d30b0506c293622c1d343691600503a61e0a17ff1074935a41dfe0997075b83b3c1e3e0b5f0bdf835fc1d5e09b936b48f0bc86d30ba706ad8256c47c16d6984fa98aa29ad30c010782830b418665c69062482924131e0d4f066785f3c1d5a0b0f072c826e414d20bbb0bdd87eec1cb60d5b05ad8209c1c4e0ea704819f90417c61fbd07499aea2b8d30c010782830b4975217c50fe2827bc14be095f046f824bc1cb209b904fa82f8c1aca0e07068382c1c14b60d5b05ad8269c1c4e0ea71c6b5aea613ea09e2a5d4c30b417c675a9061e828f4152e0cb705578965c3ff975a98782830b417c67ea9054183a0c2f2e17b706d7826e4595e399704535faa61ece0f053b54839641ced76a9847b839dc2fee332f3d54ceeac14ae23e0b554cfd2c65754aa98782826e467ae23e0b154c948447c142a984d4823dc2ffe64a9060783c141866090eb254c243c1e0a6529071c83d14188a0cb90bfb83bdc13ea0b050bff8303c14ee0a5707b382bdc1c1e080f2b1882ddc19ba0e7906a499b245dd26111056a9882412ee))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x483506ff973e49bf24055067f8337c15be0877341ad4164a0a94835858283c141e7277d505cb82edc1ebe0f7f21ca826baefab0f0529ea836843fce0897077383964da8a0955348a54f56101e0f0528ea82554cbaa0e5907179e314812a0b2eb2ead27541b8a081706eb992141c5d49d5bc628335413ed51d587829fb541cb23f54bf6adbb548e0a09f6b76ac2394a6294ed5858287ffc1d120c57356a51b561e0a0b57072c91d12d5ab0e0f0507820041e0a082d0bff951541e020d8905c483e24109208e705738355c151e0d8f05a783d3c159e0a2d0696937e410c65755068783964c909575584d498d54f18a0c4f04909cf44a62a0d99220082ea2c6ab0955272a82c141e0a1fff042c83d5416aa2013062794c5410160c0b062c838cc1a660f0f262a8222c1bd60f91284253956160a0f050fff821641eaa0b55042883144189e5315062c83c3c98aa0e330785827aca1094c55874582fac623d5455a9ca973e46aae54d926829f5e481b20ad53fca54156baf2748505d75015619ce5f58bfcad536489f269b92fac90164dbf27625056f9ae54a0b20baeb5cac3c141cb248e9206c54e5610c61ff73eca50e561cb24484becac2d9c19ee17ff06079ba54bd2a0a772cca8257ce32959958407827dc19aa4194b8cac27bc2f3e0cd5298a5065611ee711504fb57a56e62a1ffeb74ac3c143ffe0d99072c83164e62a4a9505879ec54111d4a95a94a824bcb9295295bfa8972543f5e55252ee257256f12a549506379ec54165d5495bc7c839dce1b22b1ebc4ac7ffc11ca7f1528e282abc1cde0b552d8a502561daa0d2ebf8ac24841cee7f513d129d0c4962a0b9d076a9ac52f62b55252d8adfd44bb896b15b26883bda962b42d136125cc561eaa78c4a98ac31dc19ee4315857b9c4545a1617f70600822c4d22a0c610530825849c2a0c16b48ac295c91d20ef6b88adf2942faa09210bfb83bdcf0ca0f67390a53856185a0edd2d6292c94942a17ad075e83494a6494a1587be94b02e42b0a57278288f84c8ca0b9d048a96b14964a0e77058283c14fea259793d1285e743f3a2e7728ac89dec12d60d6b07b593b1410b20f330719834cc19665ba50fd985fcc19160d8b056585fac1936085b05258272c11560e1b04b982d2c14360c4b079588c44134a4c6506ac835dcd2ca0b77045c90b941ac60c23045182e4cd1ca0845053c935941efa0b6923c882014f24942e585828378c10860c63040982e4cd1ca08453fb2829e41efa4d64b472c3cc41bc61fff1ae78394cf09209b0bfb2c2c14108a4765072a8213412a65a3137cc51d9618020f310bff87ffc18221fc13f2c8838412e20c4104d89cb44f4c94d65861685eb45d9e0d2523129aaa47e9622bab4b2c2c141bc617ff0fff9a99410860c630409827e4187208390494830a41c627a6586be8353412a56a6584008378c3ffe0d6304918204c1e1a09351788834d298cb094306b191dc4a3716465a43299e94f551786587ad9621411b66e78a432c20b414660b330559838cc1e660eb3070d8326c11d6634507b159e96160a08591e3c9d0c2b74b5559058287ffc10b23c793a189b2042f3a1f9d263c825ac1ad67ea504e683c341c660d333c6c8386c2f960eab06b182a94b8497ea5879882c143ffe08591e3c9d0c4d9024c7906b582734111a0d3304d88d91417e635cf32445f2962fee63253c5283bdc1cee0edd19629aa14f10978a58600822c418c20a6104b08279c122e0c17049283b74a64a0ebd06de830b4b58a32f50bd68369414aa4b2585c394fa41f0d5325979782852c64b4d2505ce82c1410b25525389253496658a4525077b554963ffe0b5527625149690b20df6bc92c22a41b3a358729f482f1ae24b4c251e3c9b0c2c24b0b05042c8fcc479ee2b771c828232aec4b4059043b55896185a0bad2b1c518962f7a3c32bd12c31ac14d60e330799825ac1e360d1b28ac8b9dcf2f15c258fea85ed2d84b5dc50437530961e620b0504168378c3ffe0a33049982ccc15667f510719834cc1e660eb30465831ac3fd60e1b04358326c11d62e771e0f83d8c16c608ad2258942c41446290f05a15771678f26c311cd78fdbc5cee179d13bd83ccc3f660f7306458362cb46151c5858283c141cb256c5055783ce4f9894ec5858283ce4b18956c58782839649eb20aaebd62d63141ced5ac5846382b1c14b60d5b061382e9c58023536be62c28cc16660ab3071983ccc1d660c6b070d9dd12f18b0c7722fc56316160a08592b8293d6414660b330559838cc1e660eb306359dd16193608eb173b9bc128e8b17ff046882b5c126e0f37055b836dc86896345bcbc9d542868b5d45076e85f5aba8b70850beb5b5161e0a17ff24a28340c172e0bb707bf82bfcd28b0e593a4252516948a0c690bff999141dfe0997075b835fcec6223e1180096cc2cc8b0edd060b87f5c187e4c853a42529161e0a17ff374292614e88a0ed7058f8327c1cb27b84ba22d211412ce0d5706eb834dc116e5485061b521168f0a0cf73fc298e1416fe6f84bfc2c3c141cb26584b7c2c5ffc1b9e087f077f9a7e4167d4785b5c287ffaf70b1fff31c29ae161eea0cf704fb87fdce209638587bb833dccb0a748505ee83d3c137e69f9049f596162ffe0acf05df825fcf3f20d3ea4c2c368415ce17e7040b82c5c192e5485070b5ba16ed0a3556a742c381c90b17685878283964950a0f6707078295ce9096a85ad40828da950b0a97065b9b21418b60a5b06138335472a96c8591f085f7a990b0edd0bef5d21611ee6484aa42dd4148bf164858bfb91216910a6884bc42c8f84b10b341521c45a2168af20ef6a442c3b741ded7085876a90b02a10b0de30bff837a41dd20c93065e5bc16e8b20f62a782d7344ba6259b8ab82c386c720a5040a382c5ffc940a450506c48339c12ae0e8f05c78253c1d9e0bcf3a82953629a0b405906cf5d4163ffe086307ba939e28a0b35570fff9b8141eea0cf73882c2fdc18ee0b67062b83ddc141e78f8b702d53e49bf253f92fac993e480b21fb7066f923e4c1f1) (ReplayFast.Prog.seq (ReplayFast.packedGroup 5 0x79f53aa68340c172e0bb705e782a7c1efe0abf2b26820faea9b79f530a682c5c1a6e094f050f826fc10fe0f3f2b268277ac29b79f507b3823dc1c1e0df7052b8203ccc99564d857b9a932cc9b0af7053b949341ded5a4d87bb9a9363fee0bf705079493618ee0b67062b83c1493ea6f0d06cc82b14148a0b45072c831647eaa30a1067b981349b1a0e76b026c2c143ffe49f506e99c644bb1a08e504909eb1416aa0e7724fa8218ca71a0b9d24a854e36160a1fff24fa8374cd8615d8d84aa83b54b7e94d8d8782927d410c60ef705b382b54b5226f0d168082e74158a0a45062c8331c158e0977072d8356c1cce0ba705828378c17c649f504908fdbc612e201707998202c3f660acb0719828cce11a0ef905fc82ddc10260d132d688244ae11b0b050fff927d41ba6084506bc99622de1b0cf705fb8283c87ea08e5076a9943493ea086312a296a44fa1a0a2f388688f82fa1b0b050fff927d410c60dd3185090c52ca1b0b0524fa826a41e7230a1047b98432e21b0c5b052d93a12c21b0f31058282f8c3ffe79f524fa8218c1ba67ca53c3296a4410b20b9d168082d7414ba7d3104638331c158e0a5b072d8356c184e086706ed83e1c1cce088705d3824841cca3f6f079987ecc1ee67d7106bb8babc122645d1115982fc45f7d5bf5858287ffc93ea0dd3277c93b14165d43f59850917d413ee0b050fff927d41ba60f5522fc517d68f0a49f4bcfac7ffce1ea08f524fad5bd4ddea64590bff82b3c163e097f2d7a5bbd6133e08ff0fe796bd2adeb0b050fff8339c1d125f58ad7ac33dc2ffe0c0f058287ffca9b25cf5074491012b9eb0b050fff83a24b9f256252a7c9d894c9f269b9202c82b7cd06970f5858285ffc3ffe587506e9832141d0a0d8505c283e14b9f24df9202a94fe4fef217ff3e3a90dd489f2097ea1badc5d46aae5625220290164a9f27625327c9b7e4add20adf282a8f1e4978171758bff825548cea0aff077f82adc1d6e0f1f06af82d7c2f7e6c74a33ad5894880a40593ebc9d894c9f26df9268282b7c98e97c758bff9a6e41afd6c759aab931d680b254f91d0c9cfe4175e79b5051f561d61e620b0506f185ffc3ffe5eb506dc82ee42f720be70bf38335c1dae0c8f074782bbc1dde0c1f070f8247c163e089f064f986d41d1259b504aa837bcf36a0c2f079c98492f36b68e90782566d6936a612528da526d6160a0f3928dadb514185d61b5858287ffc1d1253f8af5ac3cc41bc617ff259a82fd42fea1ff5068b82c5c1c6e0d3707278253c143e085f062f83afc137e0bbf0fdf821fc3ffe30a12a7c8373418d60a6b071983ccc1466096b05058346cee6a49452d9a5dcd61e0a09552d9a8396491d209dead9ac3cbc684a7338a59ac2c149daa09851aab8383c160a0f05249a83c5c166e0d4f052f836fcfaf20f3934a2822ba926b0b0507829516414ee463505ee8325c116e0e5f047f83ce4d28a0caea31ad1c14d46a1fb73e1a5a8d6160a0f393e1a8359c13ae46d5041b5f0d611ee) (ReplayFast.packedGroup 1 0xbff9e7d4a19a0db90bf383b5c1d1e0c1f048f82c7c193e1fef057b969341bdd50cd8bff8303cf3ea17f735a682f74192e08b704678347c16fe0cbf2b2682f7ad69b)))))

private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check : (ReplayFast.runProg 8 (ReplayFast.evenMask 8) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = neg 8 ||| pos 12 ||| neg 22 ||| pos 36 ||| neg 68 ||| pos 76 ||| neg 103 ||| neg 107 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 8 ||| pos 12 ||| neg 22 ||| pos 36 ||| neg 68 ||| pos 76 ||| neg 103 ||| neg 107) :=
  ReplayFast.finish_target 8 8 (ReplayFast.good4_fromStore2 (Replay.init h0)) pr check

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (neg 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  C5SharedInput.rootMap_claims (Replay.init (Packed32Bank.Shared0.bankLink m sz extraU0 extraU1)) _

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 8 ||| pos 12 ||| neg 22 ||| pos 36 ||| neg 68 ||| pos 76 ||| neg 103 ||| neg 107)) (b8 : f 8 = true) (b12 : f 12 = false) (b22 : f 22 = true) (b36 : f 36 = false) (b68 : f 68 = true) (b76 : f 76 = false) (b103 : f 103 = true) (b107 : f 107 = true) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [17, 24, 45, 72, 137, 152, 207, 215] := by
    by_contra hno
    have : (neg 8 ||| pos 12 ||| neg 22 ||| pos 36 ||| neg 68 ||| pos 76 ||| neg 103 ||| neg 107).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 17 : Nat) ||| 2 ^ 24 ||| 2 ^ 45 ||| 2 ^ 72 ||| 2 ^ 137 ||| 2 ^ 152 ||| 2 ^ 207 ||| 2 ^ 215).testBit k = false
      have h17 : (2 ^ 17 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h24 : (2 ^ 24 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h45 : (2 ^ 45 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h72 : (2 ^ 72 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h137 : (2 ^ 137 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h152 : (2 ^ 152 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h207 : (2 ^ 207 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h215 : (2 ^ 215 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h17, h24, h45, h72, h137, h152, h207, h215]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 17/2=8 by decide, show 17%2=1 by decide] at ek; simp [b8] at ek
  · rw [show 24/2=12 by decide, show 24%2=0 by decide] at ek; simp [b12] at ek
  · rw [show 45/2=22 by decide, show 45%2=1 by decide] at ek; simp [b22] at ek
  · rw [show 72/2=36 by decide, show 72%2=0 by decide] at ek; simp [b36] at ek
  · rw [show 137/2=68 by decide, show 137%2=1 by decide] at ek; simp [b68] at ek
  · rw [show 152/2=76 by decide, show 152%2=0 by decide] at ek; simp [b76] at ek
  · rw [show 207/2=103 by decide, show 207%2=1 by decide] at ek; simp [b103] at ek
  · rw [show 215/2=107 by decide, show 215%2=1 by decide] at ek; simp [b107] at ek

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
  have b12 : CertH5.Sinz.extAssign p w 12 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (12 : Nat) = CertH5.slot 11 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (11, true, false) (by decide)).mp ⟨i, (coord (q i) 11 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b22 : CertH5.Sinz.extAssign p w 22 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (22 : Nat) = CertH5.slot 21 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (21, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 21 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b36 : CertH5.Sinz.extAssign p w 36 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (36 : Nat) = CertH5.slot 35 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (35, true, false) (by decide)).mp ⟨i, (coord (q i) 35 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b68 : CertH5.Sinz.extAssign p w 68 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (68 : Nat) = CertH5.slot 3 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (3, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 3 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b76 : CertH5.Sinz.extAssign p w 76 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (76 : Nat) = CertH5.slot 11 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (11, false, false) (by decide)).mp ⟨i, (coord (q i) 11 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b103 : CertH5.Sinz.extAssign p w 103 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (103 : Nat) = CertH5.slot 38 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (38, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 38 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b107 : CertH5.Sinz.extAssign p w 107 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (107 : Nat) = CertH5.slot 42 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (42, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 42 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  exact Packed32Bank.L1Data.block (CertH5.Sinz.extAssign p w) result b8 b12 b22 b36 b68 b76 b103 b107


theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H2 :=
  (Packed32Bank.R0.main Packed32Bank.L0Proof Packed32Bank.L1Proof)
