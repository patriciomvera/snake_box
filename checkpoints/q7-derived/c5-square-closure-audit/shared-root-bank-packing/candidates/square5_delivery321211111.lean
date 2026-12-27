import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
  (∀ z ∈ ([(47,true,true),(35,true,true),(31,false,true),(3,false,true),(7,false,true),(11,false,true),(7,true,false),(38,false,true)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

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
  (∀ z ∈ ([(47,true,false),(35,true,true),(31,false,true),(3,false,true),(7,false,true),(11,false,true),(7,true,false),(38,false,true)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

theorem main : H1 → H2 → OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
  intro A B s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 jall
  by_cases en : ∃ i, q i = (fun h : Fin 6 => (47 : Nat).testBit h.val) ∧ (s i == s 0) = true
  · exact A s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 (fun z hz => by
      rcases List.mem_cons.mp hz with rfl | hmem
      · exact ⟨fun _ => rfl, fun _ => en⟩
      · exact jall z hmem)
  · exact B s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 (fun z hz => by
      rcases List.mem_cons.mp hz with rfl | hmem
      · exact ⟨fun h => False.elim (en h), fun h => by cases h⟩
      · exact jall z hmem)

end Packed32Bank.R0


namespace Packed32Bank.R1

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
  (∀ z ∈ ([(31,true,true),(47,true,true),(35,true,true),(31,false,true),(3,false,true),(7,false,true),(11,false,true),(7,true,false),(38,false,true)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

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
  (∀ z ∈ ([(31,true,false),(47,true,true),(35,true,true),(31,false,true),(3,false,true),(7,false,true),(11,false,true),(7,true,false),(38,false,true)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

theorem main : H1 → H2 → Packed32Bank.R0.H1 := by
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

end Packed32Bank.R1


namespace Packed32Bank.R2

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
  (∀ z ∈ ([(48,true,true),(31,true,true),(47,true,true),(35,true,true),(31,false,true),(3,false,true),(7,false,true),(11,false,true),(7,true,false),(38,false,true)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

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
  (∀ z ∈ ([(48,true,false),(31,true,true),(47,true,true),(35,true,true),(31,false,true),(3,false,true),(7,false,true),(11,false,true),(7,true,false),(38,false,true)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

theorem main : H1 → H2 → Packed32Bank.R1.H1 := by
  intro A B s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 jall
  by_cases en : ∃ i, q i = (fun h : Fin 6 => (48 : Nat).testBit h.val) ∧ (s i == s 0) = true
  · exact A s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 (fun z hz => by
      rcases List.mem_cons.mp hz with rfl | hmem
      · exact ⟨fun _ => rfl, fun _ => en⟩
      · exact jall z hmem)
  · exact B s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 (fun z hz => by
      rcases List.mem_cons.mp hz with rfl | hmem
      · exact ⟨fun h => False.elim (en h), fun h => by cases h⟩
      · exact jall z hmem)

end Packed32Bank.R2


namespace Packed32Bank.R3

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
  (∀ z ∈ ([(4,false,true),(48,true,true),(31,true,true),(47,true,true),(35,true,true),(31,false,true),(3,false,true),(7,false,true),(11,false,true),(7,true,false),(38,false,true)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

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
  (∀ z ∈ ([(4,false,false),(48,true,true),(31,true,true),(47,true,true),(35,true,true),(31,false,true),(3,false,true),(7,false,true),(11,false,true),(7,true,false),(38,false,true)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

theorem main : H1 → H2 → Packed32Bank.R2.H1 := by
  intro A B s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 jall
  by_cases en : ∃ i, q i = (fun h : Fin 6 => (4 : Nat).testBit h.val) ∧ (s i == s 0) = false
  · exact A s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 (fun z hz => by
      rcases List.mem_cons.mp hz with rfl | hmem
      · exact ⟨fun _ => rfl, fun _ => en⟩
      · exact jall z hmem)
  · exact B s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 (fun z hz => by
      rcases List.mem_cons.mp hz with rfl | hmem
      · exact ⟨fun h => False.elim (en h), fun h => by cases h⟩
      · exact jall z hmem)

end Packed32Bank.R3

namespace Packed32Bank.Shared0
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def bank : Replay.Store :=
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (.fork (leaf 738238467) (leaf 1275109379)))) (.fork (.fork (leaf 2348851203) (.fork (leaf 4496334851) (leaf 738254851))) (.fork (leaf 1275125763) (.fork (leaf 2348867587) (leaf 4496384003))))) (.fork (.fork (.fork (leaf 2348965891) (.fork (leaf 4496449539) (leaf 4496580611))) (.fork (leaf 638797008801739530532833755139) (.fork (leaf 9329221763) (leaf 9329238147)))) (.fork (.fork (leaf 10939883651) (.fork (leaf 13087367299) (leaf 13087432835))) (.fork (leaf 11545744547843) (.fork (leaf 20341837570051) (leaf 37934023614467)))))) (.fork (.fork (.fork (.fork (leaf 20342374440963) (leaf 37934560485379)) (.fork (leaf 37935634227203) (.fork (leaf 21441483431939) (leaf 21442020302851)))) (.fork (.fork (leaf 39034206347267) (.fork (leaf 39035280089091) (leaf 1122313))) (.fork (leaf 40134925950983) (.fork (leaf 40134925950981) (leaf 92919001391241))))) (.fork (.fork (.fork (leaf 1138699) (.fork (leaf 14844413698051) (leaf 23641312026627))) (.fork (leaf 85221614641283) (.fork (leaf 85221748859011) (leaf 94018647187587)))) (.fork (.fork (leaf 80999653353768227677749252) (.fork (leaf 81000833945388945089052676) (leaf 112711552868493))) (.fork (leaf 81605370651179753903570950) (.fork (leaf 113811198713999) (leaf 120900256599719085723467916))))))) (.fork (.fork (.fork (.fork (.fork (leaf 14844816416771) (leaf 14844950634499)) (.fork (leaf 28039358603267) (.fork (leaf 45631544647683) (leaf 85222151577731)))) (.fork (.fork (leaf 85222285795459) (.fork (leaf 46732801187861) (leaf 83417800140907063963435012))) (.fork (leaf 83418980732527781374738436) (.fork (leaf 117110136316053) (leaf 118209782161559))))) (.fork (.fork (.fork (leaf 84628054252200188107210760) (.fork (leaf 84628054252200188107194376) (leaf 123318403422882320981606548))) (.fork (leaf 26) (.fork (leaf 154) (leaf 2080612379)))) (.fork (.fork (leaf 1946378259) (.fork (leaf 1946378251) (leaf 2080595987))) (.fork (leaf 2080595979) (.fork (leaf 698225385127853240133640929290) (leaf 12550627475)))))) (.fork (.fork (.fork (.fork (leaf 14698111123) (leaf 12550627467)) (.fork (leaf 14698111115) (.fork (leaf 51129237069845) (leaf 51129237069837)))) (.fork (.fork (leaf 51131384569883) (.fork (leaf 85837127663781805736230924) (leaf 52228882915351))) (.fork (leaf 52231030431771) (.fork (leaf 86441664369572614550765582) (leaf 1318945))))) (.fork (.fork (.fork (leaf 53330676293663) (.fork (leaf 53330676293661) (leaf 106113677861009))) (.fork (leaf 1335331) (.fork (leaf 54428308889603) (leaf 54428443107331)))) (.fork (.fork (leaf 54428711542787) (.fork (leaf 124805644050563) (leaf 124805778268291))) (.fork (leaf 124806046703747) (.fork (leaf 1351717) (leaf 29140078370853)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 24741763391493) (leaf 55528357437477)) (.fork (leaf 29139809902597) (.fork (leaf 55528894308389) (leaf 55528088969221)))) (.fork (.fork (leaf 88255274414891845003001860) (.fork (leaf 88255274414894044026257412) (leaf 126945623585573977877397636))) (.fork (leaf 30239724216359) (.fork (leaf 25841275035655) (leaf 56628003282983))))) (.fork (.fork (.fork (leaf 30239321546759) (.fork (leaf 56628540153895) (leaf 56627600613383))) (.fork (leaf 88859811120685952352403462) (.fork (leaf 127550160291364786691915910) (leaf 1384489)))) (.fork (.fork (leaf 57728185999397) (.fork (leaf 89462576903014139050622984) (leaf 89464347790445215167578120))) (.fork (leaf 89464347826474012186542088) (.fork (leaf 89464347826477860678582280) (leaf 89464347826477860678565896)))))) (.fork (.fork (.fork (.fork (leaf 128154696997159993552978084) (leaf 90068884532267569981440010)) (.fork (leaf 90673421238059478307651620) (.fork (leaf 90673421184014633310388236) (leaf 90673421238059478307602444)))) (.fork (.fork (leaf 129361999467265690067828876) (.fork (leaf 129363770354696766184784012) (leaf 129363770408741611182047372))) (.fork (leaf 91277957943850287122169870) (.fork (leaf 91277957943850287122137102) (leaf 129966536164050399005032590))))) (.fork (.fork (.fork (leaf 129968307051481475121987726) (.fork (leaf 129968307114532419996565646) (leaf 1450033))) (.fork (leaf 35737416622121) (.fork (leaf 35737416605737) (leaf 106114751733905)))) (.fork (.fork (leaf 132504104607913) (.fork (leaf 132504104607889) (leaf 92487031319406406267060242))) (.fork (leaf 131177380490087439629828242) (.fork (leaf 131177380490088539141456018) (leaf 33538661720085))))))) (.fork (.fork (.fork (.fork (.fork (leaf 93091568025198314593337364) (leaf 103915996995733)) (.fork (leaf 131781917195880447467733140) (.fork (leaf 131781917195880447467618452) (leaf 105015642841239)))) (.fork (.fork (leaf 135802505322675) (.fork (leaf 132386453901671256282251414) (leaf 1515577))) (.fork (leaf 35737953558569) (.fork (leaf 35737953542185) (leaf 66524816023605))))) (.fork (.fork (.fork (leaf 66524816023593) (.fork (leaf 106115288604825) (leaf 136902151184553))) (.fork (leaf 136902151184537) (.fork (leaf 1548349) (leaf 35738221977645)))) (.fork (.fork (leaf 68723839311925) (.fork (leaf 35738221912093) (leaf 68723839311917))) (.fork (leaf 95509714816837451367415836) (.fork (leaf 106115557138605) (leaf 139101174472877)))))) (.fork (.fork (.fork (.fork (leaf 1564735) (.fork (leaf 35738356211759) (leaf 69823350956087))) (.fork (leaf 35738356146207) (.fork (leaf 69823350956079) (leaf 69823350956063)))) (.fork (.fork (leaf 96114251522628260181950494) (.fork (leaf 140200686117047) (leaf 140200686117039))) (.fork (leaf 4362592317) (.fork (leaf 4362592313) (leaf 8657575999))))) (.fork (.fork (.fork (leaf 4362575929) (.fork (leaf 4362575921) (leaf 8657575997))) (.fork (leaf 4362543153) (.fork (leaf 4362543137) (leaf 8657575993)))) (.fork (.fork (leaf 4362477601) (.fork (leaf 8657575985) (leaf 8657575969))) (.fork (leaf 792320313167227029817276104736) (.fork (leaf 12953575613) (leaf 12953575585))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 17248559295) (leaf 17248559293)) (.fork (leaf 17248559289) (.fork (leaf 17248559265) (leaf 1109271653573455062324326301856)))) (.fork (.fork (leaf 1597507) (.fork (leaf 54430456635395) (leaf 54430590853123))) (.fork (leaf 54431396159491) (.fork (leaf 124807791796355) (leaf 124807926014083))))) (.fork (.fork (.fork (leaf 124808731320451) (.fork (leaf 46734412161093) (leaf 55530505183301))) (.fork (leaf 42336097181701) (.fork (leaf 55531042054213) (leaf 46734143692805)))) (.fork (.fork (leaf 55530236715013) (.fork (leaf 97926681115943859833552900) (leaf 1630279))) (.fork (leaf 56630151028807) (.fork (leaf 43435608825863) (leaf 56630687899719)))))) (.fork (.fork (.fork (.fork (leaf 56629748359175) (leaf 98531217821735768159698950)) (.fork (leaf 99135754527527676485877828) (.fork (leaf 99135164195684672269221896) (leaf 99135754491495030974873608)))) (.fork (.fork (leaf 99135754527523827993837576) (.fork (leaf 99135754527527676485877768) (leaf 99135754527527676485861384))) (.fork (leaf 99740291233317385788735498) (.fork (leaf 100344827939109294114947140) (leaf 100344237589254090412032012))))) (.fork (.fork (.fork (leaf 100344827939109294114947084) (.fork (leaf 139035177109791426989342860) (leaf 1695823))) (.fork (leaf 139639713815582235803861190) (.fork (leaf 1712209) (leaf 53331750412361)))) (.fork (.fork (leaf 53331750395977) (.fork (leaf 132505178595533) (leaf 114912858316945))) (.fork (leaf 132505178595473) (.fork (leaf 132505178579089) (leaf 102158438020456222074355730))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1744981) (leaf 51132995510293)) (.fork (leaf 102762974726248130400632900) (.fork (leaf 102762089264516544363790356) (leaf 102762974726248130400632852)))) (.fork (.fork (leaf 102762974708232082422267924) (.fork (leaf 102762974726248130400518164) (leaf 141453323896930263275028628))) (.fork (leaf 141453323878914215296663700) (.fork (leaf 1761367) (leaf 52232641470487))))) (.fork (.fork (.fork (leaf 65427317907527) (.fork (leaf 103367511432038939215151126) (leaf 142057860575698924233867414))) (.fork (leaf 1777753) (.fork (leaf 53332287348809) (leaf 53332287332425)))) (.fork (.fork (leaf 66526963769417) (.fork (leaf 136903762043093) (leaf 119311441764505))) (.fork (leaf 136903762043033) (.fork (leaf 136903762026649) (leaf 1794139)))))) (.fork (.fork (.fork (.fork (leaf 67626206978075) (.fork (leaf 67626341195803) (leaf 138003542139035))) (.fork (leaf 138003407855771) (.fork (leaf 138003407790235) (leaf 1810525)))) (.fork (.fork (leaf 53332555767885) (.fork (leaf 68725987057749) (leaf 53332555767837))) (.fork (leaf 68725987057741) (.fork (leaf 53332555702301) (leaf 68725987057693))))) (.fork (.fork (.fork (leaf 105181121517887267174711324) (.fork (leaf 1826911) (leaf 53332690001999))) (.fork (leaf 69825498701911) (.fork (leaf 53332690001951) (leaf 69825498701903)))) (.fork (.fork (leaf 53332689936415) (.fork (leaf 69825498701855) (leaf 105785658223678075989245982))) (.fork (leaf 53332690051153) (.fork (leaf 70925010280529) (leaf 106390194929471084095537232)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 106389051217826615441096736) (leaf 106390194929471084095537184)) (.fork (leaf 106390194929471083827036192) (.fork (leaf 106390194929469984315408416) (leaf 226)))) (.fork (.fork (leaf 6913040483) (.fork (leaf 7718346851) (leaf 6778806339))) (.fork (leaf 6778806307) (.fork (leaf 7181492323) (leaf 7718363235))))) (.fork (.fork (.fork (leaf 6913024035) (.fork (leaf 7718330435) (leaf 7718330403))) (.fork (leaf 876496006111077417330701516834) (.fork (leaf 15235309731) (leaf 1193447346517305449837751713954)))) (.fork (.fork (leaf 64328209031237) (.fork (leaf 64328209031205) (leaf 55531981545509))) (.fork (leaf 134706081079523) (.fork (leaf 130307497681061) (leaf 57731273482279)))))) (.fork (.fork (.fork (.fork (leaf 61029808365639) (leaf 61029808365607)) (.fork (leaf 65427854876743) (.fork (leaf 65427854876711) (leaf 56631493189671)))) (.fork (.fork (leaf 135805726941411) (.fork (leaf 66527500755017) (leaf 66527500754985))) (.fork (leaf 57731273269289) (.fork (leaf 66527500738633) (leaf 66527500738601))))) (.fork (.fork (.fork (leaf 57731139051561) (.fork (leaf 66527500509225) (leaf 136905372803303))) (.fork (leaf 132506789404841) (.fork (leaf 136905372803301) (leaf 132506789388457)))) (.fork (.fork (leaf 136905372803241) (.fork (leaf 138004616012003) (leaf 138004750229731))) (.fork (leaf 138004481728715) (.fork (leaf 68726792233005) (leaf 110016824881924623630630988))))))) (.fork (.fork (.fork (.fork (.fork (leaf 132507057823949) (leaf 132507057823917)) (.fork (leaf 139104396091597) (.fork (leaf 139104396091565) (leaf 132507057627309)))) (.fork (.fork (leaf 140203907735783) (.fork (leaf 132507192058063) (leaf 132507192058031))) (.fork (leaf 140203907735759) (.fork (leaf 140203907735727) (leaf 132507191861423))))) (.fork (.fork (.fork (leaf 149916247450678124873580720) (.fork (leaf 149915694034844014924660912) (leaf 149916247450678124873384112))) (.fork (leaf 149916247450678124604948656) (.fork (leaf 149916247450677025093320880) (leaf 67627817787491)))) (.fork (.fork (leaf 67627952005219) (.fork (leaf 67627683438675) (leaf 67627683438643))) (.fork (leaf 2007157) (.fork (leaf 68727597867109) (leaf 68727597867093)))))) (.fork (.fork (.fork (.fork (leaf 68727597867061) (.fork (leaf 66528306045013) (leaf 66528306044981))) (.fork (leaf 66528305913909) (.fork (leaf 112434676543674628493180980) (leaf 139104933028069)))) (.fork (.fork (leaf 139104933028053) (.fork (leaf 139104933028021) (leaf 136905641205973))) (.fork (leaf 136905641205941) (.fork (leaf 136905641074869) (leaf 2023543))))) (.fork (.fork (.fork (leaf 69827109511271) (.fork (leaf 69827109511255) (leaf 69827109511223))) (.fork (leaf 66528440279127) (.fork (leaf 66528440279095) (leaf 140204444672231)))) (.fork (.fork (leaf 140204444672215) (.fork (leaf 136905775440087) (leaf 136905775308983))) (.fork (leaf 2039929) (.fork (leaf 113643749955258445950943320) (leaf 113643749955258445950812216)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 113643749955258445145505848) (leaf 113643749955257345633878072)) (.fork (leaf 152334099125940578825207992) (.fork (leaf 152334099125940578019901624) (leaf 152334099125939478508273848)))) (.fork (.fork (leaf 122) (.fork (leaf 250) (leaf 8523849851))) (.fork (leaf 8255332459) (.fork (leaf 8255332443) (leaf 935920755438411884356153589818))))) (.fork (.fork (.fork (leaf 1252872095844639916863203786938) (.fork (leaf 68727732084845) (leaf 68727732084829))) (.fork (leaf 68727732084797) (.fork (leaf 68727732019293) (leaf 68727731888189)))) (.fork (.fork (leaf 114852675792886373586534460) (.fork (leaf 139105067245805) (leaf 69827243729007))) (.fork (leaf 69827243728991) (.fork (leaf 69827243728959) (leaf 69827243532351)))))) (.fork (.fork (.fork (.fork (leaf 115457138711701987074490430) (leaf 140204578889967)) (.fork (leaf 2105473) (.fork (leaf 70927023611969) (leaf 70926889394241)))) (.fork (.fork (leaf 70926620958785) (.fork (leaf 141304358904001) (leaf 141304224686273))) (.fork (leaf 141303956250817) (.fork (leaf 4210947) (leaf 4235779))))) (.fork (.fork (.fork (leaf 4243715) (.fork (leaf 4268551) (leaf 4276483))) (.fork (leaf 4301323) (.fork (leaf 4334095) (leaf 4342019)))) (.fork (.fork (leaf 4366867) (.fork (leaf 4227341) (leaf 4243725))) (.fork (leaf 4210959) (.fork (leaf 4243733) (leaf 4342041))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4210971) (leaf 4292891)) (.fork (leaf 4325659) (.fork (leaf 4342043) (leaf 4227357)))) (.fork (.fork (leaf 4210975) (.fork (leaf 4260127) (leaf 4227365))) (.fork (leaf 4243749) (.fork (leaf 4276517) (leaf 4210983))))) (.fork (.fork (.fork (leaf 4260135) (.fork (leaf 4227369) (leaf 4260137))) (.fork (leaf 4276521) (.fork (leaf 4309289) (leaf 4358441)))) (.fork (.fork (leaf 4210987) (.fork (leaf 4227373) (leaf 4243757))) (.fork (leaf 4210991) (.fork (leaf 4260143) (leaf 4210995)))))) (.fork (.fork (.fork (.fork (leaf 4243765) (.fork (leaf 4227389) (leaf 4243773))) (.fork (leaf 4292925) (.fork (leaf 4211007) (leaf 4292927)))) (.fork (.fork (leaf 4227393) (.fork (leaf 4260161) (leaf 4292929))) (.fork (leaf 4227397) (.fork (leaf 4243781) (leaf 4211015))))) (.fork (.fork (.fork (leaf 4260167) (.fork (leaf 4227401) (leaf 4260169))) (.fork (leaf 4276553) (.fork (leaf 4309321) (leaf 4342089)))) (.fork (.fork (leaf 4211019) (.fork (leaf 4309323) (leaf 4227405))) (.fork (leaf 4243789) (.fork (leaf 4211027) (leaf 4227413)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4243797) (leaf 4211031)) (.fork (leaf 4227421) (.fork (leaf 4243805) (leaf 4292957)))) (.fork (.fork (leaf 4211039) (.fork (leaf 4260191) (leaf 4227425))) (.fork (leaf 4260193) (.fork (leaf 4292961) (leaf 4211043))))) (.fork (.fork (.fork (leaf 4243811) (.fork (leaf 4276579) (leaf 4358499))) (.fork (leaf 4227437) (.fork (leaf 4243821) (leaf 4227445)))) (.fork (.fork (leaf 4243829) (.fork (leaf 4227449) (leaf 4260217))) (.fork (leaf 4276601) (.fork (leaf 4325753) (leaf 4358521)))))) (.fork (.fork (.fork (.fork (leaf 4211067) (leaf 4292987)) (.fork (leaf 4325755) (.fork (leaf 4358523) (leaf 4227453)))) (.fork (.fork (leaf 4211071) (.fork (leaf 4432411) (leaf 4465183))) (.fork (leaf 4497955) (.fork (leaf 4530727) (leaf 4563499))))) (.fork (.fork (.fork (leaf 4424081) (.fork (leaf 4456849) (leaf 4506001))) (.fork (leaf 4538769) (.fork (leaf 4424089) (leaf 4538777)))) (.fork (.fork (leaf 4424101) (.fork (leaf 4440485) (leaf 4407719))) (.fork (leaf 4456871) (.fork (leaf 4424105) (leaf 4473257))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4424109) (leaf 4440493)) (.fork (leaf 4407727) (.fork (leaf 4456879) (leaf 4407731)))) (.fork (.fork (leaf 4522419) (.fork (leaf 4424117) (leaf 4440501))) (.fork (leaf 4407735) (.fork (leaf 4456887) (leaf 4424129))))) (.fork (.fork (.fork (leaf 4489665) (.fork (leaf 4522433) (leaf 4440525))) (.fork (leaf 4407759) (.fork (leaf 4424149) (leaf 4440533)))) (.fork (.fork (leaf 4407767) (.fork (leaf 4407779) (leaf 4440547))) (.fork (leaf 4473315) (.fork (leaf 4506083) (leaf 4424177)))))) (.fork (.fork (.fork (.fork (leaf 4456945) (.fork (leaf 4489713) (leaf 4555249))) (.fork (leaf 4424185) (.fork (leaf 4456953) (leaf 4473337)))) (.fork (.fork (leaf 4555257) (.fork (leaf 4407803) (leaf 4489723))) (.fork (leaf 1138707) (.fork (leaf 286731) (leaf 1335307))))) (.fork (.fork (.fork (leaf 1138723) (.fork (leaf 1335435) (leaf 11275427880))) (.fork (leaf 11543863340) (.fork (leaf 11678081070) (leaf 12080734260)))) (.fork (.fork (leaf 12214951990) (.fork (leaf 1138747) (leaf 1532043))) (.fork (leaf 548875) (.fork (leaf 1597451) (leaf 1138755))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1597579) (leaf 13691347020)) (.fork (leaf 14228217940) (.fork (leaf 14362435670) (leaf 745483)))) (.fork (.fork (leaf 1794059) (.fork (leaf 1138779) (leaf 1794187))) (.fork (leaf 1138795) (.fork (leaf 1925259) (leaf 16107044875))))) (.fork (.fork (.fork (leaf 16107266160) (.fork (leaf 942091) (leaf 1138803))) (.fork (leaf 1990795) (.fork (leaf 16643981323) (leaf 16644137080)))) (.fork (.fork (leaf 286739) (.fork (leaf 1335315) (leaf 11274616851))) (.fork (leaf 1597459) (.fork (leaf 14362501206) (leaf 745491)))))) (.fork (.fork (.fork (.fork (leaf 1794067) (leaf 1925139)) (.fork (leaf 16107044883) (.fork (leaf 942099) (leaf 1990803)))) (.fork (.fork (leaf 16643981331) (.fork (leaf 11274616867) (leaf 11275624488))) (.fork (leaf 11544059948) (.fork (leaf 11678277678) (leaf 483363))))) (.fork (.fork (.fork (leaf 1335355) (.fork (leaf 1532067) (leaf 1597475))) (.fork (leaf 1335363) (.fork (leaf 13690830883) (leaf 13691543628)))) (.fork (.fork (leaf 14228414548) (.fork (leaf 14362632278) (leaf 745507))) (.fork (leaf 1794083) (.fork (leaf 1335387) (leaf 1794211))))))) (.fork (.fork (.fork (.fork (.fork (leaf 876579) (leaf 1335403)) (.fork (leaf 1925283) (.fork (leaf 16107044899) (leaf 16107462768)))) (.fork (.fork (leaf 942115) (.fork (leaf 1335411) (leaf 1990819))) (.fork (leaf 16643981347) (.fork (leaf 16644333688) (leaf 12550733864))))) (.fork (.fork (.fork (leaf 11274838056) (.fork (leaf 13087604776) (leaf 112161460944936))) (.fork (leaf 117659019165736) (.fork (leaf 11275034664) (leaf 14698217512)))) (.fork (.fork (leaf 11275165736) (.fork (leaf 15771959336) (leaf 131952670539816))) (.fork (leaf 11275231272) (.fork (leaf 16308830248) (leaf 136350717116456)))))) (.fork (.fork (.fork (.fork (leaf 14698250284) (.fork (leaf 100067638165556) (leaf 13087703092))) (.fork (leaf 14698315828) (.fork (leaf 13087719478) (leaf 548923)))) (.fork (.fork (leaf 1597499) (.fork (leaf 1794107) (leaf 16107044923))) (.fork (leaf 16643981371) (.fork (leaf 16644530296) (leaf 13691805772))))) (.fork (.fork (.fork (leaf 14228676692) (.fork (leaf 14362894422) (leaf 745539))) (.fork (leaf 1794115) (.fork (leaf 1597531) (leaf 876611)))) (.fork (.fork (leaf 1597547) (.fork (leaf 16107044931) (leaf 16107724912))) (.fork (leaf 942147) (.fork (leaf 1597555) (leaf 16643981379)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 116561923440716) (leaf 14698512460)) (.fork (leaf 131955086458956) (.fork (leaf 136353133035596) (leaf 14698578004)))) (.fork (.fork (leaf 131955623329876) (.fork (leaf 876635) (leaf 1794155))) (.fork (leaf 16107044955) (.fork (leaf 1794163) (leaf 16643981403))))) (.fork (.fork (.fork (leaf 16644792440) (.fork (leaf 16107044971) (leaf 16643981419))) (.fork (leaf 16107069552) (.fork (leaf 16643981427) (leaf 113)))) (.fork (.fork (leaf 4496351235) (.fork (leaf 1275158531) (leaf 2348900355))) (.fork (leaf 9060786307) (.fork (leaf 9866092675) (leaf 10939834499)))))) (.fork (.fork (.fork (.fork (leaf 13087318147) (leaf 9866109059)) (.fork (leaf 10939850883) (.fork (leaf 13087334531) (leaf 10939949187)))) (.fork (.fork (leaf 13087563907) (.fork (leaf 955748349207967563039883952259) (leaf 1089541))) (.fork (leaf 7147429601283) (.fork (leaf 11545476112387) (leaf 37933755179011))))) (.fork (.fork (.fork (leaf 78582687194285503361908741) (.fork (leaf 77524764762243) (leaf 81922811273347))) (.fork (leaf 90718904295555) (.fork (leaf 108311090339971) (leaf 90719172731011)))) (.fork (.fork (leaf 108311895646339) (.fork (leaf 108312969388163) (leaf 1105927))) (.fork (leaf 8246941245443) (.fork (leaf 12644987756547) (leaf 39033266823171))))))) (.fork (.fork (.fork (.fork (.fork (leaf 39033669476355) (leaf 79187223900077411688054791)) (.fork (leaf 78624276406403) (.fork (leaf 83022322917507) (leaf 91818415939715)))) (.fork (.fork (leaf 109410601984131) (.fork (leaf 91818818592899) (leaf 79790579942186610048679940))) (.fork (leaf 84122371432583) (.fork (leaf 92918464454791) (leaf 110510650499207))))) (.fork (.fork (.fork (leaf 92919001325703) (.fork (leaf 110511187370119) (leaf 84122371432581))) (.fork (leaf 92918464454789) (.fork (leaf 110510650499205) (leaf 92919001325701)))) (.fork (.fork (leaf 110511187370117) (.fork (leaf 110511187435657) (leaf 110512261177481))) (.fork (leaf 14844279480323) (.fork (leaf 41233498071043) (leaf 1155085)))))) (.fork (.fork (.fork (.fork (leaf 24740957888517) (.fork (leaf 42333143932933) (leaf 42334217805837))) (.fork (leaf 81000834017453136398098442) (.fork (leaf 95117487743109) (leaf 112709673787525)))) (.fork (.fork (leaf 95118293082253) (.fork (leaf 112710479126669) (leaf 112711552835717))) (.fork (leaf 119691183188135269071143044) (.fork (leaf 1171471) (leaf 25840603750407))))) (.fork (.fork (.fork (leaf 43433863667727) (.fork (leaf 81605370723237347941498886) (leaf 81605370723245044590043146))) (.fork (leaf 113809185431687) (.fork (leaf 96217938927759) (leaf 113810124972175)))) (.fork (.fork (leaf 113811198828687) (.fork (leaf 79724190736521) (leaf 97316511015049))) (.fork (leaf 114908697059465) (.fork (leaf 97316510998665) (leaf 114908697043081))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1204243) (leaf 98416693764227)) (.fork (leaf 116008879808643) (.fork (leaf 1220629) (leaf 15944596496389)))) (.fork (.fork (leaf 29139004497941) (.fork (leaf 46731190542357) (leaf 29138736029701))) (.fork (leaf 46730922074117) (.fork (leaf 29139004465157) (leaf 46731190509573))))) (.fork (.fork (.fork (leaf 46732801122309) (.fork (leaf 83418980840614172431630340) (leaf 99516339658901))) (.fork (leaf 117108525703317) (.fork (leaf 99516071190661) (leaf 117108257235077)))) (.fork (.fork (leaf 117110136348821) (.fork (leaf 1237015) (leaf 17044108140551))) (.fork (leaf 30238650343447) (.fork (leaf 47830836387863) (leaf 30238247673863)))))) (.fork (.fork (.fork (.fork (leaf 30238650327047) (leaf 47830836371463)) (.fork (leaf 47832446984199) (.fork (leaf 84023517438318590189256710) (leaf 84023517546408279848181778)))) (.fork (.fork (leaf 84023517546404981246148614) (.fork (leaf 84023517546408279781031942) (leaf 100615985504407))) (.fork (leaf 118208171548823) (.fork (leaf 100615582834823) (leaf 118207768879239))))) (.fork (.fork (.fork (leaf 118208171532423) (.fork (leaf 122713866717090412655427718) (leaf 1253401))) (.fork (leaf 84122774184073) (.fork (leaf 119307280507017) (leaf 119307280490633)))) (.fork (.fork (leaf 3959660571) (.fork (leaf 3959676955) (leaf 1812094987))) (.fork (leaf 3959644179) (.fork (leaf 6107127827) (leaf 3959644171))))))) (.fork (.fork (.fork (.fork (.fork (leaf 6107127819) (leaf 6107389979)) (.fork (leaf 10537361555) (.fork (leaf 1015176725534081272640691126410) (leaf 1286173)))) (.fork (.fork (leaf 15944730714125) (.fork (leaf 33537051025429) (leaf 121506840682651))) (.fork (leaf 121506572230797) (.fork (leaf 121508719730843) (leaf 124527476834463938610626700))))) (.fork (.fork (.fork (leaf 1302559) (.fork (leaf 17044242358287) (leaf 34636696870935))) (.fork (leaf 34636696870927) (.fork (leaf 52228882915343) (leaf 88521357615255)))) (.fork (.fork (leaf 105014032031895) (.fork (leaf 105014032031887) (leaf 122606218076303))) (.fork (leaf 122608365592731) (.fork (leaf 125132013540254747425161358) (leaf 53330676293657)))))) (.fork (.fork (.fork (.fork (leaf 106113677910169) (.fork (leaf 106113677910161) (leaf 106113677893785))) (.fork (leaf 106113677893777) (.fork (leaf 124806583574659) (leaf 55528894341157)))) (.fork (.fork (leaf 99517413499013) (.fork (leaf 125906229502117) (leaf 126945623549545180858433668))) (.fork (leaf 1368103) (.fork (leaf 127548389367904913555996806) (leaf 127550160255335989672951942))))) (.fork (.fork (.fork (leaf 31338833174565) (.fork (leaf 22542605918217) (leaf 57728185999399))) (.fork (leaf 89464347826477860678582308) (.fork (leaf 128104447402149) (leaf 128104447385737)))) (.fork (.fork (leaf 90068884532266470469812234) (.fork (leaf 128759233702948603344208010) (leaf 128759233702949702855835786))) (.fork (leaf 1417261) (.fork (leaf 33538124898341) (leaf 59926403915789)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 90671650296583557193433100) (leaf 90673421238059478307651596)) (.fork (leaf 103915460059301) (.fork (leaf 103915460059277) (leaf 130304812884139)))) (.fork (.fork (leaf 130304812884109) (.fork (leaf 129363770408741611182047396) (leaf 129363770408741611181998220))) (.fork (leaf 1433647) (.fork (leaf 34637770743847) (leaf 34637770711055))))) (.fork (.fork (.fork (leaf 91276186993368266130636814) (.fork (leaf 91277957943850287122169894) (leaf 91277957943849737030778894))) (.fork (leaf 105015105904783) (.fork (leaf 131404458746027) (leaf 131403384971407)))) (.fork (.fork (leaf 131404458745999) (.fork (leaf 129968307114532419996565670) (leaf 129968307114532419996532878))) (.fork (leaf 35737416622125) (.fork (leaf 106114751783057) (leaf 132504104607919)))))) (.fork (.fork (.fork (.fork (leaf 106114751766673) (leaf 132504104607917)) (.fork (leaf 92487031319405306755432466) (.fork (leaf 1482805) (leaf 64325524299813)))) (.fork (.fork (leaf 93089501971846011145191444) (.fork (leaf 93091568025198314593337380) (leaf 93091568025198314593222676))) (.fork (leaf 134702859460787) (.fork (leaf 134702859460773) (leaf 134702859460757))))) (.fork (.fork (.fork (leaf 131779851142528144019587220) (.fork (leaf 131781917195880447467733156) (leaf 131781917177864399489368212))) (.fork (leaf 131781917195878797998850196) (.fork (leaf 65425170161703) (leaf 93694038668630720082395158)))) (.fork (.fork (leaf 93696104730989123407855638) (.fork (leaf 93696104730989123407757334) (leaf 135801968418967))) (.fork (leaf 132384387839312852956790934) (.fork (leaf 132386453901671256282251430) (leaf 132386453874649108426571926))))))) (.fork (.fork (.fork (.fork (.fork (leaf 132386453901671256282153110) (leaf 132386453901670706190794902)) (.fork (leaf 66524816023607) (.fork (leaf 35737953443865) (leaf 106115288719541)))) (.fork (.fork (leaf 106115288719513) (.fork (leaf 136902151184567) (leaf 106115288703129))) (.fork (leaf 136902151184565) (.fork (leaf 1531963) (leaf 67624059232283))))) (.fork (.fork (.fork (leaf 67624193450011) (.fork (leaf 67623924949019) (leaf 67623924883483))) (.fork (leaf 138001394393243) (.fork (leaf 138001528610971) (leaf 138001260109979)))) (.fork (.fork (leaf 138001260044443) (.fork (leaf 35738221977629) (leaf 68723839311901))) (.fork (leaf 106115557138589) (.fork (leaf 139101174472885) (leaf 106115557073053)))))) (.fork (.fork (.fork (.fork (leaf 139101174472861) (.fork (leaf 134200063987519584241811612) (leaf 35738356211743))) (.fork (leaf 106115691372719) (.fork (leaf 106115691372703) (leaf 106115691307167)))) (.fork (.fork (leaf 140200686117023) (.fork (leaf 134804600693310393056346270) (leaf 4362592289))) (.fork (leaf 4362575905) (.fork (leaf 12953575609) (leaf 12953575601))))) (.fork (.fork (.fork (leaf 12953559217) (.fork (leaf 12953559201) (leaf 12953526449))) (.fork (leaf 12953526433) (.fork (leaf 12953460897) (leaf 17248559281)))) (.fork (.fork (leaf 54430859288579) (.fork (leaf 124808194449539) (leaf 1613893))) (.fork (leaf 117111747322053) (.fork (leaf 125908377247941) (leaf 136617030286623793684693124))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 47834058006599) (leaf 47833655336967)) (.fork (leaf 118211393151111) (.fork (leaf 127007486173319) (leaf 137221566992414602499211398)))) (.fork (.fork (leaf 1646665) (.fork (leaf 44535120453701) (leaf 57729796874311))) (.fork (leaf 57729796874309) (.fork (leaf 48933166948361) (leaf 57730333810761))))) (.fork (.fork (.fork (leaf 57730333745161) (.fork (leaf 137826103698209809360273604) (leaf 99740291233316286277107722))) (.fork (leaf 138430640403998419151503498) (.fork (leaf 1679437) (leaf 100344827885064449117683724)))) (.fork (.fork (leaf 100344827939109294114897932) (.fork (leaf 130305886871693) (leaf 139035177109791426989342916))) (.fork (leaf 139034586759936223286427788) (.fork (leaf 139035177055746581992079500) (leaf 139035177109791426989293708)))))) (.fork (.fork (.fork (.fork (leaf 100949364644900102929465414) (leaf 100948774286038799349235726)) (.fork (leaf 100949364644900102929432590) (.fork (leaf 131406606491851) (leaf 122609439694991)))) (.fork (.fork (leaf 131405532717199) (.fork (leaf 122609439662223) (leaf 139639123456720932223631502))) (.fork (leaf 139639713752531290929283214) (.fork (leaf 139639713815582235803861134) (leaf 139639713815582235803828366))))) (.fork (.fork (.fork (leaf 53331750412365) (.fork (leaf 132505178595529) (leaf 132505178579145))) (.fork (leaf 132505178546321) (.fork (leaf 102158438020455122562727954) (leaf 140848787191138354948751506)))) (.fork (.fork (leaf 51132995625029) (.fork (leaf 64327672045637) (leaf 64327672045589))) (.fork (leaf 64327135043605) (.fork (leaf 134704470319253) (leaf 141453323896930263275028676))))))) (.fork (.fork (.fork (.fork (.fork (leaf 141452438435198677238186132) (leaf 141453323896930263274913940)) (.fork (leaf 52232641470535) (.fork (leaf 65426780905495) (leaf 103367511432038939215151174)))) (.fork (.fork (leaf 103366625961301253300994070) (.fork (leaf 103367511405016791359471638) (leaf 103367511432038939215052822))) (.fork (leaf 122609976631447) (.fork (leaf 135804116164759) (leaf 142057860602721072089546950))))) (.fork (.fork (.fork (leaf 142057860602721072089546902) (.fork (leaf 142057860602721072089448598) (leaf 53332287348821))) (.fork (leaf 66526963769431) (.fork (leaf 66526963769429) (leaf 119311441666201)))) (.fork (.fork (leaf 119311307448473) (.fork (leaf 136903761928345) (leaf 67626072629275))) (.fork (leaf 138003676356763) (.fork (leaf 139103053717709) (leaf 121510330736797)))))) (.fork (.fork (.fork (.fork (leaf 139103053717661) (.fork (leaf 139103053652125) (leaf 143871470702081848601378972))) (.fork (leaf 143871470702081848601313436) (.fork (leaf 140202699579599) (leaf 122609976598687)))) (.fork (.fork (leaf 140202699579551) (.fork (leaf 140202699514015) (leaf 1843297))) (.fork (leaf 70925010313297) (.fork (leaf 53332555735073) (leaf 53332287299617))))) (.fork (.fork (.fork (leaf 106390194929471084095471648) (.fork (leaf 7181475939) (leaf 6913024067))) (.fork (leaf 7718396003) (.fork (leaf 7181459523) (leaf 7181459491)))) (.fork (.fork (leaf 6644326435) (.fork (leaf 15504023779) (leaf 16309330147))) (.fork (leaf 15369789635) (.fork (leaf 15369789603) (leaf 15772475619)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 16309346531) (leaf 15504007363)) (.fork (leaf 15504007331) (.fork (leaf 15772442819) (leaf 15772442787)))) (.fork (.fork (leaf 16309313731) (.fork (leaf 16309313699) (leaf 1876069))) (.fork (leaf 59930430972003) (.fork (leaf 64328477483107) (leaf 64328745918563))))) (.fork (.fork (.fork (leaf 59930162520133) (.fork (leaf 59930162520101) (leaf 107598678076773038304034852))) (.fork (leaf 130307766132963) (.fork (leaf 134705812644067) (leaf 128108474425541)))) (.fork (.fork (leaf 128108474425509) (.fork (leaf 134705544192165) (leaf 125909316706469))) (.fork (leaf 1892455) (.fork (leaf 65427989127267) (leaf 57731273482311)))))) (.fork (.fork (.fork (.fork (leaf 65428391780451) (leaf 108203214782563847118569510)) (.fork (leaf 131407277777123) (.fork (leaf 135805324288227) (leaf 128108608643271)))) (.fork (.fork (leaf 128108608643239) (.fork (leaf 146893563953245979992965286) (leaf 1908841))) (.fork (leaf 108807751488355205487820840) (.fork (leaf 132506789404873) (leaf 136904835915977))))) (.fork (.fork (.fork (leaf 136904835915945) (.fork (leaf 132506789388489) (leaf 136904835899593))) (.fork (leaf 136904835899561) (.fork (leaf 136905372803273) (leaf 147498100627510491568734376)))) (.fork (.fork (leaf 1925227) (.fork (leaf 67627280851043) (leaf 67627415068771))) (.fork (leaf 67627146567755) (.fork (leaf 67627146567723) (leaf 138004481728683))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1941613) (leaf 68726792429645)) (.fork (leaf 68726792429613) (.fork (leaf 59930162339885) (leaf 110016824881924623630630956)))) (.fork (.fork (leaf 110016382146554406048989228) (.fork (leaf 110016824881924623630434348) (leaf 139104396091621))) (.fork (leaf 139104127590605) (.fork (leaf 130307497500845) (leaf 139104127393965))))) (.fork (.fork (.fork (leaf 148707174039094307952623788) (.fork (leaf 1957999) (leaf 69826438291535))) (.fork (leaf 69826438291503) (.fork (leaf 110621361578709332567834702) (leaf 110621361578709332567834670)))) (.fork (.fork (leaf 110621361578709332567638062) (.fork (leaf 140203773452495) (leaf 132507192107241))) (.fork (leaf 141303419363561) (.fork (leaf 132507192074449) (leaf 141303419347177)))))) (.fork (.fork (.fork (.fork (leaf 132507057856721) (.fork (leaf 141303419314385) (leaf 1990771))) (.fork (leaf 138005152948451) (.fork (leaf 138005287166179) (leaf 138005018599603)))) (.fork (.fork (leaf 68727329300565) (.fork (leaf 68727329300533) (leaf 68727329169461))) (.fork (leaf 64328208916533) (.fork (leaf 112434676557187077582389332) (leaf 112434676557187077582389300))))) (.fork (.fork (.fork (leaf 139104664461525) (.fork (leaf 139104664461493) (leaf 139104664330421))) (.fork (leaf 134705544077493) (.fork (leaf 151125025727869210456785108) (leaf 151125025727869210456785076)))) (.fork (.fork (leaf 151125025714356761367576756) (.fork (leaf 66528440148023) (leaf 69826975162455))) (.fork (leaf 65427854778423) (.fork (leaf 113039213253971786519593046) (leaf 113039213253971786519593014)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 113039213249465437307715638) (leaf 140204444672183)) (.fork (leaf 136905775440055) (.fork (leaf 140204310323415) (leaf 140204310323383)))) (.fork (.fork (leaf 140204310192311) (.fork (leaf 151729562424653919393988790) (leaf 151729562420147570182111414))) (.fork (leaf 136905775554777) (.fork (leaf 136905775456473) (leaf 136905641238745))))) (.fork (.fork (.fork (leaf 152334099125940578825339064) (.fork (leaf 8389615723) (leaf 8389615707))) (.fork (leaf 8389615675) (.fork (leaf 8523833459) (leaf 8523833403)))) (.fork (.fork (leaf 8255332411) (.fork (leaf 8255266907) (leaf 8255266875))) (.fork (leaf 17114833147) (.fork (leaf 16980599003) (leaf 17114816755)))))) (.fork (.fork (.fork (.fork (leaf 16846315755) (leaf 16846315739)) (.fork (leaf 16846315707) (.fork (leaf 16846119099) (leaf 2072701)))) (.fork (.fork (leaf 68727732019261) (.fork (leaf 139105067245757) (leaf 139105067180253))) (.fork (leaf 139105067049149) (.fork (leaf 153543024963568506460930236) (leaf 2089087))))) (.fork (.fork (.fork (leaf 69827243663455) (.fork (leaf 140204578889951) (leaf 140204578889919))) (.fork (leaf 140204578824415) (.fork (leaf 140204578693311) (leaf 154147487882384119948886206)))) (.fork (.fork (leaf 141304358969537) (.fork (leaf 141304224751809) (leaf 4227333))) (.fork (leaf 4243717) (.fork (leaf 4210951) (leaf 4260103))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4227337) (leaf 4292877)) (.fork (leaf 4260111) (.fork (leaf 4292879) (leaf 4227349)))) (.fork (.fork (leaf 4210967) (.fork (leaf 4260119) (leaf 4227353))) (.fork (leaf 4276505) (.fork (leaf 4325657) (leaf 4243739))))) (.fork (.fork (.fork (leaf 4243741) (.fork (leaf 4292893) (leaf 4292895))) (.fork (leaf 4292907) (.fork (leaf 4292909) (leaf 4292911)))) (.fork (.fork (leaf 4325683) (.fork (leaf 4227381) (leaf 4210999))) (.fork (leaf 4260159) (.fork (leaf 4358465) (leaf 4292939)))))) (.fork (.fork (.fork (.fork (leaf 4292941) (.fork (leaf 4211023) (leaf 4260175))) (.fork (leaf 4325715) (.fork (leaf 4276565) (leaf 4260183)))) (.fork (.fork (leaf 4276567) (.fork (leaf 4292959) (leaf 4342113))) (.fork (leaf 4309347) (.fork (leaf 4243813) (leaf 4211047))))) (.fork (.fork (.fork (leaf 4227433) (.fork (leaf 4292973) (leaf 4211055))) (.fork (leaf 4260207) (.fork (leaf 4292975) (leaf 4211063)))) (.fork (.fork (leaf 4243835) (.fork (leaf 4243837) (leaf 4292989))) (.fork (leaf 4260223) (.fork (leaf 4407683) (leaf 4440451)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4473219) (leaf 4505987)) (.fork (leaf 4538755) (.fork (leaf 4424077) (leaf 4489617)))) (.fork (.fork (leaf 4407703) (.fork (leaf 4456855) (leaf 4456857))) (.fork (leaf 4473241) (.fork (leaf 4407707) (leaf 4440475))))) (.fork (.fork (.fork (leaf 4489627) (.fork (leaf 4522395) (leaf 4538779))) (.fork (leaf 4424093) (.fork (leaf 4440477) (leaf 4538781)))) (.fork (.fork (leaf 4407711) (.fork (leaf 4456863) (leaf 4489631))) (.fork (leaf 4522399) (.fork (leaf 4473253) (leaf 4506021)))))) (.fork (.fork (.fork (.fork (leaf 4506025) (leaf 4407723)) (.fork (leaf 4440491) (.fork (leaf 4489643) (leaf 4506027)))) (.fork (.fork (leaf 4506029) (.fork (leaf 4555181) (leaf 4489647))) (.fork (leaf 4506031) (.fork (leaf 4555183) (leaf 4473267))))) (.fork (.fork (.fork (leaf 4473269) (.fork (leaf 4555189) (leaf 4473271))) (.fork (leaf 4555191) (.fork (leaf 4424125) (leaf 4440509)))) (.fork (.fork (leaf 4407743) (.fork (leaf 4456895) (leaf 4456897))) (.fork (leaf 4473285) (.fork (leaf 4407751) (leaf 4456903))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4424137) (leaf 4473289)) (.fork (leaf 4506057) (.fork (leaf 4489675) (leaf 4506059)))) (.fork (.fork (leaf 4424141) (.fork (leaf 4489677) (leaf 4506061))) (.fork (leaf 4538829) (.fork (leaf 4456911) (leaf 4489679))))) (.fork (.fork (.fork (leaf 4506063) (.fork (leaf 4538831) (leaf 4407763))) (.fork (leaf 4473301) (.fork (leaf 4522453) (leaf 4538837)))) (.fork (.fork (leaf 4456919) (.fork (leaf 4473303) (leaf 4538839))) (.fork (leaf 4424157) (.fork (leaf 4440541) (leaf 4555235)))))) (.fork (.fork (.fork (.fork (leaf 4407783) (.fork (leaf 4424169) (leaf 4473321))) (.fork (leaf 4424173) (.fork (leaf 4506097) (leaf 4424181)))) (.fork (.fork (leaf 4440565) (.fork (leaf 4407799) (leaf 4456951))) (.fork (leaf 4522489) (.fork (leaf 4440571) (leaf 4522491))))) (.fork (.fork (.fork (leaf 4555259) (.fork (leaf 4424189) (leaf 4440573))) (.fork (leaf 4489725) (.fork (leaf 4522493) (leaf 4555261)))) (.fork (.fork (leaf 4407807) (.fork (leaf 4456959) (leaf 4522495))) (.fork (leaf 1204235) (.fork (leaf 11274616843) (leaf 11543085067))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 11677319179) (leaf 12080021515)) (.fork (leaf 12214255627) (.fork (leaf 483339) (leaf 1531915)))) (.fork (.fork (leaf 13690830859) (.fork (leaf 14227767307) (leaf 14362001419))) (.fork (leaf 876555) (.fork (leaf 1925131) (leaf 1990667))))) (.fork (.fork (.fork (leaf 1204259) (.fork (leaf 1335443) (leaf 11275493416))) (.fork (leaf 11543085075) (.fork (leaf 11543928876) (leaf 11677319187)))) (.fork (.fork (leaf 11678146606) (.fork (leaf 12080021523) (leaf 12080799796))) (.fork (leaf 12214255635) (.fork (leaf 12215017526) (leaf 483347)))))) (.fork (.fork (.fork (.fork (leaf 1531923) (leaf 1204283)) (.fork (leaf 1532051) (.fork (leaf 548883) (leaf 1204291)))) (.fork (.fork (leaf 1597587) (.fork (leaf 13690830867) (leaf 13691412556))) (.fork (leaf 14227767315) (.fork (leaf 14228283476) (leaf 14362001427))))) (.fork (.fork (.fork (leaf 1204315) (.fork (leaf 1794195) (leaf 876563))) (.fork (leaf 1204331) (.fork (leaf 1925267) (leaf 16107331696)))) (.fork (.fork (leaf 1990675) (.fork (leaf 1204339) (leaf 16644202616))) (.fork (leaf 11543085091) (.fork (leaf 12080021539) (leaf 12080930868))))))) (.fork (.fork (.fork (.fork (.fork (leaf 12214255651) (leaf 12215148598)) (.fork (leaf 1531939) (.fork (leaf 14227767331) (leaf 14362001443)))) (.fork (.fork (leaf 1925155) (.fork (leaf 1990691) (leaf 94569274638376))) (.fork (leaf 95668786282536) (.fork (leaf 98967321215016) (leaf 100066832859176))))) (.fork (.fork (.fork (leaf 11274772520) (.fork (leaf 116559507521576) (leaf 95669054717996))) (.fork (leaf 98967589650476) (.fork (leaf 100067101294636) (leaf 11543207980)))) (.fork (.fork (leaf 12550766636) (.fork (leaf 11543273516) (leaf 13087637548))) (.fork (leaf 112161729380396) (.fork (leaf 11543470124) (leaf 11543601196)))))) (.fork (.fork (.fork (.fork (leaf 15771992108) (.fork (leaf 131952938975276) (leaf 11543666732))) (.fork (leaf 16308863020) (.fork (leaf 136350985551916) (leaf 11677425710)))) (.fork (.fork (leaf 12550783022) (.fork (leaf 11677491246) (leaf 13087653934))) (.fork (leaf 112161863598126) (.fork (leaf 14698266670) (leaf 11677818926))))) (.fork (.fork (.fork (leaf 15772008494) (.fork (leaf 131953073193006) (leaf 11677884462))) (.fork (leaf 16308879406) (.fork (leaf 136351119769646) (leaf 12080078900)))) (.fork (.fork (leaf 12550832180) (.fork (leaf 12080144436) (leaf 112162266251316))) (.fork (leaf 116560312827956) (.fork (leaf 12080341044) (leaf 12080472116)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 15772057652) (leaf 131953475846196)) (.fork (leaf 12080537652) (.fork (leaf 16308928564) (leaf 136351522422836)))) (.fork (.fork (leaf 12214296630) (.fork (leaf 12214362166) (leaf 112162400469046))) (.fork (leaf 12214558774) (.fork (leaf 14698332214) (leaf 12214689846))))) (.fork (.fork (.fork (leaf 131953610063926) (.fork (leaf 12214755382) (leaf 16308944950))) (.fork (leaf 136351656640566) (.fork (leaf 1531971) (leaf 1597627)))) (.fork (.fork (leaf 13690830907) (.fork (leaf 13691740236) (leaf 14227767355))) (.fork (leaf 14228611156) (.fork (leaf 14362001467) (leaf 1531995)))))) (.fork (.fork (.fork (.fork (leaf 876603) (leaf 1925179)) (.fork (leaf 1532011) (.fork (leaf 1925307) (leaf 16107659376)))) (.fork (.fork (leaf 942139) (.fork (leaf 1990715) (leaf 1532019))) (.fork (leaf 1990843) (.fork (leaf 13690830915) (leaf 14227767363))))) (.fork (.fork (.fork (leaf 1794243) (.fork (leaf 1925187) (leaf 1925315))) (.fork (leaf 1990723) (.fork (leaf 1990851) (leaf 16644595832)))) (.fork (.fork (leaf 13690953804) (.fork (leaf 13691084876) (leaf 15772254284))) (.fork (leaf 13691150412) (.fork (leaf 16309125196) (leaf 117661971955796))))))) (.fork (.fork (.fork (.fork (.fork (leaf 14227824724) (leaf 14227955796)) (.fork (leaf 15772319828) (.fork (leaf 14228021332) (leaf 16309190740)))) (.fork (.fork (leaf 136353669906516) (.fork (leaf 14362042454) (leaf 14698594390))) (.fork (leaf 14362173526) (.fork (leaf 131955757547606) (leaf 14362239062))))) (.fork (.fork (.fork (leaf 16309207126) (.fork (leaf 136353804124246) (leaf 1925211))) (.fork (leaf 1925339) (.fork (leaf 16107921520) (leaf 942171)))) (.fork (.fork (leaf 1990747) (.fork (leaf 1990875) (leaf 16108052592))) (.fork (leaf 1990763) (.fork (leaf 1925235) (leaf 16644923512)))))) (.fork (.fork (.fork (.fork (leaf 16309420144) (.fork (leaf 136355548954736) (leaf 16644989048))) (.fork (leaf 39193231434) (.fork (leaf 39327498320) (leaf 39461732434)))) (.fork (.fork (leaf 39595999320) (.fork (leaf 39998783592) (leaf 40133034092))) (.fork (leaf 40401535092) (.fork (leaf 5866057) (leaf 48861127243))))) (.fork (.fork (.fork (leaf 49666531917) (.fork (leaf 50471936591) (leaf 6243057))) (.fork (leaf 6324987) (.fork (leaf 52619682389) (leaf 6505233)))) (.fork (.fork (leaf 6431319) (.fork (leaf 6587163) (leaf 6595163))) (.fork (leaf 98) (.fork (leaf 64) (leaf 96))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem bankLink {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (neg 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) bank :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.pinC 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 4] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [1, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 4] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [2, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [2, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [8, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [16, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 4] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 4] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [4, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [4, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [8, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 17] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 33] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide))), (sz.lift (by decide) (m.sepC 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [2, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [7, 11, 19] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 4 (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 1 [0, 12, 20] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))), ⟨(sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 21, 37] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [7, 22, 38] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 24] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 40] (by decide))), (sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [13, 25, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 26, 42] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pinC 12 0 (by decide))), ⟨(sz.lift (by decide) (m.pinC 12 1 (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [13, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [13, 4] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 8] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [14, 4] (by decide))), ⟨(sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 12 1 [8, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [4, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [4, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 45] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 5, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 29, 45] (by decide))), ⟨(sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 46] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [12, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))), (sz.lift (by decide) (m.sepC 15 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 15 0 [14, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 0 [13, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 1 [11, 7, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 16 (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.sepC 17 (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 21, 25] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 1] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 21, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 1, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 2] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 50] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.sepC 19 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 19 0 [17, 27, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))), (sz.lift (by decide) (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.sepC 23 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 23 0 [22, 19, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 0 [21, 19, 31] (by decide))), (sz.lift (by decide) (m.upC 23 1 [19, 31, 7] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 23 1 [19, 31, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [31, 7, 55] (by decide))), (sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.upC 25 0 [29, 17, 9] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))), (sz.lift (by decide) (m.upC 25 1 [24, 29, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.upC 26 1 [24, 30, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 26 1 [24, 30, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))), (sz.lift (by decide) (m.sepC 27 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 0 [25, 31, 59] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [31, 19, 11] (by decide))), (sz.lift (by decide) (m.upC 27 1 [31, 19, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [31, 11, 59] (by decide))), ⟨(sz.lift (by decide) (m.sepC 29 (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 13] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 21, 61] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 30 (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 14, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 63] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [29, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [29, 23] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [23, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [23, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [15, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 15] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [27, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide))), (sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 32 (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 32 0 [40, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 32 1 [40, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 41] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 37, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 41, 49] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 41, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 0 [35, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))), (sz.lift (by decide) (m.sepC 34 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 2] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 42, 50] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 34 0 [35, 50, 2] (by decide))), (sz.lift (by decide) (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.sepC 38 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))), ⟨(sz.lift (by decide) (m.sepC 39 (by decide))), (sz.lift (by decide) (m.upC 39 0 [38, 35, 47] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 39 0 [37, 35, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [38, 37, 55] (by decide))), (sz.lift (by decide) (m.upC 39 1 [38, 37, 7] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 39 1 [38, 55, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [37, 55, 7] (by decide))), (sz.lift (by decide) (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 41 (by decide))), (sz.lift (by decide) (m.upC 41 0 [45, 33, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.sepC 42 (by decide))), (sz.lift (by decide) (m.upC 42 0 [40, 46, 10] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 42 0 [46, 34, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 43 (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [42, 47, 35] (by decide))), (sz.lift (by decide) (m.upC 43 0 [41, 47, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 0 [47, 35, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 41, 59] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 41, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [42, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [41, 59, 11] (by decide))), (sz.lift (by decide) (m.sepC 44 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 44 0 [45, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 0 [46, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 44 1 [40, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 1 [36, 60, 12] (by decide))), (sz.lift (by decide) (m.sepC 45 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 45 0 [47, 41, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 0 [47, 41, 61] (by decide))), (sz.lift (by decide) (m.upC 45 0 [47, 41, 13] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 45 0 [47, 37, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 0 [47, 37, 13] (by decide))), (sz.lift (by decide) (m.upC 45 0 [47, 61, 13] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.sepC 46 (by decide))), (sz.lift (by decide) (m.upC 46 0 [47, 42, 38] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 46 0 [47, 42, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 0 [47, 42, 14] (by decide))), (sz.lift (by decide) (m.upC 46 0 [47, 38, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 46 0 [47, 38, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 0 [47, 62, 14] (by decide))), (sz.lift (by decide) (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 47 0 [46, 45, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 47 0 [43, 39, 63] (by decide))), (sz.lift (by decide) (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.pinC 48 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 56] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [49, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [50, 52] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 56] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [50, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [56, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [32, 16] (by decide))), (sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 17] (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 18] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 34] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [50, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 59, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [50, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [49, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 59, 19] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 51 0 [49, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [59, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 55, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [50, 55, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [49, 55, 59] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 55, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 1 [55, 59, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 1 [53, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 36] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [61, 37, 21] (by decide))), (sz.lift (by decide) (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 53 1 [55, 49, 37] (by decide))), (sz.lift (by decide) (m.upC 53 1 [55, 49, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 1 [55, 61, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [55, 61, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [55, 37, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 54 1 [55, 50, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 1 [55, 50, 38] (by decide))), (sz.lift (by decide) (m.upC 54 1 [55, 50, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 54 1 [55, 62, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 1 [55, 62, 22] (by decide))), (sz.lift (by decide) (m.upC 54 1 [55, 38, 22] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 40] (by decide))), (sz.lift (by decide) (m.upC 56 0 [60, 48, 24] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 57 (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 49] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 61, 41] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 49, 41] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 49, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [59, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 49, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 41, 25] (by decide))), (sz.lift (by decide) (m.sepC 58 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 42] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 62, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [59, 50, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 50, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 42] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 42, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 59 (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pinC 60 0 (by decide))), ⟨(sz.lift (by decide) (m.pinC 60 1 (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 62] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [56, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [56, 44] (by decide))), (sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 53] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 57, 45] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 45] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 45, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 53] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 30] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 46, 30] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 58, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 63 (by decide))), ⟨(sz.lift (by decide) (m.upC 63 0 [62, 47, 31] (by decide))), (sz.lift (by decide) (m.upC 63 0 [61, 47, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 63 0 [59, 47, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [62, 55, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [61, 55, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 63 1 [59, 55, 31] (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 0 (by decide))), (sz.lift (by decide) (m.conC 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 0 0 1 (by decide))), ⟨(sz.lift (by decide) (m.conC 1 (by decide))), (sz.lift (by decide) (m.bitC 0 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.conC 2 (by decide))), ⟨(sz.lift (by decide) (m.conC 3 (by decide))), (sz.lift (by decide) (m.bitC 0 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 0 0 (by decide))), (sz.lift (by decide) (m.bitC 5 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 6 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 0 1 (by decide))), (sz.lift (by decide) (m.bitC 11 0 4 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 12 0 0 (by decide))), (sz.lift (by decide) (m.bitC 12 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 4 (by decide))), (sz.lift (by decide) (m.bitC 13 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 14 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 0 1 (by decide))), (sz.lift (by decide) (m.bitC 17 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 17 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 0 2 (by decide))), (sz.lift (by decide) (m.bitC 18 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 18 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 0 (by decide))), (sz.lift (by decide) (m.bitC 19 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 19 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 3 (by decide))), (sz.lift (by decide) (m.bitC 19 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 20 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 0 0 (by decide))), (sz.lift (by decide) (m.bitC 21 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 22 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 0 1 (by decide))), (sz.lift (by decide) (m.bitC 24 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 25 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 29 0 0 (by decide))), (sz.lift (by decide) (m.bitC 29 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 29 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 30 0 0 (by decide))), (sz.lift (by decide) (m.bitC 30 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 31 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 1 (by decide))), (sz.lift (by decide) (m.bitC 31 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 33 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 0 1 (by decide))), (sz.lift (by decide) (m.bitC 34 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 34 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 0 (by decide))), (sz.lift (by decide) (m.bitC 35 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 35 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 3 (by decide))), (sz.lift (by decide) (m.bitC 35 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 36 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 0 3 (by decide))), (sz.lift (by decide) (m.bitC 37 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 37 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 0 0 (by decide))), (sz.lift (by decide) (m.bitC 41 0 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 41 0 1 (by decide))), (sz.lift (by decide) (m.bitC 42 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 45 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 0 1 (by decide))), (sz.lift (by decide) (m.bitC 45 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 46 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 46 0 1 (by decide))), (sz.lift (by decide) (m.bitC 47 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 47 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 0 2 (by decide))), (sz.lift (by decide) (m.bitC 48 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 48 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 2 (by decide))), (sz.lift (by decide) (m.bitC 48 0 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 53 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 0 1 (by decide))), (sz.lift (by decide) (m.bitC 57 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 57 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 0 (by decide))), (sz.lift (by decide) (m.bitC 59 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 59 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 3 (by decide))), (sz.lift (by decide) (m.bitC 59 0 4 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 60 0 0 (by decide))), (sz.lift (by decide) (m.bitC 60 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 4 (by decide))), (sz.lift (by decide) (m.bitC 61 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 62 0 0 (by decide))), ⟨(sz.lift (by decide) (m.conC 6 (by decide))), (sz.lift (by decide) (m.conC 7 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.conC 8 (by decide))), ⟨(sz.lift (by decide) (m.conC 9 (by decide))), (sz.lift (by decide) (m.conC 10 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 7 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 1 1 (by decide))), (sz.lift (by decide) (m.bitC 7 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 7 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 0 (by decide))), (sz.lift (by decide) (m.bitC 11 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 17 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 1 1 (by decide))), (sz.lift (by decide) (m.bitC 18 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 18 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 0 (by decide))), (sz.lift (by decide) (m.bitC 19 1 2 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 21 1 0 (by decide))), (sz.lift (by decide) (m.bitC 21 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 22 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 1 1 (by decide))), (sz.lift (by decide) (m.bitC 24 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 24 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 1 0 (by decide))), (sz.lift (by decide) (m.bitC 25 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 26 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 1 1 (by decide))), (sz.lift (by decide) (m.bitC 31 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 31 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 3 (by decide))), (sz.lift (by decide) (m.bitC 37 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 38 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 1 0 (by decide))), (sz.lift (by decide) (m.bitC 41 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 42 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 0 (by decide))), (sz.lift (by decide) (m.bitC 48 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 48 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 3 (by decide))), (sz.lift (by decide) (m.bitC 55 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 55 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 1 2 (by decide))), (sz.lift (by decide) (m.bitC 55 1 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 59 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 1 (by decide))), (sz.lift (by decide) (m.bitC 59 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 59 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 0 (by decide))), (sz.lift (by decide) (m.bitC 60 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 8 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 16 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 16 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 19 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 25 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 28 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 32 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 44 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 55 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 19 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 44 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 19 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 19 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 28 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 32 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 44 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 44 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 55 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 28 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 19 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 37 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 19 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 55 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 59 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 32 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 55 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 37 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 32 1 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 44 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 55 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 59 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 37 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 41 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 44 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 44 0 59 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 44 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 52 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 55 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 56 0 59 0 (by decide))), extraU0⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [2, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [4, 8] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 8] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 16] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [1, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [2, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [2, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [8, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [16, 32] (by decide))), ⟨(sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))), (sz.lift (by decide) (m.sepC 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 9] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 33] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 5] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 3, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 17, 33] (by decide))), (sz.lift (by decide) (m.sepC 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 10] (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 34] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 34] (by decide))), (sz.lift (by decide) (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 10] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 18] (by decide))), (sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [2, 7, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [2, 7, 19] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 7, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 3 1 [2, 11, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [2, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 7, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [1, 7, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [1, 7, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 11, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 1 [1, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [7, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [7, 19, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 36] (by decide))), (sz.lift (by decide) (m.sepC 5 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 5 0 [1, 13, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [1, 13, 37] (by decide))), (sz.lift (by decide) (m.upC 5 0 [13, 21, 37] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 21] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 1, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 1 [7, 13, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 13, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [1, 21, 37] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.sepC 6 (by decide))), (sz.lift (by decide) (m.upC 6 0 [2, 14, 22] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 6 0 [14, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))), (sz.lift (by decide) (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [7, 14, 22] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 14, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 1 [14, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 7 1 [6, 5, 3] (by decide))), (sz.lift (by decide) (m.upC 7 1 [6, 3, 23] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 7 1 [6, 3, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 7 1 [5, 3, 23] (by decide))), (sz.lift (by decide) (m.upC 7 1 [5, 3, 39] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 8 (by decide))), (sz.lift (by decide) (m.upC 8 1 [12, 0, 24] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 40] (by decide))), ⟨(sz.lift (by decide) (m.sepC 9 (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 41] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 1, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [13, 1, 25] (by decide))), (sz.lift (by decide) (m.upC 9 0 [13, 1, 41] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 9 0 [1, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 13, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 25] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 1, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 1 [13, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.sepC 10 (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 42] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 2, 26] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 10 0 [14, 2, 26] (by decide))), (sz.lift (by decide) (m.upC 10 0 [14, 2, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [2, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 26] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 2, 42] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 10 1 [14, 2, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))), (sz.lift (by decide) (m.sepC 11 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 11 1 [10, 9, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 11 1 [10, 3, 43] (by decide))), (sz.lift (by decide) (m.upC 11 1 [9, 3, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [13, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [14, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [8, 4] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [8, 44] (by decide))), (sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [4, 44] (by decide))), (sz.lift (by decide) (m.upC 12 0 [28, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [13, 8] (by decide))), ⟨(sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide))), (sz.lift (by decide) (m.sepC 13 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 29] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 15, 45] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 5, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 29, 45] (by decide))), (sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 14 (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 30] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [15, 12, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 6, 30] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 6, 46] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [12, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))), (sz.lift (by decide) (m.upC 15 0 [11, 31, 47] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 15 1 [14, 11, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [14, 7, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [13, 11, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [13, 7, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 17 0 [21, 25, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 1 [21, 25, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [21, 25, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 18 (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))), (sz.lift (by decide) (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 19 0 [18, 17, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 19 0 [18, 17, 3] (by decide))), (sz.lift (by decide) (m.upC 19 0 [18, 27, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 19 1 [18, 17, 51] (by decide))), (sz.lift (by decide) (m.upC 19 1 [17, 3, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))), ⟨(sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 21 (by decide))), ⟨(sz.lift (by decide) (m.upC 21 0 [20, 17, 29] (by decide))), (sz.lift (by decide) (m.upC 21 0 [17, 5, 53] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 21 1 [20, 17, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 1 [20, 29, 5] (by decide))), (sz.lift (by decide) (m.upC 21 1 [20, 29, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 21 1 [29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 22 (by decide))), ⟨(sz.lift (by decide) (m.upC 22 0 [20, 18, 30] (by decide))), (sz.lift (by decide) (m.upC 22 0 [18, 30, 6] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 22 1 [20, 30, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 1 [20, 30, 54] (by decide))), (sz.lift (by decide) (m.upC 22 1 [20, 6, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 22 1 [30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 23 0 [22, 21, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [22, 31, 7] (by decide))), (sz.lift (by decide) (m.upC 23 1 [22, 31, 55] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 23 1 [21, 31, 7] (by decide))), (sz.lift (by decide) (m.upC 23 1 [21, 31, 55] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.sepC 25 (by decide))), (sz.lift (by decide) (m.upC 25 0 [29, 17, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 25 1 [24, 29, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 1 [29, 17, 57] (by decide))), (sz.lift (by decide) (m.upC 25 1 [29, 9, 57] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [30, 18, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.upC 26 1 [24, 10, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 11] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 25, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [25, 31, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 59] (by decide))), ⟨(sz.lift (by decide) (m.sepC 28 (by decide))), (sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [24, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [20, 12, 60] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [24, 12, 60] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 28 1 [20, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 13, 61] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 13, 61] (by decide))), ⟨(sz.lift (by decide) (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide))), ⟨(sz.lift (by decide) (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 15] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [29, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 27] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 23] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [29, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [29, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 32 0 [36, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 1 [36, 48, 0] (by decide))), (sz.lift (by decide) (m.sepC 33 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [37, 41, 49] (by decide))), (sz.lift (by decide) (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 42] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 42, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [38, 42, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [38, 50, 2] (by decide))), (sz.lift (by decide) (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 35 (by decide))), ⟨(sz.lift (by decide) (m.upC 35 0 [34, 33, 39] (by decide))), (sz.lift (by decide) (m.upC 35 0 [34, 39, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 35 0 [33, 39, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 0 [33, 43, 3] (by decide))), (sz.lift (by decide) (m.upC 35 0 [39, 43, 51] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 35 0 [43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))), (sz.lift (by decide) (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))), ⟨(sz.lift (by decide) (m.sepC 37 (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 1 [36, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 1 [36, 46, 54] (by decide))), (sz.lift (by decide) (m.upC 38 1 [36, 46, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 38 1 [36, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 1 [34, 46, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 39 0 [38, 37, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [38, 35, 55] (by decide))), (sz.lift (by decide) (m.upC 39 1 [37, 35, 55] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 39 1 [35, 55, 7] (by decide))), ⟨(sz.lift (by decide) (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))), (sz.lift (by decide) (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 41 0 [40, 45, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 0 [45, 33, 57] (by decide))), (sz.lift (by decide) (m.upC 41 0 [45, 57, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 41 0 [33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 1 [40, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 42 0 [40, 46, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 0 [34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 42 1 [40, 46, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 1 [40, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 41, 47] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [42, 47, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [41, 47, 59] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 35, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 1 [41, 35, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [35, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 44 0 [36, 60, 12] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [41, 37, 61] (by decide))), (sz.lift (by decide) (m.upC 45 1 [41, 37, 13] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 45 1 [41, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [37, 61, 13] (by decide))), (sz.lift (by decide) (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [42, 38, 62] (by decide))), (sz.lift (by decide) (m.upC 46 1 [42, 38, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 46 1 [42, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [38, 62, 14] (by decide))), (sz.lift (by decide) (m.sepC 47 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 47 0 [45, 39, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 47 0 [45, 39, 15] (by decide))), (sz.lift (by decide) (m.upC 47 0 [43, 39, 15] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 52] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [52, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [52, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [52, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [32, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 56] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [49, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 52] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [50, 56] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [50, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [52, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [52, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [56, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [56, 16] (by decide))), (sz.lift (by decide) (m.sepC 49 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 57] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 57] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 17] (by decide))), (sz.lift (by decide) (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 57] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 33, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 50 (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 58] (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 34] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 58] (by decide))), (sz.lift (by decide) (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 58] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 18] (by decide))), ⟨(sz.lift (by decide) (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))), (sz.lift (by decide) (m.sepC 51 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [50, 55, 35] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 59, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 51 1 [50, 59, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [49, 55, 35] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 59, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [49, 59, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [55, 59, 35] (by decide))), (sz.lift (by decide) (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 52 (by decide))), ⟨(sz.lift (by decide) (m.upC 52 0 [53, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 0 [54, 48, 60] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 52 0 [48, 60, 36] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 0 [48, 60, 20] (by decide))), (sz.lift (by decide) (m.upC 52 1 [48, 60, 20] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 53 (by decide))), (sz.lift (by decide) (m.upC 53 0 [49, 61, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 0 [49, 61, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [49, 37, 21] (by decide))), (sz.lift (by decide) (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [55, 49, 61] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 53 1 [49, 61, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [49, 37, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [61, 37, 21] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.sepC 54 (by decide))), (sz.lift (by decide) (m.upC 54 0 [50, 62, 38] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 54 0 [50, 62, 22] (by decide))), ⟨(sz.lift (by decide) (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))), (sz.lift (by decide) (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 1 [50, 62, 38] (by decide))), (sz.lift (by decide) (m.upC 55 1 [54, 53, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 55 1 [54, 51, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 1 [54, 51, 39] (by decide))), (sz.lift (by decide) (m.upC 55 1 [53, 51, 63] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 55 1 [53, 51, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 1 [51, 63, 39] (by decide))), (sz.lift (by decide) (m.sepC 56 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 1 [60, 48, 24] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 0 [61, 49, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [61, 49, 25] (by decide))), (sz.lift (by decide) (m.upC 57 0 [61, 41, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [49, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))), (sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 57 1 [61, 49, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [61, 49, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [61, 41, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [49, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))), (sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 0 [62, 50, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [50, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))), (sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [62, 50, 42] (by decide))), (sz.lift (by decide) (m.upC 58 1 [62, 50, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 1 [62, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 59 1 [58, 57, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 59 1 [58, 51, 43] (by decide))), (sz.lift (by decide) (m.upC 59 1 [57, 51, 43] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [61, 52] (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 44] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [61, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [62, 56] (by decide))), (sz.lift (by decide) (m.upC 60 0 [62, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 0 [56, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [52, 44] (by decide))), (sz.lift (by decide) (m.upC 60 0 [52, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [61, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [61, 44] (by decide))), (sz.lift (by decide) (m.upC 60 1 [62, 56] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 60 1 [56, 52] (by decide))), (sz.lift (by decide) (m.upC 60 1 [56, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [56, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [44, 28] (by decide))), (sz.lift (by decide) (m.sepC 61 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 29] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 53, 45] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 45, 29] (by decide))), ⟨(sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))), (sz.lift (by decide) (m.sepC 62 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 54, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 46] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 58, 30] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [60, 54, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 46, 30] (by decide))), (sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 63 1 [62, 59, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [61, 59, 31] (by decide))), (sz.lift (by decide) (m.bitC 1 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 1 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 2 0 0 (by decide))), (sz.lift (by decide) (m.bitC 2 0 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 3 0 0 (by decide))), (sz.lift (by decide) (m.bitC 5 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 6 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 6 0 2 (by decide))), (sz.lift (by decide) (m.bitC 9 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 10 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 0 1 (by decide))), (sz.lift (by decide) (m.bitC 11 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 11 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 3 (by decide))), (sz.lift (by decide) (m.bitC 12 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 13 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 0 2 (by decide))), (sz.lift (by decide) (m.bitC 14 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 20 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 0 2 (by decide))), (sz.lift (by decide) (m.bitC 22 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 24 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 0 0 (by decide))), (sz.lift (by decide) (m.bitC 26 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 30 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 4 (by decide))), (sz.lift (by decide) (m.bitC 36 0 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 37 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 0 0 (by decide))), (sz.lift (by decide) (m.bitC 38 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 40 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 0 2 (by decide))), (sz.lift (by decide) (m.bitC 42 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 42 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 46 0 2 (by decide))), (sz.lift (by decide) (m.bitC 47 0 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 49 0 1 (by decide))), (sz.lift (by decide) (m.bitC 50 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 51 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 0 2 (by decide))), (sz.lift (by decide) (m.bitC 54 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 54 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 54 0 2 (by decide))), (sz.lift (by decide) (m.bitC 58 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 60 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 0 1 (by decide))), (sz.lift (by decide) (m.bitC 61 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 62 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 0 (by decide))), (sz.lift (by decide) (m.bitC 0 1 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 0 1 2 (by decide))), (sz.lift (by decide) (m.bitC 0 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 1 0 (by decide))), (sz.lift (by decide) (m.bitC 7 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 10 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 1 1 (by decide))), (sz.lift (by decide) (m.bitC 11 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 11 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 0 (by decide))), (sz.lift (by decide) (m.bitC 12 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 12 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 3 (by decide))), (sz.lift (by decide) (m.bitC 12 1 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 13 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 1 1 (by decide))), (sz.lift (by decide) (m.bitC 13 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 14 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 1 1 (by decide))), (sz.lift (by decide) (m.bitC 14 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 14 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 1 2 (by decide))), (sz.lift (by decide) (m.bitC 17 1 3 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 19 1 3 (by decide))), (sz.lift (by decide) (m.bitC 20 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 20 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 1 2 (by decide))), (sz.lift (by decide) (m.bitC 20 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 21 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 1 4 (by decide))), (sz.lift (by decide) (m.bitC 22 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 22 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 1 4 (by decide))), (sz.lift (by decide) (m.bitC 24 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 25 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 1 4 (by decide))), (sz.lift (by decide) (m.bitC 26 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 26 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 29 1 0 (by decide))), (sz.lift (by decide) (m.bitC 29 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 30 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 30 1 1 (by decide))), (sz.lift (by decide) (m.bitC 31 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 33 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 34 1 0 (by decide))), (sz.lift (by decide) (m.bitC 34 1 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 35 1 0 (by decide))), (sz.lift (by decide) (m.bitC 35 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 1 2 (by decide))), (sz.lift (by decide) (m.bitC 36 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 37 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 1 2 (by decide))), (sz.lift (by decide) (m.bitC 37 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 37 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 1 1 (by decide))), (sz.lift (by decide) (m.bitC 38 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 38 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 1 4 (by decide))), (sz.lift (by decide) (m.bitC 40 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 41 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 1 3 (by decide))), (sz.lift (by decide) (m.bitC 41 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 42 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 1 2 (by decide))), (sz.lift (by decide) (m.bitC 42 1 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 45 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 1 1 (by decide))), (sz.lift (by decide) (m.bitC 48 1 4 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 50 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 51 1 0 (by decide))), (sz.lift (by decide) (m.bitC 51 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 53 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 1 3 (by decide))), (sz.lift (by decide) (m.bitC 57 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 57 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 58 1 0 (by decide))), (sz.lift (by decide) (m.bitC 58 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 59 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 1 (by decide))), (sz.lift (by decide) (m.bitC 60 1 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 60 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 1 0 (by decide))), (sz.lift (by decide) (m.bitC 61 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 61 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 1 3 (by decide))), (sz.lift (by decide) (m.bitC 61 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 62 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 1 1 (by decide))), (sz.lift (by decide) (m.bitC 62 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 8 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 19 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 21 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 25 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 28 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 42 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 56 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 16 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 19 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 21 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 22 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 25 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 26 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 28 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 37 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 41 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 42 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 55 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 25 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 42 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 21 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 26 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 19 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 22 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 28 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 32 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 52 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 28 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 32 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 52 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 28 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 37 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 52 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 55 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 37 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 52 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 41 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 44 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 55 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 41 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 32 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 37 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 41 0 42 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 41 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 41 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 41 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 42 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 42 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 42 0 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 42 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 44 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 44 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 44 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 52 1 55 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 52 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 52 1 59 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 55 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 55 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 56 1 59 0 (by decide)))⟩⟩, ⟨(sz.holeEC 11 (by decide)), ⟨(sz.holeEC 12 (by decide)), (sz.holeEC 13 (by decide))⟩⟩⟩, ⟨⟨(sz.holeEC 14 (by decide)), ⟨(sz.holeEC 17 (by decide)), (sz.holeEC 18 (by decide))⟩⟩, ⟨(sz.holeEC 20 (by decide)), ⟨(sz.scStep1C 11 (by decide)), (sz.scIncC 12 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(sz.scIncC 13 2 (by decide)), ⟨(sz.scIncC 14 3 (by decide)), (sz.scPropC 15 3 (by decide))⟩⟩, ⟨(sz.scPropC 16 3 (by decide)), ⟨(sz.scIncC 17 4 (by decide)), (sz.scPropC 18 4 (by decide))⟩⟩⟩, ⟨⟨(sz.scCapC 18 (by decide)), ⟨(sz.scPropC 19 4 (by decide)), (sz.scCapC 20 (by decide))⟩⟩, ⟨(sz.lift (by decide) (m.pinC 48 0 (by decide))), ⟨(sz.lift (by decide) (m.pinC 31 0 (by decide))), extraU1⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
end Packed32Bank.Shared0


namespace Packed32Bank.L0Data
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def s0 : Replay.Store :=
  C5SharedInput.rootMap (Replay.get Packed32Bank.Shared0.bank) (C5SharedInput.unpackIndex 32 0x3a701a7205390c9c049c804e61e380e39031c868e028e7011c0e1c830e408701073001c0fec83f640fb037b3c17b007b21dd906ec02ec8676609d801d90f6c83b601b670d6c056c80b6439b019b3026c0c6c8236401b03eb3e0f5807590dac82d600d643ab306ac02ac8656412b002b38796039640cb21a580a5980960716418b204580859e00581f9907cc81e606e64173301cc0ecc836640b3033338266006643d320e98069986a602a6405321c980c99f81260226401321f180f19038cc3630163203190e8c068ce05181919048c8046078660e1806190d0c8286008678706030640832081800190ff4c1fd00fd21be905f401f4e1de80de902f4867a027a601e81ee9077481ba06ba7c15d005d21ce906740274863a608e800e90fb483da01da70db405b480da43ad01ad302b40cb4825a402d03cd3c1cd00cd21a6905340134c38d018d2046904340034e1fa80fa903d486ea02ea603a81da906d4816a066a7f04d400d487aa41d500d521aa982aa00aa439520ca804a9c115001521f2907940394c3650165203290e940694f02940c94824a402503c520e29818a068a4145202281c29c18500852082900140fe4c1f900f921bc905e401e4f8772037240b9219c809c900e4c3d901d9206c90d640564e02c81cc9066481320632608c800c90fa483d201d2786d202d2406921d480d4902a4c3290129201490f240724e06481a4905248092071260c4804490424801207e27e0f8807890dc482e200e243b1306c402c4866241310031387a203a240d121a880a8980a207224191204880889e00881f09078481c206c24161301840e84834240a1032138242004243c120e08060986820282404121c080c09f02040404800243fe01fe207f186fc02fc407e21df00df1c0be033e209f100f80f78c1de00de21af105780178f0e780678813c431e011e300780fb883dc40ee036e382dc00dc43ae20d700571865c025c402e21e700e71fe06701a710538809c071c418e302380438801c43f601f6381ec06ec4176203b01db1836c016c4336209b001b1e1eb00eb1035886ac02ac405630e580658812c41160016387cc03cc40e621b300b3180cc074c41a6205301931f04980098878c41c600c621a31828c008c438620c300431c106000621fd107e803e8c37a017a203d10ee806e8f02e80ce88274403a03da20ed181b406b4415a202d01cd1c19a009a218d104680068c3ea01ea207510da805a8fc06a03aa20d5102a80ca88254601501e510728819406947052801288714418a008a30428002887e441f200f23c3720172203910ec806c8816461990099100c887a403a4703480d4882a4405203923064802488224401203e23e0f1007110d8882c400c443a230688028886444122002238784038440c221a100a11808407044182204100811e00101fe107f081f806f860be003e10ef08378017870cf004f0807843dc01dc303700d7082b8405c039c3f83380138431c208e000e10fb0c1ec00ec21b6105b001b0e1d600d6102b086580258601601e61073081980698782980098438c20c6004610430c00c03f420fa103d00dd0e0ba003a10ed083680168619a009a100d087a803a87c0d4035420aa101500e508328604a008a1005087c803c8703900d9082c8406403a43069002908648412400243c3c401c4206210d100510c044038420c2102100410e00201fc107e081f006f060bc003c10ee0837001707e19c009c100e087b003b040d830d60056080b043980198381300230401821f400f4181d006d04168203401d41e0d4005410ca08250005043c8307200320869041480048387100310408820840004187e003e040f021b800b81f01c00ec0836040b0033020981806007a041d0206801a81c150005021c8106400240c110001021f0107800380f0d80058080c043a001a0302800c808240402003c0383800180434020a000201870003004080208000001ff).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb95089cc2d943c7306170bd4458e6088a1a398242848e60b0a1c39879c850e6167218398d2c840e60cda1fd9823685f660c9a1bd9826684f661e9a1dd98c6c857660b2a19d982ae8476629b21ed98bb485b661f661ad9831d84b6616761cd985e182b8a29b30b6107bb463660a2610d9857587d661dd6175985f586d661f6613598339875661ee6155985dd865660a761159835d879660b26165985e1847a234b30401092cc2f4438b305130a2cc2d6c30b30f5b082cc136c3f330fb30bccc19cc37330b7309ccc2fcc3b3305cb0accc10ac3333041b08ccc2b6c3d3305f30b4cc3e2c35330fcb094cc2c6c3933053b0a4cc17ac313304bb084cc6ba43e3305950b8cc2e5436330f01098cc2e043a3306310a8cc2cc432330f5d088cc15743c33045d0b0cc2f9434330665090cc3d2438330ae30a0cc3e5430330511080cc2f0c3fd304190bf4c3d3437d30f9309f4c2da43bd305550af4c3da41fc119e987a685e8223d30ed3057147ba6099a16e987a685da235d304010974c2d6c39d304db0a74c3ecc31d30b730874c2ecc3ed305eb0f5445da617a21b69828984da60c161d6985dd871822ad3041502ca465a60a261169856d879a60bb6166987d9869a616e6126985ad871a61f7614698336861a608da106987a6872023f531dc9028945ea608021ba9830a84ea60aba1da987a0856a60bc619a985d9846a61f660b3a8f54c42a42d53061d0d54c2b74255305950e54c2e54295306150c54c2d941e8110a982b287ca617ba0b948b94c15943f911b2985e884ca60a261d29856d854a60bb6192987d9844a616e61e2985ad858a60a161a2987dd848a60cda1c298236850a6099a182987a68718220530673027547f260a2617c9879986f2617ba13c985ca8772615d615c982f58672617d611c987d987b2616e616c987b986b26177612c9826d873260d7614c983368632608da10c982f187d261e9a1de08ba4c2eec36930fbb09a4c3ecc3a930b730aa4c2d2c329305db08a4c18743c93043d0cc4459260b8604c88d24c2e9c249304670e24c3dec28930afb0c24c2b9c209304170bf847e261f4204688bc4c12c43713059309c4c2de43b1304050362456260d3a06688cc4c15240cd111898804819a23d1304010b44c1424351304010944c1824391305a905874522617261889858e842263e6204168f84c2c4c2e130ba70d84c3e9c261304670e84c3dec2a1304fb0c84c2bec221304470f04c2d1c2c1304170d04c44c424130b930e04c100c3f61140987bd8151a301305290234440262be21ff187ee818722fe30b130df8c184c27e304130ef8c188c348115f18334867c61f3a05a888f8c3eec20a11ef18a50850022de30b270d78c13ec16cd12f185c9873c61ffa0f028a78c528415cd18f187d9843c6177610508fb8c2c4c2ee306130db8c104c26e310210eb8c108c2ae304330cb8c119c22e30b930f38c2bec082d167185d9869c60ae6127187d9871c616e6147187d5861c61f7610b08838c11e40d891fb1858282c622f630b970dd8c2c64276306190ed8c2ff41e5115b182b6866c61dd211b185f487ac6173a06c88b58c2d2c356304cb0958c3ecc39630b730a58c2eec3163066b0858c41440d891f31857d8119a2e6305b90d98c12e4083d133185b0819ba3a630b610787454c616c206968c98c2d84083d1131827e878c609f20be88b18c2c4c34630ba70918c119c386319c10a18c3dec30630afb0818c2b9c3fa304170be8c104c37a3061309e8c158c33011dd187ee85d422ba305670ce8c3d9c23a30f7b0f68c2bec2da30fe70d68c179c3c4112d18791873461ea214d183098634615b210d1877387d4609f605c68ba8c3b740c391b51828984d4616a61d5182a982ba22aa31e5102b34654617a2115189288144a3ca30f7b07934594608021a5182d2814d224a3054d0e28c2d343a211451834186146210204828828c144c3f2305330bc8c2ccc0b251b91828984e461dda1d9182f68164a2b230bd10cc8c3b4423230ad10f48c11c42d230f71025846a4617a212918289872460a5a14918316862460962109185668164a3e230f3d0b88c14f416391b1182c984c4617a606c48e88c12c42a2305930c88c3c2c22230af3033d478460a0e16118583868461ef6121182fd870461fce141185f387882302305130808c3ce43fc313a10bf0c18f437c305e309f0c114c3bc30ed302c94578631c219e1823083c5223c305670f70c3d9c2dc30f7b0d70c2bec25c30ba70e70c3f9c29c305e70ae04638617a210e1828987d8615d6176182f586d861f66136185b9875860c16156185dd8658609b611618c30879860cda1661823686986169a126182a6871860962146185968164a30c30bd10830c17c43f430bf1025845e860c5a05928dd0c3ecc177513a1879c876860c7a15a1858a8668617c611a185f587a861ee606ba8b50c1a6c3543067307ad44a860ada1ca18d9082c4a29430f7b07f3462860ada10a1830987c8608261721829184902364306130990c104c3a4305630a90c2d8c32430b930890c3f0c16391e2182b68588616261a2183098488608261c218211850860a461821894082e4a2043056d0fe0c184c2f8304130de0c148c270113c183628770617f204b08ae0c7104162519c1858984706174e1ec1823385b061ef61ac1857d84b060ace1cc1857385306082e18c18281843060c261f41820985d06084618408da0c2c4c268305670ea0c3d9c2a830f7b0ca0c2bec22830ba70f20c3f9c2c8305e70ec0469060ac60b928920c2d8c16391c4182098510620821841821982e4a2083056d0fc0c184c2f0304130dc0c3f0c270304dd058e476060c26158188c08660609a60b9288c0c15b43d0306130b40c104c3503059d0940c198c16391c8187e68164a290306730c40c1a6c0d69108182b687c061626170182be86c061efa1a008980c3ff43a030f7d05c9454060ada190183418440609061e0185be8580617fa0b1c8d00c2c7424030efd05c94700616e6050a8a00c2c4c300304b30800c1acc1725) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb4b08aec2cec3cbb04690b2ec178c34bb0b5d08ca449760a261c5d85d9851760c16185d878d8417615b61f9d85dd85e762fda1b9d8ace84e7617c61d9d8d36852e22b3b04010ccec3cec233b04bb0f4ec1aec2d3b06730d4ec2dcc253b0f730e4ec1a6c293b04db0c4ec2b2c213b0beb0f8ec3eb42e3b06690d8ec11a4263b161d0e8ec3d042a3b05290c8ec3e84223b061d0f0ec1a740d29161d8200868760a26121d8590870760942141d835a860761f6a101d829a87fb616861c808bf6c100437db0bd109f6c144c3bdb0b4d0af6c153433db04b108f6c164c3ddb04050b76c69b435db0f3b0976c12ec39db06bb0a76c19cc31db0b730876c3dcc3edb04ab0bb6c19ac36db0acb09b6c1b143adb06690ab6c11a432db0b7908b6c15243cdb06490b36c75140c391a6d82f1849b60d4611948e36c144c28db0f2f0c36c7a2420db0b4b0fd6c3d2c2f5b04cb0dd6c2b2c275b0fb30ed6c19cc2b5b0b730cd6c3dcc235b0bbb0f56c12ac2d5b066b0d56c136c255b06bb0e56c178c295b0be30c56c2d0c215b05c309ba47cb60802172d88a686cb62cea132d82f6874b623ca152d8334864b608d2112d85ae878b60a52162d832e868b60bc6122d859d870b61e76142d825d860b61f66102d833987f3616e617cd85d986f360c1613cd878d87736177615cd834d8673609b611cd87a087b36164216cd825086b363e9a12cd87d6873360d6a14cd87da863360a6a10cd85a187a123e9b0bd10ba6c2d34369b054d09a6c4fe43a9b04b10aa6c6e44329b040509c24453608021e4d85e8859360a261a4d8252849360b4a1c4d831f851360d02184d827684136321a1f8d859d85e361e761b8d825d84e360d761d8d87d9856360ce6198d85b9846361ee61e8d830585a3617761a8d87c584a360d361c8d8335852361596188d83348423609921f0d82e185c36176a1b0d825a84c3608e21d0d85ac854360a9a1e148c86c144c221b05e30f06c2f8c2c1b0b430d06c170c241b1ef50e06c1324281b06690c06c2d2c201b0f4b0ffac132c2feb0fb30dfac19cc27eb0b730efac2eec2beb04ab0cfac19ac23eb04db09ba47bd60a2616f585c586bd61f1612f58225873d61f6614f58339863d616e610f585dd87dd608d6177587ad86dd60d56137582c9875d60ba615758769865d60d8a117587d6879d6169a0b788b3ac100434eb12b5093ac465438eb0b3b0a3ac1aec30eb0fb3083ac3dcc3f6b0bb30bdac2b6c376b0acb09dac2fac3b6b061d0adac19a4336b046908dac1a743d6b0b490b5ac1a54356b0fa107a044ad608021cb585e8852d60a2618b582c1842d61f061f35822185cd61eda1b358ffc84cd6378a1d35859d854d61e761935825d844d60d761e358334858d608d21a3587d9848d60ce61c3585b9850d61ee6183585d9840d60c161fd5834585f561f161bd5859584f560d361dd583358575609b619d585f58475638aa1ed585a685b5609621ad5886a84b561e821cd58daa853561f4218d582568165221ab04010faac2c842eab04a105da46d56080213558264875561e8215558350865561f42115582d0879560d2a16558578869561e6a1255878283d6238ab04010a2ac2f4430ab0fad082ac16d43f2b04b50bcac3c84372b04c909cac19443b2b0b590acac12c4332b04f103624465617a21e95828985a5617c61a958d0a84a5609861c9585a1852560b86189585a6842560c3a1f15856d85c560bb61b1587d984c5616e61d158795854561f5619158285844561f7617888f0ac12c42c2b1d8902c9468560a26121582f18705617c6141582618605616861015830e87f9615b617e582ed86f961f6613e585b98779616b615e587dd867963bc20fac88f2c2b2c3dcb10e50b72c3dcc35cb0b430972c1aec17c51ce5823485396298a18e585ae856a221cb05130fb2c2d2c2ecb0acb0db2c3ecc26cb0f730eb2c2eec2acb06bb0cb2c164c22cb06a302f1479961fca05948b32c193434cb05d503364499608021c6585e8851960a2618658de2841960cd21fa5823485e961f121ba58fe284e961f661da587d58569616b619a5859d846963ff21ea582f185a9617c61aa5830e84a9616861ca5876d852960bb618a585ed842960ce61f2585b985c9615e61b2582c584c960a161d2587dd8549609e6192582c9844961e821e2582e9858961da61a2582d0848960d421c258362850961f5a18258578840960ae204b08fe2c2b6c2f8b0bb7030e46f16169613c58565877161f6615c587b98671615b611c5835d87b163ff2061c8b62c130c358b04490962c2f8c398b10850334453162e8a04008c62c2f6c218b0f410fa2c2bcc09e51745833486d1608d2134587c4875160a520f408aa2c15740d29194587d98451616e61e45856d8591609961a45825d849160c3a1c4582348511616ba05e28c22c3eb4208b061d0fc2c56e416b5178587a086e1633520be289c2c144c3b0b0bbb0ac2c2dec330b0fd302c94461616e605728f42c3f343721168582b686a161626128587fe872160bfa14888a42c15841e81188585f1842163d420aca8f82c3c442e0b04e70d82c17ec0c0d130587e887416176211048a82c18d4320b061105aa444160c021e0587e8858161dc21a0585f0848161f621c0587db8501617d218058a0084016294204468ffcc144c2ff305830dfcc2e0c1dc513f985a6877e60a9a17688afcc1594172919f98b7c847e60b2a1ef98cbc82e522df30aeb0d7cc17ac25f30fb30e7cc2dcc29f3060b0c7cc136c24f110f985d387de608ce177987bd86de615f6137982b3875e6082e15798a0083c0a32f3040108bcc3b443cf30ad10b3cc3c8434f30ba107a0449e62572066c8e3cc100428f305d50954461e617f61079820387ee61ef617b9877d86ee61fce13b98293876e628020b248adcc3ecc15b519b9876a846e617ca05948f5cc3b940d2916b9858986ae6280212f0895cc564408d91cb98351852e6168605928c5cc15b421730b130f9cc16f42e730bbd058146ce616c204ee899cc58e43a731fa90a9cc16543273) (ReplayFast.packedGroup 6 0x161b8286876ca34370401090dc3ce43837063d0a0dc2e54303704a103344406e37561feb8a3985fae25d61beb8af584fae0c161deb8f75848aa2bd7106b0cf5c75ac23d70bbb0f75c2d942dd70fb30d75c2bac172912eb85ad873ae09b614eb87d9863ae16e610eb85d987dae0bd6176b8e3c86dae172a136b82b2818723ad704010ab5c41ac32d70bbb08b5c3eec3cd70fb30b35c2dcc34d70b4b0935c15ac38d70aeb0a35c15cc30d711ab07a0441ae17a21fab828985eae20a212288dd5c176c27571b290ed5c2dcc23e115ab85e8866ae34c2051288d5c10043d570bd10b55c144c35570b950955c1654395706150a55c3e84315704690855c2ea43e5705450b95c1a743657046d0995c19b43a57061d0a95c176c32571b290895c2dcc3c570ee50b15c3eec34c11a2b8596812c2245704010e15c182c2857050b0c15c3ecc20570b730fe5c2d2c2f970aeb0de5c15cc279705db0ee5c3d042b9714730ce5c2e54239705950f65c18542d970fa10a7946b2e080212cb88458732e301614cb8e258632e369610cb8fc587d2e0c16174b8aa58142a3697040109a5c2eec3a970fbb0aa5c3ecc32970b7308a5c2bac3c9705730b25c176c34970f410925c51cc3cc91c4b8ac58512e3f16184b85dd8412e23160fba8fc5c41442f17066d0dc5c414427171a9102364762e28e616728ac5c182c3317050b08c5c3ecc3d170b730b45c2bac351705db0945c51cc39170b950a45c66e431170ae5030e4422e08021f0b85ad85c2e09b61b0b87d984c2e16e61d0b85d98542e15b6190b82f58442e28e61e0b85ca8582e0b2a1a0b8cdc8482e1fca1c0b830e8502e15ca0f408c05c2f44201705130ff9c12342fe7068d05d646fce094213f385b9877ce0bd60b948af9c3d64099119f385e8847ce0a261ef3824685bce0d1a1af3823f84bce175a1cf38fc2851ca29e7061d0c79c1a74175110f3858687dce2da6177389d986dce090613738e39851423ae70b4b0ab9c2bac32e7066908b9c1a7417291e738a3982e522ce719b9030e469ce0c9a04b48939c17742ad11c738a7887dc228e7043d0c39c17740c391073824187ece23a606828bd9c120c37671301034144ece2a660b128ed9c62cc2b6706830cd9c159c23670f670f59c47842d670f7b0d59c2bec256710f90e59c3f9c296705e70be9462ce368210b382be87cce1efa17338b428120a36670fcf0999c3cbc3a6716b10f44454ce174e19338233844ce1ef61e33857d858ce0ace1a338573848ce082e1c338241850ce0d0618338309840ce08261fd38269861022fa7056d0de9c2c4c27a706130ee9c104c2ba70b230ce9c188c304111d387be87b4e0afa16848b69c6d0435a715d10969c478421f11cd382898534e08d618d3879d8434e3b4606c48fa9c11240cd11753828986d4e08a6135382a1861123aa705130aa9c2d2c32a70acb08a9c3ecc3ca70f730b29c2b6c34a70bbb0929c1aec38a705930a29c2f8c30a705e30829c150c3f270fa3030e45e4e0cd21b93822484e4e08021d9383348564e08d2199387c48464e1f921e9385e48544a2d2705730d49c132c252705db0e49c19a4292704490c894624e08021093833487c4e08d2171387c486c4e0892131383148744e085215138c6281872322714c5030e4444e08021e1382898584e1ffe1a138a618484e2d8a1c138f618504e30c6181383048404e16121fe3828b85f8e09021be38f4484f8e16961de387a58578e099619e385658478e1f661ee3833985b8e16e61ae387b984b8e17761ce382f98538e1f9618e3821d8438e0cd61f63826d85d8e0d761b6382f184d8e17c61d6385a18558e0b26196382e98458e1da61e6383628598e1f5a1a63833c8498e0c9a1c63833e8518e082204e88c31c185c2745106382ed87e8e16e60fba8bd1c2d6c37471945026d44e8e09ae15a28ed1c174c0bc515a38e518668e23ca11a387b0873923d4705130b51c164c354706050951c15e40d891ca382008528e17a218a382898428e378a1f23830e85c8e08d21b23856d84c8e1db61d2382ed8548e1f66192383398448e16e61e23859d8588e0a961a2383158488e1f761c2382f18508e17c6182385a18408e0b261fc382e985f0e15a61bc385d184f0e24ca1dc382708570e15c219c382c08470e1fd20b288f61c3fb42d87041d0d61c16dc2587040f0e61c17b424c914c38e368630e2e8610c382db87d0e081e1f2c8ba1c100436870bd109a1c144c3a871a030aa1c15043287049108a1c16443c870b910b21c3c043487175d0921c2cec38870f3b0a21c1aec30870fb30821c19cc3f070f730bc1c2b6c37070bbb09c1c2dec3b070f8b0ac1c2cac3307069b08c1c2b2c3d070beb0b41c19a4350704690941c7d7439070bb50a41c16d43107069d0841c15343e07061d0b81c1324360705930981c3d743a070b5d0a81c197432070f590881c16543c070f050b01c12b41fa51a0382008480e17a21c0382898500e26ba180382208400e16021ffd82c085ff60a621bfd879884ff62eba1dfd859d857f61e7619fd825d847f60d761efd82dd85bf61f661afd833984bf616e61cfd87b9853f615e618fd8325843f60a561f7d82d585df61e361b7d856d84df617761d7d85bd855f61fe6197d87c5845f616561e7d8255859f60d361a7d8335849f609b61c7d8565851f617d6187d8205841f60cd21fbd823485ef63eba1bbd8f1e84ef60a9a1dbd82c9856f6367a19bd85b6846f61eba1ebd85ae85af60c521abd832e84af609921cbd822c852f631aa18bd87e9842f61e0a1f3d87ac85cf61e6a06948d9ec1874267b05490e9ec2de42a7b06c50c9ec3fe4227b05f90594478f61f5a163d8dee868f60c3a123d82a4870f60d3a143d87da860f6096a103d82a887f760a6a17dd85ba82b4237bb051309eec2db43bbb06290aeec3f2433bb04c908eec53743dbb0bd30b6ec3f3435bb06c5096ec594439bb0b5902da453760a2618dd82c9843760c0a10708faec130c2c91175d85f186d760986190c89aec45343abb125d0aaec3ecc32bb))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x156f8765865be3012061c88b7c51bc3cdf0f390b37c3dfc34df0b3f0937c143c38df05af080d451be0802186f8ad7841be094a1faf835285ebe09be1baf859f84ebe1e2a1daf831e87ea22b5f1eaf0cd7c3bdc235f0acf0a4d47abe080216af885786abe295e12af82bb872be0902198e8a57c406c315f112f0287442be15da1f2f8b9485cbe0a1e101a8d97c185c3b1d132f8b32874be0c9a152f8332864be29020f5a8897c144c3c5f063d0b17c5e8c345f066d0917c11b4385f0f4d0a17c4ce4305f061d0817c2b6c3f9f05db0be7c3ecc379f0b7309e7c2cec3b9f0fbb0ae7c77840bc519cf85ca8473e0b2a1ecf877285b3e0ad61acf85b584b3e1f661ccf83398533e15b618cf87a58433e0c3a1f4f87ae811a22e9f124f0da7c2dcc269f04db0ea7c19b42a9f144f0ca7c2f8c229f06bb0f27c3dcc2c9f0acb0d27c2fac32e5124f82658713e0bd619728a27c144c309f0f1d0827c114c3f1f0b950bc7c3b34371f0eeb09c7c19cc1f351d8f826b8563e1e2e120e8cc7c16bc231f0f330f47c3ce42d1f063d0d47c444c251f1e890e47c2d2c291f0f4b0c47c132c211f0ecb0f87c3ecc2e1f06730d87c2dcc261f0af30e87c182c2a1f0bbb0c87c2dac221f04db0f07c3fac2c1f106b0d07c3b941729120f87db8703e176e1d768a07c4bdc301f04010807c18f43fef0be30bfbc6f1437ef0b3b09fbc1aec3bef0fb30afbc3dcc33ef0bb308fbc2fac3def1a1b07a045bde2cca1af78b5086c6a25ef04010e7bc18f429ef0be30c7bc6f1421ef04690fbbc1aec2eef0fa10dbbc3dcc26ef0beb02ca475de086a1577859b865de359611778a4d879de0c6e167782ab869de2bf6127789f3871de0872147782a2861de0b0a1077829c87ede1f3217b787e886ede162613b78ecb876de31c215b78a2b866de296e11b78c9b87ade2cae16b782c686ade1f1a12b7825f872de2f0e061e8a5bc1004316f0501085bc13943e6f0b950b9bc3c54366f05dd099bc51cc3a6f05150a9bc40a41db519378200844de24561e378bab858de1e821a378deb848de1f661c37856d850de28e6183782ca840de172a1fd7830a85f5e1eca061c8debc3ffc27af0ef30eebc2d2c2baf0bcb0cebc15ac23af0b5b0f6bc3f6c2daf066d0d6bc46ac25af054d0e6bc2d3429af043d0c6bc1aa421af067d0fabc104415d1175785d986d5e0ae6135787d98755e16e6155785ad8655e1f76115783368795e2b56046c8b2bc3cdc34af0ed7092bc2f5c38af161b07cb4515e3d2e185789398415e24561f97890b85e5e28e61b97830e84e5e1eca0b948ecbc14dc2b2f0f370ccbc175c232f10f3076b47a5e3e2e1697830586a5e0a16129787d98725e16e6149785758625e0bb610978a398585a3e2f12170b8bc51cc362f1617098bc2bac3a2f05eb0a8bc3ecc322f0b73088bc2eec3c2f04db0bf34585e24e61a178c4582e52242f0adb0e0bc176c282f0fb30c0bc2dcc202f0b5b0ff3c3eec2fcf066d0df3c7c9c08d913e782008779e1fa215e785898679e1ffe11e7882d87b9e300e16e78e9386b9e0a0212e78eed8739e1f6614e785a58639e179610e7857587d9e1736176787ed86d9e34761367876d8759e0bb6156783398659e16e6116782758799e0a16166787dd8699e20a2126783368719e08da146782268619e2b56106787cc87e9e3e4e17a78a4386e9e1f1a13a7825f8769e218e15a78bc38669e2be211a7833487a9e0c3e16a7828a86a9e087a12a7878a8729e0a4214a78da88629e0cfa10a78c4383b323e4f0bd10b93c144c364f0fcd0993c10b431211d2782008549e2456192787a08449e3b0e1e27821e8589e28e61a27856d8489e0bb61c2787d98509e16e6182785a58409e0ad61fc7857585f1e1f761bc7882884f1e0cda1dc782368571e089a19c782e68471e2b561ec7877285b1e1e2a1ac782f284b1e1f421cc782d48531e1f3218c78b838431e1fa21f47858985d1e171a1b4787c684d1e097e1d4785df8551e0b72194785868451e2f0e1e47830f8591e17121a47878f8491e1e461c4787a88511e0c261847823a8411e1dce1f87827d81a9a2f0f0afd0dc3c1a0c270f16f10a824761e3a36158785b98661e1f761187882887a1e0cda1687823686a1e2b56128787cc8721e0a6e1487879b86c1a310f0bd10843c19c43e0f0571057445c1e3a0e1b0782eb84c1e26360ed68e83c15b42a0f0b130c83c2ef4220f0fbd0f03c62e42c0f1551026a4681e3bb6120787d98701e1696140785758686a300f0bb30803c13cc3ff70fb30bfdc2bcc37f70b4b09fdc2bac3bf70bdb0d1d457ee23f619fb879c819da23f704010f7dc416c2df7103b0d7dc48ac25f710bb0e7dc3ecc29f70bb30c7dc2b6c21f70bbb0fbdc3d042ef714730dbdc414426f7066d0ebdc11b42af713f90cbdc19dc22f71fbb0f3dc2e542cf70beb0d3dc3fac24f70f730e3dc2bcc28f706bb0c3dc3b2c20f71f890c0847eee080217bb8f5d86eee0b2a13bb830a876ee1f4215bb830e866ee08d211bb878e862123d770eeb0b5dc3fac35770673095dc2bcc39770b6b0a5dc3b2c317715890772442ee08021f3b85a585cee0ad61b3b857584cee34761d3b85ed854ee15e6193b8279844ee1e821e3b88d5858ee0c7a06768d1dc51cc24771d730e1dc11a4287705950c1dc3d740c39103b8eed87f6e1f6617db85a586f6e15d613db8d0d819da3bb704010aedc2f4433b7051308edc182c3db70adb0b6dc2eec35b71473096dc414439b7066d0a6dc11b431b71d5b086dc12c43eb70acd0badc15c436b7059309adc2f4c24b51d5b82008556e17a2195b82898456e08621e5b82788596e2ed21a5b85a98496e0d8a1c5b8b588516e0cd6185b8df9819a220b704010fcdc2d6c2f3704db0dcdc3ecc27370b730ecdc2ecc2b370adb0ccdc132c233705eb0f4dc51cc2d370b950d4dc746c253706690e4dc12841e81149b880d8626e33e6109b8c0587c6e16b6171b8adc84baa363706650d3944c6e0b7210f28e8dc10042a3704cb0c8dc17ac223704690f0dc3e840b29) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x37909728c18046ca3056d1328c3ffc74a30f091528c122464a306891128c2cbc78a30b4f1628c123c68a3068f1228c184470a30b111428c2bf460a306031028c17a47f23051917c8c5024088d3791879b89e460c023b9187e88ae461ffe339182f088e4617c23d91835b8b6461dae359185cb896460b2e399183018a64615fa31919548886461e063e919d308ba460ace369185e289a461ef63a9182a382c625523042509824ca461f8a229182128f2460c4a2c9182928d24630f20f109248cfd8471230ef11448c191461230f371048c2cdc7e230fff1788c155c6e2305371388cad84762306011588c3f4466230fff1188c3d847a230ee11688c17846a230be11288c185c72230f171488c195c622304d71088c18dc7c2306b71708c2edc6c230fb71308c3b5c742318611508c3c446423050b1108c2fec78230ffb1608c181c68230b731208c3dec702304fb1408c17ec602320a11008c3f9c7fc3064717f0c139c6fc3059713f0c44c477c30afd0b5c4af86080233e1820488f86162e3de185bb8b786171e35e18327897860b9e39e182178a786095e21e098f0c2d740c3921e18c308fb860c162ee182858db86161626e187d98eb8616e62ae187b98cb86169622e185758f3860ae62ce182ed8d38628e624e183348e38608d228e19b508c3860c3a20e19e60875127ec3216117b0c3ce46ec3049713b0cf58476c30fff15b0c3e640d6d336185e888d864ac205129eb0c3ffc5ac306b71ab0c2b5c52c1256187e68e586085a1d1094b0cca8462c305b3033b4858609ae3e61859b8b9860cae3661830b889824cc317a30f3f4e98615fa2a6183088c9863e0a0f029130cd28478c306851630c3e1468c306371230c6ccc70c30bb71430c414460c316b11030c59c47f430bbb17d0c3eec6f43047b13d0c3ecc77430b7315d0c3dcc67430b8b11d0c2bac7b4305db16d0c51cc6b43066912d0c11a473430f6114d0c5a4c634322a110d0cda847d43061d1750cf304099136a188da810024d4306011d50c170455430bc11950cdf040ced22a182008f2862e922ca1832487512694304971c50492867d020bae9c50c2b5c51430fff1850cec840d6d20a182ed8fc8628e616929790c2c946e430ad91390c2f640ab13b2187b08cc8256432f010fa94cc860c6e23219ba08f4860b662d2187cc8df026a430bd11290c2b6c724305db1490c3ecc62430b731090c2d6c7c43050b1710c68ac1f59362185e88988615b63a2182ed8a8861f66322185b9888861f563c21828584f0258430b731a10c176c28e52421877c8e0860b92282183628c0862d62202182348ff061f562fc18adc851ca6f83060113e0c3f4477830ee115e0c178467830bb111e0c3ec47b830f3716e0c3edc6b830ed712e0ca70473830ff107884a7060c0e31c19b60887060bf63ec1829e8bb0609ce10729b60c2fec4d8306071d60c3dec558305fb1960c2e9c458304e710604f30608022cc185658d30617d624c182348e3060cd228c187ae8c306094206949060c15b47e83107317a0c3cf416393741820089d060a263b419ec08ad060a123341879788d0609023d4187c08b50615da354185f6895063512394182d78a5061696314187a58850609963e4185658b9061d963641831e8990622263a4187d98a9060ce6324185b9889061ee63c4185798b1061ed6344185dd8910616d63841826d8a1060d76304187f5881061dca3f8185f18be060bc63781834a89e060a2a3b8182d18ae061eea338182c988e0608a60fac9ec0c2edc5b033e81033b4d60617a2258182898e6060b26298187668c6060ba6218182b881b127d0304011740c18f46d0311131340c900475032c011540cbc04650306691140c11a47903049d1640c2d2469030be31240c2cec710306bb1440c3ecc61030f731040c2ecc7e030beb0b5a4bc0617a23701828989c0616963b0187a58ac0609963301856588c061f663d0183398b40616e6350187b9894061776390187cd8a4060cd63101826d884060d763e0185f18b8060bc6360182a1898060b263a0187698a8060ba6320187d6888060d8a3c0182b883b325803069d1a00c3c74258924018bd18e0063cfe280182348c0062efe20018eff87ffe0a5217ff8cef86ffe0c3a13ff8adc815aa3bff04010affc52fc33ff0f4108ffc2ecc3dff04f30b7fc3ecc35ff0af3097fc15ac39ff0b3b0a7fc2f6c31ff0ee5087fc178c3eff1545030e45dfe15d61b7f85f584dfe1f661d7f87b9855fe15b6197f835d845fe288a061c8f3fc2f442cff05130d3fc2d2c24ff04cb0e3fc2b2c28ff1bc50c3fc3ecc20ff0b730fdfc3dcc2f7f10e50ddfc196c277f066b0edfc1aec2b7f0f130cdfc2f8c237f1d530f5fc194c2d7f04530d5fc1b14257f0fad0e5fc13c41e5914bf8e9f862fe0cd210bf856587cfe378a173f87b986cfe16ba133f835d8178a3a7f04010a9fc1924327f04a1089fc1a543c7f0f5d0b1fc1874347f0adb091fc3b6c387f0fb30a1fc19cc307f063b081fc2cec3fbf04eb0befc2f8c37bf05e309efc14543bbf0bc30aefc3dd42ea519df82008477e0a021edf87d087ae22dbf05130d6fc6cbc25bf06330e6fc16cc29bf115f0c6fc3fb421bf041d0fafc160c2ebf04930dafc103c26bf0f6d0eafc17b42abf0bff0cafc3ce4281d115f859b8797e22de165f8cfd8697e09ae125f882f8717e1dee145f85678617e20b6180a882fc10043f3f1d9f0bcfc15dc373f048109cfc2bb4331d1d9f82008567e17a2199f8c038467e3c3e1e9f878085a7e0c621a9f828784a7e0c7a1c9f88898527e2e9e189f8ce78427e15d61f1f85f585c7e1fd61b1f87d984c7e1ee61d1f85798547e15b6191f835d8447e1d9612448f0fc2f442c3f05130d0fc416c243f066d0e0fc11b4283f06770c0fc18f4203f11130ff7c6bbc2fdf1d730df7c493c27df174f0ef7c3ecc2bdf0b730cf7c15c423df0acd0f77c2eec2ddf066b0d8846bbe080212ef831e873be222614ef8d03863be339e10ef87a087dbe15d6176f87f586dbe1f66136f8579875be15b6) (ReplayFast.packedGroup 6 0xb97124cc10d4713329f107884a2661ffe309987cc882660b3205ee9f8cc18045e330fd11b8cc3b844e3305e11d8cced8473812b1987ff8cc66165e231982d982eba7a330601168cc3f446a330f91128cc11447233060f148cc2bdc62330ff1108cccfa40ba13e1987a68b8661f2604549b0cc144c4c3305a31d0cc3e8c54330593190cc150c0c39221998688144a78330513160cc19b4683313e10236490661daa381982ea8a06608c22018980cc11845d5120199ca88ffa61dde25d097f4c3d446fd30f2313f4c3f8c77d30ad915f4c3d8c0ab133e9828388fa664523de987bd8b7a6174e39089af4c10044bd306851cf4c3e1453d3105118f4c5ac443d316711f74c2eec5dd30fbb1b74c11ec4dd30fb31d74c2dcc55d30f731974c2e2c45d30aeb1e74c176c59d320a11a74c9bc449d314731c74c19a451d304691874ca68441d306ad1fb4ceda45ed304a11bb4c2d244ed3183b024a4eda608022b6987a08cda60992236987d08f5a60d3a049496b4c18d40a9d356987d9895a616e63969826d8e1a252d30adb18b4c176c42d30fb31f34c2dcc5cd30b5b1b34c142c4cd30fbb0fc54e9a637562a6995948c9a625d6226983368f1a608da2c698f748d1a61f662469857585daa70d30ed51d544a1a61daa39509834c144c40d30bb31fd4c15cc5f5304f31bd4c3ecc4f530b731dd4c2bcc57530b3b19d4c3eec47530bdb1ed4c77445b530be31ad4c178c4b5304c31cd4c2d0c56a129a982618187263531a4910d4cd8a47d530f231b944baa61e7239289b54c2e1c4d5330a907c34eaa60c162aa985dd87e2a6553050b1154c136c3fcd3ca983368b2a608da34a983168a2a2495305731c54c70042ead28a982968654261530f7b1054c2bec7e530fe71794c3d9c73a13729877389ca63ea20ed89d94c71e40c392b2985d98cca60ae6232987d98f4a616e62d2985ad8d4a60a16252987dd841aa72531dd11494c462462533cf11094c178c7c5304691714c127463c1362982b6898a60c263a2982098a8a6164612409914c141c44530b071e14c3dec585305fb1a14c2e9c48530fe71c14c2f9c2541282983008c0a61fa2202985fa8ff260bea2fc987708df260bc227c985f08ef261e2e2bc9826b8cf260c6e23c982608f7260d822dc982eb8d72617ae25c990448e7262a6229c982548c7264a9221c99c848fb26174e2ec987d38db2608ce26c983338eb261ef62ac9827d8cb2615f622c9877d8f3260a0e2cc987838d326088e24c983638e326084e28c985738c3260b0e20c985a38fd261f8e2f49820b8dd26098e274995a48ed261fe2298895a4c2be4669305c511a4c2f147a932a0916a4ce0246a93340919c4495262c6239498c508a5263c2231498573885261dce3e4982f38b9261ef63649827d8992615f63a4983438a9260a8e324987a388926178e3c4982438b1260c8e34498313891261fe2384994c48a12615f2304982e2881266f123f8987cb8be260a7233889bc4c3d444f1312d11dc4c1744571305d902ac4ce261f2e23898ad88f6260b2e2d8990508d6261f72258985b98e6260cd6187094c4c2c9463130bb910c4c9a247d1304571744c18e46d133c890bd849a261ec63a8982688aa261fb2328982e888a2609b206589e44c3be4591324211a44c1724491316b11c44c4144511304691844cb0841f7520898a988fc2609322f09834c8dc26172e270982cb8ec263e122b099c848cc263142230985738f42652122d0987bd8d426160a250982018ea4272131f1102b64a426162631098573884261dce3e0987bd8b82609f6360987f3898260c8e3a09889882e4a54130b131904c141444130f631e04c2e4c5813042307f14d0260c722409829c8147a70130f231404c3d4460132f2107f1480260a7226f09ff8cdfc45fe310511af84dfc616b627f1826d8efc61f662bf185b98cfc615b623f182f58f7c628e62df18afc8762a6be3051312f8c19b473e319e902364a7c617f631f18303887c61ef63ef182fd8bbc6174e36f18273854024de304011d78c51cc55e31e491978c19a445e31e6d02344f3c60bb62cf1825d8d3c63ba20be29278c1754293538f182bc8a3c608fa0f529878c85c441e337711fb8c118457c12f718330852126ee3040113b8c18f476e324a115b8c198466e3056111b8cb5c47ae32a7107a04b5c61f32357194b8895c608c2397193e88cec252e32e5118b8c11845a612171878c8f9c60d322e71824c8b9426ce305131338c2b6c74e30bbb15a84a9c60a26327185d9889c60ae63c7187d98b1c616e6347187d5891c61736387185ad8a1c61676307187dd881c617c63fb182f18bec60a8637b1826189ec60b263bb19ac08aec61da60fac99d8c1004476305131ed8c5d0c5b6337311ad8c5e8c4b631e7f1cd8c19a45363046918d8c3f2443630bc91f58c18745d630adb1b58c2f6c4d630fb31d58c2bcc5563048b1958c18ec45630b3b1e58c13cc59630be31a58c3d04496306491c58c2c84516306211858c2f0c416306531f98c114c5e630b711b104dcc60802273197808ecc60cd22b3182348ccc6093a233185a48f4c6179217849698c2f446a6305131298c5a4c726317a31498c79fc626318931098c568c7c630b731718c73946c630bab1318c19ac7463045b1518c3eec6463061d1118c834478630adb1618c3b6c686306c51218c3ecc706306731418c2cec60631cd31018c2f8c7fa3059317e8c7a8c6fa304f10ba949f462d263bd185b98af460a1633d18c3088f465ba23dd1933085e4a5ba30fdd1ae8c5b14564125d189988a74273a317b305894a7460c0231d187e8887461dc23ed182f08bb461f6e36d1876b89b460d2e3ad199488ab46738232d185fd88b460c0e3cd187bd8b3460bf634d185d3893461fce38d182738a3465aa214509868c3d0c76a120d182898fd460af22f51833c8dd460b26275187668d48276a306c315a8c164c66a306a3030e48d4617ba3d51856e818725aa3056d1aa8c2cf44aa304bd058e4e5460952295192488c5461e322151834c8f9460932)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x25e5824f8e7961ef629e582688c7960b4e0af490f2c178c7dcb0be31772c88646dcb06431372c2c7c75cb0f51033a4ab96168636709972c144c45cb050b1e72c3c2c59cb0b731a72c2bcc49cb33a51c72cf3c451cb2e451872c19ec397120e58254874c27ecb060b17b2c142c6ecb0fb313b2c2dcc76cb0b3b15b2c176c66cb235111b2c178c7acb361905f14b596095224a49ab2c3fd44acb05d51cb2c118452cb2e6518b2c618442cb3a691f32c6ca446a12e6583058d9960a16266587d98e99616e62a6585758c9960ae6226582ed8f19621522c6591a88eca268cb0b3b1232cd5a409753865879f8a1961fea3fa49832c9ee40ced2065986c8fa027f4b306917d2c816459b137a59dd289e96086a23a49dd2c1514574b0f451e524ce960bb6214491d2c3d547b4b24a516d2ce6946b4b04e312d2c3ce461e139a585d78a696563231a582dc88696648a3ea5986c8ba967f0a36a5876a89a9640b23aa587a78aa960ae632a5905c8f612454b0461166c4f2960d0a2ca587c28d29664f235e89252cc494714b06331452c3ccc614b3f251052c17547f893f2582008bc9617a2372587ff89c96644a3b2582ea8ac9657723325824888c9617223d25827b8b4960bee352585fb894961fee392582878a49664b22d389892c17547c49212594a28144a7c4b3a251712ca0946c4b3fc51312cc89457713a2587ff8a896784a0ff69912c3ffc444b2645025b4f0967f8a2c2594128d0964f72242593228e0960a1e2bb89412c3ce4604b063d1012c7ea46f893fc5858b8bf1616ee2bb89be2c3d844f8b04011de2c2f44578b2bb919e2c1a44478b0b911ee2c2e045b8b3ac51ae2c87144b8b04611ce2c5ca4538b3ff118e2c418c3b1521c582308fb162e522ec5899c8db160b2a26c58e9b81872758b19691562cdd14658b0fa31162c1874798b05651662c2c54698b0f751262c11b4718b0b5b1462c136c618b0fb31062c2dcc7e8b0bbb17a2cd86479e13745828989d160bc63b45859d8ad160976334587d988d1616e63d4582cd8b51617763545826d8951609ea39458834819b2528b046318a2c2e8c54312145825d8f9163ba205e29722c176c6c8b29a91e78499164f7204769d22c3b54548b05d51922c118472a122459e0c8178a788b04e31622cee14688b06011222c1704708b27b91422c1914608b0b451022cb6142a613f85876a8be167f3227849bc2c92143a612785902c86b2a770b049715c2cbc14670b348511c2c15d470093d859c028133a5b0b0f611ac2c185c4b0b0f171cc2c195c530b04d718c2c18dc430b0b371f42c2edc5d0b18611b42c182c4d0b050b1d42c3ecc550b0b731942c2d2c450b0aeb1e42c15cc590b05db1a024d2160bea0bd69242c1914710b18611442cfc14610b050b1042c461440b13f0585a28af825e0b27b91b82c19144e0b0b451d82c3d84560b06171982c3c5c460b06571e82c135c5a0b06371a82c2cdc4a0b0bb71c82c175c520b18611882c182c420b050b1f02c3ecc5c0b0b731b02c2d2c4c0b0aeb1d02c15cc540b05db1902c2fd4440b15311e02c8164580b28b90d1d4d01640b2240598ec868ea700b06011402c1034600b04971002c9ee47ff305f117fcc2fc46ff3064513fcc2d1477f333f915fcc3f047a3133f9830088fe617a23df985e08b7e61ec235f9830b897e61e2e39f9832b8a7e609ae31f9831b887e6166e3ef985db8bbe6096236f9830589be60a163af987d98abe616e632f985a588be60ae63cf982ed8b3e62a6234f995bc893e608c238f990048a3e6414230f98a39883e61f2e3f7982cb8bde60cd2377987a889de61ef23b7982c48c6a256f3390919bcc2e9c46f306671ebcc99e45af32a791abcc3dec4af30efb1cbcc165c52f30f9718bcc1b1c42f30ae71f3cc131c7b712e7982cf8d9e61dbe1860933cc15cc74f3205910504a9e640b226f0993cc59c440b1227987ff8f1e61f7e2c7985fa8d1e608c2247987ff8e1e660f2287985b0817ba60f30fff103cce3647f7330d917dcc1afc6f730fd51ca849ee60b663bb9856b88ee257732b2919dcc81645fb123b9879b8b6e27b730f7917f44b6e61fa235b996ec896e6617239b9877a8a6e61f3231b9830b886e675723eb983588bae60b6236b982fa89ae60b723d189d5cc16e455730557195cc3edc457305371e5cc3d84597306571a5cc2cdc49730bb71c5cc1184505128b9856a8f76261733b390a98482e616e63f3987dd8dd625e730ad51b9cc17544ba1273985b083eba767304a9159cc2cdc66730657119cc14dc7a730f17169ccaf646a730557129cc3e6472730435149cc90e462730f61109cc185c7c7304d7171cc18dc6c730bb7131cc3edc747305d7151ccfc6464732059111ccaca4787305b9161cc465c68733de905fd490e60c2e383987b08a0e609ae3039831b880e6176e3fd993508bf6649e237d98dd589f661e8a3bd98a398e9a257b30ad519ecc155c47b30f99120c4f7660baa26a096ecc3edc6bb320d912ecc1af473b3065714ecc2edc7db131d9856a887660baa28689f6cc185c5db30f611b6cc2cdc4db306371d6cc2fd455b304d7196cc1a5c45b304611e6cc3c5c59b330d91a6cce36449b304351ca84e3660baa28d983328fd6261b30ed50d65483661f323d589facced645eb31bab0f394dd6620a232a893acccd6408013b5985758ad6631e218e099acc129446b306a5078a4f5660c6e2d59952c8d56615aa255985fa8e5660baa2959876a8c5660a6e215982ab8f9666cb22e598230899626cb304a912e84996672a23a5987d78806254b30bb71c2c4c9660c9a225983328f166265e2c59835a8d16620a224598dd08126a70b30617142cc2d8460b304611bcc481665ee204009fccc15cc5f331dab12544de6617ea279994cc8ee6608022b9982528ce660d4a239985ab8f6660d3e2d9982ef8d66608de25998af08e6661e8a16de94ccc3d846333065710ccc3fc47d330f17174cc18046d330fd1134cc3b84753305e1154cc1a5c65331d77114cc1a6479330499164cc165c6933) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x326d877f889b61e7227149e36cbad458db2e951a36c3ce448db06171c36ca26450db0f611836c3c5c40db04d71fd6c2edc5f5b37f5076b4deb6175e27ad879c874c2775b04e315d6ce8d4675b2e8d11d6c9ee47b5b0b7716d6c3e3c6b5b064f12d6c10bc735b062f14d6c12bc45e931ad98a6886b60be23ead85f88bab6168a36ad85db89ab6669a3aad859b8aab6695a32ad820488ab6162e3cad85bb8b2b60c9e37849a56c2f44495b0fff1c56ce4b4515b04b71856c3fdc415b052f1f96c3f7c5e5b04b11b96c182c4e5b050b1d96c3ecc565b0b731996c2d2c465b0aeb1e96c15cc5a5b05db1a96c3ffc4a5b3405143c4e4b609ae292d878b8c4b6086a212d879b8f8b60c2e2e2d99168d8b60a6e262d82ab8e8b61f322a2d96c28bce2645b06011116c2f44785b0fd11616c3e64685b0bc11216c3d84705b0ee11416c1784605b0bb11016c3ec47f9b0fb717e6c19dc6f9b3f1913e6c12c4779b329115e6c2fec679b060711e6c182c7b9b0b0b16e6c3dec6b9b05fb12e6c3ecc739b0f7314e6c2e9c639b0fe710e6c139c7d9b0ef31766c146c6d9b049b1366c2d6c759b057b1566c186c659b39091166c5144799b0ed71666cda14699b04011266c1934719b3d151466c1994619b05ad1066c2f347e9b336117a6c3e546e9b33b513a6ce3c4769b065515a6cfed41f69334d859b88d360c2e3d4d878b8b53617a2354d87b08953609ae394d82588a53665ca153098a6c185c429b0fb71f26c2edc5c9b04011b26c3ffc4c9b304d1d26c2d04549b04091926c145c449b0fcf1e26c14bc589b2dd51a26ca134489b27d51c26cb5a46c19284d856a8e912609b0fff1026c84347f1b2e8d17c6cee346f1b0fdf13c6c2bfc44f13b8d9ac68ae361f1e338d832788e36179e3d8d82178b6367d1a370c9ac6cec544b1b27b91cc6c98d4531b26b518c6cdf94431b290d1f46c2f546d192e8d858b8c8926d1b270d1346cc194751b06011546c15b4651b0f091146c1224791b0b171646c193c691b042f1246c18bc711b0baf1446cdc34611b32f51046c2e647e1b06bd1786ceed40ad1370d9c5a82d3a4e1b350d1d86c2c5c561b064f1986c10bc461b062f1e86c2ebc5a1b06b9197a4d436762a250d99128e4364c6a310c9486ce2d40b7d310d915285cc2421b0b371f06c3d845c1b04d713064d8361f3235f49306ce034741b23151506c3ffc641b06bf1106ca1e4781b30691606c3f54681b2df51206c816472a1380d87cc8a036462a300d95fa8803616c23ff59bfa8bfd670ca056e9bfac2f5473e927f582af8efd617aa35f495fac839467eb0f8f11fac2f3c7beb062f113a4b7d61daa23b49afac3c5c4beb04d71cfac14dc53eb153118fac12a46de921f59d7a8fbd674ea2ef5967a8c9d26deb0461137acc3644cb13af5876a8abd678ea2784997ac1abc44e922f583578f3d616c22274967ac2f4469eb0513127ac2ecc71eb0473147ac15cc61eb04f3107acc1a47eeb0fb317bac19cc6eeb0b7313bac2bcc76eb0fab15bac2d6c66eb063b11bac2cec7aeb055b16bac3eec6aeb0bdb12bac774472eb2a7114bac2f8c62eb05e310bac18747ceb3619173ac88646ceb06a3133ac7afc17853a75834c8a9d609322790993ac816440c922759bd283c3a78eb0bb3163ac15cc68eb04f3123ac3ecc70eb0b73143ac2bcc60eb0b5b103ac2cec5f693fb5821083f825f6b0fbb1bdac2f6c4f6b1dd110da4eed6170e2bb58f788daa2676b3e19028948ed652d23db59a328b6d6795235b591a8896d616b639b585f18a6d60bc631b587d98fad2436b224505f14fad609862ae4975ac8ad46d6b04971d5a49ad64f72065e9d5ac3ffc556b06b7195ac3fd460c922b582008f2d6516a2cb583208d2d60a8238b4925ac9ee40a1d38b582ea8d752516b0fff185acccd4416b0fd71f9ac2b3c5e6b05cf1b9ac137c4e6b057f1d9acbc54566b0f39114a4ccd60baa3d34919ac3ffc63293d359c1a8b4d6626a3535879c894d6786a393582c78a4d60d3e35d4989ac3ffc426b3a351f1acd7545c6b064f1b1ac3f7c4c6b27b9059f4e8d61ffe2a3582048c8d60a5e223593dc816ba786b0461161acef54686b046d121acc0d40cd9383587f68a0d6083a35d4981ac3d84406b1ee91feac3ecc5fab0aeb1beac9d644fab0f171aea4ef5609b62bd585b98cf560bd623d593ac8f7566baa2dd585b082c3a6bab0f6112eaca65473ab2f9514eacfe5463ab0f3910eac18f47dab0657176ac10046dab0513136aca15475ab0583156ac3e0c65ab0443116ac1a4c79ab040f166ac3db469ab05ed126ac7fe471ab16f7146ac6f1461ab0b3b106ac3cec7eab04bb17aac1aec6eab05bb13aac3ecc76ab067315aac2dcc66ab0f7311aac2bcc7aab0bb316aac3fcc6aab0f8b12aac2cac72ab04db14aac2fac62ab040b10aac81647cab066d172ac67e46cab0b95132ac165474ab04cd152ac2d9464ab0f41112ac2d4478ab0fa1162ac4bdc68ab0fa9122ac2e1470ab06990af94a1567c4a3055877b88156712a180a9fcacb65477292f9585c78de560b9e279582578ff12772b0fff15cac17fc672b0ff711cac3e7c7b2b057f1b124b6565e2a35959b8a896564f723995822f8b592532b3295174a4c656171e219587cf8fa564f72045e974ac18046d2b0fff134ac1704752b3065035b4aa560d723c44994ac185c452b2c951e4ac2d8417dd2c95832b8d2566aca249585b083dba712b0b5b144ac3ecc612b0bb3104ac2b6c7e2b20590d744bc564f720f7e9b8ac9ee417fd271585b082bba762b27b9077f4ac5608c233159af4864c2462b0f331ab24f4561ffe2d159d0a8d4561f1e251585e78e4560c5e291585978c4560d5e211585d78f85656322e1587878d8561732261582dc8f112742b0fff150ac1adc642b1b39110aca264782b2739160ac9054682b0b610777490560cee381582dc8a0560b66301585b0880561fde3fe585b78bf96700a2f049bf2c9ee409fd27e583068ef9646a22be582f18cf9617c623e590f28f79609462de590928d796094e) (ReplayFast.packedGroup 4 0x385d82cf8a1761dbe305d85ef88176087e3f9d829f8be7616be379d974e89e760c8a3b9d973c8ae760c16339d828588e761e163d9d87d98b67616e6359d8579896761676399d82ed8a6760cf6319d87fa886767eca3e9d93f283d7a5d3b0f991b4ece8744d3b0f331d4ec3fd4553b38b513fa4ca761e1a229d821b8f2760bee2c9d87678d276179e249d85cf8e27615be289d833f8c27616fe209d988e8fc760c8a2f1d85a28dc7630c2271d83058ec760a162b1d87d98cc7616e6231d85a58f47615d62d1d82b98d4760bb6251d9d0e8e4761fea291d9a0286ce2623b0f99108ece8747c3b0ff5170ece8746c3b0f33130ece2d45f593a1d87ff8a8760d6e321d833b888760b663c1d829b8b0761e6e341d87db890760aae381d82dc8a0761f323c44980ec2cd4403b0bf51ff6c3ffc5fdb3d6d1bf6c18cc4fdb0f331df6c151457db0f4519f6c131447db3a351ef6cba345bdb23351af6cf3b44bdb0b771cf6c3e3c53db064f18f6c173c43db0bcf1f76c10bc5ddb062f1b76c2cbc4ddb04af1d76c1abc55db0baf1976c3e6445db2a95197a4f3b61ffe2ced92768d3b6762a0afe9276cbdb471db24b51476c9ee461db2f151076cdc547edb2635158a4bdb61ffe376d82ff89db61fee3b6d87ef8adb60afe336d87ff88db6794a28789eb6c195c5adb06371ab6c3ffc4adb31ad1cb6c191452db216d035b4c5b61e72287890b6c99b47cdb0bcf1736cdf946cdb0f390d9c499b6775a3a6d9bd68a9b678da))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x6171feec1a5c5fbb0b9917d64df7645ba27dd85a28ef76092e2bdd83008cf761fa223dd98ae8f7761ec22ddd87708d7760bc225dd830b8e7761e6e29dd9db08c77675ba21dd831a8fb7665222edd9f8c8db7665a226dd96c281a5a75bb3a1d156ec3ccc65bb3565076b48b760c2e3cdd87b08b376092e34dd87ff893760d6e38dd879b8a376743a30dd87998837656ba3f5d82548bd767aba375d9aae89d76086a3b5d878c887d256bb3d5d19aec1a5c46bb0b9918364f576743a2d5d87998e2d26abb3a1d12aec3ccc72bb0ff514aecebd45de9315d8300885760ada3e5d87ff8b976603a365d9d0e899761e663a5d87928a976174a325d87d28897608ca3c5d828e8b1761eae345d827b89176089e) (ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x3f3d98b68bcf61ffe373d916e89cf6168a3b3d8c308acf60c16333d828588cf61f663d3d85b98b4f61696353d859d894f60bb6393d943c8a4f6743a313d87998c062427b329d1f1ec2cdc5c7b0bb71b1ec18dc4c7b0fd11d1ec2ec4547b0fb7191ec1804447b3a1d1e1ec3ccc587b37dd1a1ec1914487b0f391c1ecbad4507b05c1181ec3d84407b) (ReplayFast.packedGroup 1 0x9af6743a3abd87fa8aaf61e2e32bd826b88af60cae3cbd87ff8b2f6743a34bd909e892f60bfe38bd825b8a2f61fee30bd82bf882f615fe)))))

private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check : (ReplayFast.runProg 8 (ReplayFast.evenMask 8) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = pos 8 ||| neg 32 ||| neg 36 ||| neg 48 ||| neg 49 ||| neg 68 ||| neg 69 ||| neg 72 ||| neg 76 ||| neg 96 ||| neg 103 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (pos 8 ||| neg 32 ||| neg 36 ||| neg 48 ||| neg 49 ||| neg 68 ||| neg 69 ||| neg 72 ||| neg 76 ||| neg 96 ||| neg 103) :=
  ReplayFast.finish_target 8 8 (ReplayFast.good4_fromStore2 (Replay.init h0)) pr check

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (neg 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  C5SharedInput.rootMap_claims (Replay.init (Packed32Bank.Shared0.bankLink m sz extraU0 extraU1)) _

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (pos 8 ||| neg 32 ||| neg 36 ||| neg 48 ||| neg 49 ||| neg 68 ||| neg 69 ||| neg 72 ||| neg 76 ||| neg 96 ||| neg 103)) (b8 : f 8 = false) (b32 : f 32 = true) (b36 : f 36 = true) (b48 : f 48 = true) (b49 : f 49 = true) (b68 : f 68 = true) (b69 : f 69 = true) (b72 : f 72 = true) (b76 : f 76 = true) (b96 : f 96 = true) (b103 : f 103 = true) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [16, 65, 73, 97, 99, 137, 139, 145, 153, 193, 207] := by
    by_contra hno
    have : (pos 8 ||| neg 32 ||| neg 36 ||| neg 48 ||| neg 49 ||| neg 68 ||| neg 69 ||| neg 72 ||| neg 76 ||| neg 96 ||| neg 103).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 16 : Nat) ||| 2 ^ 65 ||| 2 ^ 73 ||| 2 ^ 97 ||| 2 ^ 99 ||| 2 ^ 137 ||| 2 ^ 139 ||| 2 ^ 145 ||| 2 ^ 153 ||| 2 ^ 193 ||| 2 ^ 207).testBit k = false
      have h16 : (2 ^ 16 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h65 : (2 ^ 65 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h73 : (2 ^ 73 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h97 : (2 ^ 97 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h99 : (2 ^ 99 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h137 : (2 ^ 137 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h139 : (2 ^ 139 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h145 : (2 ^ 145 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h153 : (2 ^ 153 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h193 : (2 ^ 193 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h207 : (2 ^ 207 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h16, h65, h73, h97, h99, h137, h139, h145, h153, h193, h207]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 16/2=8 by decide, show 16%2=0 by decide] at ek; simp [b8] at ek
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 73/2=36 by decide, show 73%2=1 by decide] at ek; simp [b36] at ek
  · rw [show 97/2=48 by decide, show 97%2=1 by decide] at ek; simp [b48] at ek
  · rw [show 99/2=49 by decide, show 99%2=1 by decide] at ek; simp [b49] at ek
  · rw [show 137/2=68 by decide, show 137%2=1 by decide] at ek; simp [b68] at ek
  · rw [show 139/2=69 by decide, show 139%2=1 by decide] at ek; simp [b69] at ek
  · rw [show 145/2=72 by decide, show 145%2=1 by decide] at ek; simp [b72] at ek
  · rw [show 153/2=76 by decide, show 153%2=1 by decide] at ek; simp [b76] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
  · rw [show 207/2=103 by decide, show 207%2=1 by decide] at ek; simp [b103] at ek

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
theorem Packed32Bank.L0Proof : Packed32Bank.R3.H1 := by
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
  have b8 : CertH5.Sinz.extAssign p w 8 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (8 : Nat) = CertH5.slot 7 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (7, true, false) (by decide)).mp ⟨i, (coord (q i) 7 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b32 : CertH5.Sinz.extAssign p w 32 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (32 : Nat) = CertH5.slot 31 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b36 : CertH5.Sinz.extAssign p w 36 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (36 : Nat) = CertH5.slot 35 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (35, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 35 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b48 : CertH5.Sinz.extAssign p w 48 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (48 : Nat) = CertH5.slot 47 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (47, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 47 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b49 : CertH5.Sinz.extAssign p w 49 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (49 : Nat) = CertH5.slot 48 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (48, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 48 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b68 : CertH5.Sinz.extAssign p w 68 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (68 : Nat) = CertH5.slot 3 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (3, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 3 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b69 : CertH5.Sinz.extAssign p w 69 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (69 : Nat) = CertH5.slot 4 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (4, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 4 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b72 : CertH5.Sinz.extAssign p w 72 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (72 : Nat) = CertH5.slot 7 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (7, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 7 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b76 : CertH5.Sinz.extAssign p w 76 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (76 : Nat) = CertH5.slot 11 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (11, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 11 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b96 : CertH5.Sinz.extAssign p w 96 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (96 : Nat) = CertH5.slot 31 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b103 : CertH5.Sinz.extAssign p w 103 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (103 : Nat) = CertH5.slot 38 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (38, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 38 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  exact Packed32Bank.L0Data.block (CertH5.Sinz.extAssign p w) result b8 b32 b36 b48 b49 b68 b69 b72 b76 b96 b103


namespace Packed32Bank.L1Data
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def s0 : Replay.Store :=
  C5SharedInput.rootMap (Replay.get Packed32Bank.Shared0.bank) (C5SharedInput.unpackIndex 32 0x74e06ff417fa03fc1dfd06fec0bf833fa09fd00fe0f7e83bf7037e0d7e82bf405f839fa0cfd813f063f41a7208fc00fde05381f7d0c9c83df01df436fb049c009c878e416f81c72037dc3af81afa063902be0d1c865f60a38097d00be879f039f7c0cf834fa0a7d013e0e3e831f60238047d043e870e001f43f7b830e03ef40f7a04381bbd05dec1070077a00390ede0fecf06de07ec816f40fb037b20bd9866f00f64137a1dd801bdc1bb00bb219d904ec00ec87af61ed80ebd076c81b601af7e1abc0abd015e872f06b64197b025e045e802f43e7815b20f3dc0e78367a0b3d019e0e9e834f602d81cd9029e864f024f7804f078f41c7a063c1a3d066cc1478047a1c3d061e021ee083c003d0fee813603f740fbb0dee0c6c82f7407b83bbbe0ddc05dd0cee8277007743dbb076e036e86b7415b805ba1cddc19b809ba18dd046e006e87d7600d80f5d03ae86d702d7780d7075741aba055c195d0facc1eb00eb21b5905ac01ace1d580d5902ac82570656412b300ac0f2c805743cb81cbbf8197069741cb206581a59052cc14b804b21c59062c022c82167012e002c87e641f300f321b9982e60717407320c5c1d99e0d9805990ccc82660066408bb0f4c042e801743f381f3a0e99c0d300f3a1a99054c0dce80a661c980b9d01ce832607677c09301b3a059d044c0cce82676019c00990f8c83c607a741d3b81a706a74153a029c1c9d038cc1938093a089d004e0f8ef078e038e86c741638063a1d1d834701474323a1b18091dc023816320319068c0f0e824661e180e1d030e808607067e1a1c0a1d010e83fa01fa4383b060e020e8207400383fda0fedc3dd01dd207ed0df605f680fb61dec0ded02f6867b027b7807b07bb435d20eec0ae90174c0dd839d20ce902740d76e0aec02ed0e76863a033b411d300740fb4813b431d811dbe00ec1f6d03b486da02da41edb03b60db682db406d806d21d6dc1ad80ada1d6906b40cb6825b6016c1e6d0736815a019b7869b029b432d2026c1c6d0636c08d810da006d0fd607d6e07ac096900b486eb079a4175b01d60ed6836b40b58335bfc1cd00cd209ad00d60d34829a602681ead0e3483ab01ab4355b831a011a4155a02ac08690034c3958195a04ad04560056f0fd407d481ea437503e5a0f2d82ea00ea40e5a1b2c0b2d0196e1d2c0d2d0296864b024b4025b0f160716876a40c58345be0da80a2d0116816a066a4385b04d400d4830b43d50085a0ea9c10580d52002d0d540fe682aa60fcc07cd015486f302f37872a032a4095208a803cd0054c3e501e5207290d940594e1dcc03290e94837301734339b04e60694814a403983d9bf07660c9481b34125002521e2986b3038a40c521a280acd0514e02281c290614810a00b34399b04140666800a43f90099bc1f90319a08cd006603e486f260bc81f4d01e487720372702e40ce48272403903d920ec981b203d3435920ac802c9f0e6403a6833240990319208c986d300324169a034c1f490ea6e0f48074906a686d202d240a9b01a40ea4835240a903293c129002921e490724032486926194c0a4901248253005370e2406248112410903c9a004987e2039340c9a1a4c0a4dfc04981f121c4d0626022681e26084c1b8905c4801307e341f1b81e306e3407121d880d8902c4c3310131201890f440744f03440d4482e341510071a028987220322409121d8c0d8d02c6e198c098d0444802207c24031b0784038486c243d181d1be068c1a8d054682c200c243a130146068481424321012121c8dc0210191a048d0446004687c360f0c070d0f0486c302c3780c3038240c121d0c0d0d0286c3218121a1a0905040104e1c080c0902048043078341c1b03060404800243fe01fe3f03f80d06828340418381a0c0d86fc0103417e2080c03f10ef8e000c1ff507fa81fd06fd417eb06f802f8867c413e003e3c3de007ea1df506fa02fa867d609f401f5077881bc06bc705780178873c419e03dea0ef581bd06bd415ea02f404f1f0c780478803c43ee01ee20771873d033d409ea1b700b7101b8e1d7018f506b8815c065c412e300b8047a803d43ee81eebc0ee836ea0b750f380738819c60a70027101ba875d035d702ba0cba825d402e83cea0e75819d071c418e204700871ff00380d3a829d404e838ea1fb183ec031d408ea087400750fdae07b01bb105d883ed01ed4376b05da01da876d407601b6bc0b68336a1db104da06d8806d61eb405b1075a866c01ad41363806c07ac41d6206b01ab10558c3568156a02b1015a0e5af832d012d4116a1cb00cb10258c1160016200b50f980f9a83cd7039a0d9a82cd41e600e620335874d034d40a6a19341b31e0b300331049a804d078d41c6b031a0d1a874c41a60146b808d070d4186a04340835001ac3fa81faa07d50dea05eafc0a6007aa193104980eea8375605d401310cea878c038c40c63868c028c413aa02301c310618c086003aa083100180fe8f0f6a07e883b540da80fa21ad582b500b5439aa0cd41bd1c17a007a21dd106e802e88674609d004d50c6a823500357c3ea81eaa01d10f68076881b461ad00ad1016887340334409a381d50634436aa08d000d10fa8c16a81ea2035503a80eaaf0da805a880d441aa83aa205558354065540aa209541951c02a83caa0e55032a0d2a82956095002550e2a831500547f0f28022a8394410a80ca21a51801507e541f2a0a5002510e28e0c50045103ca86e502144172b01ca0028876543f201b2bc0b281f22199503c804ca86e460b9003910ec88065036443d2b83a501a54352a05900a95014ac3928192a0495044a004af866407c5413220f1407150d8ac1628062a01910e8a0f4883a47068a028a81a443228122a1a9182a400a4439220c900491e01141e15070a818506854142b010a0e0a83054082811238024020543e220f100711000ac36203fca0fe503f20588fc06203a220d1102880c88824461be4011105f28784038440c2380f906844142202101c110608c3bc81bca041102f20cf2f040804f28079400203fc21ee583b903f840fc21be00be1c07c03bc20de102f00cf081b9609e001e10f7086b903b87c0dc015ca02e50d700e7282b860ce404e5017087380338409c386380639411c200e008e50072c3ec03eca0f6503b207b0f03b00db286d8416c006c20b6587580358406ca1d640d65c0ac832ca096500b20f32839960560196104b0819906997f82990099438ca01600c650f30c1cc008ca06610d300432801970fd2053083e940f48374a0261871802e94074a1da40da5e0c6005a50cd2811802694034b0f52075281a9410c0354a0061c1548054a1ca50fd0065283e8607a01ba1025282e800e87c3b40114a00a50f9207928368605a007250cd086c902684034382c907a84064a1d240d250292c32481d4206a104920092f0f12071281894344835420aa1828900a84044a1c240c25c08483942082506500250800961fc40fc503e286f102f17e08a003c500508771037143e430790039086c840b8816420321c3388138a01c50e90069087b160ec405210c908248004878788038840c4206c41a210d62c1588058a0a2101100e62e1c200c2102108208000843f8307e0066281f0437801783e03c01dc106e0817006704098b0c620462803143e88138201c1c3d801e8a07450da205a280d161d440ec1036083510151786b006514128a01441e450722c0c88348a0ac101600e60e0cc00a45012287110311401830fa0022283d041088008bf87e103e140f0a1b840b8503a0c3680070a0b4101a00ea08350702a00ca0876141b080b0a0941805006614130a01841e41e1e840e85034286a102a14050b0e420642812141108010a1f05c1e080e0a1b0505820182839061d040d050282864102417c0c803482010505200f028381606041a050502808107014180b81010201404821c400c410220c1080008200050fc00ffcf07fc03fc86fe417f007f20f81877e037e40bf219f809f9c0f0003f21ef9077c037c86be61b800af9017c873e033e7e04f80b8101c0863e023e401f30fbc07bc8660413000ef21b79c16f03d0203790ebc06bc815e61978097900bc879e039e7819e069e41d0206801a81053cc04f038f20c79023c043ce0a8002810e40801e032043f7307dc03dc86ee417700773e1db80db902dc866e026e4037302400440802043e001e020701c3d701d7206b90d5c055c80ae61b001cb9065c812e022e7802e07ce41e72073805010c80c120002021e010d9c059ce03380e01030086800280404030e0006008100410000003ff).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1cb29d38c5e142ba52a7184008c9c611ca0c749138c5b3478e31ecd1b084b1c61686347199208750a48e308931c38c5acc50e31eb305294c1c6192620718f898fec653c22fb193a08790a6f63089313d8c53b477631ced05294aec6100233b18fff88ec63aca3db185b28b6c62bce35b18f2b896c62aae39b18bdb8a6c612de31b18b8f886c6193e3eb1854f8bac6133e36b18ecf89ac6173e3ab18a808aac63e0221309958c3004456325811e58c558459630c6113004d2c63ee224b184b88e2c63ce228b18f848c2c63f120a089058c7dc47e6308931798c5cb46e630b2d1398c282476631dcd05294acc63b6a24409998c796c46630b5b1e98c536c5a63095b1a98c5d6c4a631cdb1c98c589c52630ba71898c5f1c4881213184498f8c62ce22e3191188d8c6486226318b598e8c63d662a3185298c8c65862099a9118c85847863090b1618c31cc68630b2b062a490c6180238318ab68a0c63f4230319a68880c618aa3fd185958bf463e5637d1845589f4618e63bd184b98af462ae633d184cd88f462dd63dd18b4d8b74612da35d18f36897463cc239d18bb08a7462a8231d18f078874629b63ed19a088bb4639b636d1842f89b462f8e3ad18ade8ab46397a0a9c9968c5f1c153922d186008f3464b022cd185b08980269a329511268c5d8471a31e0f1468c315461a30b2b1068c7cac7ea308ab17a8c83846ea30c7313a8c25cc76a3157315a8c247c66a3099b11a8c5bac7aa3169b16a8cae446aa3096d12a8c79b472a3164d17884a546112631518e7c88546100a3e5185028b9463c0a36518517899463c1e3a51842f8a94618aa3251943088946117a3c5191088b1463e5634518455891461786385186398a14612e630518ab98814613363f918b758be462d363791852989e463cda3b918b198284a57230c0119c8c7984472317611ec8c55045b231e0f1ac8c31544b231e5b1cc8c2d6c532314db18c8c2cac43231f2b1f48c22ac5d23095b1b48c5d6c4d231cdb1d48c31cc552309731948c55cc45230ca71e48c2e9c592317c71a48c266c492316eb1c48c5a6c512323011848cfc844123096d1f88c79b45e233411042f4dc4614a627118a9982a92762314db1588cdc0466231e5b1188c2d6c7a23095b1688c5d6c6a230ca71288c2e9c7e4139118e968a4462a5a31118fb88844611263e118ae68b846139a361185048984614a63a118b858a84616e6179a9908c31cc44231cf31e08c2cac47412c118fe8852e2682308931208c77e4702328611408c22f460230a131008c734c7fc3163305294bf8641c23be09bf0c534c2bf927e184ad8589a77c315a1062a4af862c4e33e1849388f8612b63de18bad8b7862b8e35e18ad3897862d4e3c209cf0c24b4106929e18f2d8c78616b621e18a6d8fb8612b62ee18bad8db8639b626e186538eb86174e2ae18be38f08265c31e5b1170c2d6c79c314db1670c256c69c3175b1270c736c71c30ca71470c2e9c61c317c71f50483863ee23f6184498bd86165637618f9589d8618e63b6184b98ad861216336184cd88d862dd63d6190b08b58612da35618f36895863d9a39618b668a586141231618f968294a42c31f711f30c23245cc314c905044d986165a0a529330c2ec42a113a6185668a98612da3261846a889864c820aea9e30c294c58c30c7304cd4d1861926246185998e18611661f0c9430c77e460c308bd1030c21547f43161317d0c22ac6f4315730b4d49e8614d63ba18b3982baa5743172b19d0c59cc14d523a1862a8f68610aa2da1845e85e826b430c0112d0c23c47343163114d0c30c45c4131a19310854224343175b049d4fa862ada2ea19a508324a6d43095b0ad349a86178a3aa18b5685d2255430aad0ba44ca862ada22a18f898f2862e262ca1845188b0269431f131250c5c4c714314e31450c2b8c61431f531050c2c8c15393f218ab68bc86192637218f8989c862e263b218b918ac861146332196a087d4a46431e610aa04f48658420c929690c59846a430b610aa0494862ada39218f898a4862e26312184518bd0242430aa51f10c231414112e218a848d8862a822621849d8e8862eb60b5a9510c23c464430ac91110c7b242a113c219a608324a584316271a10c249c4843095b1c10c5d6c504315a71810c5a9c40431f131fe0c5c4c5f83172319604df06192627c18ae38ef06178e2bc184ad8cf062eb623c18b138f706194e2dc185d38d7063c8625c18f898e7062e2629c18b918e30263830c9310e0c589c7d8309271760c256c6d83175b1360c571c758315a71560c5a9c6e8132c18a7187d4a45830ae3054e4f3063ffa0a9c9660c206411b134c18b8989306518238c1859987d4a5183156d1860c7c4c418317131fa0c2c8c5e830a3d054e4dd063e26274195a08ed063ba61f5295a0c55b466831f1311a0c5c4c7a83155d16a0c238c153935418449895063cd6394184cd8a506141a31418a968294a42830a450fa94f9062ce62e41853587dd26c830c730e75499062ce615aa9d20c7a0c15392a4184ad87f6a6483156d1120c324c78831ffd1620c300c750134418e968282248830b431c20c81043a8528418ed88542260830c310a84481063d063f818ab68be0619263781854e89e062ffa3b8184c187d4a5703098319c0c300c3ea523818f428f6061252171896c0c28442a1135818f6c8ca024b03156d1cc0c76f453030abd054e4c6062ada218186498fa0616862e818ea18da061006268185018ea06153a2a818b4187d4a65030b451140c2ea410b13c8184008b2063ee234818fff892062bde388184cf8a206167e27009840c200441031f711f80c2e7c5e0308bf13804dc0639b617c69380c560476030a091580c79cc660309730e8548c0619263d018ed98b4062f661f529a80c23c44a030c931c80c591452031e451880c5a94420315091f00c7d4c5c0316911b00c560c39b126018aa08e8062f8e2a018e6d8536a64031f711100c224c780308731600c79cc68030c731200c25cc700309cb1400c742c60031f851000c7a4c1411) (ReplayFast.packedGroup 6 0x35d984aa89766165639d98f958a766115631d986398876612e63ed98ab98bb66133636d98b7589b662d363ad984b68ab663cda32d9850988b66139a3fe09e6cc776c18a12cd99c4c85fea69b30801126cc7c9471b32161146cc242c61b31d0b106cc31cc7eb3097317acc7e2c6eb31e7313acc77ac76b3325915acc560466b31fed11acc21a454b13d5984cd8b5667cb21d9a9aacc32b43965255985aa8235272b30c0114acc75845ed131598600885663f4223209f2cc31cc5cb309731b2cc7e2c4cb31deb1d2ccc9643fd92a598e9e87ba264b31f3d1a8c489662eb60ac69e2cc78143e252c5986498d1663c0a3740922cc23c470b30c93142cc280c60b31f53102cc77147f33156517ccc59146f330c9913ccc5424773315910a6c4ae664cd2162699ccc2d6c47332fc911804f666194e2d9985d38d6662f8e2e9892ccc200473331f7114ccc25c463331e7110ccc2b447d331ed1170c4ba662c0a30709b4cc208c155126998ae38ea66178e2a9984ad8ca662eb6229986538f266174e2068964ccedc469331e051970492663e421ee89c4cc256c194d2899843485602613316ad104cc560c41e13f1984f58bc6618e60c1a9b8cc7a142a31271985048ec6614a62b198fc28cc66398a0aa4918cc217413d13d198bc2828225a3332690fc54d4662e5209e8928cc27347233352905044a466100231198fb8884662da23e198e688b8662b0236198598828224c333c6904f44e8663c762a198a9d8c8663ab62219846d8f0663ef62c198f3d8b30268333d690fa9490662f7238198fdc8a06617f20938980cc86842a11201984008ffa62f923de897f4c55b46fd316f513f4c7bd477d3155d15f4c24c4174533e985e188fa62b0a15d29ef4c20045bd30bc91af4c53a43a6d25e984788e7a6100a29e984988c7a62aca21e98bb88fba6188a26609774c760c6dd31eb504a149ba63ea63ae9854e8aba67f120ba69974cfca43ba922e984ad8796a79d30a671674c77d469d3175b0ba3493a62b8238e98bb88a3a6154215409874c559441d315271fb4c236c2e0d2f698530855026ed30c031fe449da639b61fa69db4c236c3f0d2b698fe68562266d308190fac48da62b8a15089eb4c54245ad31fa71ab4c736c3a7525698f218e5a614061f5294b4c2bec62d317fb10b4c78e43af13e6985318294a5cd3095b1b34c796c2a81266984ad85dea74d31d5b0ffd4a9a612b617fa9934c31cc12152269853487ba278d33ea91634c5cf43fd934698f7e891a6170a0b189c34c300450d308211834c30843f71206986498fea63e262fa98b898dea63e4632c093d4c54bc775309290b274aea652520b4e99d4c28bc4753092904274f6a611262da98f3e8d6a62afa25a9846a8257a735336a906494a6a61032175898d4c20b42a1121a984cd8294a7d5309e91754c737429d136a9859989aa61166170c9d54c766c48e12aa98ae882a2265530cad0e9a48aa612b615c69e54cda8446012ca98ee38d2a6178e24a98ead8e2a62eb628a985238c2a6130e20a98baa85cd27e530b431794c2e1c6e531d5b0f1349ca63ea63b2984c18550a565336a106534cca618e6232984cd891c27a530a0304194b4a62c9235298e628294a4a53088f1c94c24a4165d29298b478c4a6125208ae9094c23c47c531e491714c25242ac936298ab6898a619263a2984518a8a62e463a809914c23c4445316891e14c26242ac92c2986498d0a63e2624298b898e0a64a4228298b918c0a61666202985e38ff263ea62fc98bad82e9a6f93167313e4c7d2c2cb13bc984398af263ce633c9863988f2612e63dc984158b7263b363c489ae4c580c3d3125c986008e72629b229c984d087d6263931e8510e4c24a47d9314e91764c7e2c6d93084b1364c31cc759316731564c532c659316cb1164c58e43e713cc985528b32618e6082a9a64c560449930c7304394e3262b0a0aa49464c7c4c619317131064c5c8c7e931ce30fa94bd263f56374984f589d2610ea3b498ff68ad26162a354099a4c294c46932c610e754f5263d6a2c7096a4c2ea46a930b4510a4495262ada39498b4c8a5262b3231498eae856a242931e851f24c24a45c9314e91b24c7e2c4c930c4b1d24c31cc549309731924c266c44930a2b1e24c91c415492c498b658d1262ce6084a9224c7ffc70930a971424c31f4106d30498f0288126100a0aae9fc4c5d6c178d2f898b5b8de263dc61e7693c4c781477130a0504c74ae2610c2154099c4c5d84121d238984788f62619262d898f828d626190a280892c4c5d84166d39898bb082a5a53130c0118c4c5d8443130c8f1f44c7a3c5d133b111b44c7e842a8126898bb08263a75132a410ae34aa2612e60c8a9944c792c4513174b1d044f22612e608ca9644c21c46111348985d489226168a0c789c44c280c51131e450acc4c2263bc6208984e28fc262ef22f098ab28dc26108a1e389384c324c761315c71584c2f1c661337c11184c256c7a13175b1684c329c6a130ba71284c5c4c72131f131484c538c768131098b9e8afc2421314c50b2c4f8262d162e098b398566a6c1317b10aa0498264a421d429d04c5fa410b12a098b138c826124e220984ad8f0262eb62c098ad38d0262d4e3f209204c750c70131ffd1d204a026185e300985518802612623ff18f898bfc63b7237f1855389fc63ab615fa9df8c5fec2ef12bf18a9e87fb267e31f7111f8c224c7be31d8516f8c2e146c2135f184d1820ca4be31d8505524e7c62ce61d4a94f8c7fa4163131f18fb8887c611263ef18a828bbc63a0a0aa49b78c74a43fd926f18ab68ebc619262af18ffe8cbc6180622f1854e8f3c63ea62cf186568d9c269e3172d0504493c6105a08329c78c224c51e309d31878c5b4c2e3120f18a71872ca7ee30c0117b8c55846ee30c610aa049dc614560aa49db8cb48418012b7197388589a66e31f7111b8c224c7ae31f8916b8c7cb46ae31e7112b8c294c72e32c6106054a5c63eba0a9c98b8c7dc442e3227104494f9c63ab6157a9738c256c188d367184f1899c62d06)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x22a904134c5563b6a215584c88f9563b062e558aa18d95657321cd8932ac31ec74ab177b14d44a9563ff632558403889563ab63c558bad8b15614f63455847d8a6a248ab0afb1c2ac5fec50ab1e3905bc4c15611e220558b228fe562a122f958b488de562eb227958e6c8ee563e322b95844c8ce5610862e9491cac27647b2b09291f544b656183209989acac26144b2b15cd1ccac5784151129958a848c6563ea621958a718fa562d5a1cb2974ac23c46d2b0c51134ac5a44752b1509154ac5914652b1565114ac25642d313c95918085592592b1dbb1a4ac5fec492b0969047c4e25612b616da944ac7664612b0c51104ac55ec7e2b1d5b0f6d4bc5639d6371598fc89c5618e609ea9d8ac7dc4562b08091ae24cc562c721738918ac25c47a2b29190f384b456100235158b60820524a2b0ab51c8ac54543ca92915840a85952622b0801108ac2b047c2b16c1170ac5ba46c2b1655130ac592c742b0b7306554a856180232158bbc888563ef23c158b628b0562d4209689a0ac7ba4482b0c730fc54e056188a28158a9887ee2602b0c93100ac8c044e513fe584008bf96181637e584c589f963f163be584b88af963dd233e58b7488f9615823de584ec82aa25bcb34b10f364d796112625e585668e79612da29e58e758c7962dd621e586398fb9612e62ee584cd8db96153626e585098eb962c262ae584318cb963b860a529172c8c0448813ce58ab68b396192634e585be893962efa09429c72c5d843e1d28e58fff8c39650ca20e59c3c8fd963caa2f6584aa8dd963c2a27658eee8ed9613ba2b658ef28cd9614262365943c8f59615362d658b4d8d59614a225658feb8e59612e629658ab98c5963b6a21658b758f99614962e658f368d9963c5a266597528e9963dd22a658f6c8c996132e22658ec18f19613222c65845a8d196148e24658ead8e1962ab631589432c749460cb08251032c58947f4b1df917d2c27e46f4b30a513d2c25b4774b1e6d15d2c2b34674b15cd11d2c27347b4b36a516d2c79546b4b09dd12d2cba94734b32f914d2c31cc634b0b1b10d2c226c7d4b1d2304094ba962ec20c969b52c224c4d4b0b2b1d52c5cac554b08ab1952c31cc454b16731e52c55cc594b099b1a52c5c6c494b169b1c52c294c514b1d2313824c296100220a58fb88fc9611262f258e758dc9615d627258b758ec9618e62b258b398cc9612e6232584f98f4963c962d258ba58d4961556252584f58e4962de629258ac58c4963a9621258ad58f8962e362e258f958d8961536262598fc8e8963caa2a2584aa8c8963c02222585808f09639e22c258f788d0963bba242584ee8e0962dba28258a8a8c09613ca202586548ff1610262fc585aa8df163e2227c58e918ef162cb22bc584e68cf1629a623c58ff48f71615aa2dc58a8c82f826b8b080112e2c7dc4738b1fff14e2c3204638b0a8110e2c53847d8b1ce11762c2b846d8b16e11362c7d9c758b09e71562c779c658b0c171162c585c798b1e171662c545c698b1d011262c27c4718b38f91462c30e4618b0bf51062cc5147e8b1e6d17a2c73ac6e8b16eb13a2c31cc768b097315a2c27ac668b1f2b11a2c2a6c7a8b25b916a2c7fb46a8b093d12a2c7954728b09dd14a2cd7e4142531458f1688516708a3e45845e897e25c8b0c011b22c2584571126458f2d8e91616b62a458a6d8c91612b622458bad8f11639b62c458b138d116174e24458be38c602708b08931422cec14608b31851022c96e47f0b1e5517c2c7fb46f0b09eb13c2c57ac770b1deb15c2c31cc670b167311c2c25cc7b0b1ceb16c2c74ac6b0b1d9b12c2c25b4730b089514c2c27346cc1318584498861616563e858b958ba163e563685845589a1618e63a858b398aa1612e632858ab988a1613d63c8584cd8b2162b5634858b75892162d3638858ff68a21612da30858af288216139a3f058e6a8bc1614a637058ace89c162c6608129d82c7d74560b23051982cd7e470f123058ab68f41611262d0586498d4163caa25058f0a8e4163bba290584ee8c4162dba21058a8a8f8163b6a2e059afc8d81614262605844d8e81618e62a058ba58c8163ed6220584568f01618662c058a998d0163cb224058e738e0163b06280584c88c016116a200596548ffe6188e2ff985238dfe6153a27f984ad8efe63ab62bf98b138cfe63b4e23f991808f7e63ea62df98bfe8550a6bf31df912fcc5d8411cd39f98ae68a7e6139a32f898fcc200443f31ceb1f7cc5bac5df30c731b7cc25cc4df308731d7cc7cac77712af98f8a8560265f31f71117cc224c79f3090b167cc266c52c134f98fbd893e63ab6155a9c7cc200451f30881187cc320441f30a811fbcc7f9c5ef33e791bbccb5e44ef325b91dbcc7fb456f329b919bcc24f446f309e504aa4f5e6162a1e5496bcc224c6af309eb12bcc77ac72f30c7314bcc25cc62f31ceb10bcc766c44f13e7984498b9e6165636798f95899e618e63a7984b98a9e6133632798b75889e612da3c798f368b1e6139a31409a3cc25b448f339110f364e1e64bb20892943cc200460f31f15103cc27747f73158117dcc284c6f73087313dcc31cc11353bb992dc8aee63fda33b9849e88ee63caa3db984aa8b6e63e2a35b98ef2856024b7315e51cdcc2cf412a929b98ff68c6e6127a21b9858a8fae62cc62eb98f2a8dae6165626b98f958eae618e62ab984b98cae65e9222b98b758f2e6139a096c965cc579447b134b9951085592497308011c5cc2b34517309e5185cce9844173096d1f9cc7d945e730b551b9cc73ac4e730c7305554ece62ada2b3986498cce62aba23398ee98768a7a7315a7169cc7e9c6a73095b129cc736c72731fdb149cc74ec62732a210bb8484e63ee23e3984498b8e613d636398ef5898e618e63a3984b98a8e639d632398e85888e63b363c3984b68b0e63cda34398ae6890e6139a29609c1cc73ac507316eb181cc31cc407309731fecc27ac5fb30a9b1becc7fb44fb3093d1decc798c14252bd9846d87bea67b316730e9548f6611263dd984d98b766167a) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2f1d85108dc763e42271d85908ec762f522b1d84348cc763e86231d84618f47629862d1d8b1b8d47613ee251d8ff78e4763b7e291d8ac98c4763f7e211d9afa8f876179e2e1d84378d876121a261d854d8e8762d362a1d8eec8c8762d8a221d84b98f0762ae62c1d8b758d0761156241d9ef68e07616be281d8f2a8c076296a201d8ec18ffb613222fed8ae48dfb639b227ed901a8efb63ef62bed86088cfb63ab623ed8aad855027bdb1f7116f6c2b346bdb096d12f6c29b473db36cd14f6c72d463db14f10456487b62eea3eed8a7a8bbb63d9a17d09b76c7e2c4ddb0a4b1d76c31cc55db15731976c27ac45db169b1e76cd7d43fd92ced8be18d3b63a5224ed8b098e3b6491a09e89476c2e1414a530ed96368200241db17eb1fb6c56045edb0b730eb94ddb67d5a276d86398edb610e62b6d84858cdb64b32236d8b058f5b63c162d6d8ab98d5b616e6256d85258e5b63d3621ac94b6c7dc462db089310b6c55347cdb1d4d1736ca1b4157d366d8fc5899b614963a6d86398a9b62ae6326d8439889b612163c6d8b058966258db09e91a36c7ba448db15291c36c29a42b01286d93568c1b614da206d8b758feb612e62fad86258deb6153621ac93d6c27742ca93bad85778aeb617de33ad98f888eb610563dad85158b6b618e635ad84b9896b613d639ad86258a6b6153631ad8ff6886b66d5a1ee89f56c226c5d5b3fe51b56c5774142526ad8fb88eab611262aad8aa68cab63a9a22ad8f1f8f2b63e7e2cad85368d2b63fda24ad938a873aa715b3d2d1456c31cc615b0c0b1056c226c7e5b35f51796c7fb46e5b1deb1396c5fac765b09731596c2dcc665b1d0b1196c75cc4b313d2d84398b4b61216352d84f5894b64b32392d8ff68a4b63c16312d9afa884b616e61e9a9f16c9bd42ad92e2d997c829b26c5b15811316cdee42c253a2d84008a8b63bda322d848b888b6169e3c2d9afa8b0b62a52342d9a648226a485b36411c16c224c505b099b1816c296c405b1d3305294ff3611e22fcd84d68df3613aa27cd8eea8ef363d120a2c95e6c25cc3ce533cd8a628294a479b1f711ee6c224c5b9b17051ae6c54642f1d25cd8a968dec2739b0ca30edc4a7363b0608d898e6c7a0c439b16e30b1e4fb362a5a0a6c9766c27143ea536cd844d89b3619363acd86398ab362ce632cd8fd588b362fe63ccd85358b33657ea34cd8be8823d2499b1d830a6c4e3362ada28cd86498c336158620cd8f61876e27e9b0c0117a6c589c6e9b1e2713a6c256c769b1d5b15a6c796c669b157b11a6cb5d42a813d4d86008b5362ada354d8572895363f3e394d95868a53665d2314d9e548761a429b0c2d0ac44f936118e2e4d8e6d82fea6c9b095b1326c796c76e13a4d8ab68a9361926324d84c1889363d0626e89e26c23c4589b0c931a26c7c14489b0a851c26c2dbc509b16031826c7844409b17b51fc6c56645f1b2df505a14de362af63ed493c6c324c771b1f5315c6c8034671b0c6711c6c7ad47b1b1d5b16c6c789c1685358d8478896361926398d8f088a6362f6a318d85a1886362c4e3e8d8f138ba3612b6368d8ead89a362c763a8d85c38aa3647aa328d8ba688a36299a0bd49e46c2e842b012c8d8f6285422691b16131246cde841495388d86288a2363a4e308d8e6d8776a411b0c190b4c4fc36296a2f0d8f418750a6e1b0991060c49c36174e3b0d9d108c562561b0c011986c55b4461b14e51e86c2b943ba92d0d85e6825b26a1b17b51286c7844721b0c511486c250c621b15991086c756418313e0d8bda8b8363c220bd49b06c78442b31260d8f4c8e8362ab215649506c3064641b0b5b1106c5d6c2cf53c0d849c8b03657b21f5a9a06c256c481b1e5b1cac4e0362f9a280d84d18c03679d235f09006c5f346be13ff58be38bfd639b637f58a6d8b9124feb095b1dfac796c5c892bf584498cfd629860c7491fac5cb47beb1d2d044a4b7d67ce21e269afac224c4beb1f431cfac230c182529f58f668c7d62d9a32f890fac7b3468813ef58af2825525deb08ab1b7ac55cc2c1526f5947a82a7275eb22f5157ac795465eb25b504aa48bd616563cf58f958b3d618e634f584b9893d6121638f58b758f0d251eb15c7187ac2f1c41eb095b1fbac5d6c5eeb16271bbac2e9c4eeb23010aa14edd615f62b758bfd8cdd611f223758a7c8f5d617f21e3896bac5aa46aeb09110ecc495d6100239758fb88a5d63fda317584f5885d62bd63e758ef58b9d62fd636758639899d62ce63a7584b98a9d616e632758605889d63c563c7585958b1d63a5634758e85891d63ae6387584b88a1d63ce2307592cc881d6646a3fb58b5a8bed6156a37b5968a89ed62caa3bb58b908aed62b0233b5844a88ed629a23db58f98828225b6b169f1adac5e7c3fd925b584008e6d612e229b58f388c6d62d8221b58b90856027d6b156d175ac589c6d6b1e27135ac256c756b1d5b155ac2bec656b15c7115ac57ec796b0a9d165ac7aa4696b15a3120c492d612ca38b591ea8a2d62c7630b5849d882d612b63f358bad8bcd62c4e373585e389cd6466a3b358bda8acd62c0633358ec18550a466b156d1e9ac557c5a6b1e1f1a9ac5d7c4a6b0a9d1c9ac76d4526b1d83189ac200c2a8521358f088f8d62c061d98971ac78446c6b1603144a498d611e23a358b1d8a8d646d22c34991ac302c446b1ceb1e1acb79412d92c3586008d0d63cb62435863d8e0d62ef628358aa08c0d6103225c8901ac760c7fab099117eac31446fab16db13eac256c77ab0c7b15eac5dec67ab08190a6c48f5611e23dd58b648b756139215089aeac58ec4bab153b1ceac256c53ab08db18eac25ec43ab1e7b1f6ac30642b312ed58a68828226dab1e910a8449b5610023ad58b5a88ee255ab16db196ac576c45ab095b1e6ac236c59ab15a71a6ac5c1c792924d586008e3562ada28d586238c3562b8e20d5854e8fd5639ca2f5585728dd563b6a0b3493aac200476ab158115aac7c5466ab1e5511aac59547aab16b5040a4b556582a0c009aaac55b44aab0a7d1caac2a7452ab) (ReplayFast.packedGroup 6 0x221384498f04e14262c138b098d04e3b86241384118e04e5bc6281385548c04e13d220138fc58ff8e10962fe386258df8e18e627e38b398ef8e12e62be384cd8cf8e2b9623e385158f78e2dd63ae296f1c224c6bc7098b12f1c562c73c71d8b14f1c31cc63c7167310f1c25cc7dc7099b1771c30ac6dc70aeb1371c772c75c70a531571c78cc65c716331171c2a9479c70a6d1671c7b343f0934e384008938e72c638e39e918a38e113630e38b4d8838e18e63f638ab98bd8e10e6376384f589d8e14963b6384558ad8e3fda336384f488d8e3dd23d63842e8b58e3e5235638b2a8958e3e4215809cb1c200452c71f7118b1c224c42c71f431f31c530c5cc71cc31b31c5db44cc735f51d31cdbb454c7089b1931c326c44c70a9b1e31c5a6c58c709e91a31c7ba448c70c731c31c59cc50c709731831c55cc40c708731fd1c242c5f470a8b1bd1c562c4f4716cb1dd1c29ac57470a2b19d1c5bac474708ab1ed1ca28c5b471ecd1ad1c28244b473ea31cd1c5604534726a318d1c7c84434715ad0f2a4fa8e10022ea385608da8e3d8214f49351c200475470aa91551c5604654715211151c7c8479470b211651c5954694716491251c55d471471fc5045c4a28e100230a38fb88828e14da3f23847a8bc8e2eea37238b6089c8e15523b238ee88ac8e3a723323850488c8e14920aa49e91c7dc45a4708931a91c584c4a4724231c91c5f0c52471dc31891c208c42471ecd1f11c7fb45c4709eb1b11c77ac4c470c731d11c25cc544709cb1911c20ac44471d0b1e11c766c4e312c2385048d08e66320a529211c224c70470a131411c584c604717c31011c770c7f871fed17e1c27ac6f871deb13e1c31cc7787097315e1c73ac67871d9b11e1cff8414d93dc3850c8b70e618635c38a768970e39da39c39b618a70e149631c395618870e2ae63ec38ee18bb0e2d3616129b61c7ba44d8730ed1d61c57745f712ac384498cb0e3f1622c385258f30e18e62cc38ab98d30e133624c38b4d8e30e14a628c384318284a618708931061c7ffc7e873e5d17a1c7bb46e87167d13a1c79f47687097d15a1c55f466871d7d11a1c2f5c7a8708f716a1c7bbc6a87169f12a1c54fc72871ebf14a1c56fc62870b2f10a1c20147c87267d1721c31cc6c8708731321c242c74870a8b1521c5d2c648714cb1121c7b2c7887152b1621c28e468870c391221cfe0c708714b518214a10e3a2a1e549821c5ed440873b8304af4fe0e2b922f8393868de0e46022b8293c1c5ad4770709e51d304ae0e5bfa33838ea288e0e4a063d8394c18b60e2f52358384348960e139e39838b6285eba5307080118c1c7dc4430715811f41c54a45d0717e51b41ca3f44d0709e91d41c28245507084b1941c292c4507164b1e41c59cc590715731a41c2dcc49071d4b1c41c5a6c51070cab1841c746441070a131f81c59545e0709551b81c7b844e070ab51d81c22545607080d1981c3034460716491e81c74445a070c511a81ce2545179250384008e40e3ee229038f748c40e18b2210386258f80e14962e038b258d80e139e260384b98e80e2ae62a0385b98c80e2d8a220385158f00e2dd62c038b4d8d00e195624038bd78e00e154a280385098c00e18f220038ec28fff612c62ffd85048dff6296227fd8fc48eff62b022bfd8f368cff62fca23fd855a8f7f6112a165496fec7dc46bfb08f112fec324c73fb3fdd14fec311463fb0a4510fec7d4c7dfb3afd177ec28246dfb1d891e1e49bf6761a093a9d7ec200455fb1ecd197eca3f445fb15811e7ece3f459fb1ee91a7ecadf449fb24650ab34e3f63b5220fc947ec54a461fb09e11f3e483f62f523f7d84e78bdf61322377d8ac189df639b23b7d9a7c8c56256fb0c4b19bec292c46fb09731ebec55cc5afb16eb1abec5a6c4afb0a6d1cbec284c52fb1e2d18bec7e8c42fb09830e594f9f613d22e7d8e8c8d9f673e2084a933ec200474fb1f8b153ec552c64fb082b113ec2cac78fb1ceb163ec226c68fb09e9123ec7ba470fb0a13143ec584c60fb1e29103ec54a47f7b1da917dec7e8c6f7b09c313deca774777b158115dec29cc677b1e7311dec59cc7b7b097316dec5e2c6b7b1f4b12dec742c637939bd84ad8a6f62b4e2b3098dec7dc4437b0c391f5ecc2f45d7b2f3d1b5ec75144d7b16a51d5ec2a94557b1d85195ec2824457b1d891e5eca2f4597b095b1a5ec27ec497b1fb91c5ec7e846b4128bd8f2d8c562617b1fa11a6e482f6159a3f3d8b5a825b25e7b1f711b9ec23c44e7b27dd1d9ec273c567b0ba9199ec5ebc467b383d1e9ec29645a7b1fc51a9ec23144a7b0b191c9ec2824527b1ee1189ec7424427b08891f1ec25b45c7b14b51b1ec57244c7b2c3d1d1ec256c547b16db191ec3144447b1e911e1ecc68462b12c3d84788d0f62c76243d94208edd2707b1f99141ec2a94607b1685101ec57247fbb156517eec541c6fbb22e918ac49f7617323bdd8b348af7610f233dd855288f762d0a3ddd8ec18b7762b9235dd9e6e897762aca39dd84ad8541a53bb080118eec7c8443bb17a91f6ec21a45dbb09cf1b6ec5ebc4dbb1dd91d6ec5b1455bb1655196ec279445bb2b5d04af4f37618f62cdd8bbd8cda269bb0c01126ec7e9471bb2301146ec569c61bb0ba7106ec256c7ebb175b17aec27ec6ebb0b5b13aec7ee476bb16310aa04ad7611e2335d8f2a88d76296a3d5d84c88b5762b92355d8ec18957654aa395d901a8a5767432315d847c885762c2228409f2ec20045cbb1f711b2ec224c4cbb36ed1d2ec27a454bb1ee9192ec54a444bb1da91e2ecca7458bb0c731a2ec20ac48bb1ceb1c2ec226c50bb35f5182ec284c40bb16131fcec7fb45f3b1dc31bcec57ac4f3b1deb1dcec5fac573b167319cec25cc473b0b731ecec5a2c5b3b1d0b1acec766c4b3b1d731ccec294c533b158118cec78cc433b16331f4ec2c845d3b15211b4ec2a944d3b0a6d1d4ec5924553b0c8905044ca761002229d86008f27611262c9d8fff8d27610e6249d8f358e2763ed6289d84f58c2762b02209d96da8fc763fda)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xc4b1af5c2a6c4bd7162b1cf5c7dd453d709e918f5c7ba443d70a131f75c2a945dd717d11b75c28cc4dd70a631d75c586455d71e711975c59a445d70b89052c4f3ae17e62ceb86358d3ae39d624eb8fba8e3ae14da28eb99b885f4261d71f711075c224c7ed70a4917b5c73146ed73349053649dae11263b6b8e668adae159a336b8b0f88dae6ad63d6b85298b5ae54d6099a9ab5c224c4ad70c331cb5cceac52d70a1318b5c78cc42d70a631f35c7abc5cd70bf91b35ce9ac4cd7361504f44e9ae3c52226a9535c31cc64d70b2b0b2a489ae70d63c6b85528b1ae1456346b84b9891ae3e5616549c35c5a1450d70c931835ca2f440d730bd1fd5c9c345f57095b1bd5c7d4c4f5708671dd5c300c10652bab8b098ceae2d3623ab8ab98f6ae1156165496d5c20046b571f7112d5c224c73571fff14d5c9d2c635729c310d5c8e547d5709e91755c7ba46d5736c31355c78a4755715291555c76a465571ddd1155c577479570c691655c7b7469571fa91255c29a4715714e11455c2b8461570b671055c7d9c7e5709e71795c779c6e570c171395c585c765715171595c2bc4665709f11195c5b9c7a570ae71695c284c6a571ce71295c2fe47257089b1495c326c62570a9b1095c5a6c7c571e9b1715c77646c5716c51315c31cc745716731515c25cc645715731115c2dcc78571ff31615c2f2c6857099b1215c296c70571d4b1415c586c60570a2b1015c5bac7f9708ab17e5c782c6f972ecb13e5c972c77970a9315e5cb72c67970acd11e5c27f47b973c0b058c4b72e14da35cb8a968872a4b9708931ce5c294c53970ac518e5c2e14154921cb8ad88fb2e3ce236cc9765c224c6d9709c31365c770c75970a531565cdd2c65970a6d1165c54cc79970aa51665c5a1469971d831265c264471973a191465cf37461972a211065c256c7e9730bd17a5c541c2ac9374b84ba859524e9708011da5c7dc45697089319a5cdbb446971fed1ea5c27a45a971ee91aa5c27ac4a9715eb1ca5c77ac5297092918a5c31cc429716731f25c25cc5c970c0b1b25c226c4c97178b1d25c7d2c54971d9b1925c284c449716131e25c908c58971dc31a25c75d448970a531c25c25c450971e331825c28cc40970a631fc5cf9745f171ce11bc5c2b844f171d011dc5c29642cd12b8b8ef68ce2e17da238b848b8f62e186e2d8b8e768d62e6dda258b9c568e62e13d2298b84948f972631728d310c5cda2c7d1709171745c30dc5ca5368b840089a2e3ee23a8b84498aa2e4816328b8f4088a2e2ca23c8b84a88b22e2aa2348b8f008922e6d66388b844d8a22e1936308b8b4d8822e18e63f0b8b398bc2e2ae6370b84f589c2e13363b0b852d8ac2e2b16330b8b6588c2e14d63d0b85258b42e1156350b84f48942e3dd2390b97598a42e29ea310b847a8842e10ba3e0b8b668b82e3fda360b85548982e14a63a0b8eee8a82e2bba320b8f6e8882e11723c0b8f2a8b02e3f8a340b8ad6874ca481708011c05c7dc4501708931805ceacc40170a811ff9c58045fe71d011bf9c2bc44fe709f11df9cdacc57e7089b19f9c326c47e70a9b1ef9c5a6c5be71e9b1af9c31cc4be716731cf9c25cc53e7157318f9c2dcc43e70b8b1f79c532c5de70bcb1b79c7eac4de709eb1d79c266c55e70a5b1979c5fcc45e7158b1e79c5b2c59e715cb1a79c29ac49e70a2b1c79c5bac51e70a4b1879c22ac41e71e0b1fb9c27a45ee71ee91bb9cbacc4ee72c731db9c5b3456e70a5319b9c99cc46e71d6d1eb9c77745ae715dd1ab9c31a44ae71edd1cb9c2aa452e7163918b9c868c42e71d331f39c7f145ce708b91b39c55d42ca926738ff68e9ce2e522a738fc28c9ce154a22738a628f1ce3e8a16689639c29b468e727b31239c7fb470e717291439c217460e71cf51039c5dd47f6717d117d9c31d46f671ff50f3849ece11263bb38eb68aece18d233b38fd488ece15523db398d98b6ce2a6635b38a96896ce154a39b395388a6ce3a7208f498d9c224c43670a531f59c2b1471912eb38be18da626d6716131359c5f0c44253ab39e498aace716632b3863988ace3f163cb3844d8b2ce3dd234b38509892ce2bba3d229c59c224c516708731859c242c41671fab1f99c27ac5e67099b1b99cdf4c4e6733331d99c584c566724d319724ccce10022333864d8f4ce15362d338b4d8d4ce2ce6253384b98e4ce2ae6293385358c4ce2dd6213385258f8ce11562e3385368d8ce13d226338f748e8ce68662a338ac08c8ce14d222338f908f0ce3fda2c33842e85952686708011219c224c70670ac11419c7b0460671f751019c73d47fa70c7517e9c770c628137d3840089f4e3ee23bd384498af4e3d9a33d38b6688f4e14123dd385298b74e398a35d392698974e193639d3854d8a74e2d3631d38b398874e12e63ed38ab98bb4e2b9636d3851589b4e14963ad385528ab4e13d232d38f7488b4e3f0a3cd38b948b34e165234d39c3687fb249a70a131c69c218c7a4528d384498c34e2dee20d3900c8fd4e3f162f5384258dd4e1896275385258ed4e18e62b538b398cd4e12e623538ab98f54e13362d538ae58d54e145625538b758e54e2d36295385098c54e2c2621538ee18f94e10463ae29729c20046ca73c931329cd38c74a71ced1529ca70c64a709e91129c7ba478a715dd1629c29a468a71edd1229c284c70a7089b1429c326c60a70a9b1029c31cc7f27167317c9c25cc6f27087313c9c242c77271fab15c9c266c67270a6b11c9c5bac7b27158116c9c2b046b271ec112c9cba4c73270a6d14c9c7dd463271cf510c9c31d47d271dc312e64ba4e3ee236938f6689a4e2d9a3a9394fa8aa4e141232939bd888a4e398a382c9e49c200459271f711a49c224c49270b651c49c239451271d9f1849c540441271f6d1f89c884c5e27089b1b89c326c4e270a9b1d89c5a6c56270c731989c59cc462709731e89c55cc5a27090b1a89c266c4a27158b1c89c29ac52270a2b1889c292c422709e91f09c2aa45c2708231b09c53d44c2717751d09c7c2454271d391909c5b345845) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2f678fb88dd9e462a27678f388ed9e12e22b6785578cd9e17f2236785378f59e11622d678b988d59e5daa158092b3ce2643cb539678be38a59e39b631678a6d8edc242cf15c71f33c256c5ccf15071b33c57242ac9266785d38e99e2eb62a6785ad8fdc264cf0a031133c200c74993c6786018b19e3ffa3a4c9a33c2ea418b1246798e08e19e5412286795f08a3d260cf156d1033c569c7f4f0ba717d3c256c6f4f175b13d3c589c774f0bc715d3cf304168533a7840088e9e3ee23da78a708b69e15c20b189ad3c224c4b4f0c2b1cd3c326c534f215b05524c69e133621a78ecd8fa9e18e62ea784b98da9e3f1626a78ef58ea9e758e2aa78f748ca9e13d222a78e738f29e3f5236f09653c74a413d134a784008929e3ee238a784498a29e29c230a785708829e39ce3f2792138bc9e3dd2372784f489c9e3f523b278e948ac9e3fda332784f588c9e18e63d278aa58b49e113633c69a93c224c4a4f1cd31c93c570c5959292784498c49e3f16212785258f89e18e62e278ab98d89e13d6262784cd8e89e2d362a2785298c89e2c26222785098f09e2b862c278b3187fb2684f1d230b094909e112638278fc58a09e1096302785258809e18e63fc78b398bf1e2ae637c784cd89f1e3a963bc78b4d8af1e14a633c7858c88f1e29a616129ee3c27a45b8f1d2918e34d71e14da25c785098e71e3c5a29c78fd1872ca638f080110e3c27a47d8f1ee91763c54a46d8f1fa91363c5ea45e8d3ac78f398ab1e189632c78ef588b1e13d23cc78e948aa1a598f1de11a344d31e100224c784f48e31e3dd228c78a948c31e3a5220c786348fd1e10d22f47907687fb26e8f15830fac49d1e10023b478fb88ad1e13e233478a7888d1e448e3d4785c28b51e154a35479de48951e1056394785158a51e18e6314784b98851e13d63e4786258b91e3e56364784f48991e3a523a4795438a91e16ca32478bb285952448f27871e23c2a94588f0c2b1a23c28ac488f16731c23c25cc508f171b1823c312c408f0a9b1fc3c27a45f0f16131bc3c24a44b0d27878f428ee1e730e2b8786398ce1e3f162387858d8f61e11362d8784f48d61e2c2625878e948748a730f089314c3c27ac630f099b10c3ccbe47d0f0a531743c29b46d0f1e6d1343cca1c750f3307064d4aa1e61da1fec9943c2004450f0a131e43c584c590f08631a43cdc1c490f0b651c43c5d94510f1f6d1843c748c410f171b1f83c59cc5e0f172b0b2a4dc1e3fda27078e948ec1e13d22b0784258cc1e2ce6230785b58f41e2d6a0bcc9683c5f1c6a0f1cdb1283c536c7ee139078b5d8a41e13f6310784d487ee2420f08011f03c224c5c0f1fff1b03cc62c4c0f0a191d03cb3b4540f2b8b1903c8bec440f0bc91e03c7f24580f17671a03c2404480f20191c03c7e2c500f084b1803c312c400f0a4b1ffdc31cc5ff716731bfdc25cc4ff715731dfdc266c57f716f319fdc752c47f7161b1efdc28ac5bf716eb1afdc5a6c4bf70a131cfdc584c53f71dc318fdc294c43f71e331f7dc58cc5df70aa51b7dc29b44df71d851d7dc2b3455f709fd197dc5f843a3122fb84008f3ee3ee22cfb92ed8d3ee3d0224fb85288e3ee3be228fb8b8b8c3ee18ae20fb84ab8fdee2dae2f7b8eeb8ddee146e277b8f008edee16022b7b8e788cdee3de2237b96ed8f5ee41762d7b91dd8d5ee18e6257b84f58e5ee3fda297b94e18c5ee472a217b8f748f9ee3b2e2e7b8ed48d9ee2bba267b86348e9ee3f522a7b85098c9ee2f2e227b84cb8f1ee15362c7b85fc8d1ee3bb2247b8b628e1ee12e6287b85158c1ee154a207b8b428feee3b062fbb9e6e8deee12b627bb8ae48eeee2a0e2bbb8ab28ceee4e1a230091ddc224c7b771f8b16ddc20ac6b770b2b12ddc226c73771ee914ddc2a9463770a1310ddc584c7d770b85175dc57746d771fed135dc908c757715eb155dc77ac65770975115dc59cc79770973165dc74ac69771d9b125dc294c71770c63145dc58cc617723fd0f36482ee11263f3b8fe28bcee4276373b863989cee3f163b3b844d8acee3dd2333b850988cee2c263d3b8aee8b4ee3c66353b8ee1894ee3fda393b85298a4ee3bd6313b84b98766a427708931f1dc7ffc5c771e4b1b1dc2f2c4c7709eb1d1dc7fb4547729c3191dc7ba4447715dd1e1dc31a458771fa91a1dc284c48771fe91c1dc2b1450770c9b181dc2a4c407715331fedc59cc5fb70a6d1bedc5bcc4fb71d4b1dedc586c57b70acd19edc27f447b717e1058c4f76e2cc222d096edc73ac6bb72dad0b754976e100239db84498a76e5b5631db8eb28876e16ca3edb8bb28bb6e11ca36db8af389b6e2aae3adb8bdb8ab6e12de32db8b8f88b6e153e3cdb85cf8b36e2a0234db8f808936e15da38db95d58a36e138630db8ee18836e10463f5b85178bd6e4ed6375b9d0d89d6e51363b5b8ea28ad6e3f8a335b9f2d88d6e14da3d5b8e758b56e2dd6355b86398956e12e6395b84cd8a56e1536315b85298856e3c660a129f2dc7dc45cb708931b2dc54cc4cb70a531d2dc266c54b7159b192dc5e6c44b70c731e2dc59cc58b70b731a2dc7e2c48b7154b1c2dc31ac50b71ceb182dc226c40b7178b1fcdc5c2c5f3709e91bcdc7ba44f371f751dcdc25b457370a1319cdc282447371e291ecdc76a45b3708791acdc23444b370b091ccdc52d453371fa318cdc742443371eaf1f4dc59a45d372c3d1b4dc2fe44d3717991d4dc256c55370b19194dc27ec453716271e4dc53f459371fb91a4dc30e44937270d1c4dc29146029289b84498c26e7236209b85368fc6e66362f1b85098dc6e2c66271b85298ec6e67e22b1b9e648266a6637089b118dc2a6c7a370c73168dc25cc6a3732f9128dc28ac4be1391b8fb88a46e39d6311b8f758846e18e63e1b85b98b86e1216361b8b158986e4be20a089d0dc7dc454370893190dc53c4443730eb1e0dcf3ac58370c731a0dc2e2c4837174b1c0dc266c503732f9180dc294c40370a6d1ff5c2bac5fd716eb1bf5c7bac4fd716731df5c25cc57d70b7319f5c5fcc47d70a6b1ef5c282c5bd7) (ReplayFast.packedGroup 6 0xc0318d7c30b42fa921af863d8fabe2af62d949757c31ec6f1936af86268bc5a4d5f16271d57c249c555f095b1957c5d6c455f15a71e57c5a9c595f0c4d1f504d2be100224af84858e2be3a1628af86398c2be12e620af8fc58fcbe16562f2f8f398dcbe3dd2272f92b187952765f08011597c77e4665f08bd1197c25547a5f1ec104f44b4be168a34669a97ca73c4a5f2b971c97cc8bc525f3e2f1897c242c425f262f19a74f8be6b9e2e2f90178d8be1336262f8ef28e8be18e62a2f859582552645f1ceb1117c5bac785f0c731617c25cc685f08731217c7cac705f26d51417c2554605f15e50ff6480be10023fcf9ae78bf3e133637cf8ecd89f3e18e63bcf84b98af3e3f1633cf8f1588f3e16563dcf8f398b73e6d9e15809ae7c7dc44b9f08931ce7c91c4787129cf8ef58c73e427221cf84b98eaa27d9f1f711767c9584112536cf840089b3e3ee23acf84498ab3e12aa32cf8f2a88b3e3e2a3ccf8f908b33e3dd234cf85748933e2e4a38cf842e8a33e3cda30cf84b68833e3fda3f4f8ef58bd3e4272374f84b989d3e102a3b4f8ecd89582569f1f2d05044cd3e1002234f84858f53e3a162d4f86398d53e12e6254f8fc58e53e1656294f8f398c53e3bd6214f8ac08f93e572e2e4f84aa8d93e3caa264f8f8a8e93e3e42300e9527c2004649f348f1127cd43c789f238f1627ca13c689f258f1227c242c709f3f8f0e854a13e1002304f84cd8813e3b363f8f86398be3e12e6378f859589e3e3ce63b8f8ef58ae3e2b02338f95cb8a10a471f3e8f1ec7c963c5b1f099b1ac7cda3c3b35258f92388e63e12da298f92388c63e41621e6c90c7cae5c4ead3e8f84858ba3e3a16368f863989a3e12e63a8f85958aa3e3bd6328f95cb88a3e12aa3c8f928a8b23e3fca1fec9a47c2004491f1ceb1c47c5bac511f0c731847c25cc411f08731f87c27ac5e1f1f2b1b87cae5c4e1f09551d87c7954561f25151987c7454461f1fed1e87c7f942b012d0f8f028cd5a6a1f1f711287c224c721f154d1487c753418d9310f8f608843e12e63e0f8f95825525c1f08011b07c53044c1f1cc11d07c27a4541f261504aa4c83e11720aa89107c7dc4781f08931607c5534681f1d4d1207c78fc701f0c6d1407c92b4572d300f8ff68803e10ba0ae89ffbcbbdc5fef29f71bfbc307c4fef1fb31dfbc30e457ef1eb519fbc9bdc62b123f78a94854627bef164d16fbc919c6bef3f1712fbc750c73ef3b9716384a7de136631f79884887de154a3ef79664827aa5def35d71b7bcabdc41ed26f78a6d8ebde6e022e96957bc26cc65ef0aa5117bc20ac79ef0a2b167bc31cc69ef0973127bc27ac71ef0c4b147bc2a6c61ef34d7130c483de10023f77860f8bdde3f6637778f0289dde51ae3b77925b8adde736e3377979b88dde18723d77933b8b5de3f1635778b25895de18e6397785b98a5de13d631778655885de3fda3e778f2a8b9de12aa36778f8a896da4cef08011d3bc27a454ef1ee9193bc8edc44ef0b2b1e3bc31cc58ef09eb1a3bc7fb448ef2a871c3bc7ea450ef0a69183bc31a440ef178f1fdbc233c5f6f15811bdbc5abc4f6f0b291ddbc5b14576f082f19dbc2114407923b784008f6de3caa2db784aa8d6de3e4225b78bf285602736f087314dbc75cc636f0c7310dbc2dcc7d6f1f8b175bc2cac6d6f17eb135bc7ba4756f1fed155bc7ea4656f1ddd115bc233c796f1e55165bc7764696f14b5139b492de17ca38b7959b8a2de2c9630b785b9882de19563f3784aa8bcde296a3737861c89cde666231589d9bcc45c16852b3784008ccde13d223378f748f4de64b22d378e948d4de3e5225378fce8e4de105e29378bc78c4de108a21378bec8f8de2c062e378b388d8de686e263786398e8de10e62a378ac08c8de144222378bd48f0de7e9a2c3797748233a686f0bf3121bc20ac706f0c6b141bccf5c606f17d1101bc2a947faf1dad0e7a4bf5e100237d78f9089f5e16423bd78b2a8af5e5dea1e7099ebc7e2c47af0b2b1eebc27a45baf085d04aa4d75e151a25d7861c8e75e171a29d78ac68c75e183e21d78fd98fb5e3c0a2ed78bb78db5e3d1a26d784778eb5e4e122ad79e908cb5e654222d786538f35e12b62cd78ad38f52269af3bad126bc7e742c2538d795cb8255251af33570bb74c35e2f1a20d79e908fd5e4e122f5799508dd5e737a0ca693abc94543fd93b5785aa8535256af1f9d04f44cd5e2c9a23579d888c5627aaf08f116abc7b8c6aaf087112abc313472af171314abc329c62af16a710abc269c7caf095b172bc5d6c6caf1cdb132bc58ec74af0b07152bc28ec64af2a21112bc5dc478af1565162bc30c4591934578b1d8915e147631389c2bc591441192857856685dd260af2f97102bc7fb47f2f1f3d1f7a4be5e3a7a3d789bcbc7ba44f2f26150f2a4ee5e56522c2895cbc7cf4672f1d3d0ff648e5e2a461cf49ecbc5ea42b012d9785668d25a6b2f0c9312cbc7c8c732f1e1314cbc7d4c632f16830b1e4865e2a123e9785e287d4a5d2f1e5b1b4bc2d6c4d2f095b1d4bc5d6c552f1627194bc2e9c58e122978ae38f25e12b62c978b138e25a692f1cb5124bc24b418d938978ea18a25e78ce0b42984bc750c412f2b8105a14fc5e742e0c92978bce45c6e2f0b43138bc589c762f0927158bcaf84662f095b118bc5d6c7a2f28f5168bc569c6a2f16a71ff34945e16ba15a89c8bcc704522f1ffd188bc300c422f3a4d0ea14f85e2eee2e178b7b8d85e6c922018930bc31cc3d953a178ae38a85e178e321784ad8885e2eb63c178b138b05e194e341785d38905e3a86381785a18a05e3e2630178b898805e3ba638c09ff3c55b45fcf0c931bf3c7c4c4fcf17131df3c328c57cf1f2319904cf9e100223e78f748f79e13d22de784348d79e1652158092f3c750c73cf326705a14a79e192631e784d68879e48ce3ee78ea18bb9e168636e7961489b9e194e3ae785538ab9e12b632e78ead88b9e2b8e3ce78ad38b39e168e34e784e38939e58e238e79b148a39e13ea30e78be9858b241cf1d5d04d44fd9e1002))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5a4184fe9a9062fc21718a520c21cce4831e732920c31ccc48309732120c73acf8831d9b2e20c25b4d8833ecf0f3653106aa027441939b951062eae64418e6b911066d5e0b96bc20d5e04b0832f973420ccd3c908379813820cae5ca0831fed3020c2f9412a94041bf409fe06aa025f81a7c09be0611ae2736a7c0cf7dcef031757168755e06a7026781848591e063a167b81863996e0612e66b81859592e063bd6738195cb99602a703798131c0cae5c870365813ec0c2cacbb031f2b36c0c31cc9b0309733ac0c266cab0316eb30c0596065f2e4581964782552f30309eb2cc0c77acd3030c7324c0c25cce3031ceb28c0c766cc303096d20c0de4043cd97e8184eb97a0639be6e818e9793a062c9a7681855195a0662b2668192b38f1628d0308013d40c23c4b5030c933540c7ffc95032f6f3940c8f7ca50371013140c280485033bef3e40c31ccb9031f8b3640c552c99030b2b3a40c75aca9030a1b3240c887c890315eb3c40c77acb10316733440c25cc91031d2b3840c742ca1031d9b3040c91c48103096d3f80c79b4be031ccd3780cfb3c9e030c393b80de404ae0375013380c53348e031e5f3d80d1004b6032dff3580cfaa4960309e93980c793ca60308953180c7cf486030c553e80c7304ba0338f13680c27f49a032bbf05e65d4065b7e55018beb9940679ca45019bee8589af2031f712c80c224cd203152d2480c74b44e617101840094406669e61018ac09040673fe7e018f9e97806572e6e0184f5938063bd6760186399580612e666018fc5918063c567a018595968063b366a0192389280612da72018f3694806399a62018f16908067d9e7c01840a9700618aa6c018f0a930063e4274018a7495006187264019edf9100611e27801864996006119a68018a66920063cbe70018e6f940063c0a60018b26900065bfe3fff8f278bffe125237ff8e9789ffe15463bff84988affe3e2633ff84fa88ffe154e3dff8ead82d1a5bff16031affc2d0c4bff2f291f064e7fe16fe29ff91d78c7fe12e621ff84a58fbfe16962eff8b558dbfe3b3626ff85aa8ebfe48e22aff84b68cbfe3cda22ff8f168f3fe7d9e2cff9b3f8d3fe165624ff86558e3fe18e628ff85b98c3fe13d620ff8b258fdfe3dd22f7f84f48ddfe14d2277f8bd48edfe3fda2b7f8e948cdfe1872237f9cbf8f5fe13ae2d7f8f2f8d5fe3c9e257f973f87b3a72ff2dbf14bfc5f5c62ff155f10bfc553c7cff15cf173fc264440dd367f8400899fe3caa3a7f84aa8a9fe3c2a327f8f8a889fe2e2a3c7f8f908b1fe3dd2347f8fc5891fe18e6387f8fd58a1fe13d6307f843a881fe3fda3fbf842e8befe2f3a37bf8ece89efe757e3bbf861c8f6fa577f1f7119dfc2224477f0c890b8c4f6fe737e2dbf9b5f8d6fe11ae25bf93d785d5a737f156d14dfc324c637f177d10dfc7df47d7f3ce5175fcadc43a6936bf99fb89afe5a1e0a5e9d5fc23c4557f0c93195fc2334457f14cd1e5fc797c597f1cdf1a5fc5f7c497f157f1c5fc79fc517f1f8d185fc23fc417f1d7f1f9fc53fc5e7f1cff1b9fc2bfc4e7f16ff1d9fc7bfc567f09ff199fc57fc467f1dff1e9fc2ffc5a7f177f1a9fc5ffc4a7f16031c9fc7dfc527f1e4f189fc2a8c427f1d2f1f1fc85245c7f31c91b1fcdc644c7f0b450ff44e8fe10022a3f926f8c8fe13ae223f8b5f8f0fe13662c3f8efc8d0fe117a243f90838e0fe1872283f97b78c0fe12da203f8f368ff7e47be2fdf93ef8df7e63be158093efcefbc77bf0c7315efc7e2c67bf0b2b1d9748f7e10e63ddf8eb98b77e18e635df85b98977e3f1639df85958a77e2fd6221e98efc200443bf23af1f6fc25cc5dbf1d9b1b6fcf37c4dbf2e9f1d6fcb17c55bf1e55196fc27ac45bf1f211a0a4f37e12aa2cdf9e4f8d37e4e2a0b2a926fc837c71bf1df9146fc54dc61bf17bf1b9b4837e10023f5f97b78bd7e703e375f99a789d7e723e3b5f86398ad7e10e6335f84f588d7e13363d5f8ac08b57e572e355f92388957e12da395f8f368a57e53ea315f861c8857e5f3e3e5f962f8b97e12aa365f84558997e19563a5f8ab98a97e16e6325f8b4d8897e2c963c5f924c8d04258bf08011a2fcba7c48bf1e551c2fc7c5450bf1f21182fc7fb440bf1ee91fcfc5e7469192f9f8a9b8de7e2f7e279f84008ee7e793e2b9f974f8ce7e3caa239f8f8a8f67e3e422d9f8ff68d67e3dd2259f8bce8e67e1496299f8ab98c67e2d36219f8b098fa7e67ee1f5e974fc5cac6d3f0cab134fc59cc753f0b73154fc24ac653f164b114fc8c6410293c9f84008b27e12aa349f84558927e1956389f8ab98a27e16e6309f8b4d8827e2c963f1f8f748bc7e13d2371f8f9089c7e14d23b1f8bd48ac7e6822331f8ff688c7e3f9e3d1f8faf8b47e3a52351f84c88947e40de1f4e9c8fc2004523f1f8b188fc78ac423f0b2b1f0fc887c5c3f17eb1b0fc2dcc4c3f1d731d0fc5604543f36cf190fc22f45fdd221f95cb8f07e67ae2c1f8f748d07e3caa241f8eee87fb2703f3bef140fc31cc603f1f8b100fc2cac7fdf3b2f17f7c54dc6fdf1f5f13f7c5efc675d3bef84008afbe3ee233ef844988fbe12163def84f58b7be133635ef95cb897be48e239ef84b68a7be3cda31ef9d77887be14123eef8ee68bbbe191236ef852989bbe2a6624ee9d77c200455df1f711977c224c45df14f11e77c292459df32f91a77c274c49df0aa51c77cd92451df0a2b1877cc43c13d120ef8fb88fdbe18921f1097b7c20046edf1ceb13b7c5bac76df0c7315b7c25cc66df087311b7c27ac7adf0c4b16b7c7cac6adf2b9712b7c255472df23af14b7c27a462df1ec10ac0485be129a3e6f8f6b8b9be39de366f849f8dcda4cdf352f1d37c883c54df350f1937c73ac44df271519174f1be2cfa2c6f85eb8d1be3dde246f8a9f8dcda70df09e5142b4a1be125237189837c5d543e69206f8b018febe3c222faf9ac68debe711a0b4293d7c78147bed3baf8bbd87362575f17f50fba4cebe187233f691d7c20047b5f0c4b16d7c7cac6b5f1ee912d7c7c843ca939af8aba82052535f) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x96d27c8c79b4ef2309cd2bc8ca394cf231fed23c8c27acf7231deb2dc8c31ccd723097325c8c226ce7231d9b29c8cff8414256391af5082d5a872309553ec8c7954bb23081536c8c78ac9b23092b3ac8c31ccab23167332c8c27ac8b23084b3cc8c7fb4b3231ddd0f745a6468d22499184b99c6462dd6519184b698646b52241918b099fa462d365e918ab99ba4614964e9184558f75aed231f8b2b48c2cac443d66918b25827a28d230c4b3d48c7cac7bad5a9184499aa462f3a4a918e699ca4612aa529185e698a462e5642918b3982daaf9231ceb2e48c2bacd92316eb2648c31cce92316732a48c25ccc92309eb2248c24acf1231f2b2c48cae5ca6c16891857c922463df270918bcb94246a4221d96b048c2004812375113f88c2d94be2317653788c555c9e23096f3b88c2c7cae23171f3388c327c8e230a9f3d88c767cb6230b9f3588c315496230b2b3988c7caca6230c733188c25cc8623090b3e88c266cba2316eb3688cd73c9a235ea10b0f5d44610025511b1b099446179245118fe49e4463e2e591184db9a44612ee49118abb9c4462eee51118fbb984462dee41118f7b9f84612025e1184769b846b1c24e118ff19d84685c256118e7c998462e4a46118b129e84615f25a118afc9a8463df24a11855b9c846b7c214b6a908c3004c42308f12108c5934f8230aa32e08c24c4d8233b112608c7c4ce8230ca72a08c2a9cc82309a72208c256cf0231d5b2c08c736cd023163b2408c551ce02315fb2808c2d1cc0230a3b2008ca884ffc317712ff0c76c4dfc3087127f0c5ec4efc315092bf0c29d4cfc3154123f0c3114f7c338690afa56f863ee26be1861c92f86bd4273e1968794f863f6e63e1863b90f8613ca7de1907097786417a6de185669378618aa75e18e759578615d665e18639917862ce679e18555967863f5669e18bf9927863a9671e18ad59478614d661e18b8d90786b5c27ee1a37097b86cb426ee18e7a93b8618ea76e18be895b86122a66e185848ed5a8dc308933d70c534c2a455ae1925c9ab862a324ae1848a9cb862e6e52e18b3b98b86108a3d56a170c8064f9c31f8b2e70c312cd9c30c732670c25cce9c3090b2a70c266cc9c316eb2270cd73cf1c35ea10fdb563863bee68e184d9923863bf270e1845e94386420e60e1900c903863f167f61842597d8618966f618b2593d8618e677618b3995d8612e6676185b991d8612167b6184cd96d8612566b618b7592d86195673619ae794d86102a0954b1b0c55b486c30c933eb0da984bac3174336b0c2b0c9ac316c33ab0c2d4caac31e3732b0c22fc8ac315bf3cb0c99bcb2c31db534b0c30e492c3566138b0dd984a2c3167f30b0c26cc82c31df93f30cbdbcbcc323df3730c25b49cc366610f365d9863c0a1d12ab30cdf74194d66618400919862cfe7a61845e96986420e2fdeb530c224c94c370213930c7d0ca4c314c33130c2e4c84c317933e30c58dcb8c31fef3630c52fc98c31dbf3a30c5db4a8c31ced3230c564c88c34ea12c305e186f34257a0ac30d8184d0c31cf92430c77e4e0c34da1053f54186cb4275a0b030df68480c375a13fd0d9684bf4309df37d0d5e849f432d0f053f5de862e5a0894abd0c2004cf4308bd23d0c584cf74336ed2dd0c226cd743169b25d0c31cce743157329d0c21ccc74308ab21d0cecbc2b017da1bcd09768614fe6da18f0293686ab4275a1af5082d7aab434a2132d0c82f48b4327a11c375e686100259a1845e9a6862c2649a19b769c6863dd251a18b4d986863e4241a18ab99fa8611561e54af50c30e4dd4317b519fb53a86136676a18a9295a862e4a66a1853f91a8618727aa1b41096a8610026aa18f0292a86ae4272a1850094a863bca62a1b25090a862b9a7ca18af09728694426ca19c37932862ba274a18b359528655120a88b250d288489431f713c50c2b34b143386f3450c31ac91430a6b3850c31cca14316733050c242c8143152b3f90c5cacbe430aeb3790c28249e430c553b90c8fd418d95721840099c86bc42472196879ec8613be5b2184f29ac86159a4b219c379cc8618d65321853598c862cd6432186399f4862ce65d2184b99b48610e64d2185559d486109655218b95994863de645218ed59e4862b025921862a9a4863a2a49218f909c48616aa51218a749848629aa4121846a9f8863c320be0af10c2004dc431f712710c53c4ec4315cd2b10d9084cc430c732310c21ccf4431f6b2d10c5604d44372212510ccd5c13bd722184f2948862eea62218535908862ce67c218b959708615d66c21862a9308618da74218b8a950863a2a08acb210c31ac88432d0f3c10c277cb04309e50bba5a08657ee0b5ea410c2c442cb17021847894086192660218eda9008612fe7fc19e3797f06549e6fc1933793f0642de77c1ae6095f063e0a67c1844291f062cae7bc1861c96f0697826bc18b9299b029783080139e0df304a7830a1f31e0c77e4878308bd3ee0c841cbb832f6f36e0c8f7c9b833c4d3ae0c9f7cab831f8f32e0c56048b8341c13ce0c2cacb3830cab34e0c31cc93830b7338e0c27aca383164b30e0cf31c4c3141c184009fb063caa5ec184aa9bb063e424ec1962f9db063dd256c1920a827aacd830a252360c5494f58324712d60cd924d583099b2560c766ce5830c732960c25ccc5830b2b2160c77ac443d7cc18f02880f2b9833a3f3660d1a0499831cf93a60c5c94a98316253260c7be489830c3924605e30641c258c1bc209a3068e827d40a460c23c4e1830c932860d0104c18320e12060de104fe8347412fa0df504de834c4127a0c5d34ee8314cd2ba0c797cce832dff0f2751d0610027b41850096d062fca6b4184aa92d0618aa73418e9e94d06572e6341844a90d0667b215eabea0c2004ba83334f36a0d29049a8315813aa0dc504aa830c7332a0c27ac8a832b973ca0c7954b283095534a0c7c5492830be50ff65c5063ffe51418579985063f1641418aa59f9063c565e418e759b90614364e4184b69d9066d9e56418b66999063d9a46418f9e9e90611d2) (ReplayFast.packedGroup 6 0x15c934c4c9c3493134ad138c4df224a3130a6d30c4d5a2483130a533f44c22b4bd130a493744c2a949d130ad33b44c7b4c18b95689844999a262c66468984999ea262a665a8985529aa262cb24a898b3c9ca262d0a52898fe798a2614de42898b628ff72f9131f712e44c224cd9130c932644d9c24e9130a532a44c2f34c9130c332244c3224f11308892c44c7c24d1131f532444c2a94e1131d452844c7d14c11314c52044cff74fe1316392f84c7fa4de131e452784c2914ee1317392b84c24643b1d6709844991c2639a67b098b6983172b6131f713584c224c96131ee53984c2654a613179d3184c767486136ff13e84d1824ba1315ad3684c28349a1369093a84c274caa131dcd3284c2a948a130a093c84c2124b213178904505a4263ee2490984499c42614a6510985e69842629e2410986449f8263e125e0985529b82612e24e098fa29d826298a56098f5899826192208a0a304c7dc4f41308932d04c324cd4130a6d2504d0024e4130a092904ce9c4c4130a532104cd504f8130c332e04c54ccd813163f2604c2a94e81316852a04c7614c81309852204c7d3cf0130aaf2c04c9c34d01309312404c7e34e01316032804d2b44c013380d0fa9500263ee27ff1862497fc63f1208a0b7f8c7dc49fe308933bf8d2fc4afe315ad33f8c58cc8fe30a533df8c2d8cb7e315d335f8c74b47a314bf184499cfc614da53f1b6f898fc6152643f185b19f7c62ec65df1855885832dbe31f7126f8c224cebe30a532af8c2f34cbe31e3322f8c3224154979f18ed4967c62f5269f18434927c63f9e71f18537947c63b0661f184c8907c62d8a277cbf78c2004bde308bd3778c841c9de34b713b78d6dc4ade35cf13378c27a48de31ee93d78c7e74b5e31f293578c584c95e3089b3978c5a6ca5e30c733178c55cc85e308733e78c22ac6ac55cf18fb89b3c611264cf18fc59d3c6109654f18625993c6149644f186399e3c62ce658f184b99a3c62ae648f184cd9c3c616d650f18515983c62dd640f18b4d9fdc62c265f7185099bdc62b864f7185299ddc62c6657718f1999dc614da477185529edc619120bccadb8c2174d6e3179d127652dc65bb67371bd3894dc63dd26371af3890dc6eae27d718534975c681626d718ff6935c64e2a1e2abab8c2004aae3507132b8c56048ae308733cb8c75ccb2e30c7334b8c2dcc92e31e2b38b8c226ca2e317eb30b8c205482e30a133f38c9eb43fd95e7185959b9c611564e7186399d9c62ae6567184f5999c62d3646719b5687fb2f4e31f712d38c224cd4e31f8b2538c312ce4e30a4b2938cdbb4c4e30c732138c25ccf8e315732e38cab0cd8e31f6b2638c28ace8e3169b2a38c2a4cc8e316132238ca49cf0e30ad32c38c734cd0e30aa52438c29b4e0e30a490456541c6ef62607184f4901c614967fb19b7697ec62ae66fb18aee93ec62d360a12bbd8c2004af630b2933d8c7b048f6316553dd8c7774b7631fed35d8c27ac976315eb39d8c31cca763167331d8c2c6c8763089b3ed8c74acbb63161336d8c284c9b6308953ad8c748cab63080d1a93596c6100245b184499e6c63ffe59b18ba19a6c62c6e49b18ff79c6c6297e51b18edf986c62eda41b18e769fac62b265eb1853f9bac616be4eb19b769dac6117a56b19afa99ac6420e46b1861c9eac613d25ab18f749aac611364ab1864d9cac62d3652b18f1498ac618e642b18b399f2c62ae65cb184399b2c63c964cb18ba59d2c6123654b18495992c6115644b184419e2c62b9258b1a0589a2c62b0248b185949c2c6115e50b18402982c667766f30a058c2004fe630a012f98c7c8452296f31840093cc62b0277319d1695cc62a526731859491cc62fd27b31845796cc6108a6b319fee92cc65c6a73318ea294cc63a22633184c890cc614b20bcebe98c224cba634b513698c2acc9a631fb33a98d84c4aa631ded3298c2fb48a631f433c98c2e4cb2630c373498c5db492631ced3898c29fca2631df93c30584c6ec6241318b3e9f8c617ae5e318f779b8c62a7e4e318adf8ceeaec637cd12b18dab44cc6372312318c555cf463096f2d18c5c7cd4630a9f2518c2e7c67757231be18948c615ae623184bb908c65ede350ebe18c2004b86354313618c2c5c986309013a18c23b4b1c154318400990c63ee2443191ef9e0c6b7a258318f009a0c639e24831849b9c0c6117a50319083980c6d3224031a1c89ff4616565fd184559bf4619564fd186399df462ae657d185b999f4613d647d18b4d9ef462c9631acade8c7dc4d7a3089325e8cbdbce7a3096d29e8c79b4c7a34ad121e8c22f4fba321072ee8d2744dba333d726e8d1a44eba369912ae8c31cccba3097322e8c3224f3a31dcd2ce8c266cd3a30a2b1b8852746100271d1845e94746420e61d193ef9074687227ed18ac097b4616566ed1865593b4618e676d185b995b4613d666d18b2591b4644d21fecbd68c287cb5a3153731685ab463bf24ad1850f9cb462a6e52d18b5f98b462f7e42d18b3f8ceeaf9a364d12e68c77e4d9a30abf2668c217ce9a309372a68c77dc6a5d64d1840091346c1a278d185b2963462eca68d1858f9234610be70d1862a94346117a3878b068d7d4481a30ad73fa8c25dc4cdd5f5184009bd46f6a24f51b3a89dd46162e5751848096382cea3352f23a8d0144126d7b51847696d4659726b51849b8d4ba96a3080139a8c7dc4a6a3609131a8c5a0486a31e813ea8c2944baa3165136a8c55449aa317f13aa8c315caaa316d732a8c575c8aa31dd73ca8c30dcb2a30a3734a8daf0492a3639138a8d5944a2a31f5730a8db94482a35a513f28cb2e4bca32d0f049b5b94639f24e518efc9d946d1220936ab28c82f4cca30acd2328c2794f4a33e4105755694680a26a51849b929463c0a7251a62894946572e625184f5909465af27c5186399714629ae6c518e759614298a370513a28c7caca8a33e793228c25cc88a314d73c28c5bacb0a30c4d3428c82f490a323570fab5c14612aa505184f29814666ae1f56a028c224cff2308bd2fc8cb76cdf23))))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xc73354cc59cc95330973394cc2dcca5331f8b314cc78ac85330b2b3e4cc57ccb933080b364cc5a2c9933096b3a4cc742ca9331d9b324cc5fac89331ee93c4cc7fb4b1331ddd344cc7ea491330c69384cc5774a1331655304cc2244813308153f8cdf924be331e75378cc283413614f1986009dc663a8257198a9499c66165247198fa79ec66155e5b1984229ac66426a4b19971a9cc6612f6531985488b9a2c6330801218cc2804fa3362e92e8cdf864da330c73268cc21ccea3309eb2a8cc7fb4ca330a69228cc7ba4f233084b2c8cc592cd2331673248cc2dcce233092b288cc32acc2332755208cc5b34b8317e198400978663f166e198f1593866165676198f749586614d266198590918662a427a19a058968663fda6a198af5928663bd672198b399486612e662198b45908663a167c198ecd9f922b8331f71360cc224c983308733a0cc242ca833174b320cc27ac8833099b3c0cc7fb4b0330a53340cc29a490330c33380cc7ba4a033084b300cc592c803316733ff4c2dccbfd3092b37f4c32ac9fd327553bf4c7b34afd36ee9050459fa6100247e98fb89efa611265be9a9749afa614024be9b1749cfa613d253e98fc598fa6109643e98b259f7a618e65de98b399b7a616e64de984399d7a6121655e98ba5997a613d645e984cd9e7a6125659e986559a7a63fda49e993aa9c7a614d251e98f66987a62d9a41e985049fba614a65ee986199bba6398a4ee9b5749dba62ada56e9a56899ba68a0246e9a7d49eba685d25ae9852e8550ad5d30b032574c760ce5d348210fe754ba6f9d262e98f1e90ba695a233f6be74c2004b9d31f713674c224c99d309e93a74c7e2ca9d3084b3274c312c89d3164b3c74c31ccb1d316733474c25cc91d30b733874c21cca1d3090b3074c792c81d309eb3fb4c266cbed31f7337b4c752c9ed316cb3bb4c2dacaed3161b33b4c5c6c8ed30a2b3db4c32acb6d3158135b4c7fb496d3716939b4c734ca6d309d331b4c773486d316d33eb4c2a94bad30a0936b4c75149ad317453ab4c2314aad32ec932b4c7fa48ad30aaf3cb4c8fdcb2d3080534b4c7d3c92d315c93c945c5a6100251698fb8985a63ffe416984fe9f9a6a4d25e698bf29b9a62d824e6985e69d9a6124656698644999a6577e466985529e9a629725a698fa79a9a62b924a698ea29c9a68a520aaea934c5954c4d373a92134c2774f8d316dd2e34cba4c17996c698449931a63ada74698b4e951a63e7a6469bd24911a613d278698fc5961a62c9668698639921a616e6706984cd941a619566069bd64901a6b5527fa9a1d497ea614a66fa9861993ea6192677a9938695ea695a267a98fa991ea618067ba9a28096ea6766e6ba98aa192ea63d063554b9d4c7dc4a7531f0931d4c2224138143a984699f6a683525da98f149b6a63a524da98b949d6a63e9e55a98557996a62c0645a984229e6a6426a59a984bd9a6a62af649a984ad9c6a63ab651a98ad3986a63c4e3014a0d4c2004fd5309e92f54c7e2cdd53084b2754c31cced5316732b54c21cccd531feb2354c5604f5531fe5338456aa610026aa98fb892aa6845272a9b49494aa618e662a9843990aa612167ca98a95972a62b026ca98f94932a63fca74a984f4952a62caa64a98425912a6189678a9844a962a62ce668a984b9922a63a9670a98b65942a63fd660a98515902a62dd67f29853697ca63a5a6f29850493ca62f0a7729855295ca62b9267298ea291ca6ba527b298ace96ca614466b29855792ca6100a7329a56894ca67fba6329842290ca63e9e7d2984f085c62ba530c5d3694c2bf49a531f4f3a94d14a4aa530aaf3294c27442971452984029e4a6108a5929a5688ff72d25308012494c7e2ce2531ceb2894c7e6cc25309e92094cc964fc530a6d2f14c7e74dc53085d2714c74a4ec531f292b14c2e74cc5316552314c5604f4533a712d14c574cd4530a732514cc804e45316732914c74b4c4531d2b044a508a610027c298449970a6df926c298639930a63f1674298e75950a613d264298536910a610ba78298f94960a62caa68298ac0920a614e670298f39940a62ce6602984b9900a63a567fc98ecd97f2662820894b7e4c20049f9308933be4c21ccaf93099b33e4c56048f930a533de4c7ca4b7931fe535e4c27a497935ec90b2a5cf26112653c985f298f262caa43c9a6e49f72613d25dc98fc59b726bd923c60a6e4c2004eb931f9d2ae4c7ca4cb93158122e4c21ccf3930a732ce4c31ccd393167324e4c31ace3931ceb28e4c74acc393177520e4c29b4fd9317f5044a57b263f166ec9862593b2618e676c984b995b262a5666c98b7591b267d9a0894bd64c2004b59308933564c2804959379f13964c7ba4a5931f8b3164c212c85930c4b3e64c292cb9930c733664c59cc999309733a64c55cca99308733264c23cc899309f33c64c7fccb193090b3464c2a2c91931e4b3864c5d2ca19314cb3064c7b2c81931fab3fa4c79acbe931f6b37a4c7c6c9e93099b3ba4c5fccae931d4b33a4c5b2c8e930a6b3da4c2dacb6931feb35a4c216c96930a2b39a4c5baca693160b31a4de924869366493ea4c2f94ba93165536a4c57249a9317213aa4c5c54aa931d2132a4ca9c48a937e493ca4c29b4b293177534a4d012492930c2338a4c2abca2930a5330a4c201482934ad12b445f9263ee25e4984499b9262b5a4e498f669d9262d9a5649969482822cc931ddf2324c21d4f8917a498f14969263a526a498b94929263e9e7249855794926108a6249909a909266fba097abe24d7624b8933f673624c5fe4989308053a24c29bca8930aaf3224d0124889348493c24c288cb09315853424c77345821484984499c12614a6504985e6981263e8a5788a024c224cff130a6d2fc4d9e24df130a5327c4ccbe4ef1315332bc4c2614154967898fb891e2611267b89854996e2614466b898ac292e26154a73898ae994e26149263898ece90e26115a7d898b8a85952bb13080136c4c7dc49b1308933ac4d6c24ab13165532c4c5c848b1317153cc4c7484b313) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4f04af82c2eecde0b1ffb2782cb5543af177058ab695c16103a67058e5e91c163d067b059c4b96c162c4e6b058f1392c162a4e730584ad94c163ab66305846d90c1618f67d058bbd974162ff66d058f5d934162af675058afd954162e0e65058f0291416c40a7905862896416132269058acb9241618327105a082944162aca61058b429bfe2820b1d453f02c5a94bc0b66053702c2e5c9c0b09b93b02c26a4ac0b16030acc598162a72460592a49e8163d2e5a0596a49a81642924a058fcb9c8163b5252058b7187de2c40b1e112102c7644f80b1e972e02c2064d80b09a92602d8014e80b1d452a02c5a94c80b09b92202c2e5cf00b1e852c02c24a4d00b0aa52402cd924e00b082b2802d2fe413d160058ab29001629b27ff98b4297fe62b2e6ff9abfc93fe63f2e77f98b7185de2aff30b4533fcc2ea48ff30aa53dfccd924b7f31ee935fcc20ac97f3271515cb5cfe63bb653f9a03c98fe639b643f98e5e9f7e63a4e3896aefcdd6e4dbf3657926fcd97e4ebf31e5f2afcc5d7cd2f165f98ab6917e6192679f9b6bc967e62e8669f98561927e62d8671f98f61947e6183a61f9848e907e612a67ef9ab3097be62b926ef98f0293be6162676f9bb3095be63c7a66f98f3096be28df33dc73d7cc7a146c915af99a819abe6517a4af984ad9cbe62d7652f984fd98be62a0e42f998ac9f3e63f425cf985b89b3e63ae24cf98aad9d3e616b654f98ead993e62eb644f985dd9e3e63ef658f98ffd9a3e6120e48f98b3d9c3e6542a50f98637983e62ad240f9adbc9fde618a25f798f089bde62e9e4f7984d49dde61032577985dc99de6539a477986579ede65a9217ceadbcc2644d6f31e9125bcc5f3ce6f317c529bcc2d14c6f30ba921bcc5594faf31ee92ebcc5a146c916d79acdc935e6397a75798f41955e68a021d42b2bcc23c48af30c933cbcc7c14b2f308853e605a5e68a024979a8bc9c5e69d723158a8bcc72f47e1961798600905e611e27e798649979e63b026e798608939e6178276798be0959e63b8266798628919e613227a798f48969e62a126a7994d7929e63ea672798471949e6a8f262798e59909e62a6a7c798f1a971e62c7a6c798aea931e63cd274798ffc8c8a2a8f316a5323cc7a9488f309c53c3cc5624b0f31d13343cc24e490f31fcd383cc26e42f4550798e85981e67c423648a03cc5b6cff731ddb2fdcc256cdf731cdb27dcc571cef731d27309c55ee62c7667b9849d91ee612b67bb98bad96ee62c4e6bb985e3984e297731f7139dcc224ca7733ac731dccc69c877309733edcc294cbb731d0b36dcc28ac9b7314c5130d5d6e62ada55b98649996e616fa45b98bbe9e6e68a021542acdcdeae462b169b98ab6926e6192671b98561946e62d8661b98aef906e63c0a7eb9ab3097ae62c9a0b12b75cc308c2ee94eb98ab69dae629b656b9999899ae639b646b98ade8cb42f573156d2d5cc796cd57314db255cc256ce5731cdb295cc589cc57317c7215cc2a74f97315bd2e5cc7ff416856cb98400932e6149674b98455952e63dd264b984f4912e63bba78b98f6085952b1731ee9345cc27a49173085d17eb5c2e6100250b98fb8982e62b0240b984399fce614e65f398f399bce618e64f398b399dce612e65739860599ce63f16473985959ece63a565b398e859ace612e24b398f389cce613d253398f8498ce610ba433985049f4e62caa5d398f9882252da73156d269cc324cea7316c32a9cc7b0cca7317cf229cc31bcf27309912c9cc5b14d2733155249cc7fe4e2730b79289cc580c54a961398ab6904e6712e7e398ade82a72bc73156d371cd7a849c731cbd3b1cc56f4ac730a9d331cc5f1c8c731cdb3d1cc536c62b15a3984009a8e611264a39a1ec9c8e62f9252398b7b988e6120242398b809f0e611da5c398b769b0e67bd24c398efb9d0e63f1654398425990e61896443985259e0e62c965839845e9a0e6420e483986399c0e62ce6503984b9980e62ae6403985b99ff662a565fd984cd9bf6612564fd98b759df662d3657d9865599f66102a47d98b099ef6614265bd98b2a9af66112a4bd986319cf66101a53d9852998f6639a60a6ca1ecd96c4fbb37ef12eecc7d7cdbb30a1f26ecc54dcebb316bf2aecc5efccbb3167f22ecc30e4f3b36c692cecdde64d3b360d924ecde7c4e3b362e928eccd054c3b3156d20ecc224cfdb309eb2f6cc206cddb3099b276cc7fb4edb31f5d2b6cc29a4cdb31f15236cc7ba4f5b30c4b2d6cc25ccd5b316eb256cc29b4e5b342e9296cd2b44c5b3270d216cd1404f9b335552e6cc2974d9b31543266ccc054e9b30b032a6cc234cc9b33fe105ee51366112678d984c2963663ba268d9855292366297270d98a99943662c4637b0b06cd8ba481b308013facc5724beb37c5937acc56049eb34f993bacc27a4aeb31f8b33acc312c8eb30c733dacc25ccb6b309f335acc5d2c96b309eb39acc266ca6b316eb31acc7fb486b30a6d3eacc7d74bab320ef36acd4964c2b14d5984499d5663ffe55598549995662b0a455985529e5662e8a595985a29a566115a495985419c566162a51598eb182f72c2b3156d20acc224cfcb34ad12f2cc9c34dcb34501272cd0ba4ecb335552b2cc2974ccb31543232ccc054f4b30b032d2cc760cd4b308d3252cc7f3ce4b321090529549663b5262598fd49096618d27058be2cc21ccb8b31d73362cc31cc98b30b733a2cc7e2ca8b317eb322cc7ba488b31fed3c2cc76a4b0b31fa9342cc31a490b31f5d382cc7f3ca0b30a6f302cc5b1480b34ad13fccd0ba4bf33315537ccc7ff46aa94f998f1493c62ef3315ad2bccd9fa4cf331e2923ccd8c64f73362e92dccd7a64d733257525ccc7d74e733559929ccc54a4c7334f1921ccc7d3cfb3317a52eccc8f54db3324b526ccc7844eb3316031aea55666100265998ac09166610e67999863996666181669998fc5926663c56719985959466612e261998f74906663bba7e999cd785952bd330801374cc57249d334f193b4cc5604ad330873334cc29cc8d331e733d4cc75ccb533) (ReplayFast.packedGroup 6 0x6115348ac7cbc922b0929388ac7744a22b16230a5c584567fce411598ac9f8563ae25e158aad9b8562e924e158ead852eaec2b1f712b0ac23c4cc2b156d230ac224cf42b1fff2d0ac2824d42b1d89250ac5424e42b1611290adc054c42b0aa5210ac5a14f82b1e852e0ac2e14d82b5fe5260ac7cbce82b0a532a0ac2a74c82b0c31220adc494f02b15c72c0ac7334d02b095b240ac2cec2b1170158fb8940562f12601584249005614927fe5bf24829b2bfcb089337f2c324c9fcb1fff3bf2c5a14afcb1e8533f2c2e148fcb1f2f3df2c294cb7cb0c3135f2c328c97cb0c3339f2dc494a7cb1f5331f2c733487cb08333ef2c5624bbcb1e6736f2c736c3e754de584009d7963ee255e5bbd299796190245e58a709e79615c259e584049a79616ce49e584f39c796182e51e58b0b98796122e41e58a8b9fb962c025ee585f39bb9618724ee5b0d291b92edcb0b032b72c760ccdcb0a590e7351b963a2e7ae5845e96b96420e6ae58bf392b96677672e5bbb294b9629fa62e58b0190b963ffa7ce58a7397396beca6ce58fae93396feca74e58ff6953966dda64e584f59139613d278e5863996396125268e58aa592396163670e5844d94396163260e58b0990396170a1d22bfb2d73c4594d5f658ab69bd96153a4f659aaa88a5aeecb75652bb2c739ccecb1d8323b2c2644f6cb15432db2c589cd6cb1d2725b2c256ce6cb1cdb29b2c58ecc6cb1ddb21b2c8f54facb0c512eb2c3044dacb1e1126b2c58444c69756585cc95596b2ca6565857391596e4ca79658f419e6e2b2cb496534b2d73c464b1496584499c5965bb65165bd38985963dd2416584f49f9963f525e658ff69b9967ab24e6584f59d9962bd656658639999962ce64665844d9e9962c265a65859c9a99617864a659ad38294ae4cb08932932c54e4c4cb5fa52132d1f14f8cb169d2e32cb76cd8cb7a712632c7ba4e8cb09e92a32c7ea4c8cb1fed2232c27acf0cb0c732c32c262cd0cb0b1b2432c226ce0cb0aa92832c584cc0cb1d232032c2a4cff4b0b851a5357e96148a6fa5900693e966fba0866bbd2c7dc4af4b089333d2d06948f4b094d3dd2c5534b74b1d4d35d2c7b5c974b097739d2c73bca74b093f31d2c7cfc874b08bf3ed2c597cbb4b0a6d36d2c73ac9b4b16eb3ad2c31ccab4b097332d2c27ac8b4b0c4b3cd2c2a6cb34b2b9734d2c27a4934b61a538d2c2afca34b24d714b6586963f665e38a0d2d68e4fd4b1fb32f52c30e4cd896ea58ab693a96192676a58ffe95a96180626e8b352c224c8d4b4bb93d52cae5cb54b09eb3552c77ac954b0c733952c25cca54b082b3152c766c854b33cd05525f2963ee25ca584499b2963ffe4ca584949d2963d0a54a596a499296c44a44a58a789e296ae4a58a58f9e9a296572e48a584f59c29617d650a58639982962ae640a585659fc9614365f25b2929bc9639964f2584fe9dc9629a622c8ab92c7dc4ce4b08932392ceb1cf64b3dc72d92d2ee4d64b09732592c7e2ce64b084b2992cbb24c64b0b4b2192c31ccfa4b16732e92c534cda4b17192692c532cea4b16cb2a92c2c24662965258fc5914962a96792584159649629d269259437924962f320aa4b892c7dc4a24b09eb3092c77ac824b0c733f12c25ccbc4b1ceb3712c742c9c4b2b4f05365d8967b8e56258fc5998961096462586399e8962ce65a2584f59a8963fd64a258ff69c8963a52522585f283172c44b1f712112dd094f84b2b972e12ceb1cd84b3dc72612c25cca0f174258fb89509613d664258ef59109618e6782584b996096105668258e8588482904b08933812c2e14a04b0a533012c766c804b31a73fe2c25ccbf8b1deb15cb5bf1611c61d12a7e2c7d4cef8b0c032be2c7c8ccf8b0c2d041951f16749a3e2cbde2c23c4b78b0c9335e2c26b4978b098939e2c7f4c145953c58e8482822c78b1ead0ba450f1619267dc5845d977162b4e6dc58ba4937163d5a1f52bae2d8714ab8b389732e2d84e48b8b15433ce2c56f4b38b15c734e2ce934938b095b38e2c7c8ca38b09fb0edc587162ada41c58b139fb163c4e5ec584ad9bb163ab64ec58ae39db162bf656c59ce682a72cd8b0c012362c23c4f58b5df92d62c7544d58b0b512562c5d44e58b1e092962c2424c58b1f172162c5f5cf98b16372e62c78dcd98b0b812662c2104e98b16092a62c5d5cc98b73f92262c5724f18b77052c62d3214d18b1e05306252316177670c58ffd9431612d21d78b062c55b4818b69853fa2c7514be8b16a537a2d69149e8b0c513ba2c2644ae8b159733a2df5148e8b61393da2c2a74b68b162735a2c789c968b1ffd39a2d2114a68b095b31a2c756c868b2eaf0f4b5f5162b8e5d458ee39b516178e4d4584ad9d5163ab655458bad995163fb645458b5d9e51612f6594584fd9a5162c4e494585dd9c5163ff651458b3d98516712e4145860c9f9162ee25e4584899b9162a264e45950a9d9163b7256458fcb99916172e464592a49e9165a921e96ad22c55b4d48b1e112522c7644e48b1e972922dee14c48b15972122d2114f88b0a9d2e22c571cd88b095b2622c5aece88b09fb2a22c589cc88b09a92222ce25cf08b09b92c22c78f4d08b46f905cb521162d3a70458ade94116712e60458f13901163ab67f858afd97e16739a6f8585cb93e16429277858f4295e163f526785855291e167dee1fecbdc2c760cb70b1dc535c2c5b14970b558539c2c56f4a70b389731c2c589c870b095b3ec2c76ecbb0b0c7b36c2c5dec9b0b15693ac2c2064539955858ab69961619264585854e9e6167c5a59859bb482f1ad30b156524c2c5a14e30b7c8528c2c760cc30b099120c2c3144fd0b1e112f42cef54dd0b095b2742c7f6ced0b16bb2b42c27eccd0b0a072342c589cf50b38972d42c550cd50b17712542c56f4e50b0c032942c544cc50b09a92142c2ee42a897c858acb97216b10a6c85abfc87e5a990b15073a42c5c1ca90b095b3242c236c890b15c73c42c549cc2715885af829a2163ab648858ee39c216c27250858b139821612b640858edd9fc162ff6))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5a0d8ae99a836154a4a0d85369c8363b86520d8ea298836e02a420d8f169f03618fe5c0d85049b0369eea4c0d8e849d03612b6540d8b1d990362a12440d8f4898452f01b58352c06ca1bcd01b1d6d2406c788ce01b76250ff4540362ada600d8fff900363dbe7ff5b31c97fd6153a6ff58b4e93fd614ba77f5968795fd6b7ea67f5a5b8831fa8feb1d4f3dfac240cac715bf58fff9afd63c7a4bf5845e9cfd65a1e0c7ea9fac55b4c7eb1fff21fadebd4fbeb0c7f2efac22f4dbeb6ef526fad2dc4ebeb169d2afad73c4cbeb7f6522fac2a74f3eb09e92cfacc964d3eb1d4f24fac571ce3eb1e2928fac7cbcc3eb1e1120fac2114fdeb095b2f7ac25ec3b316ef59b4593bd6143276f5967695bd6b06a66f593a591bd66eda3dc2bd7ac55b4b5eb1fff357ac7f8c95eb6255397ac5724a5eb5661317ac781485eb270d3e7ad98e4b9eb0a9d367ac5a7499eb7dd53a7ad1ad4a9eb1f2f327ac328c89eb42493c7ad5ad4b1eb1d4f347aceb1c91eb0973387ac742ca1eb0c8b307ac28ac81eb16eb3fbacdf749ee95f758ac09bdd62fca1654a7bac23c4eeeb156d2bbac324cceeb16db23bac27ecf6eb15072dbadf9d4d6eb095d25bacf164e6eb766129bac2dc4c6eb315921bac2d6cfaeb1f5b2ebac5d6cdaeb08db26bac24eceaeb1efb2abad45d4caeb16a522bac3114f2eb0a452cbac5424d2eb1f5324bac7a44e2eb1ead308a545d62aca61758edc905d612f20938bf3ac23c4bceb7275373ac31449ceb0a913b3ac7a44aceb3159333acd6848ceb0b5b3d3ac7ee4b4eb175b353ac311494eb093b0a845c9d63ee252758478989d63dc242758b089f1d662b25c758ec89b1d62ab64c7585ad9d1d63eb654758ead991d62eb64475846d9e1d629765875849d9a1d63df648758a849c1d63b1250758504981d63b0a40758f669fed615125fb585529bed614da4fb584689ded63a8a57b58f1699ed6177247b58ba49eed63b620938addac224cd76b1fff25dac7fb4e76b09eb29dac57acc76b0c7321dac59ccfb6b1f8b2edac5e2cdb6b1ee926dacf71ceb6b34c72adac76a4cb6b1dcf22dac59a4f36b1faf2cdac2644d36b16c524dadf864e36b0a6d28dac9954c36b095b20dac541cfd6b15652f5ac5a14dd6b0aa5275adc054ed6b1533056255ad63c2266b584229c9528d6b08013d5ac7ffcb56b5835355ac753c956b1e11395ad74d4a56b1fed315acf564856b09eb3e5ac57acb96b1deb365ac5fac996b0c733a5ac59cca96b0973325ac2dcc896b1f8b3c5ac20acb16b1ceb345ac286c916b1f9b385ac5a2ca16b1d0b305ac75cc816b1ee93f9ac27a4be6b1dfd379ac78a49e6b0b293b9ac5604ae6b17a9339ac773c8e6b09913d9ac3144b66b16db359ac7b6c966b095b399ac756ca66b163b319ac55ec866b5a953e9ac5a143b315d358fff9b4d6517a4d3584ad9d4d62db6553584bd994d63b0e453586289e4d61322593598ac9a4d63b9e493585ad9c4d63f5251358bad984d63dd24135849d9f8d62ada5e358fff9b8d63f164e3584259d8d6189656358639998d62ce6463584b99e8d612165a3585459a8d613364a358b0d9c8d610b652358515988d62dd642358efe9f0d6b52a5c358b429b0d6130a4c358ac29d0d63b325435997c990d62eba443585369e0d6399a17d4ac1ac7dc4d06b1e85241aceb1ce06b0929281ac25ccc06b09e9201ac742cffab1e8b2feac28acdfab16eb27eac766cefab1f8b2beac212ccfab364923eadc054f7ab0c732deac59ccd7ab0a0925eac27ace7ab16cb29eac7b34c7ab1fed21ead136414d97dd58ab6977563ffe6dd58f6f937565a1e75d58b2695756114665d584ae91756162679d58fd19675696aa69d58f9792756b5aa71d58ea794756758e61d5a4aa90756eaaa7ed584b997b5618e66ed58a7593b563a3676d58ecd95b563f5666d58f3591b5610367ad5843a97352b5ab1e11356acdf7495ab16db396ac25eca5ab0c51316ac266485ab31593e6ac264454195cd586499b3563ffe4cd58f429d356758e54d5849499356472a44d584b99e356109658d59b249a356145648d58b399c3562e3650d5a3aa9835611a640d58fa99fd5639c65f558a719bd563f5e4f55841f9dd5618d25755858a99d569ab20a0ca3aac224cf6ab0a532daac248cd6ab1f45176452d5612627355945e94d5612b663558fed90d5613f67d558bb89755617726d5598ac935562af23c0cbaaac7e2caaab1e2b32aac2cac8aab1ee93caac27a4b2ab1ddd34aac54a4522949558ff69c55613d651558af59855618e641558b399f9563f165e558f159b95616564e558bc59d9563dd256559ee399956698e4655a058859a2f4ab1e112d2ac2114d4ab1599252acdc3418a172558f5487662a4ab1e290ecc589563c7a42558f9e9f1563b2a5c5595cb9b15613d64c558af59d1563bd654558639991562ce6445584b99e1561596585584159a15618d648558e759c15614365055858d981563f3640558b459fe563a165f958ecd9be562b924f95937e9de563ffe5795bb8a99e563a9e47958efe9ee563c225b958fb89ae562ada4b9584499ce56192653958fff98e56acc2439596879f6563c0a5d95b31c9b6563dbe4d9593869d656153a5595965799656107e4595ad4a9e6562d0a5995bb4a9a656141249958e969c65614da51958e66986562d9a419585299fa5618665e958fa99ba5616464e95a7d2820caed2b1f712b4ac5c24cd2b1ecd234ac5e14f52b098511cb56a563ee26a95847892a56112672958fff94a56154a62958ea290a56e02a7c958504972563a126c958f66932562a1274958536952563d2264958a999125618a278958529962562db668958aed9225611a670958ae99425612b66095846d902562c467f15a1e297c562e0e6f158f9793c56108a2128bb8ac23c4ae2b0893338ac7ffc8e2b56613d8acb43cb62b1e05358ac7b7c962b270d398add854a62b1d09318ac7614862b1ecd3e8ac5424ba2b0aa5368ac29b49a2b1e913a8ac7514aa2b1e2d328ac54cc8a2b0a533c8ad98e4b22b) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x581d85049a07614a6481db80a9c0763962501d861998076154a401dbf249ffb63ea65fed8b429bfb62a424fed8a819dfb6a4aa14e8abf6c7dc4cfdb089323f6df7b419257bed8fb896fb611266bed864992fb63ffe73ed8ea094fb69dda63ed8efe90fb6b3da7ded8536977b63a5a6ded8a96937b6141275ed8529957b611a665ed9d38917b63ea679ed84e19bf12b3db1f7134f6c7b3493db16cd38f6c2824a3db1fe130f6dc05483db0aa53f76c7e14bddb0b293776c2f4413814eed8fb89dbb63ffe56ed850c99bb6a5da46ed8f669ebb6a9da5aed85049abb63e5e4aedb80a9cbb63d0a0aa4a976c7dc4c5db0a6d2176c74b4f9db152d2e76c2824d9db33f12676c5744e9db09e10544553b6112664ed8649913b62d9a78ed8529963b6186668edbc3687d4a91db08013876c7dc4a1db08933076c324c81db1fff3fb6d4e34bedb652d37b6c2f949edb784d3bb6d4cb4aedb15c933b6d59848edb42493db6c7814b6db270d35b6d3ab496db1f8b39b6c212ca6db0c4b31b6c592c86db0c733eb6c59ccbadb097336b6c2dcc9adb08733ab6c242caadb0a8b32b6c54ac8adb1fab3cb6c7dacb2db099b34b6c7dcc92db16f338b6c5fcca2db088b30b6c29ac82db1feb3f36c586cbcdb085b3736c28ac9cdb16eb3b36c32acacdb16553336dc6b48cdb406d3d36c5604b4db08953536ddeb494db1d413936d0eb4a4db0a193136c294c84db73c93e36c30ccb8db1ecd3636c7d4c98db0a093a36dc054a8db0aa53236c7a1488db1f2f3c36c7c8cb0db28bd3436c256c90db16db3836c5aeca0db09fb3036c26a4fce9406d84009feb62e425fad8e909beb6db5a4fadbf2490122ef5b08012bd6c7ffccf5b158123d6c2254f75b43ad2dd6dcf24d75b0bfd25d6c7b34e75b0c5d29d6c7f84c75b1d7504e050eb62d9a7dad8536976b62fea6eb8b6d6c20049b5b1fff3ad6c2804ab5b171532d6c20fc8b5b2bf53cd6c3134b35b0ae334d6c87b4935b09c305895c6b6100251ad8b94986b63e5241ad8fce9fab643da5ead8ac09bab62e2a0c74a756c2004ed5b0c932b56c7ffccd5b1ee92356c27a4f55b32592d56c76a4d55b1e292556c7ca4e55b1d292956c7cbcc55b1d4f2156c2114f95b1e112e56c7664d95b15032656c7d4ce95b0c332a56c2e0cc95b5f2d2256c5604f15b08692c56c5ea4d15b1faf2456c773ce15b09c52856c2644c15b15652056c7364fe5b26690a8357cb610026f2d844993cb610e6772d8f3995cb618e6672d84b991cb616567b2d8ecd96cb62caa6b2d852992cb63e42732d8b6693722a65b08013196cd9b4865b09e93e96d62e4ba5b1f293696c56049a5b70b93a96c21ccaa5b4dc91535594b61926452d8ff69e4b613d6592d8af59a4b63bd6492d8bf59c4b62b92512da124984b63c0a412d86399f8b62ce65e2d84b99b8b616e64e2d93869d8b61316562d8fc5998b61056462d85959e8b618d65a2d8e759a8b62d164a2d8be59c8b63a56522d8e85988b63b36422d8eb99f0b63dd25c2d84f49b0b63b524c2d8f149d0b6c85a542da5c696f32c85b08012216c7ffcf05b1d4f2c16c7844d05b47cd2416c54e4e05b33e72816c2ca4c05b1faf2016c5604ff9b16e32fe6c5ea4df9b1dcf27e6c2644ef9b16c52be6c3144cf9b3895122a51f363ffe7bcdb5e687cbab79b0a192dda5af3610024bcd84499cf36192653cd8fff98f363a9e43cd85549f7363c225dcd84229b73614024dcd85609d7363d8255cd8ecc997362caa45cd8a819e736112a59cd8fa99a736186649cd85299c7362d9a51cd95d7829b2c39b080120e6c55b4fd9b1fff2f66c7b7cdd9b4c4d2766d5984ed9b70cd2b66d2dc4cd9b1fed2366c31fcf59b09eb2d66c5facd59b1e052566c5934e59b0c732966c2dccc59b1f8b2166c78acf99b0b2b2e66c75ccd99b1ee92666c27a4e99b40b12a66d1134c99b15812266de134f19b1fdd2c66c2ca4d19b0b132466c2a8c3e5d70cd8649943363ffe60cda7a69033618fe7f4d8f0297d364e1a6f4da5c69dd329e9b76f104005dd361002574d8fb899d362ada474d84499ed3619265b4d8fff9ad362c9a4b4d96879cd363fba534d858998d361386434d85519f5362e465d4d8f979b5363ea64d4d992c9d5367ab2554d8b94995361866454d8fc59e5361096594d86259a5362c96494d85299c53618e6514d8b399853612e6414d85b99f9362b0a5e4d84399b93612164e4d8fb59d9362d96564d842d999361456464d8b759e93619565a4d85529a9365d924a4d8a5c9c9362e8a524d8504989363e12424d84e89f13614da5c4db3c485602d89b09910e6c531363ffe744d8f1e95136117a644d863f911365a1e784da6c68324ab09b0c933426c7ffc909b658d3826d1e34a09b5d8d3026c55b4809b0c933fc6c7ffcbf1b663937c6c9c349f1b0a9d3bc6c5a74af1b4b7133c6d2e3418fd478d86499ee36871a5b8d93869ae36a71a4b8d85d99ce362b661f52a9c6c7ffcc71b6ef5063f50e3619267d8d8fff97636117a6d8d863f936361766758d8ad9956364e1a1f52b2c6c55b48b1b1fff3cc6d4fd4b31b14fd34c6c5724931b500d38c6d1fd4a31b156d30c6c224c831b0c933f46c7ffcbd1b0a193746d6c349d1b1e3d3b46c22f4ad1b2b973346c31fc8d1b09eb3d46c77acb51b0c733546c25cc951b1f0b3946c20aca51b1ceb3146c7e6c851b1d0b3e46c766cb91b56613646d98e4991b1e053a46c2a74a91b270d3246c5574891b1e033c46c744cb11b1f533446c2ccc911b1f333846c30cca11b1ce33046c294c811b1faf3f86c2e14be1b16cd3786c574c9e1b57f93b86c588cae1b1dcf3386c7cbc8e1b09913d86c9f549ee95b0d8fb89ac3611e24b0d8ab69cc361126530d864998c363ffe430d9d639f43612e65d0d8e859b43619164d0d8f459d4361296550d85a5994361456450d8b759e4363b36590d862d9a436f01a490d8f979c436acc2510db31c98436100a410d93869f836153a5e0d8aae9b8363c064e0d852e9d8363ea6560d86199983614a6460d85c29e8362d9a) (ReplayFast.packedGroup 6 0x1d5f23feda674f7fb16652dfec7994d7fb09a525fec2e94e7fb086529fec5764c7fb0bd921fec773cfbfb1d4f2efedf294dbfb1f2f26fed65f4ebfb09732afec742ccbfb0c8b22fec2d2cf3fb0a2b2cfec53acd3fb16eb24fec766ce3fb0c5b28fed95f4c3fb1edf20fed6fd4fdfb3dc72f7ec7e2cddfb084b277ec592cedfb0c732b7ec59cccdfb0b73237ec21ccf5fb092b2d7ec32acd5fb48fd257ec7334e5fb7cfd297ec31fcc5fb0931217ec7984b9f97cfdae7892dc2b9fb164d367ec2a8c99fb2d0f3a7ed93f4a9fb37dd1c83593f62ada44fd850a9e3f612ba58fd8efa9a3f67c9a1fb8a47ec7dc4e1fb0893287ec29b4c1fb447d207ec2a4cfefb0b852fbec2a94defb622527bec2924eefb08ad2bbed0df4cefb152923bec2784f6fb09192dbec2a24d6fb171925bec5e64e6fb311529bec2bf4c6fb0b1524aa50df610027d7d8ac0975f62e2a6d7d8b2a935f6102a757d8ece955f62f3a3a70b2bec59d48afb5c3d3cbec7f8c92f9597d8ef59a5f6572e3ac6a4bedfaf4e2fb3dc728beceb1cc2fb31a720bec7e2cfcfb084b2f3ec592cdcfb0973273ec31ccecfb16732b3ec2dccccfb1e8b233ec232cf4fb16eb2d3ec21ccd4fb1fab253ec27ace4fb0a6b293ec32acc4fb43bd213ec5a74f8fb0be52e3ec5954d8fb687d263ec29b4e8fb447d2a3ed0eb4c8fb2bf5375c511f61126787d8529961f63e5a4bb8b43ec200490fb1f71383ec224ca0fb1ecd303ec5b3480fb0a093fdec294cbf7b1d8937dec30cc9f7b47bd3bdec5604af7b0b1133dec5c84fc9147bd86499eef63a825bbd93869aef63ea64bbd8f919cef6517a53bd84ad98ef6717a3906a1dec2004fb7b1f712edec224cdb7b423d26dec7fb4eb7b15ad2adec7b34cb7b16cd22dec7ea4f37b0a092cdec294cd37b701524dec7c0ce37b165928dece0b4c37b0b1120dec2774bee97ebd860097af63ee26ebd844993af6192676bd8fff95af63c7a66bd8f9e91af63b2a7abd95cb96af613d66abd8af592af63bd672bd85f594af62fd662bd863990af62ce67cbd84b9972f62ae66cbd85b9932f617e674bd8605952f63f1664bd8415912f618d678bd8e75962f6163668bd8b45922f63b3670bd8435942f63ae660bd92cc902f6847a7f3d8e6697cf63d9a6f3d8b6693cf61412773d852995cf62a46673d8ec491cf618667b3dad1e96cf63a826b3d8a9492cf629d2733d8ed494cf61752633d8fd790cf64e1a7d3d8fa9974f63e466d3dac9e934f62dc6753d8e89954f6194e653d84ad914f63cb6793d9b048edd2b27b156d349edf8f4927b095b389ec58eca27b15c7309edd854827b1e03054e5f8f611e25e3d8ab69b8f610ce4e3d84199d8f63c06563d854e998f6720e463d85e39e8f618623018ad1ec2004d47b1581251ec87b4e47b0b11291ec31d4c47b1cb13f24508f614da7c3d8f169d0f2b87b1fff361ec31fc987b08bd29c65d0f63fc6543da21e990f64e1a62dca21ec2004f07b0a012c1ec5f94d07b1529241ed8f74e07b2b97281ec27acc07b0beb201ec31ccffbb15732feec7c2cdfbb154b27eec31acefbb0b1b2beec21accfbb52ed23eecafd4f7bb17752deec7dd4d7bb46e125eec548ce7bb08c129eec2e142e3163dd840090f767b8e7ddd9d63977763f166ddd8425937762c9675dd84b99577618e665dd8b399177616e679dd8ef996776191669dd85a592776119671dd8fd59477613d661dd8535907762e367edd865597b7641de6edda97693b763fda76dd8b2a95b7657ea66dd8fd491b762dba7add8bba96b763eea6add8b2c92b768dc272dd846094b763f8a1718b16ec200485bb1f713e6ec55b4b9bb0c93366ec7ffc99bb09ad3a6edd974a9bb3dc7326eceb1c89bb1f8b3c6ec592cb1bb0973346ec31cc91bb0b73386ec322ca1bb0873306ec23cc81bb09eb3faec32acbebb158137aec7fb49ebb0a213baec5ea4aebb1f5d33aec7c548ebb40093daec5954b6bb0a0935aed2ee496bb1ee539aec7424a6bb1d8531aec234c86bb57f93eaec7d4cbabb1faf36aec738c9abb439d3aaec2a74aabb0ca332aed4e748abb095b3caec27ecb2bb1d8734aec7b1c92bb0ca738aec28b4a2bb1d1330aec297482bb095d3f2ec5f54bcbb1fb9372ec7b849cbb08d105445d9761002565d8fb8999762ada465d86499e9763ffe5a5d8f1e9a9763b2a4a5d8aca9c976572e525d84f5989762bd6425d8bf59f17618e65c5d8b399b17616e64c5d86359d1761636545d8a79991763ae6445d8ac09e1761442585d8bd49a1768012485d85049c1763a12505dbb4a98176aff2405db3529fe763f5e5f9d84699be763ea64f9d8e719de7649fa579d8e5999e761706479da1ce9ee76153a5b9d86519ae763a264b9d86539ce7612b6539d8edd98e7612d22c3ca1cec23c4fb3b1dc72ecec2f1cdb3b1d5b26cec5d6ceb3b0bbb2acec7feccb3b093b22cec25a4f33b15092ccec76c411f1699d8400926762ada719d8449946761926619d8fff90676b09a7e9d8fae97a76103a6e9db0e693a7691da769d8f1e95a763e7a669d845e91a763b2a7a9d8aca96a76572e6a9d863f92a7613d6729d8af594a763bd6629d8bf590a7618e67c9d8b399727612e66c9d85b9932762ee6749d8579952763e16649d8fc5912762a96789d84e5962761056689d8e75922761436709d8fcd942762d16609d84b5902763a167f1d8ecd97c763ae66f1d8ae493c76acc2771db31c95c768492671d8f0291c764e1a7b1da1c696c76595e6b1d841f92c76f7da731d8ac094c76c43a631da48e90c7614da7d1dabf6974763c5a6d1d84fe934763da6751d846995476154a651d8fa9914763a8a791d85c19647611c6691d927e872ca923b1f71388ec224ca23b0c93308ec7ffc823b15ad3f0ec7b34bc3b16cd370ec28249c3b17e13b0ec294cac3b09fd330ec72c48c3b23813d0ec30ccb43b150d350ec7cbc943b1f53390ec7e8ca43b1f230e89588761002421d8fb89f07611265c1d86499b0763ffe4c1d8ea79d0763bfa541d8f0899076afda441d8f669e0762d9a)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1fa722f1c736cf3c71d3b18205678e3ee269e38b1d9278e2b4e71e3a7719478e14da61e38f669078e99c67ee3850497b8e2d0a6ee3b80a82a929dc71f713b71c224cadc71e2d3371d0b8c8dc70a093d71c7424b5c71d853571c2a9495c715333971c294ca5c708ad3171c234ca8c542e384499f38ee02a5ce38f969b38e51da0aa4a671c7dc4e9c708f12a71c224cc9c70c932271c7b34f1c716cd2c71d7e0cd1c70a092471c294ce1c716152871c7624c1c70c332071c7c1cfec715092fb1c7d4cdec7175b27b1c299cef897763853b95d8edcc66763853691d8e399a7b63a0b196d8e396e6b63860292d8e154673638ae494d8e2c9a6363849890d8e17727d6384fd9758e2bf66d6385fd9358e12b675638ead9558e39b665638b1d9158e2a8e79638ad39658e1076696384639258ec8c671638bb89458e13ea61638e86829d282c71e853f31c24a4bcc7522305525b98e3ee24e6384499d98e3c5a5663bed19998e12b646638b1d9e98e2b4e5a6391ea9a98ec8c64a638e5b9c98e3d0a526385529898e2a66426385249f18e14a65c6385049b18e115a4c6384699d18e3a12546385fa91a8ac8c708f12231c324cf0c70c052c31c2a8cd0c7164d2431c24c4e0c70bb92831c57ecc0c71dfb2031c756cff47175b2fd1c20ecdf471d0727d1c2a9cef470a672bd1c5dc4cf470b1323d1dce8cf74715652dd1c84a4d7471f3325d1d3f142a1173a38b5294e8e148a63a3862290e8e4bd246a2bed1c27ecbb470a0736d1c541c9b4745a33ad1c3014ab470aa332d1c24c4177145a38fb89e68e112659a38e5b9a68e3d0a49a385529c68e2b9251a38f029868e3a8a41a38a999fa8e14925ea38ab29ba8e14a64ea385049da8e11a656a38e8485512cd477ef105fb51a8e11e27aa3864996a8e2c766aa3844392a8e188e72a38ad394a8e2a1262a38b4a90a8e3ea67ca38f489728e130608b4b651c300499471f713a51c55b4a94708933251c7ffc894748033c51c5394b1471ce53451c2b94914716e53851c779ca1471d573051c2edc8147156f3f91c7c7cbe47089f3791c7a7c9e47159f3b91c5e7cae471f9f3391c7e048e470a1d3d91c5474b6471e1f3591c30e4964765033991c7ecca6474cc33191c58bc86474bc33e91c313cba47597d3691c7a149a4709293a91d470caa4709733291c742c8a47094b3c91c2d2cb2470a2b3491c5dac924716eb3891c766ca24715c93091c781482470aa53f11c7514bc4768233711d488c9c470a6d3b11c54ccac470a493311d1f0c8c470a533d11c2824b447095b3511c234c94471d093911c281c2a89522384499888e9846422385e69f08ec44a5c238b699b08e3fd2286ea611c7dc4e84708932a11c7734c84708892211c294cf04709192c11c53143fd16823a6c19208e2aca702384ad9408e3a0e60238ead9008e170e7fc3a3e197f0e14da6fc38e6693f0e2baa77c384ea95f0e3dc267c38a7e88e028f871f713de1c78b4b7870a4935e1d4f14fa054bc38b019cf0e3c2253c38eea98f0e3b0e43c385c39f70e2f0e5dc384239b70e12b64dc38ead9d70e2eb655c38e6d9970e2b4e45c38f139e70e137659c385bd9a70e602a49c38ad49c70e3c8a1d98a8e1c7dc4c3870a1920e1d65f4fd871e852f61c25ccdd871d0b2761c322ced871e8b2b61c28accd8716eb2361c766cf58715c92d61c2a94d5871d452561dc054e5870a092961c7b34c5871dd12161c2a24f9871ee12e61c80d4d9877ca505675330e180a74c3a9019530e189e64c3acbe9130e12e678c38e859630e191668c38f459230e129670c385a59430e145660c38a759030e2dd67f438ecd97d0e18b66f43a68193d0e2cea77438ae495d0e3ee26743847891d0e19267b43be2196d0e3c7a6b4395cb92d0edc8673438b4294d0e188a6343852290d0e154a7d43b80a9750e14126d438f669350e14da75438f169550efa06654384ad9150e2c4e79438ea19650e130669438fa99250e3b4e71438fd39450e3ab661438e6d9050e148e7e438e9d9790e6daa0b34b721d360c9c87095b3b21c58ecac8715a73321d7e0c8c870a6d3d21c78b4b48724d53521df40c948709913921c7424a4870acf3121dc4948487482531125f10e19265c43ad419b10e9b064c4384ad9d10e2c76544386239910e2b4e4443afc19e10e14da58438f169a10e49aa48438e9a9c10e1322504384c19810e159e40438fa99fe0e11a6447cafc1c7dc4df0708f127c1c224cef070c932bc1c7334cf071ecd23c1c5b34f7070a092dc1c294cd7071d8925c1c30cce707150929c1c7d4cc707161121c1c300cfb0777c52ec1c5f54db073b690b335360e3ee2758384789560e1126658386499160e2a0e79838ec39660e2aca69838ea29260e154a718385c29460e3b0a618385299060e14127e83861997a0e3b126e838f9693a0e14da76838e6695a0e2baa668384ea91a0e2c227a8386018d062b50708013541c7dc4950708933941c26b4a50716853141c311485070a453e41c2a94b90770153641c282499071ecd3a41c29b4a9071e2d3241c54cc89070a533c41c22b4b10752ed3441df40c9107095b3841c761ca1071ec73041cff3481070a2d3f81c53f4be0715d53781ce9c49e071ee13b81c2c64ae070a893381c7fa48e070b753d81cf71cb6071f8b3581c592c96070c733981c2dcca60708733181c32ac86077d890ac05f40e11e25d038b1d9b40e6daa24d4a681c547cea0715c92a81c24c48a056503bf788317a8a071fb33c81c2a8cb207164d3481c57d492071d473881c2d1ca2071f473081c231c8207095b3f01c756cbc0708db3701c736c9c070afb3b01c20ecac070aa73301c56ec8c070bfb3d01c5dc4b4070b133501c26a494070bb93901c55e4127152038b019880e3c2242038eea9f00e3b0e5c0385c39b00e108e4c0384ad9d00e3ab654038e6d9900e2c764403863d9e00e3db6580385bd9a00e47aa7a54a401c7ffce0074de52801c7efcc007087f2001c785cfffb08372ffec73dcdffb1def27fec2cfceffb173f2bfec26fccffb) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x56f38f5099bce154246f38b9a9ebce148e5af38f239abce3ab64af3846d9cbce3c7652f38ed398bce157642f38a849f3ce3ea65cf38f569b3ce178a1748a679c23c4e9e70c512a79c7a44c9e73c3d2279ca2f4f1e7095b2c79c2cecd1e716bb2479c27ece1e70b272879c7984c1e708052079c30c4fee709a92fb9c7ee4dee7158927b9c7f3476717773ae99995caaee7163b33b9c74ec8ee7095b3db9c736cb6e7162735b9c219c96e71fa739b9c8034602953738b6d98dce3db643738eed9f5ce12b65d738ead9b5ce39b64d738ad39d5ce18ce55738e939d4cacae70adf22b9c59c47b8579738597965ce4a5269739437925ce6cfa09e8b8b9c55b4a2e7160330b9c784482e75e393f39dc9ccbce74b333739c31449ce7206f3b39c7a0cace71d833339c5b6c8ce71edb3d39d7d94b4e7095b3539c756c94e7095d10d75c9ce2ada527384c8989ce3d224273b0399f1ce712e5c738aa19b1ce3d064c73849a9d1cebeca54738f2e991ce12ba44738eea9e1ce3b0e587384239a1ce12b648738e6d9c1ce18f6507385bd8b652c0e708f12039c589cff671e272fd9c256cdf671d5b27d9c58ecef670c7b2bd9c55eccf67150923d9c3064f76716450acc56ece3ee26bb3844992ece3ffe73b3bb5994ece120a63b38a8290ece3a0a7db38f73976ce10ae6db3852b936ce3d6e75b38adb956ce3cde65b38a77916ce2dde79b38af7966ce17de69b38bf7926ce2de271b38eb7946ce7fee61b3861c906ce3c7a7eb3957b97ace183e6eb38fd993ace397a7178bb59c2004ad671f713359c7ffc8d677fd33d59c5a04b5670a513559c5fc4956717173959c315ca56709573159c5b5c85671dd73e59c7f5cb9670c373659c28dc99671e013a59c2c04a9670b573259c30e4896715c93c59cceecb1675e393459c24dc916709b33859c22f4a16721073059c7d5c816763333f99c765cbe6759653799c265c9e6709913b99c760cae674b333399c5a5c8e6709293d99dfd94b66709e93599cb76cf4e14b338b019ccce3c2253339c468550ac66765332199d7d94fa671ffd2e99d3e94da6745012699c9c34ea6730152a99c2914401965338449914ce192679338fae964ce3d066933bc19924ce2d2e7133bfb2944ce8a0261339386904ce3fda7e339b76978ce2a866e3384f5938ce2bd676338ef5958ce3dd266338601918ce18e67a338b39968ce12e66a33af38928ce3ea672338f15948ce113662338e95908ce3b367c338619970ce102a6c338b09930ce142674338529950ce2caa64339a93910ce101a0894bc19c580cb0671e113419c2114906715433819c749ca0673f4d3019c736c80670a911e6c5ff4e3ffe5fd3b4299bf4e15664fd384d99df4e144a57d38a9299f4ebba647d384a69ef4e3dae5bd38ebb9af4e39de4bd38f8f9cf4e127e53d3859f98f4e117e43d38b2f9f74ebc720abeaee9c7ffcdba73e1726e9d354ceba717432ae9c58dccba709f722e9c7fbcf3a7179f2ce9c52fcd3a71dbf24e9c7efce3a70a7f28e9d78e416bd61d386009074e2ada7ed3864997b4e103a6ed38f4193b4e397a76d38ea195b4e666266d3978b91b4e2c4e7ad38f1396b4e124e6ad38a9392b4e12b672d38ead94b4e2eb662d3846d90b4e2c767cd38edd9734e15f66cd386239334e3f8e74d38ad39534e12ce64d38b9d9134e3d7678d38afd9634e170e68d38b939234e2d4e70d38b839434e47aa60d3b0bc9034e2a827f5384d497d4e15226f53854a93d4e2d427753845a95d4e639a67539acb91d4e2c7a7b53849c96d4e2e666b5390a0856e296a7097b39a9c55eca6a7095b31a9c756c86a715c73ea9c789cbaa7613936a9c7a0c2a854d538fff9d54e48e255539b249954e7792455384cd9e54e3b36595385cd9a54e18e6495384b99c54e2ae6515384c59854e165641538ef59f94e572e5e5384f49b94e3dd24e53b1299d94e16ce56538fb39994e13ce46538ef39e94e182e5a538b0b9a94e3c2e4a538a8b9c94e17ce5253af1c8745ac4a73ac72129d114cf8a74c532e29c7fb4d8a76cb905545314e7ac60800ba29c58bca8a71cb73229d78e43c5d445384009e14e7ab2585385948e1b2d0a70c012429c23c4e0a7156d2829c7ffcc0a76ca32029c2504ff271dc92fc9c20a4df270c2927c9c28a4ef2716292bc9c7d9ccf27089723c9c76dcf7271d772dc9c2ddcd72714f725c9c2bdce72709f729c9c57dcc727178121c9c3104fb27161d2ec9c7474db27087726c9c30e4eb2766a32ac9c7ecccb27629322c9c7cdcf32716032cc9c7844d327099924c9c25ece327157b28c9c2decc327095b20c9c756cfd271cdb2f49c58ecdd2715a72749c7b6ced271e272b49c211ccd2723d52349cc054f5270c512d49c550cd5271e912549c24d4e52715092949c30b417a962938fb890a4e14327c93acbe9724e12e66c938e859324e191674938f459524e1296649385a59124e145678938bb59624e29d668938b759224e3b367093862d9424eeec660938b3a9024e96267f138e5b97c4e3d0a6f13855293c4ee02a7713850495c4e3d9a6713853691c4e9dc67b1384ad96c4e140e6b138a839168a96271f713989c23c4a62708933189c3014862759e33e89c256cba2716db3689c7f6c9a2709fb3a89c541caa2716273289d5f8c8a270a6d3c89c78b4b22742e33489c282492271d093889c7614a2270aa53089c7514822715333f09c294cbc2708d33709cd99c9c2717a53b09d904cac2715093309c7a448c270c513d09c7b84b4270a893509c234494270bb93909c270ca4273a713109c53f4842731553e09c2d0cb82708b73609c544c982757f93a09c5dc4a8271db10b5b5904e192644138f1d9e04e3a7658138ead9a04e39b648138fbd9c04e2ace50138fd39804e3ea6401384c19ff8e6e8e5fe38e599bf8e116e4fe38e719df8eaff216b6abf1c7dc4cfc708f123f1c224cf7c70c932df1c7b34d7c716cd25f1c2824e7c70a5329f1c7624c7c7701521f1c30ccfbc70aa52ef1c5a14dbc715b926f1c26e4ebc71f232af1c7d4ccbc7) (ReplayFast.packedGroup 6 0x6ceb8fcb933aee7f274eb8ae4953aef6d664eb8601913ae3ffa78ebafb5963ae397a68eb8b71923ae712e70eb8b13943ae12b660eb8bfd903ae2b4e7f6b976685de2bed7156d37b5dba949ed70a9d3bb5c2714aed71ce333b5c771c8ed73a690bbc5edae19265b6ba5a99adaecad64b6bbae29cdae2d4a536b852298dae8f8a436b8ade9f5ae712e5d6b98339b5ae2c4e4d6b8fa99d5ae12b6556b8e718efc2cad7156d22b5c2074f2d71e832cb5c5b8cd2d7154324b5c589ce2d71e2728b5c256cc2d71d5b20b5c31ecfcd717fb2f35c7aecdcd715fb2735de954ecd717792b35c26a4ccd716a504dc519ae11e27a6b8ab6969aea0d66a6b8601929ae3ffa726b9d26949ae2b92626baf1c909ae14de7c6b8557971aebeca6c6ba7d4931ae85d2746b861e951ae3fba646b84e2911ae7fba786b8622961ae587a686b84ad921ae2db6706baaf98c8f2a0d715c93035c23c480d70c933fd5d78e4bf570a6f37d5c2abc9f574fa53bd5c9c34af57450133d5cc0548f5716533dd5c2914b7574fa935d5cff7497571ea339d5c7b14a757083331d5c30b4787943ab8fd99eb42fb5708012ed5c7ffcdb57560b26d5c7594eb570b652ad5c5d94cb5708e522d5c5fb4f35715e72cd5c795cd357155724d5c5edce357166f28d5c25bcc3570b1f20d5c5c7cfd570c9f2f55c2a7cdd57099f2755c767ced570b9f2b55c5404cd571f6d2355c587cf5570c392d55d3b2cd55774ab2555c7844e55733bb2955dc5ccc55717a52155c8f54f957163b2e55cd754d957095b2655c760cde5574ab8427952aea65664aba855912ae3a7678ab8e6d962ae3f4e68ab9180922ae9e5670abb0558217aa15723d53f15582ae2c7640ababdc9fcae12b65f2b8f419bcae2c4e1542a795c26ccee5708bd2b95c976cce5716552395c247cf6570cab2d95c2dccd657164b2595c27a4e6575d3319d454cae2db6632b8eed90cae12b67d2b8e6d974ae2b4e6d2b8e93934ae4602752bb9fc954ae712e652b842f914ae3c7a792b84d9964ae4bb6692b8b2a924ae123e712b8655944aea6e6612b85b9904ae67526690bf15d58acbc571e3d3715c22f49c57085f3b15c7ecc4e6d562b8b2a998ae1656462b8b959e8ae3e565a2b86559a8ae18e64a2b8b399c8ae12e6522b85b9988ae1216422b8ba59f0ae13365c2b8bf99b0ae11164c2b8ea59d0ae14d6542b8515990ae2c96442b92389e0ae13d2582b8f749a0ae1252482b8ed49c0ae6776502b8fb8980ae11e2402b84499ff2eab965fcb86289bf2e3dc24fcb8b089df2e2a1257cb8ec499f2e141247cb8ec29ef2e154a5bcb8ea29af2e62aa4bcb8e679cf2e298a53cb8bcc98f2e14a643cb858c9f72e3b9a5dcb8a699b72e15124dcb8bba9d72e2ce20830aae5c7dc4cb9708f122e5c7444f39709912ce5c7a44d3971ccf24e5c5424e3971d0928e5c2824c39708c520e5c2a94fd9716192f65c2964dd970b033cdc53b2e29fa76cb8b0195b2e180666cb8ffe91b2e109e7acb9d2696b2ea3166acb8e8892b2e132272cb8f4894b2e399e62cbb4a590b2e2ada7ccb84499732e19266ccb8b1d9332e3c7674cb849d9532e3a7664cb84ad9132e3ab678cb8bad9632e39b668cb8b6d9232e2c4e70cb8ab39432e178e60cb8fd39032e153a7f4b918097d2e3ea66f4b9c4b93d2e1866774b8f1e95d2e397a674b8b2a91d2ebc967b4b842f96d2e16566b4b8f9592d2e1156734b8ec294d2e1366634b863990d2e12e67d4b8ab99752e13366d4b85159352e2dd6754b8b4d9552e14a6654b85529152e2c26794b8e699652e3a8a35c6b4a5c23c49297150938a5c7424a297678b30a5d792c829708bd3f25d869410bd5e4b8fb89b92e11264e4b8b2a9d92e1656564b8f959992e1156464b86559e92e18e65a4b84b99a92e2ae64a4b85b99c92e1216524b8ba59892e1336424b85159f12e2d365c4b8b259b12e14124c4b92389d12e13d2544b8f749912e118a444b99d49e12e1752584b85529a12e3d5e484b85c29c12e2c32504b85fc9812e14a6404b852c9fe2e18665f8b85199be2edd4a4f8b85099de2e10be578b8fd99874acf171f7123c5c5b6cf7171ddb2dc5c256cd7171cdb25c5c569ce7171d2729c5c8c04c717389721c5dcfe4fb171e3d2ec5c217cdb17165526c5c26cceb1725db2ac5c2caccb171f2b22c5c31ccf31709732cc5c242cd31716eb24c5c2824e31708c513a35462e2ada618b84499062e19267e8b8ae497a2e4dfa6e8bab8593a2e18a2768b8b6d95a2e3bb6668b84ad91a2e39b67a8b862396a2e2b8e6a8b8ad392a2e3a4e728b854e94a2e4602628b8fa990a2e712e7c8bb9fc9722e18666c8b8f1e9322e107a748b842f9522e2caa648b845a9122e1366788b85959622e3e56688b84559222e3c5a708b86399422e12e6608b8ab99022e13367f0b8b7597c2e2d366f0b852993c2e14da770b8e698584aae1708f13385c7b848e1716113d85c5424b6171d893585c7dc4961716713985d8694a617085f3185c26cc861708bd3e85c976cba1716553685c2cac9a17172b3a85c22acaa170c733285c59cc8a1715733c85c242cb21717f33485c222c92171d4b3885c5c6ca217169b3085c2824821723813f05c584cbc171d853705c20c49c171d233b05c77341511560b84499982e3ffe460badd99e82e2bda5a0b8b3e9a82e3cfa4a0b8ebe9c82e10a6520b86299882e142e420b8aeb9f02e17ae5c0b847b9b02e3dde4c0b8b4f9d02e2a7e540b8f5f9902e2b7e440b85b69e02e12be580b861c9a02e2b92480b99dd9c02ee2e6500b84a79802ebc72400b85df9ffce13665ff3845e9bfcef2e64ff38a9c9dfceeee657f3860199fce3ffa47f3afb29efce749a5bf39a8190fcad7e708f125f9c5a94e7e70c4529f9c72ccc7e71ead0a8450fce11e27df3aaf9977ce18a26df3a679937ce3d2275f386228f0f2abe70c0132f9c55b48be70c113cf9c5844b3e71ed534f9c764493e76ef338f9c5504a3e7155b30f9cccc483e71d5b3f79c20f4bde70a470b9a5bbce18024ef384789dbce1926))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xafd3fbdc7d743fd95f7b8ed49bdee12d24f7b85749ddee3eba36f0abbdc76c4c789677bb5bd8324a8ef70c933dbdc73acb6f74b7b35bdc738cab194b7b86499cdeeab1a537b8fc898dee11e2437baebd9f5ee8f761508aebdc55b4daf70c3126bdc5624eaf71ccd2abdc29b4caf71e2d22bdcc564f2f7155b2cbdc536cd2f71d5b24bdc736ce2f70bbb28bdc7fecc2f7156720bdc5f1cfcf71cb32f3dc2e0cdcf70a9d273dcb554ecf70ca32b3dc23e4ccf71d710589519ee19267a7b8fff969eea7766a7b841b929ee2b3e727b863f949ee3e5e627b8fd7909ee2b927c7b9386971ee5fba6c7ba5c6931ee11e2747bb03d951ee148a647b8ab2911ee3d8a787b945e961ee12b6687b859d921ee787a707b8b08941ee1862214cb03dc324c80f71f533fddc2714bf7737dd37ddc23c49f7715073bddc5594af770c4533ddcf0f48f771e913dddc76c4b7771ead35ddc5d249777315939ddc93e4297553bb860098eee11e243bb8ab69f6ee8dd65dbb8eb29b6ee29ca4dbb8e729d6ee15ca55bb8b72996ee3bce45bb84ab9e6ee3aae59bb85db9a6ee3cde49bb8f8f9c6ee2d3e51bb8bcf986ee3f0241bb85209faee143a5ebb8a8e9baee2c5e4ebb862f9daee135e56bba90199aee2b9246bb8fd99eaee189e5abbbc1d9aaeeac764abbaa9d9caeec17652bbbc5d98aee2aca42bb86229f2ee2a125cbb8f489b2ee3b624cbba1e29d2ee12b654bb8ec3992ee3d8e44bbaa818ff32f17715072c5dc5c1cd177095b245dc236ce17715a7285dc549c602960bb8469902ee148a7f3b8ab297cee2a0e6f3b8e8393cee2e0e773b84ad95cee3ab6673b846d91cee170e7b3b863396cee2a4e6b3b84ea92ceeef8a733b8aa194cee399a633bbe8190cee16067d3b8ec1974ee3c5a6d3ba9ce934ee14da753b8fd1890b2aa7708f1329dc5a948a771ec53c9dc5424b2771611349dc775492771d87389dc2e1ca2771f87309dc256c82771d5b3f1dc236cbc7715a7371dc789c9c7716673b1dddf146029563b8b1d998ee3a76463b84ad9e8ee39b65a3b8b5d9a8ee13f64a3b8a839c8ee2c4e523b8653988ee3f4e423b84d49f0ee602a5c3b85229b0ee3e464c3b8ab29d0ee720e543b8adc990ee12f2443b85b882c4af07708932c1dc324cd07714fd241dc300ce077475b281dc58ecc0771e3b201dc74ecffb7095b2fedc756cdfb71cdb27edc541cefb71d872bedc7b1ccfb7162723edc2eecf7b71ffb2dedc291cd7b7156725edc7e9ce7b71f5329edc30ccc7b7098321edc2714fbb71ce32eedc72ccdbb71d4326edc5cd4ebb715652aedc78b4cbb71e3d22edc7444f3b709912cedc2b3cd3b7096924edc2de4e3b708f928edc72e4c3b71d3120edd140cfdb7151f2f6ddef14ddb715d5276dc7b84edb75adb2b6dcc5c4cdb716cd236dc5924f5b73e09052956b6e3ee26adb844992b6e14da72db8e7594b6e15d662db8b7590b6e18e67cdb8b399736e12e66cdb84859336e151674db8ba59536e13d664db84cd9136e111678db8ea59636e10b668db8f959236e2c9270db85299436e2e3260db85049036e2ba67f5b85b497d6e3a526f5b854493d6e16ea775b8b2c95d6e5b6a675b8b6e859528eb708f13dadc324cb6b7631b35addbe6c96b7178339addc56ca6b7095b31adc541c86b715653eadc3114bab7150936adc7a449ab717353aadc291caab71e4732adc756c8ab708db3cadc769cb2b71d6734adc7d4c92b71ce335f95c56e3ee2515b86499856e188e415b8ad39f96e12ce5e5b8b9a9b96e3a6a4e5b8fa99d96e3a22565b84c89996e3c5a465b86569e96e39c65a5ba9ce9a96e592a4a5b8e8f9c96ed7e6525b8e849896e2c22425b86189f16e3a625c5b8ab29b16e3a0e4c5b85839d16e3ae2545b8ead9916e2eb6445b8b9d9e16e2d4e585b8ac49a16e1626485b8e669c16e1386505ba80d9816e18e6405b84859fe6e15165f9b8b2482822df370c9327cddce6cef37095b2bcdc569ccf37096723cdc7d4cf73709832dcdc738cd7371d4325cddafcc61d1739b840094e6e3ee2639b847890e6e19267d9b8b6d9766e2a0e6d9b8b139366e2aca759b8ea19566e188a659b85819166e1306799b8ec19666e2a12699b8fa99266e3b12719b8f489466e3b62619b8ed39066e18a27e9b8ead97a6e3dc26e9b8a5d93a6e1776769b8ffd95a6e918a669b8ba491a6e12d27a9b8e5c96a6e3c5a6a9b847c92a6e8a06729b8fd194a6e2a3e629bb38d90a6e14127c9b8f669726e14da6c9b8e759326e15d6749b8b759526e18e6649b8b399126e12e6789b84399626e13d6689b9c169226e1116709b842d9426e3e56609b95cb9026e74e27f1b854497c6e18466f1b85ba93c6e2ba2771b96da95c6e55f21654b38dc242c8e37150b3d8dc31ccb6371673358dc73ac9637165b398dc29b4a6371d3318b858c6e1002431b84789f46e19265d1b8b529b46e3d8a4d1b84e29d46e2d8a551b8a849946e3ea6451b85679e46e3a12591b8b089a46e1862491b8ad39c46e8a06511b84ad9846e2a3e411b8b6d9f86e16765e1b8b5d9b86e13f64e1b8b139d86e720e561b86289986e2b12461b84d49e86e13865a1b8e889a86e399a4a1b84dc9c86e3cf2521b9e9c9886e189a421b8a899f06e3a3e5c1b8ea19b06e16064c1bb0f59d06eafd6541bbdf59906e2fca441ba80d9e06e18e6581b84399a06e2e96481b8ac09c06e2f521658a80dc7dc4c0370893200dc73acffd71f9b2ff5c29b4dfd715d327f5c54b4efd71d2d1b0855fae572e67eb8fb491fae6f9215eabdf5c5954b7d7171535f5c2c5497d75deb39f5c31cca7d70c6b31f5c73ac87d717753ef5c5fd414d95deb84009b7ae3ee24deb84399d7ae121655eb84f5997ae2b0245eb85049e7ae5b6a59eb8a949a7ae3a5a49eb862e9c7ae14da51eb9dd087faac3d71f7120f5c2cacfdd71f2b2f75c31ccddd709732775c242cedd716eb2b75c2824cdd71d2d053651bae87567aeb860096bae11e26aeb864992bae8cd672eb8ea894bae16a262eb8ba890bae17027ceb8a9b973ae172e) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5d678ec79b59e171e4d6785948d362eacf08932ab3c79f4cacf1d7d22b3de5cc129d79678fff9659e3f7e69678f0b9259e3fae71678e7b9459e2bde616784cf9059e167e7e678f5f9799e18fe6e678f979399e3f5e766790b09599e117a66679a6c9199e12167a6785949699e18e66a678fc5827a294cf08f13933c324ca4cf1fff3133daa9c84cf16a53e33c7b14b8cf09c53633c5b1498cf15093a33c7d4ca8cf0c2d3233d4e9c88cf1fbf3c33c785cb0cf1fd73433c73dc90cf15ef3833c267ca0cf0b3f3033c7afc80cf0c7f3fd3c7cbcbf4f1dcf37d3c85849f4f08bd3bd3c242caf4f1d0b33d3c31cc8f4f09733dd3c7e2cb74f1deb35d3c7ba4974f325939d3c7ea43fd953a78ab698e9e566243a786019f69e2a865da784199b69e2fba4da78b2e97d92eb4f0c012ad3c55b4cb4f1fff22d3c7594f34f14e52cd3c2b94d34f1de724d3c255ce34f0bb728d3c79bcc34f1f1f20d3c5a7cfd4f159f2f53c5e7cdd4f1f812753c2874ed4f21612b53c742ccd4f09732353d65f4f54f0c4f2d53d480c97856aa78fff92a9ecc7272a7a28094a9e4e1a62a797ee90a9e98f67ca78ab29729ef64e6ca78fdf9329e3c2e74a78feb9529e39ee64a78af79129e133e78a7859f9629e3d7e68a7863f9229e3e5e70a790b09429e117a60a784859029e3a167f27863997c9e12e66f278fc593c9e113677278ef595c9e3dd26727992c919c28e4f15dd0ff65ec9ee2e65b2795989ac9e6fba4b278ab69cc9e19265327850398c9e3b0e4327b0939f49e128a5d278fa99b49e602a4d2798ac9d49e3ffa55278aad9949e3eb64527854e9e49e3ab65927846d9a49e2bc64927861e9c49e3ff651278f7d8a152c24f08f12093c55b4fc4f0c932f13c5514dc4f1fd32713c300cec4f15432b13c5f74cc4f5f652313c7974f44f09d52d13c58d4d44f09352513cc564e44f155b2913c2d6cc44f1d5b2113c5d6cf84f14bb2e13c24ecd84f15092613c76c42e9174278fa79509e14fe64278efb9109e157e78278e8b9609e10be6827860f9209e177e7027849b9409eb2fa6027998088582804f21613fe3c242cbf8f1d0b37e3c2c2c9f8f0c733be3c25ccaf8f157333e3c7e2c8f8f0b2b3de3c79ccb78f1deb35e3cae5c978f09e939e3c7ba4a78f4c5331e3c7fb4878f6cb91c365f71efb565dc78e7c9b71e2e4a4dc784129d71e2c4a55c7857c9971e3bf245c78f7c9e71ed38e59c7b76394b1ad38f1fff24e3c595ce38f1db728e3c55bcc38f1def20e3c287cfd8f1fb32f63c30e4caf16ec78fff93b1e13ae76c785bb95b1e113e66c78e9f91b1e2e7e7ac78e5f96b1e2d7e6ac78f2f92b1e3f6672c7861c9b5e2a58f0c013163c55b4858f1fff3e63dfe1cb98f08293663c30a4998f16293a63c225ca98f14f73263c2bdc898f15f73c63c21dcb18f0bf73463c72dc918f16b73863c7ecca18f15c93063c30e4818f59473fa3c30c4be8f4b4737a3d291c9e8f15653ba3c541cae8f1d0733a3c256c8e8f1d5b3da3d0a1cb68f15fb35a3c7c8c2b714b4784789cd1e192653478b5298d1e3d8a434784e29f51e2a125d478b1d9b51e3a764d4784ad9d51e39b6554784fd9951e3f4e45478adc9e51e3e461f52aca3c23c4d28f0c9324a3d191ce28f16a528a3c7b14c28f09c520a3c26e4fc8f09fb2f23c77ecdc8f095b2723c5d6cec8f163b2b23c569ccc8f0a6725d15191e948e7a478ab29691e13726a4793f88741a948f08f13923c324ca48f0a453123c3114848f74473e23c2de4b88f1d793623c738c988f1db11a0c5d11e11e2544786499911e3ff6444784039e11e3ab658478bad9a11e3c7648478ed39c11e397650478a849811e3ea640478f4895deaff0f156d2fc3c324cdf0f1fff27c3dba1cef0f69872bc3c7c74cf0f0ac323c3c5b0cf70f1ec32dc3c78dcd70f0c1d25c3c21fce70f167f29c3c32bcc70f1fb321c3d5984fb0f0b132ec3d661cdb0f798726c3c7984eb0f0b712ac3ce334cb0f0bb922c3c2114135179879bee85aeab30f37dd04fd5a61e3ffe4987b5439c61e2eae51878faf9861e3c3e41878eaf9fa1e18725e878fd99a5e2dd0f156d2743c7ffced0f0b1d2b43c5f5ccd0f09bf2343c5efcf50f1fb32d43c30e4eb716a87a33d92a1e2cca72878f3294a1e134a628785d29c21a850f08f13e43c324cb90f163b3643c569c990f54873a43d37142a11548786499921e2b4e448784b39e21e3ea658878e71885f2d10f1fed2443c7c0c18b1708784789421e2ada608784499021e3ffe7f07861c97c1e2bb26f0785ec93c1e3f7e7707841b95c1e39ee67078af791c1e133e7b078acf96c1e167e6b078f5f92c1e18fe73078f9794c1e3f5e63078ee790c1e3a9e7d07adfd9741e11a66d078f919341e62b275078f309541e172265078f2d9141e2ab6790785ad9641e29b6690784ad9241e3ab671078bad9441e39b66107859d9041e13f67e0786539781e10ce6e078a5d9381e127676078be39581ee0f666078a849181e3b627a078ba49681e3c5a6a07ba039281e16e2720785899481e3f4662078b719081e153a7c078b4e9701e3c066c0784199301e399a4006ba03c55b4a80f08933203ce41c880f1fb93c03c5a74b00f1e033403c2574900f08333803dd984a00f1ccd3003c7e8c800f0a6d3ffdc73acbff70c7337fdc27ac9ff7099b3bfdce0b4aff71fed33fdc7c0c14a547fb8fb89efee9fd60892adfdcdf7497f56bfba02d87dc297f70b3b39fdc329ca7f726fd31fdd1dec87f70c733efdc27acbbf7099b36fdcae5c9bf70b913afdc23c4abf7156d32fdc224c8bf70c933cfdd9decb3f74b7b34fdc2bac93f716eb38fdc59cca3f7097330fdc216c83f70c4b3f7dcc564bdf7155b377dc2d6c9df714db3b7dc756cadf7175b337dc736c8df714bb3d7dc2eecb5f71ffb357dc2e9c95f717c7397dc7d4ca5f70c33317dc294c85f7577b3e7dc5424b9f71611367dc30c499f715893a7dc7334a9f71fa1327dd7dec89f708f93c7dc75c4b1f73fe7347dc2c4c91f709c3387dc5974a1f715d3307dc2a7481f7) (ReplayFast.packedGroup 6 0x66778fbb919de2dde7a77854f969de127e6a778edf929dedd0e727790b0949de117a62778485909de3a167c778639971de12e66c778fc5931de3bd67477b3ab89862a8ef6f37323bd01dc88ef095f3c3bd3cdcb0ef7ab7343bc2efc90ef0a65383bc2014a0ef08bd303bdc5cceacd407784009fede3ee25fb7aadb9bede29c24fb785709dede3fe257b7840499ede122e47b785f39eedef56e5bb7b0d29aede14ca4bb784029cede2ff253b78e8b98edee2e643b785739f6de2dce5db7845e9b6de29ce4db784949d6deb82e09e8aadbdeadccb6f0a6522dbc2014f36f17f92cdbc7814d36f41b724dbdc5cce36f742728dbc22f4c36f7f6723f3506de16ae7eb785af97ade2c3e6eb78fdb93ade2cbe76b78faf95ade3ade66b78ad791adeecce1e2ebd5bc7ffcb56f4737355bd92dc956f0c39395bc2f64a56f1fbf315bc785c856f1fd73e5bc73dcb96f15ef365bc267c996f0b3f3a5bc7afca96f50270ea7592de100244b78fff9e2de9e6e58b7b79b9a2debd0e48b78fdf9c2de3c2e50b78feb982de39ee40b78af79fcde133e5f37859f9009ade6f75a70f0f53cde3ffe77378b4f95cde3d7e6737b0d28257a8e6f78d73d9bc30e4b66f74d7359bc22f4966f5137399bdb4dca66f7cd7319bd779c866f5a373e9bc5a7cba6f6cd704af5b4def26e4d378b4f9d4ded26e5537a280994de4e1a4537918091d5af26f5a372c9bd175cbbcd69378b4f924de12be7137baeb9d59aa26f1de7309bc2f9c826f66393f1bd1404bc6f270d371bcbf749c6f4fa53b1bc9bf4ac6f2301331bd505c8c6f71733d1bd31ec8ead5a3784499a8de3ffe4a37b5eb9c8de3f1652378425988de1496423786399f0de2ce65c378ab99b0de12164c378ea59d0de2c3654378b4d990deb5ae44378b099e0de8bae5837b1cb9a0deffae4837a0eb9c0de42c2503784c9980de479a40378ace827f2ffaf1f1f2febc597cdfaf663927ebd1404efaf270d2bebcbf74cfaf4fa523ebc9bf4f7af23012debd31eca82d6bd784f492f5e3dd273d7a38b94f5eb5ae63d7a2eb90f5ec72e7dd7a0eb9775e3e3e6dd78b2f9375e4f5275d793869575e5fba65d79180931ea8baf09573cebc2d5cb3af7f6734ebd140493af270d38ebcbf74a3af230130ebd31ecfcad41d7b1cb9fb5e42c25ed78f379bb5e3ade4ed78bc79db5e4e1a56d797ee99b5e125246d791809eb5e98f6082ead6bdf35cd5af62d7256bc8584e5af1e6f296bdb35c3add62d78f8f90b5ed9ae165ebe6bc255cb9af0b57366bc9c3499af230138b95d35e3ebe54d7862f9935e95a244d7b8b99d09af1af1fff2c6bc785cd1af1fd7246bc73dce1af15ef286bc2cfcc1af1ebf206bc31fcfeaf21612fabc22f4deaf090b27abc31cceeaf1f8b2babc27a4ceaf47170f7451d5e10027b57844996d5ee84e6b57845e92d5eaa2e7357bf2b94d5e13da63578af690d5e3cfa7d578ebe9755e10a66d5786299355e2bae755784a79555e2f5e655790b09155e121679578e859655e18e6695784b99255e3f1671578aa59455e3ce661578f749055e47ee2898bf2bc2004bcaf1f71372bc7ffc9caf63973b2bc5a04acaf1e81332bc79448caf09513d2bc2fc4b4af17f1352bc7f5c94af0c37392bc7804a4af1697312bc5e5c84af6f973e2bc27a4b8af1ee9362bc74a498af0ba93a2bc31a4a8af0997322bc7fb488af1d833c2bc27acb0af1deb342bc550c90af0c73382bc25cca0af14fd302bc2bcc80af154b3fcbc252cbf2f17e114f85be5e3f164f9784259de5e18e657978b3999e5e3c9647978f659ee5e2de65b97853c9ae5e69124b978bf09ce5e14c653978ff48909ac72f080121cbd779cfb2f58972ecbc7e2cdb2f084b26cbc292ceb2f164b2acbc31cccb2f167322cbc55ccf32f0b732ccbc242cd32f152b24cbc5bcce32f1d4b28cbc5a6cc32f0cab20cbd5c5cfd2f16132f4bc284cdd2f7c97274bc8584ed2f1daf2b4bc593ccd2f1e63234bc258cf52f36ed2d4bc74a4d52f5b71254bc5674e52f1655294bc5c64c52f0895214bc28042fc17c978fb89725e11266c978b829325e2f1e74978b579525e3cc664979b769125e3a5278978ace85462b12f09e9344bc7ba4912f4717384bd5c5ca12f6f17304bc8584812f0bef3f8bc5e3cbe2f34c70b575bc5e3e7e4f178ed79dc5e698e164eab8bc59bcce2f0b1f10b051c5e10027b17848596c5e3a166b17863992c5e12e67317859594c5e113663178ef590c5e6bea7d178b099745e14266d178fce9345e2bba7517952387fb2aa2f0801328bc7dc48a2f1fff3c8bc3204b22f0a81348bc5384922f0ae1388bc7fc4a22f0809308bc285c822f1e173f0bc245cbc2f14e7370bc5b9c9c2f5c173b0bc27a4ac2f1ee9330bc74a48c2f0ba93d0bc31a4b42f1fed350bc739c942f09eb390bc760ca42f0c73310bc550c842f154b3e0bc53f4674d5c1785259b05e484e4c178ab99d05e14c64fb0aa0bc2004c82f1f71220bd299cf02f79672c0bdc5ccd02f2b31240bdd09ce02f1e3d280bdd59cc02f7f67200bd1f9cffcf14e12ff3c2b84dfcf14e727f3c2b9cefcf09292bf3c27a4cfcf367d048c51f9e10027be7aef396f9e8bce6be785b292f9e2eca73e78b3794f9e163e63e78b2a90f9e42c27de7993482caabbcf080136f3c5f249bcf1eb73af3c25dcabcf3de932f3cb46442c145e7b8f39e79e2eda59e78e769a79e575249e79b76827a2e3cf72e728f3d6d9cc3cf27a920f3c76bcfdcf152f2f73c27a4ddcf1f8b2773c292cedcf0c732b73c55cccdcf09eb2373c5a6cf5cf16132d73c284cd5cf1fc32573c798c3fd972e7840094b9e3ee262e7844990b9e160a7ce78b829739e105e6ce78bc79339e2d5e74e784949539e758e64e79a639139e12e678e784259639e3de668e785a59239e2ce670e7848c9439e2d9660e78bf09039e11821738bfb3c2004becf1f7137b3c59449ecf09513bb3c5a5caecf1d9733b3c24a48ecf09e93db3cb1242e715b6790b09ad9e12164b678e859cd9e18e6536784b998d9e3f164367acbe9f59e13d2)))))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x57af844999ebe170a47af8ec29eebe14a65baf85e69c492d75f3ff525d7d9f3ce75f72af29d7d4f3c45c963af93fa8329a875f1fc33ed7c294cbb5f08630ff65b6be167a4daf849e87fb2eb5f0c711550556be153665afa0d7916be12e679af8a6489dc2b35f0b4534d7d623c935f7f0f38d7c2a6ca35f216130d7c25cc4ee141af8fb89fabe11365eaf854d9babe18e64eaf84b99dabe121656af851599abe42c22120a357c598c14257aaf847896abe19266aaf8a5992abe169217c4b957c55b4a55f16bd25e758abe73127caea157c2cf4b11d7caf8ab6972bee15e6caf8b01932be100674af8a87952be2ebe64af8f0f912becf9e78af9ffa962be153a68af8b5e922bee79e3f0cb857dfcbca15f1e8f3057c243c815f4aab0a875fcbef65e5f2f8f089bcbe2ebe4f2f8f0f9dcbecf9e572fa9e799cbe4602472f9ffa91f3af65f0c012d97c55b4d65f712f2597c5394e65f1f9f2997c787cc65f3d4d2197cac34fa5f1d872e97c2e1cda5f08472697c256cea5f1d5b2a97c736cca5f15a72297c789cf25f0b7b2c97cc054d25f1e452497c77a44269712fb3e7944becc5e612f8baf904bee79e7e2f8aa1978be16866e2fa3e7938be3b06762f8ae3958be12b66fceb317d80bc8c5f1da53d17c7e94b45f09653517d30bc945f09913917c760ca45f2ee93117c3144845f2e353e17c5b6cb85f15e93617c256c775d4c2f9dfa9d0be12b6542fb7e7990be5c8a442f8f2d9e0be16b6582f84ad9a0be2eb6482f8b6d9c0be12f6502f8b3d8d432c05f15432017c2d0cff9f1d832fe7c9fd4df9f097b27e7c77a4ef9f2e452be7ca834133167cf93fa8589a8f9f156d3de7c550cb79f0b4335e7c5f74979f0bbd054e5cf3e460253cf85d398f3e2eb643cf85ad8b912fb9f1d692ee7d803cdb9f0ad926e7c2764eb9f1ed92ae7da33ccb9f61cf22e7d273cf39f5ecf2ce7c7e3cd39f1e4f25a75273e3ffe71cf8ef79473e2e7e4b4eb0e7c573c839f14cf3f67c7b3cc29d5ecf84789bb3e19264ecf8ec19db3e859e56cfa5a799b3e2e9a46cf8fa69eb3e299a5acf8f2f9ab3e2c064acf84c89cb3e7c1a52cf8f9a98b3e5ce21d86a167c23c4f99f0c932e67c7c14d99f08852667c2a14e99f0b6f2a67c7844c99f09912267c580cf19f14d92c67dad3c2b3168cf86009233e2ada70cf8fff9433e105260cf86149033e14527f4f857b97d3e10ee6f4f8f9b93d3e116e774f8f0895d3e1322674f8b0191d3e3b067b4f84cc96d3e11b26b4f9334825ea969f156d39a7c324ca69f1fff31a7d853c869f177d3ea7c23f4ba9f17d736a7c26fc9a9f1e1d3aa7c557caa9f15cf32a7c553c8a9f1e113ca7c2644b29f24b534a7d2ccc929f0c5138a7c7694a29f6a4f0b6d5853e3ffe414fb9279f93e106e5e4f8f1b9b93e2eae4e4f8f4b9d93e2b2e564f8f089993e1322464f8ec19e93eb01e5a4f8ae492ccad49f095b2527c5dec29b1724f8ae49093aa49f08193127c26444999424f8fff9f13eaf1e5c4f8acf9b13e3abe4c4f8ea79d13e3b9e544f8f089913e13222d02a227c224cf09f1f8b2c27c292cd09f0c732427c55cce09f099b2827c5a6cc09f16132027c284cff1f0a632fc7c798cdf1f0a5327c7c570c6dd9778fa5c68324aaf1f156d33c7d4c3c8f1f0c1d3dc7c2474b71f175f35c7c5d3c971f17cf39c7c7844a71f160331c7c2644871f1d833ec7c3144bb1f4b3336c7c276c9b1f1ddb3ac7c7eccab1f175b32c7c736c8b1f0c273cc7c749cb31f0a7d04a15a63e2ada498f901a9c63e77aa518fb31c9863e12b6418f8b139fa3e2a865e8f8ffe9ba3e18064e8faaf982a72ed1f08f12b47c324ccd1f15c52347c7714f51f15092d47c58ecd51f1d3b2547c256ce51f1cdb2947c589cc51f1fa72147ce5a42a857c8f86009723e991e156cb647c58ec2a114c8fb3879d23ee2e6548f8a729923e15ca5202a247c5424f11f161106285623e1126688f8b099223e1426708f8fe19423e1786608f85319023e3cc6253abf87c242cbe1f1d0b3787c31cc9e1f09733b87c226cae1f1deb3d7359c3e1802470f8ab69ec3ee2e65b0f8a729ac3e15ca4b0f8fc09cc3e143a4bc2a987c55b4c61f0c932187df83cfa1f0c4f2e87c293cda1f158f2687d98e4ea1f45012a87c9c34ca1f1d832287c8c04f21f1d432c87c550cd21f0a5d2487c300ce21f0a9d2887c7d4cc21f1dc52087d57cc40697e0f8ab69783e19266e0fb6079383e3c3e760f8b679583ecc72660fa2809183e4e1a7a0f84c89683e3b066a0f91809283e3a86720f8aa19483e466a620f85019083e187a7c0f8fa99703e3b8a277cb607c3004981f156d3a07db35ca81f14e53207c2b94881f1f813c07c2874b54d580f8ed29a03e3f4a480f85329c03e12ca500f956a83142c01f1fff2007df71cffef1f492ffbc5324dfef0ca527fbc3094efef09252bfbc2c94cfef52f723fbd39dcf7ef53f72dfbc2f5cd7ef1eef25fbc54fce7ef4df70f5f54fde3ffe63f7ab7b90fdeebee7df784f3977de182e6df78f0b937de187264f6bafbc7ffcabef7ef732fbd27dc8bef64f73cfbc2194b3ef0c3934fbc21fcf56d49f784a69c7de2dae51f78abb987de29de41f7bfab9bb1afdef09052f7bc315cddef09b7277bc73bcedef7f5734e355bde100266f7852891bde16ce7af78f8b96bde14ae6af78aab92bde3dae72f78b1b9009aa5ef0801317bc772485ef1f673e7bc5c5cb9ef15b7367bc5edc99ef1d773a7bc23dca9ef09f72013593de2ada44f78fff9e3de9cee58f7bf3b9a3de3e3a48f78ba19c3de2a2e50f7851b983de3dee40f78bf79fdde173e5f77845f9bdde2b7e4f77843f9ddde2ebe577790b099dde8492477784859edde3a165b7786399adde12e64b778fc59cdde165653778f3998dde3bd64377acbe9f5de572e5d778ba79b5de13d24d778f749d5de3c2255778b01995de3c524577a6299e5de3b525977a38b9a5de3b3249778ff69c5de2cfe51778fd2985de18d241778fd49b4e2fcef54772f3bde35cdcef1e053d5b539de2cfa76778b0b959de3bae) (ReplayFast.packedGroup 6 0x7abf863996afe12e66abf84f592afe3e5672bf95cb94afe7dea218eb15fc224c857f096d3e5fca6143cd95cbf84e69b2fe3dfa4cbf8fb89d2fe2daa54bf8b36992fe3bc234f0a25fc580cf17f1e111fc6562fe2ada68bf8a88922fe41ce3814b85fc24c4d27d50bf98ac982fe3cb640bf8a6d9fcfe12b65f3f8e6d9bcfe2c4e4f3f86539dcfe2f8e2608ab9fc796cce7f14db239fc256cf67f1cdb2d9fc329cd67f17c7195052cfe1002733f95cb94cfe64b2633f84f490cfe59a61ee8be9fc7784c4495d3f8f308a622da7f0c01269fc23c4ea7f1d512a9fc3004ca7f08f1229fc7d44f27f16092c9fc30e453cd693f8478924fe1926713f8ba6944fe119a613f8e97904fe15462bfebf1fc750cbc7f3d21371fc747c48cd4e3f9bf8856e2ec7f0aa32b1fc7c4ccc7f37f105dc518fe19267a3f8f26968fe2aaa6a3f8543928fe2d0e723f8f43948fe12b6623f8bad908fe11b67c3f8ad3970fe124e6c3f8f53930fe1686743f8ea1950fe78b2643f84c18ed02887f77df1db85e0feefbe3158ac1fc77acd07f0a9b33ef520fe2c76703f849d940fe3a76603f84ad900fe2eb67fdf8e6d97f7e2c4e6fdf85e393f7e3f4e22e4bbefc2d6cafbf2399199859f7e62121612a3efc2d6cf7bf2399132256f7e18026bdf9710823c297bf16b513375cf7e170a53df8f7e8574ac7bf7edf21efdb77cfbbf15a1297b5777e3b423c8cb6efc20049bbf08bd3aefd9a8cabbf1da132efc2e848bbf59df3cefd9b7c2b0159df861c9a77ea3be49df8ad09c77ee8be44dea8efda33cc3bf0a1920efc5684d2bd7edf856c97b7e13b26edf8f6c9a33a9dbf08933b6fc27acadbf099b3ed759b7e112646df84399eb7e3ce65adf86399ab7e12e64adf84159cb7e3ad652df8e7598b7e113642df8ecd9f37e2c265cdf85099b37e2b864cdf8be19d37e14a654dfb6f89937e2c660a6ca26fc2004f1bf08932c6fcda2cd1bf4d5f246fcb76ce1bf7a71286fc27a4c1bf1ee9206fc7ea4febf17a92fafc7fb4debf09eb27afc5faceebf0c732bafc2dcccebf1f0b23afc2c6cf6bf089b2dafc75ccd6bf161325afc5604e6bf0b2929afc2b04c6bf14c121afc748cfabf0ad32eafc734cdabf0a893a125357e1002755fae789557e13d2655f8f749157e3f3a795f8f949657e2f52362cb4afc7dc492bf089338afceb1ca2bf2ddb30afde9c482bf34c73f2fcb6acbcbf0973372fcdb0c9cbf1fcb3b2fc28acacbf176b332fc766c8cbf1fed3d2fd5ebcb4bf09eb352fc57ac94bf0aa5392fc31cca4bf1673312fc226c84bf35a73e2fc584cb8bf0a53362fc972c98bf0a491a935d17e758e545f84b99917e3a16445f90b09e17ed0be585fb5998f71ad0bf173d242fcb3b4fec9705f84ec9417e3db2530eb02fc300480bf1e5b3fcfc2d6cbf3f095b37cfc5d6c9f3f0bc13bcfc5b6caf3f16bb33cfc25ec8f3f167b3dcfde9542b515b9f851885622d73f1dc925cfc7ddcd75d739fb15794e7e6712699eb1cfc260c6ab1439f8ec19f67e13225d9f8b9a9b67e148e4d9f84a39d67e3ab6559f8e6d9967e14f6459f8e7d9493af33f309706495667e5d2e2e44b4cfc5d84933f088f38cfc283ca33f1e8f30cfc325c833f0a973f4fc5a3cbd3f08e7374fc5c3c9d3f1e0f3b4fc5fdcad3f150f334fc74dc8d3f586f3d4fd347cb53f0a65354fc2014953f080f394fc7a14a53f429f314fc26cc4f11429f8b389f27e4f125c9f8bfc9b27ecc724c9f86079d27e517a549faf8f9927e62b2449f84ad9e27e1806589f99989a27e2c4e489f8aa19c27e3c7a509f8ec19827eb11e409f8ffb9fc7e2db256eeaf8fc55b4de3f0c93278fca2f4ee3f31592b8fc256cce3f0b5b238fcccc4f63f16272d8fc5d6cd63f1e3d258fc2e9ce63f588f298fc7d4cc63f3015218fc30ccfa3f14fd2e8fc7ff4da3f29713bf75347e2ce2561eba8fc23c4aa3f0991328fc5714891d451f8b1d9e47e3c76591f849d9a47e12b6491f8ead9c47e2eb6511f8b139847e2ace411f85e39f87e4de21542af0fc2e14dc3f1d85270fc2f345c59761f93f08550aac3f0c93330fd86948c3f15c93d0fcbf74b43f5987350fde61c943f4fa5390fd1404a43f6639310fc9c34843f098f3e0fc9bf4b83f2301360fcb1c4983f09b33a0fc78f4a83f62ef320fc203c883f1e853c0fda7bcb03f1f53340fcc054903f0c33380fc53f4a03f1ffd300fd7d94803f1f5d3ff7ddfbcbfdf588f37f7c303c9fdf09c523775dfbe100257ef844999fbe113647ef864d9efbe18e65bef8b399afbe13d64bef84cd9cfbe2fe653ef8b6598fbe3fd643ef842d9f7be3fda5def85299b7be11524def8fe19d7be67d255ef862e997be297245ef8ee69e7be2d9a59ef8b6087f42d3df156d24f7c300ce3df154328f7c760cc3df1e8320f7c7fdcfddf35552f77c5b64dddf165d2777d9bbceddf59af060755bbe168a55aeb377debbc8ddf7b271fee5ebbe11e25aef8b529abbe3d8a4aef84199cbbe185a1508a977c2f0c875d62ef847890bbe19267cefa63d973be181e6cefb337933be2aca74ef8ea2953bec6de64ef8fa9913be11a678ef8601963bea74e68ef8aa1923be399a70ef8616943be3b0660ef8f41903be2a127f6f8ffb97dbe6aaa6f6f8ec493dbe2db2776f8b4e95dbe5136676f849291dbe42c27b6faad796dbe3a166b6f850992dbe12e6736f8f3194dbe3bd61fecb1b7c300486df08f13eb7c324cbadf0c3336b7c594c9adf0bc53ab7c7714aadf301532b7c54248adf1ff73cb7c7ff4b2df1d0934b7c30c492df16d938b7d79bca2df161330b7c270c82df1fb93f37c2f0413515e6f84499b9be11364e6fa0d79d9be18e6566f85c2886a2ccdf08f12337c55b4f4df0c932d37c2914d4df0c452537c7d4ce4df30152937c5424c4df09832137c7ff4f8df1ead2e37c7a44d8df5f652637c7f74e8df083d2a37dafccc8df08b52237c759cf0df08db0f23561be39f2686fb0d2921be2b92706f97ee941be4e1a606f84c7901be46027faf84fc97ebe2df26faf840793ebe98f60c0ebbd7c300caa65)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xac418e6fb31062c9a50bec620c5b2de8831673064d6d1063ffed441856ca51062ccae4418f32a9106134ac44185d2a110610caf841ec20ae10618721ebeec20c7ffd3083a8417420c30e415eda841861cbfe03908382814420d1d05e08309eb5820c5605a083334f4820c31cdc0831f8b5020c78ad80831ceb1b67601063fb61770ffc0c7ffd7f03087f6fc0c20dd3f031cf777c0c57bd5f031def67c0c267d1f03159f7bc0c2cfd6f03173f6bc0c26fdcf0197819d888e563cf031fff53c0c57658f030bd943c0c7f65f7031dcf5dc0c753db7030a8f4dc0ca93dd703352f55c0c757d97036bc145c0f5605e7030c7f59c0f3605a703597d49c0df295c7032f6f51c0da6fd8703097341c0c7cbdfb03096d5ec0c79b5bb031d0b4ec0c7335db033ecf56c0d8bf43dbdcd818412a36062c4af581857cad6063df27086eac0c77e52b0308bd3c2f796063ffea5819687b16063dbe8581ccc0be606107eb9818626b660665c23158ccc0c8384f081e98194e7aa60613cac981925ca260618aaf1818f4ebdc036303090b68c0c266c4b1d91818649b86062f1a2020d0c0c20058303a68140c0e5a05fd0309555f40c7955bd0309734f40c2c55dd0317155740c79cd9d031deb118763a0612daf6818f36ada062d9ad6818f6691feb2d031d0b7340c5baca301a6818595b1a063e5686818639bea0612e6ba8184859d603b503096d4d40c79b5d5030b2d46406aa0613d6ca818ef5a2a0618e6f28184b9aca0639d6d2818ecd9d6fb25031e737140ccc049481a28184ecb0a063db24e4ec140c2005f90309555e40c7955b90317e54e40c2f95d90315815640c7c543fd9cc819ffa9cabb1903172d18b87d20614223888da40c224da9031e7d4a40c55f5c903bf015240c257d890308a51dc1612061216f8818b85ae20618e6d88185b9a620639d6e8818bcdaa20648e21e6ce440c5a442a1188818653bc2062d4eb08184adb42062eb690818ad3b8206124e799ed040c324d810314c74040c569dfe0339a90fa96fc06c122088eef80c569d3e0309677780c319d5e030b0738bf73c069f7e168ec780c7c7d6e01f7018a6e87fb36e034fbf0b8775c06156a9701bee7af803ce031f8b5380c312d8e030c734380c25cdf603090b5d80c266db60316eb1ae766c069f7e098ef580c9b543fd9ab01a7df8283b96034fbf047362c069f7e1d36f980c7bf566030b850a8c74c069f7e088ec980d3efc2a1de3018439a8c063ce6c3018639a0c0612e6fd018e75af4063a16dd018ecd8d73b3a0317357680c7cd55a030aad0b4a7340619268d018f2dbd40616b6b50184adb54062eb695018433b9406174ea5018fa9b1406148a35f0c280c796df20314db5c80c256db2031cdb4c80c5aedd20317c75480dcabc1351c9018ad1a240613461d02f880c2b5d620309776880c78fd22031f3f7080c2afd4203350f6080cbc542cbd81018649bf8062d4a8c00df00c52d5bc0316b54f00d8abcd33dee01af0f82a935c0317c76700c736d1c0314db1cac7d80672b2b6019d1082e9bac0315e115546580618728600f300c5a354c030acd6300cb65c4ab186018eda9e0fbf40331095d00c9865b403583f4d00c284dd4031ee95500c7e748e4dca018e66820cb140344ff0eb97c8061126b2018649b48063f1692018625b880618e6a20184b9b080613368201997cbf0062dd6bc018529b70062cda9c018619bb006399aac019e9487d4b98030a330b3c630063d32f40184e28e5a3680317b53e4775006cdfe2b30ca00c329dc80316a75200c256d8803175b4200c58edf0030b071a5c6e006ebfe5ffeec00c7f6d30030a3b7400c256d50031cdb6400c571d100315a77800c269c7d41b0019cacb40063cb6900185adb800629b6a00184adb00062eb680018e6d9fffe2c4e3d98afffd98e4dfff26af27ffcc564efff1e5b2bffc2d6ccfff29e123ffc256cf7ff175b2dffc790cd7ff0ca725ffc2e9c58b173ff860094ffe3b8263ff85e090ffe2ee27dff84dc977fe10e20938b6ffcd9249bff3bc919f35d7fecc7266feaaffc5634cbff1e8d2d7f517fe3dc679ff843885de2b3ff1ee334ffc21c493ff177938ffc5dc4a3ff1cb90f1c587fe168a41ffabfc9fbfe17525eff9b249bbfe48e24eff8f749dbfeff8a1d9aab7fc538cc73d66ff9d68855b28dff156d3d7fd38e466ad5aff8ab69abfe9c72437ea57fc324ce5ff09c5297fc7b8cc5ff1f53217fc5c8c16257cff8ec4973fe186617c4b67fccf9c99ff1ee93a7fcc964a9ff1d73327fc31a489ff0b733c7fc5fac3fd958ffab9298892d1ff14e3247fc5ab4e1ff0bb1287fc2c4cc1ff1771207fc2bd43e197f7f840097dfe77926f7f9b2493dfe13d2777f8f7495dfe16523d96b3bfc7b8c8eff08710fbc5edfe15465b7f84989adfea2ea0b12a5bfc28c4a6fd737f9ba387d4aa6ff0c0131bfc93a42b11437fb31c9f5fe90fe3158aebfc23c4daff0c9326bfc5a94eaff0c452abfc2914caff527f22bfc5424f2ff1f532cbfc2ec468c1697f8f4c925fe102215a8b8bfc23c4a2ff0c9330bfd99fc82ff16a53f3fc7714bcff15c5373fc7d4c9cff15093b3fc5c8cacff0a031278599fe11e2467f86499e9fe2aca5a7f8b229a9fe3c8a4a7f8a849c9fe61321f52a93fc23c4c4ff0c93213fc5594f8ff0c452e3fc291453296c7f8f7c92cfa98ff08733a3fc75cca8ff0c73323fc2dcc88ff1f8b3c3fc5facb0ff2b970f745a1fe3bd64b3ea43fc796ce0ff0b5b283fcec44c0ff095b203fc5d6cff7f08df2fdfc329cdf7f0ba71f5053efe3b6a6baebbdfc5ed4af7f3ff52ccf59efe11ce47bfbcdf9eefe2b1a5bbfa6df9aefe159a4bbf84f29cefe29aa53bf84d598efe2b5643bf86399f6fe2ce65dbf84f59b6fe2e5638d6a6dfd78e417cd75bf8449956fe12da65bf8f36916fe2d9a3660bcdfc5f9cb37f164d2f5f5a6fe133649bf8ecd9c6fe18e651bf84b9986fe3bd67690a0dfcf9e4fd7f2d79182b57afe2ada6ebfa71c9dafa9d7f66bf2b5f5dafe3b6a50beab5fc91c4c57d66bf8e7591afe2dd6) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x9fa184adbbe862b8e66fed7d0c30059f4308f147d0c28c5ef431e315bd0c5425af431ec54bd0c5595cf43150753d0c256d8f431e5b43d0ca5a5f74316a10aa06ee8611e2dba18fd2a6e8614caeba184b2aae864602cba18ad3a2e863b4ef3a185d3ace863f4ed3a184ada4e863ab6e3a18bada8e8639b6c3a18feda0e861676fda18a5daf686148edda18e63a7686114eeda185adab6863a76cda1dad0a3687ae82f5a193308f4e36b430c016ad0c23c52b430a3172d0c78c54b43157162d0c54250b4315417cd0c2ab573430ca16cd0c3255334375af74d0c22d5534326a164d0c323513431ec578d0c7a0c17c5b1a1c710b4686a40691a18ae4b86862ceaa1a18ac6b0686189e81a1aba197103fd43f7215f50c76d5bd437dc74f50da6fddd43a1815750cbdbd9d431e6d4750c25b5ed431ccd5b50f8285ad4386a14b50e3885cd4320e15350cfb3d8d4347411a5761a86fa62faa19824aea861926daa1a1d5a6a872942eaa18fafaaa86155ecaa18a9ba2a862b92f2a197eeaca86cc72d2a1a280a4a864e1ae2a1a7d2a8a8698f6c2a1937ea0a86f91efca1b337af28614dedca18fa7a72862acaeca1a9d3ab286698ecca18ea2a32863ea6f4a19b24ad2861866d4a18ee29209329430c017250c23c549431cbd6250d9bfd094315c77c50c256d714316db6c50c541d314366397450c754551430b516450c5d4511430b817850c2105614316096850c5d5d214315c93062782862adaa0a18649b02863e3a80a18561bfc862d86bf218f1bb7c862cfe9f21851fbbc863f66af218f02b3c86acc28f21862682c4bee430c015b90c55b5ae430c934b90c2a35ce43158d5390c7a358e438a214390c2b0df64316c35d90c7b0db6430c1d4d90c577dd643167f5590c32bd96431fb34590c7815e64309315990c2c4da6430aa74990c756dc6431ebb5190c57ed864355874190c2f041771fd219824af4861802dd218478a74868756ed21d290ab4863aa2cd2185a8a34862a6ef521846bad486aa7ed521b37fa54862b92e521f3608571b4a430c936290d7a1d0a431f5f7c90c2abd7243163f6c90c777d324309317490c572552437c8f6490ca2f51243ef417890c9c3562434fa56890cbf75224326fd7090ef70542431f4f6090c256d024325e97f10ddebd7c4316db6f10c75153c43751f7710c7d4d5c4336496710c30cc90498e218600bd8862adab6218a72b58862dca96218eabb98863f02a621850eb18863c3e86218a8fbe88618beba218b17b68863c0a9a218fd9ba8861262aa218ae4b2886f91e4502c510c3005e443156d5910f2085a4431fb34910c7815c443c8c15110c5395844316e54110c755df843151f5e10c58bdb8431d1f4e10c24c5d8430aa35610c57d598431d474610c2d1de84308c75a10c256da8431d5b4a10c736dc843163b5210c2bed884314c74210c569df04309675c10c741db0430aa74c10c2fedd0432a215410d75fcf6fdc821862fa20863ebef0218557ac0862c7ed0218a9ba40863bbee0218f5aa8086100ac0218498a00873382ffc1ebe0aff062b4adfc18bd2a7f065442efc18e9dabf06aee6cfc1a41fa3f0639b6f7c18bc1adf063f4e451eebe0ef7052f831f8b73e0c31cd4f8314cb63e0c7b2d0f830a397de0d0ba5778328bd6de0cbf75378326fd75e0fbd055783450165e0c9c351783666f79e0c256d6783156569e0d31ed2783177171e0c5b6d4783751f61e0c29bd07831d317ee0cd2243f9dbdc18f74b77063b529dc1ece0bb7063f9eadc19ee3b370617528dc18fa7bd70614deb5c18b01b5706108a95c1d360b970610e2a5c184c1b17063d0685c19e9cbe7067d6ab9c1cba089e33b3831d836f60667061802e9c18fd2aa70612cac9c19180a27062b4ef1c185d3ac7067a72d1c184ada47062eb6e1c18fd8a87063fb6c1c184fda070616b6fec18b7dafb06e7fe1540ef60e9b053d831f4f7760cd31d5d830a6f6760c21c51d8316c57b60cf4e56d83451f6b60cf3752d832a217360c256d0081a6c18b01b1b06108a86c18aa1beb06aee6bac18493b6b067e9a9ac19510bab062eb6aac18fd8b2b0618761770c560c2005e5830a255960c5495a58324714960cd925c5833bc95160c266d85831d9b4160c2e6df9830c735e60c25cdb98315734e60c262dd9830b2b5660c77ad9983597d4660d2cfde9832b975a60c27a5a9831ee94a60d894dc98317ad5260ee30589831ec14260c7ca5f183241f052a6e3061002d8c18ac0a63061552e8c18f90aa30610ba0a54e460c3005118308f17860c781561835aff6860c754521830b517060c735d418308d76060c5725018330d77fa0c5dc57e833a89337f77d0617529f41a22787ba3de8337dd0fed6bd061926cf418ec1a3d063b8a428efba0dd87c2c75b741a3dd87d4bae831fcd25bf65d062adae7418aa1a9d06602ac7418ec1a1d062fbafb418be6aed066aaadb4184aea6d062d46eb418419aad0610cecb418b33a2d0612b6f341846dacd0618f6d3418ebda4d06183235c8f1a0c7634420da3418b018f833868317b50fdb60d0618e6fd4184b9af5062dd69140eea0c27ad3a831deb76a0c31cd5a83097366a0c73ad1a831d0b7aa0c766c4b1db54194e7b5507c60295419917b950612daa5418f36b150673f285418639be5061656382edca0c7f0c3fd9d9419af28908b328320e174a0fa6050501a9418fbab25062eea8941841185f43e283860158a0d98e44b01d1418f1ea180322830ab558c0785061872a141baffa180382830c39672060506156a7dceff20c224d7c8316136f20c284d3c831dc31f347b9071482ae41933388c039c8377df1fb8639061126f6418439ad9063ce6d6418eb9a590618e6e64184b9a990616e6c641844da19063b36fa418bf5ae9066212da418b09a69061426ea418be1aa9063b867daee520c5f0c3fd98a41861cbc9064dee3f70d920cbfa413a9d2418ea8a490616a21770f120c77e5f401a2418bddb090761021fbac120c5a3df8830a7f5e20c77e46be9dc4184b6a710643ea1e6cf620cc424420d) (ReplayFast.packedGroup 6 0xb734ec8c7515db230a2556c8c21cd9b2309eb46c8c5b2deb23092b5ac8c5c6dab230cab4ac8e8a45cb23087f52c8c20dd8b230af742c8c77bdf323159f5cc8c5cfdb32309bf4cc8c31fdd3231e0554c8c7ffd93231e9544c8eeb85e323b71158c8c52d5a3230ab548c8c5ad5c32315c950c8d200d83230a8d40c8c7a35fd23083f5f48eba45bd2315d94f48c9c35dd23778f47486ba463ffece91be528773b1d231fff7b48cbf756d2315656b48cd40d2d2328bd7348c256d4d2331596348c7f6d0d23155b7d48c7d6d75231d5b6d48c236d35231ffb7548c7bed552359ff6548c7ebd15232d497948c773d65231fe96948c2645252309197148c7b8418a1a2918f4ab0a4775c282918a7ebf2478622bc91db88b7246296a9c91855abb2462d6aac91b743b3246fb568c91b763bd246d38eb491861cb5246151a94918f46b92462b1aa491e848b124618be84918a9bbe2462cfeb8918fafb62462c7e98918eefba2462b92a891ddd0b22476122889184c8bc2463b06698ed848df2943f9dd0918600a42462adae0918f02a82463f66c091ef88a024639caff118572afc46873e6cc2ef88fdc453e230c017788c23c55e231d516788c2d451e231e374e707dc46d3726978db88c7dc5ae2308934b88e4c45ce231e8d5388c56358e23ad114388d488df623166d5d88c54cdb6230a494d88c22b5d6230a535588c534d96230afd4588c52e5e6231fed5988cb455a6231515052a64c4697bee311c140a8c46a446096ce188c30050623156d7e88c30a57a230bf76e88c7ecd3a230c397688cc5556a21ad11c570b34463dfa8d118b7ebd44612462ec8da88c22ddaa232d494a88c2314b1fde5118fffa94478c22c51184eba144616eef911844fae4463a7ed9118b9fa6446397ee9118b5faa4463f66c9118f02a24463d2af111c560ac446b2fad11184b9a44461296e11185a5a84461456c1118ecda04461872fe118552af8474422de118546a78463d1aee118ac6ab8462fbece11d620a38462f6af6118f2fad84715c2d61185d7a58463dc6e61198aca98464ace1712e308c23c50c230c937d08c7ffd7423c2116d08c7c15342308857508c595d54231db76508c55bd14231def7908c287d64231fb36908c30e4f98192118fb7b88462b1aa211e3b09f4c384231fff4108ea045f823087f5e08c20ddb8230af74e08c567dd82309bf5608c31fd98231e054608c7a55e8238ac15a08d65f5a82309734a08c5badc823784d5208c7ffd88232d0f4208c7b7df023158d5c08c82f5b023e5814c08c52d5d0230ab524016a0462adac811d808a20462e3af0118eda9ba1b6023c3e16808f2b85202315f77008c2fdd40231fb36008c781500231e957ff0e2b057fc3597d6ff0c25cd3fc31d0b77f0c252d5fc30b4b67f0c28ad1fc316eb7bf0c766d6fc30c396bf0eeb852fc314fd73f0c76d58fc1a7e1f5b0917fb8fc30b4343f0c789df7c315275df0c756db7c308db4df0c581dd7c3170755f0e4f8597c30a8d45f0c7a35e7c3158d59f0c79dda7c33d21053b64f8697bee3e1a2d1a8f87b6c21e6ce1f0c300507c3156d7ef0c53957bc30ae56ef0c5b953bc31f9f76f0c28755bc30c5f66f0c7ecd1bc31e057af0c76d56bc38ac16af0d65f52bc3097372f0c252d4bc30b4b62f0c28ad0bc30c397cf0c572573c30aa56cf0c751533c3bae174f0c53f553c30b4364f0c789d13c3092778f0c549d63c31d5b68f0c5d6d23c308db70f0c581d43c30b8760f0c2d1d03c309c77f70c5c9d7dc316a76f70c5c1d3dc315657770f5b855dc30a8d6770c59351dc34bdf7b70def156dc309d50f0f75b86192696e18f89b9b8617a6a6e18aa2b1b862f4686e18518beb8664521ef4dd70ca1bdb5c323814d70c7fa5d5c30b995570df4fcf949cae18edab338315c308937970cb52565c31f45707074b863ee292e18bb8b8b8610e2a2e185d8b0b863f6282e18f30bf38614debce1adefb73862e8a53c4ce70c735dd9c315c95670efe842ee1cce18ab6a33861926f4e1c270ad3861586d4e18b61a53863c6ee4e18b3fa93863f66c4e1ab309d98309c30c017c70c23c571c396016c70c754531c315377470c7ecd51c31e056470c7a5511c38ac17870e9d8561c30a8d6870c563521c3553f046b783863fd2a0e1f9808294b81c30c934070c796dfec30b5b5fb0c256dbec3175b4fb0c589ddec30ba712b46bd861926cf618438bdd831ec309d11aca7dd865912b7618bb8b5d863ea697618f22abe83cec315b5221f69d86d4c2c7618a5aa1d86156afb618b5a9379376c328c9064976d86156a600ecdb0c2de5d6c32cd90b896ad863b6a8140e5b0c23c516c30c9379b0c25ed66c3162769b0c5a6526c31d4371b0c284546c315831a0c70d86192683618bbdbf5862b4e737edeb0c270dbac314fd0ae9675861546ed61860287c4b5ac31cfd0ae9735862b9a3440c6b0c2735eac314d3046a6d5861126d5618631a55862cc6e5618529a95862b861fece2b0d4bbc112585618649be5863f72b96184dcb6586134699619766824e3d2c3089354b0c25b592c320110f36625863b7af1618b21ac5863f06d1618621a4586157a3e2cf0b0c52d542c31f6160b0c5d8502c31fff7f30e69857cc308c96f30c53253cc30ca57730c2c955cc31f256730c7eb51cc386617b30c785d6cc31fd76b30c73dd2cc30a8f7330de35d4cc30ba16330c768479018661855abe9862d6aba618ad0ae183b4c315a17120669862b42ea618fffaa9864e1aca61855aa29862d6af261f130ac986151ed261863fa4986171a7dcef130ee18544c30b8d6130c5e5504c309377e30c2efd78c30a7f6e30c307d38c30abf7630c217d58c31d176630c77dd18c3098f7a30c5efd68c31f5f6a30cbf7528c37c8f7230d31ed48c31f4f6230c29bd08c309d97c30c2be5fa41b861bee7b6186191e739ecc30c3005d0c31ebb5430c55ed90c315994430c7a65e0c31fc10ad46c1861262d0618551a41861626e0618edca81863dc60938e030c2c4d00c30a3b7fd0c736c134dbfa18fedb7e87b002)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x158d40d8d2f7dfd631db55f58c787dbd63f7d14f58f6a056341eeb18ab6abac61926ceb18fffa3ac71562f6b18561adac62d86d6b18f61a5ac6183ae6b1843fa9ac62cfec6b18589a1ac73662fab18553aeac62bbedab18eada6ac61262eab18f5daaac62bf6cab18f309561b15631fff7958f4ac56563f01104df74ac6192692b18fffb8ac78e62a2b1863fb0ac62b9282b1df98bf2c63dbebcb18498b72c615469cb1c798bb2c62d0aacb18522b32c6188a8cb18552bd2c7e162b4b18f46b52c6107e94b1f458b92c63fb6a4b1851db12c612b684b18e6dbe2c62b4eb8b184d3b62c63ea698b18a7182c4bd16317715458c7e8591631e614458c2ec4b7bdf0b1a5efac2c72162d0b18a5abdf4321631f717058c224d416361816058c963d01631e6d7f98c54cce0e1bf318fffb7cc62b1a9f31a5efbbcc63abeaf3184dab3cc7efa25c40c798c24c5ee630aa35b98cdf75ae63156d4b98c27edce631fb95398c2575cc61c731cd98a1cc61872fb318ae4aecc6ebfedb31d5988777b3663158d7598f1d84b881ab318fb8b2cc611268b318b3abccc61262b331f098b4cc63d1a9331acc3b8cc65fbaa331e898b0cc7c2c283318ab2bf4c63a8abd318552b74c63b0a9d3185c2bb4c61412ad318529b34c63b128d318f96bd4c61866b5318b36b54c6399a953185e6b94c63eaaa531945eb14c612b68531856dbe4c61676b9318b5db64c6144e99318fd0ba4c63cc2a93198acb24c6b7be8931e680bc4c62b12b131e480962fba26316854898e04c41549e131a5efa84c78ec2c131b0c0b208302631e8d7f18c58fd7c63ef416970778c63ffe9e31d318bb8c617eeae31862fb38c62d7e8e31863fbd8c6143eb6318bdfb58c62a6e96318b3fa5803cc631e612a7e698c63ffec631cca8a18c71462fa318f97ae8c62e5eda3185cba68c63a5eea318e5baa8c62c5eca318657bfb4314631fff7918f08c564630b776918c227d2463173f7118dc2fd4463f1515108708c63ee282318ab6bf0c61126bc318649b70c63ffe9c31c3e8bb0c63a8aac318b52b30c6134a8c318ad2bd0c6154ab431e4e8b50c63b0a943185c2b90c61412a4318529b10c63e5a8431c418be0c63e3ab831844eb60c63d869831843fba0c74422a8319804b20c62b1a15dec418c3005e063156d5818c7ffda063b7d14818fff45c06316295018c2bdd806330094018fbf4414edffd18fffaff4749a2dfd1ff68a7f477da2efd18ac6abf4697becfd18edaa3f463cdaf7d1855a96ecb6fa30c016be8c23c52fa3164173e8c79054fa31d5163e8c2d4567a187d18600bef4611e2bbd18ae4b6f47a7a29bd18b20baf463c82abd18ea8b2f4616a28bd18bebbcf463c6eb3d1d82885dc3a7a31f7149e8c55b5c7a30c9351e8c7ffd87a3acd141e8fe345fba31d895ee8e9145bba30a094ee8c7615dba30aa556e8f27459ba391d146e8c7c75eba3089d5ae8c2b0daba3087f4ae8e8845cba33c5952e8c7a358ba3158d42e8c269df3a30a3f5ce8c577db3a31cdb4ce8c2ec5d3a3093154e8c28ec2ee1c9d18ab6a27461926f1d18fffac746163ad1d18b8ea3d4323a31fff70e8f9b4543a3a4d160e8fdb4503a3bed17f68d57fd4421bed18600b7b462ada9ed18a72bbb462dcaaed18fc0b3b46143a8ed1aa818547beda3158d5b68c7b35ada34bdf4b68ead8412d9e6d18600a9b462adac6d18449a1b463ffefad18614aeb461452dad18b14a6b4615eeead1dd28aab462d6ecad1b0ffa2b463e8af2d18ff4acb46116ed2d18529a4b4786c2e2d19663a8b463b9ac2d184ada0b4610eefcd18b13af346194edcd18bdaa73463e26ecd1deb082d0b59a31fff6668f134519a3b4d17a68fa10529a1b4d18fffb5346187209beca68c7ffdc9a30c395268c567d4821c4d18fffa13461872087efc68c23c571a3156d6c68c324d31a3d0d17468c2b0d51a33c596468c329d11a394017868c256d61a30c45364774346180290d18ab6b8347bea2a0d18414b03462c5280d18a7bbfd461882bf51d228ac543bea3156d4fa8c324ddea31fff57a8f1d459ea30b1d47a8c2df5eea3177d5ba8c26fdaea3a2114ba8c790dcea3158d53a8ffe44124dc751cea8a1d462acafb518522aed46188adb518600a6d4611e2eb518a84aad462c76cb51849da2d463a76f35184adacd462eb6d3518e6da4d46194ee35185e3a8d463f4ec3518f89a0d467fcefd51855caf5462d72dd518520ac5433aa31fff76a8c541d5aa30b0766a8c256d1aa3175b7aa8c569d6aa316a76aa8c81a52aa39d6172a8e21454aa3159f62a8c747d0aa3151f7ca8c5a3572a399816ca8d2f7d56c199518fffba5463b6ea9518ab7b25463bde895191c4a4843e2a3158d0e6f6c5461926d151e328a45462c76e1518f1da85463a76c15184ada05463ab6fe518e6daf9463fb6de518a83a7946194eee518bedab9463f4ece518ab2a39462e26f6518f89ad94640d2d6518fa9a59463d72e6518e71a994614e21770e328c23c50ca315097d28c3115a4a1ba518ed8b694764a29a518bfdba94612b6aa518fedb29462a0e8a518653bc947f0a21770d928c76c43af1d2518478a49461926e2518a84a89461862c25184dca094613f6fc518afdaf14612b6dc518eada714617b6ec518ad3ab1461076cc518553a314640d2f4518bb8ad1462e26d4518f89a514614e2e4518f918fd2348a30a456228c7c8d08a394011e2c7e1462acab8518f5c87c4bb0a30bb5137b661463dc6a7e0f428c532d50a31ecb6428c28e418f188518ae3bc1462b4e3fe6d828c7f6da0a30a3b4828c256dc0a31cdb5028c571d80a315a74028c269c7fcdff918badafe462dbedf918b53a75833f23156d77c8c324d5f230ac367c8cf1651f23364d06537de4672ceb7918ab6b5e463d7a97918bde82a73cf231fff53c8c54e58f231ef943c8c7a15f72309295dc8f9445b7231e3d4dc8ceb1dd72309e955c8c25cd97231f8b45c8c212de723164b59c8cd925a723094b49c8c2d2dc723176b51c8c53ad872316eb41c8c766dfb230c735ec8c59cdbb23) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x14f75544c2bdd951315f74544c72dde5130bf75944f79c5a5131e954944fb225c5130a8d5144c593585130c4d4144d2f7df9130a775e44c79ddb91308774e44c5ed583e1ec89fdb8ab2262e4acc89857ca32262d6ef489c844ad2263c7ad489e878a52262b92e489861ca92263ceec48997c4a122610e2f8898fbcae2262ff6d88984ada62263fb6e8898a83aa226194ec8898bb8a22261626f0898618ac2263d72d089a5a38d99b2113bf097044fbc2541131e776044c29dd0113168d7f84ec3c53301bf09cc28b7c262d4a9f0984d28f55bde1309313b1f6bc262adacf098649a3c263ffef709ef78adc27ca12d7098f8ea5c261586e7098b61a9c263aa6c70985a9a1c263c6efb09843faec26195edb098fd9a6c279612eb098f26aac2610fa9f90e584e8c2516134bdf7984c5d7d661317b56984e9dc5261369b97184e07c5c141a3098546b0c262b1a83098f46bf427f6e2bd098589b74262bbe9d09851fbb42615f2ad098653b3426134e8d098498bd42618deb50984adb542639b6950984388d15bca131fff5284e08258a1308374284c77bdf213159f5c84c5cfdb21309bf4c84c7cbdd213784d5484c7a5592131fff4484c5725e213d6095884ed825a2134bdf4884e9dc5c2131d5f5084ed10582136bc14084cbf75fc13270d5f04f9605bc131e3d4f04d31eddc13a1815704c7ebd9c13083f4704c2be5ec130c4d7db86d8263ffea608eb04c7ffd2c1315c97304f88254c130a8d6304c56350c131e8d7d04fedc57413d9f16d04c7b7d3413083f7504c2be5541309316504c2a8d14138f317904c7ebd64130c456904c7b8d2413c0617458788263ffea209a5efb0826136a1d5ec104c7ecd5811fc098478af0261926dc098f82a7026110aec098b2bb484358131db56604c23c518130c937a04e902568131f056a04c2215281316577204c55bda421a409b743b10262ada8409e5f8be02610fab8098e5eb60262b7a9809fbf8ba026153aa8098ae3b202612b688098fedbc0262d76b00984fdb4026cc7290098600b802611e2a0098ea8b002616a280098ba8bffc61702bff185cbb7fc613529ff18ae4bbfc61772aff18a8985dc39fe3093147f8c2a8c3f71f7f18eabadfc62c5ed7f18ae4a5fc77da2e7f18b3aa9fc62b1ac7f1c8f8a1fc697befbf1d3b8aefc6189adbf1b5e0a6fc6549eebf1fdb8aafc62c4a78c0e5f8c300517e3156d79f8f27c567e3d5f169f8c539527e31ce571f8c755d47e3089f61f8c58bd07e315c97ef8c30e57be3bed16ef8d18fd3be3fb7176f8c56355be3172566f8c58951be34bdf7af8e9dc56be32a4f3c60757c63d2a95f1ff78b97c70be2a5f18e97b17c6e17ef150c2f8c5635f3e31e8d5cf8e7c45b3e333574cf8c24bdd3e308df54f8c9a64fafdc9f18546a27c63c9af1f18b26ac7c6189ad1f1ff78a47c62a3ee1f18e8fa87c697bec1f1d3b8a07c6d7829980ff78da9857de34bdf53b877bc63ffe9ef1862fbbbc62d7eaef18557b3bc618fe8ef1850fbdbc62f7eb6f18a9bb5bc62cfe96f18f4ab9bc765e2a6f18546b1bc697be86f18fafbebc61872baf18bdab6bc685d29af18f1ebabc74ee2aaf1b5e0b2bc6549e8af1ff50bcbc615f246ead978fedc5a5e317254978c2be5c5e30a6f5178c572585e30c394178e53c5f9e3b4f15e78f03c5b9e31ceb4e78c5badd9e30c735678c25cd99e308734678c27ade9e31f2b6c786d3c61216d4f1d2788742b29e3099b7278c766d49e30c736278c25cd09e30b2b7c78c79cd71e31deb6c78cae5d31e3d0f17478c58fd51e3f7716478c777d11e3158d7878e0a0561e34bdf5078743c63d1a90f1a5efb83c74302a0f18a5aa9dc381e3b7714078c58fdfee32fdd5fb8d2b45bee3f7714fb8c777ddee3158d57b8d2f7d9ee31f5f47b8c9c3498f5f7718498b1dc36ee31e8d6bb8d86052ee34bdf73b8c76d54ee30ab53ee371dc610e28771f7a085dc3f6e38ac15db8d65f5b6e309734db8c742dd6e30c8b55b8c7a2d96e3094b45b8c2d2de6e30a2b59b8c5dada6e314eb49b8c5badc6e31d9b51b8c316d6ae1c3718fb8a0dc61126fd71a5efaf5c7e162dd718552a75c63b0aed7185c2ab5c61412cd718529a35c63e5af571e858879b36ae31fff6ab8eb9c52ae3de7172b8fa5c54ae3087f62b8c20dd0ae31def7cb8c567d72e3173f6cb8c26fd32e3784d063f7a5c63f66a971862fb25c62d7e89718557bc5c6143eb1718bdfb45c62a6e91718b3fb85c73662a171d438b05c63bbe81718f46bf9c61262be71cce0858fbbce31fff4f38c2bdddce31fb305fb6b9c61802ce718ab6a39c63ffef671ef18ad9c63c7ad671f038a59c61052e6718b14a99c6112ec6718edba19c616eefa718a7bae9c615eeda718afba69c6396eea7185fbaa9c62b92ca71e938a29c62b1af271a5efac9c63b6acf30e938c23c524e30c937138c29dd44e30aa36138c24c504e30bb97e38c27ed78e315fb6e38c2fed38e3095b7638c756d58e31cdb6638c58ed18e315a77a38c20ed68e30aa76a38c231d28e317717238c2c4d48e3a8716238c7a3508e31e777c38c2c3570e314e36c38c2ec530e309f57438cc6a43ea5a871a5efb21c7e16288718edabc1c6154ab071fbe8b41c63b0a907185c28b433c0e308f15038c324d80e31fff4038f5ec5ff63a3b15fd8c7c15bf6308854fd8c55bddf6309ef57d8c77bd9f63081f47d8c287def6366ff5bd8c30e442cdd7b18478a5ec61926e7b18fffa9ec62e9ac7b18466a1ec6113efbb18e9faeec62e7edbb18e5fa6ec62d7eebb18e97aaec73662cbb1b37fa2ec639bef3b18ae3acec61546d3b18498a4ec612b6e3b18ea3827d347630c0161d8c7ffd07638db17ed8c79057b6317d76ed8c20dd3b63153776d8e7c455b631e8d66d8f1d852d018db18fffbd6c78b62b5b18557b56c63e5e95b18b97b96c62c5ea5b186579d7fb8b630c0142d8c55b5f3631fff5cd8fbac5b36314e54cd8c7395d3630ae554d8c7a7d9363159f44d8c7e7de3630a1d58d8c5475a3630c5f48d8c30e5c36315c950d8efb458363) (ReplayFast.packedGroup 6 0x1d254454ec2a5e1531ed718ac6c2a62b1ad0a9f894a42a74652e0a984eca82a62b42c0a98400a02a74e52ff2985e4afca62f92df298f8ba7ca6136eef298b9babca62dd2cf2991eaa3ca61896f72984b9adca62dd6d7298edaa5ca6417ae729b8b987edb4e539e296394f4ca50e531db57d94df73d7653b8496d94fcb25365382817594c27ad56531deb6594c31cd165309737994c73ad66531d0b3e2074ca62d6a932984f2b3f23c653c3295194c2a5c62b1c3298ac6a0ca77a52fd298f6b998e37a531e056e94c30e53a5308017694fc4a55a53b1296694c2f251a5317c97a94c7c5d6a5309b76a94c56852a530ae97294c7e2d4a530c4b6294c31cd0a5309737c94c242d7253099b6c94c5bad325324717494c82f552531fb76494c7ad51253b8294d987c4a62aae3158d894c5685a25308014894d2f7dc2539e295094c76d582538f494094ee125fc53f2c95f14daf05bc539f896420678a6156a2a4ef714c30e59c51ae298f7c9cbb39c53e2c94714c2a35ec53a4295b14c2535ac530c174b14c5b5dcc5315775314c53bd8c53171f4314c54fdf45314bf5d14c3135b45317df4d14e28a5d45315a15514c5d859453bfc90f87628a6296af2298b5a9bb1b645309156914fbf2418a992298478b88a61926a2298f2db08a616b6822984adbf0a62eb6bc2984bdb70a62a0e9c29849dbb0a62cf6ac2985d3b30a62aca8c298b62bd0a63d8ab42984e2b50a6183294298a84b90a7e9021f52d214fa0a5885314b54214c5ad5f0530ab54fa46e0a63df2d829857c919ab3053240923e77a0a7f312a8298528b20a616ce88298f8bbc0a614aeb0298aabb40a63dae902985ebb80a62c6ea0298ad0b00a6189a80298e6bbff267312bfc98eb4b7f26c1229fc98452a7e23df930acd57e4c27959b91cfc9f964a3f26539e38d6fbe4c2b5d6f9309776be4c2c7d2f931f3f73e4cd43d4f93170f63e4c73ad0f9316eb7de4c31cd779309736de4c21cd379309eb75e4c7cad9191abc98fffb2f263d3a8bc98ff6bcf267e3214bcd9e4c2c65a793091949e4c2e7413f9e3c98566a8f2613cac3c98a6aa0f261356fdc98ad5af72618e6ddc98b39a77261336edc98575ab72648e220bce6e4c20051b9308937ae4c7ffd6b9334976ae4c24b52b93091572e4c73ad4b930aeb62e4e12050b9308557ce4c31cd739316736ce4c2ead33931e6b74e4c246d53931f1b64e4c266d1393088b78e4c56ad63930a6b68e4c5c6d2393085b70e4c91c54393fc4960e4c560503931e217f64c58857d93150d6f64c28d53d930a337764c23755d930c836764c294d1d931fed7b64c5d8d6d930c236b64c7a752d930b457364ce9c4d7f5a6c99238a5a038d9308014364c7c2df5931ceb5d64e3a05b5930c6d4d64c7acdd59315255564f65259593f94923fd62b27a5920800f964c2cad65933329107074b2616ca92c98bb283153c5931f715164c224d8593a0c94164c2535f993154d5e64c7535b99308174e64c2b5dd9931ed75664c25dd99931cef4664c2c7de9931e3f5a64c7cfda993158d4a64fc325c9930c6d5264c73ad899316eb4264c31cdf19309735c64c21cdb19309eb4c64c7cadd193c8c95464ec0042e1dc8c99107a2327f0928280f864c52d5619316b56864c2ad52193165f7064ddefd5e91a0c9dba4b0326296a80c98ac6bfd262d6abf49855ab7d26dd8e9f49b4e3bbd279e92af498ad0a3d239e931d6939cf63d26fb9ef7498b07ae1836e9308936ba4f55252e931ded73a4c2fb54e931f4363a4c530d0e931f937da4c245d76930c376da4c58dd36931fef75a4c52fd5693158d65a4ec0051693168f79a4e8d2566934b5169a4fe1252693087371a4d7a858691a34984529418386930b5f41a4c31cdfa930c6b1c376f526159add4984f2a752613563da8f6a4c2b355a9309e566a4d59451a931f757aa4c91c56a932c610635755278a9295498528b952618aea5498b6ba18038a931e0542a4c5d850491f949eb00ae52612421580eca4c7ffd32931eb374a4c91c55293099b64a4c2e6d12930c7378a4c55cd62930b2b68a4c26ad22931ceb70a4c286d42931eab60a4c215502930c6d7f24f98057c930b556f24d1fed3c931e9d7724c57f55c931de10a6a73927b5028e4992c7bd9262d66b6498acdb5926173696498b39b99262ae6a6498bd5b192612d686498a8dbe9263d56ba498fb8b69263ffe9a49848aba926125aaa4996cbb292618da8a498eaabc92662e2b2499cf0b4926186a924985c4b89262e22a2498a86b092615ba0c82c124c56853091fc498400af1263ee2dc498449a71262e82ec4985a0ab12639eacc498b6aa312629a6f44984cead1268dc2d4498529a51263fdae449c7b0a91262e06c4498ab1a112645260a08fc24d777c1001b8498f39b6126439e9280cc24c5635d093bf895424c305d909315774424c53bde093171f5824c54fda0931f0f4824ca93dc0937d315024c229580931db54024e4a05ff13df8937636fe275f12c788efc4ca73d32819f89cb40bbe26ff8aa180d7c4c20059f130b6547c4c5d95ef1315e75bc4c59bdaf130c9f4bc4c783dcf132fe153c4c2294fa61c7898400a1e263ee2fb89c5c4aee261902db898a70a6e262dc2eb8985b3aae2613cecb89850b99efb1713d38979c4c241567130a57430074e278712938985ebb8e263ddea389af50ad203871308f141c4fe625fb131e095ec4c7c5dbb130a974ec4e7c45db137d3156c4c57259b1308a546c4c2765eb131ed95ac4d06fdab131e974ac4c565dcb131d8352c4c76d58b13099142c4d2ccc2eadf989fe04a180373131fff6cc4c30e533131fd905477a62611e2a9898be2b2626f55e89898aa482cd3e3130c9358c4c5555a3130a8748c4c5a1dc3131e8750c4c256d8313175b40c4c236dfd1315a75f44c249dbd131ea7120b67a263ad2f688f744f22042eb1ae898ab2b3a2616f28e8995348541bed130c015b44c55b5ad131fff4b44f9e45cd1330495344ebc258d1308294344c30a5f51316295d44c225db5131db74d44c2dddd513))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa47718cc74ed4633dd19618cc591506330a997e8cc54257a331e910628774662aca9d19f08cba623da3315c9668c6b4663c9af188e68cc7a351a338f697a8cee4643c3db5198f1eb546610fa95198f02b94662b92a519c7b4b14663c3e8519e174be4673232b919f180b6467f092afa8cc8cc2a35d233158d548cc7a359233151f448cc747de23315a1588cf0865a2339e190b176446678c21f8af08cc23c542331edb608cc741d023315657f0cc2d657c3315c56f0ccb60418a19e19c574bb8679432ae198f6cb3866159e8e198ec1bd8661322b6198b9ab5866188e96198523b9866128ea61984adb18663ab686198e6dbe8662a0eba198b13b68663c769a198ed3ba86639f6aa19922c8550b9433fc19450cc266de4331d9b590cc31cda4330973490cc7e2dc4331e73510cc77acd8fdc2198551a0866108a96e8fe0cc23c578330c936e0cc91c5383387e9760ceffa558330a03660cc7d4d183315a77a0cc769d68330ba76a0cc5e9d28331fa7720cc256d48331d5b620cc5d6d083308db7c0cc736d703316bb6c0cc25ed303309fb740cc329d50330a47640cc5bed10331e7b780cc74ed6033e769680cc74d520331735700cc56a540331d49600cc7645003309917ff4ce15c2a11bfe98aa1b7fa62c4e9fe98f13bbfa62a4eafe984adb3fa63ab68fe9846dbdfa62c76b7e98ad3b5fa612ce97e98633b9fa62e0ea7e9b8bfb1fa7cbd20acec3f4c5e0df7d31d835df4c2b3db7d3e5e94df4c569dd7d31da755f4c2e9d97d317a745f4c256de7d31d5b59f4c5d6da7d308db49f4c5aedc7d3097b51f4c27ed87d30ca741f4c7fedfbd316fb5ef4c79edbbd3e7694ef4c78e5dbd30c1956f4c58bd9bd3d16946f4c7be5ebd316855af4c5a95abd361ff4af4d17fc135de5e98449a97a61926c5e98fa9a17a611a6f9e98b91ae7a63c8ad9e98529a67a6298ae9e9cb74aa7a62c5ec9e98f7ca27a6fefef1e984c2ac7a77dd2d1e984ada47a62a0ee1e98653a87a610cec1e98ab2a07a695fefee9f900a8ba37dd30c7b6f74c781d3dd30c477774c30655dd398616774c756d1dd31d077b74c2a9d6dd315656b74d2bfdd31196e98498b9ba62beaa6e98ea3b1ba6168e86e98463beba612b6bae98eadb6ba639b69ae9857dbaba63a0eaae98553b2ba617f67b7ec574c260de5d314e35974c32b5a5d332a94974c5c35c5d322590b2368ba6d9fe09aee174c7dc505d308937e74c313d79d309d96e74f1da539d3f8497674c21cd59d30a736674c79cd19d3e3017a74c31cd69d316736a74c25cd29d3158d7274c7a3549d30b956274c20ad09d309ab7c74c73ad71d308eb6c74c742d31d31d9b7474efb4551d324716474c58bd11d3ae297874e8da561d3166d6874c292521d315337074c22b541d35cbf0529703a613b2c768c074c52d5fed31e955fb4c5ad5bed31e1f4fb4c30e5ded315c957b4cce259ed31d6947b4df23deed30c4f5bb4c2765aed315a163b465da7e022a768f3b4c211560c1a7698fb0bf5a38ed30a194f4461da61002fb6985a0a4da376d308016db4c224d36d31fff75b4c2d0556d3174165b4c7d0516d316d579b4c73d566d3159d1bf074da64e720b54c9b4c7d0429a9e36984948246346d31f7161b4c224d06d315cd128c7f5a611e2bd69d9d4b75a7fcd29d698546bb5a61872ad69eab4b35a63c128d698484bd5a63d1ab5698f02a7c43aad31e054ab4c23c5cad30c9352b4de5e58ad3156d42b4c324df2d3e9695cb4c2b0db2d316c34cb4d59841625e969aaffaa5a639bec9698f46a25a62fbef169baffac5a6ae7e3158e8b4da5fc2b3191698f22b85a62c8aa1698fa9b05a6d1fe1508c0b4c5a14c3fdfe69e934a39a37cd31e736f34c25cd3cd31d9b53647b9a6146eae69864bb39a610724fbec734c30e5ecd3ba695b34c275dacd31cbf4b34c7c3dccd30c7d5334c58158cd31db55620619a6296afa698b5a9ce7b74d31e056d34fa9a534d317610b077a9a62ec2aa698f47b29a6152e8a698e87bc9a62c9ab269baff974fba4d31d694934ef1a5c4d30bd75134c7bbd84d3153f4134c56fdf8d3f3a9056f6f1a718d2dc698482a71a614aeec698a77ab1a62fdecc69f9d485dbb18d3c8697a34c253568d30c176a34c5b5d28d315777234c5c7d48d314bf6234f61a508d31db57c34e28a570d3afa93763761a7f0929869c514ba1a7c602a8698eda9bb1b90d390694434c7c5de0d309b75834c7bdda0d3f3a9063b641a75752e069b4e3a81a76f52c069861cafea300d3e3017c247fea7e7521f56dfd4da6e5bf53270d4fd4d1405df5366396a006bea697becfa994e7a3ea6114af7a995cbad5036f530a516bd4c2d9d2f53155773d4c7b5d4f53163763d4c235d0f5315a17dd4c78157753164d6dd4e7c4537539f8975d4c2294d781aba98a5ab2ea6d38e8ba9861ca1983e7531e05237f6cea62adad3a98649a4ea72352e3a98ba1a8ea61586c3a98b61a0ea63aa6fda98a8baf6a6146edda98f1ba76a63deeeda98bf7ab6a6173ecda9845fa36a62b7ef5a98ac6ad6a62b42a5a8ead4c31f52b53160572d4d8ebc3a25a5a9ccd4b16a63d1e85a9863ebe6a62c0ab9a98e89b66a6681a0ca6ccd4c75a5d353c4d154d4c78159353566144d4c744de3531e3d58d4e9ca5a35308a56894646a7dc52e1a98f1ea86a618fac1a9b37fa06a6178efea98be3afaa62eb6dea98e6da7aa61276eea98a6dabaa71d52cea9852b8c5631d53c6a97b54c58dc62b1b6a98a5ab5aa62d6a8140cb54c2795cd53386f5354cae8412a9c6a9d154a1aa6129afaa9860baeaa62daedaa98abba6aa62e3eeaa98a9faaaa63e1ecaa98ac6a2aa72552f2a9d394acaa62e4ad2a98452a2b032553f8497154e28a57091a2a9fe54b0aa614a23158c154c52d50951fca98400af2a63ee2dca9dc54a72a629c2eca98b70ab2a61012cca985b3a32a613cef4a9850bad2a62b1ad4a9861ca52a62b42e4a9fc54a92a6296ac4a98b5aa12a6156ab860fc54f8f249b7db8a9cc54b62a617ae3158cc54f8ca5d1530ad95454c22959153) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x85398f4cbe4e62d32b9398521b64e62f0699398501ba4e61422a9398ec8b24e6ed1e8939845bbc4e6fefeb1398ac2b44e71c7291398ed3b84e62f4ea1398fd3b04e63ab68139846dbf8e639b6be398643b78e6148e9e398ac3bb8e63a76ae398baab38e73a021508c71cc224dec730c935b1ce0405ac731f534b1cc5addcc730c33531ce4464d9fdc6398b1da18e62ff6fa398f03ae8e62b4eda3984b3a68e6cefeea398fb8aa8e61126ca398b5ba28e6d9fef239b6ffac8e7dab2d2398fc5a48e6130ae2398ac2a88e62e76c2398f9da08e618e6fc398eadaf0e639b6dc398485a70e61336ec398e83ab0e63ccecc398504a30e614a6f439b8bf9f3fb68730aa36a1cc24c52873cff1721cc27ed487315fb621cc77ed0873095b7c1cc756d7073175b6c1cc58ed30731e07741cc569d50730967641cc20ed10731d07781cc2a9d60730a67681cc5dc52073717f701cc2c4d40734aff601cc2ec5007314e30be27ff667a42bfd9ca6cb7f6618729fd98478bbf6617d2afd9859bb3f67a9b28fd9c66cbdf66396eb7d98f7cb5f67b93297d98ad0b9f67a552a7d9f6ecb1f663db287d9845bbef672532bbd9c8c0b6f663e269bd98ad3baf663b4eabd98fd3b2f662e468bd984adbcf663ab6b3d98e6db4f6612f693d98fbdb8f663a76a3d9feecb0f662d4a83d98b22bba23fbb3bcd95eecc5a65bbb315c54eecc214596c1edd9ed6cab76779b2cdd98478a37661926f5d9f4ecad76612b6d5d98b1da57662b4ee5d9c8c0a9766154ec5d98eada17662af6f9d98b4cae7663d32d9d98508a676614062196f4ecc7dc553b308f164ecc25ed13b30ca778ecc5a6563b3918168ecc5c4d23b30a1170ecc214543b31da760ecc7e9d03b32f897f6cc750d7db31d5b6f6cc736d3db31d3b776cc54255db3e119676cc76251db308b77b6cd87fd6db30ba96b6cc26152db34c7f736cc28254db3090b636cc742d0db30c737d6cc25cd75b31f8b343f76b6611e29ad98b42bab662d4aaad98b22b2b6759b28ad9abfcbcb66116eb2d9c94cb4b67230292d98ed3b8b663f4ea2d98eadb0b6639b682d98fbdbf3663a76ee88de6ce5005b9b315654e6ce4605d9b336a10a836b3665f12ccd9cdb085adb19b30aa37a6ce758569b30845271f753676ed21f36ca6cc5eedc9b38a99043d693663ffec4d9f0cca13663c2ef8d98febae36639eed8d984cfa63662b3ee8d9f0acaa367d332c8d98f02a236611e2f0d98649ac3663ffed0d98f46a4366107ee0d9f22ca83662b92c0d997eea0366b30eff598547afd6666aedf598f1ea7d662b42ef5998acabd6781d2cf598f2da3d662ab6f75985adadd663eb6d7598ea7a5d6612b6e7598eada9d662eb6c759846da1d663fb6fb59859daed66194edb598ffda6d66398eeb59849daad66174ecb598f7da2d67ced2f3598f97acd675ec2d3598f7ca4d663f5ee359f8aca8d662acac3598ea2a0d67dab2fd598f6caf5663b9edd598ee2a75662b8ae958f6acc7dc55ab308f166acc224d1ab30c937aacdb3fd6ab36dff6aacc7e2d2ab3158572acc26154ab30c7362acc242d0ab3099b7cacc282572b30a536cacc762532b30c3374acc542552b31f5364acc284512b3082d2dcf7c56611e2b159c8b48324ba2b30a5348acc2e259801e1598fffa85663c0ac159c22ca0567c8b2fe598547af9662b92de5999aba7967a4b2ee59856cab966174ace5985eca39676882f659c798ad9663a9ed659fc24a59663e5ee6598f42a996610e6c6598539a19663ce6fa598f7cae9667792da598639a69662ce6ea5984b9aa966144aca598e75a296611d6f2598e85ac9663b3690b0e92cc568524b31fff712cebea544b31d5f612cc26d504b326fd7e2cf03a578b31d4f6e2cc784538b337dd762cc23c558b316db662cc2ced18b30c517a2cc7a4568b315096a2cc28c528b3164515b4791675c02a459cbc0b1167f332156cc22cc52d5f0b315a15c2cc7ffdb0b317614c2cc7d85d0b3d6a905476a1663ffec8598f6fa21663c0af0598fffac1662b1ad059ebcca4166107ee0598ad0a81663ffec0598f4aa01677f32ff998bb082a3b7f331fff6fccf4ca53f339e2977ccc757d5f3309b567ccdf73d1f33b8497bcce7e256f3308a56ccc75e663ffe9799c8ccb9e662b42a799f6ccb1e66151e8799e994bee673c52bb998eafb6e66136a9b99ab30bae66cc72ab999386b2e66fb9e8b999f50bce677092b399f964b4e663c7a9399c140b8e6613d6a3998ef5b0e6618e6839984b9bf66639d6bd998e85b76663b369d99923897103db33156d56ccce5659b331e5b46ccc2d6deb3314db5accc256dab33175b4accc736dcb330ca752ccc2e9d8b3317c742cccfa85f33309bd5cccc7ef41539d999fc24a6666d7829f88f4ccc2b6553331fff64ccc56851333b98978ccf1da563330bd90ea7746664a2e156cc8ccfde445931e1998600a86662adac1998fd9a06672ed2fe998eb2afa6629cade998e72a7a6615caee998b72aba663bcece9984aba3a663aaef69985dbada663cded6998ab7a5a663e3ee699844fa9a662d3ec6998f4fa1a662f3efa998fcfaea663f02da99850ea6a6701d2ea99861caaa663b6af498e54cc31a43fd98a9984adbca6611b6b2998ad3b4a663d4e9180c94cc329dc5330aa7514cc5a9d8533095b414cc756df933175b5e4cc58edbe01dc998ad2a72662f4aec999510ab2672802cc998e9da32664ed29180fa4cfc2646711b499c140b526732829499862ab926648e2a499858ab12661336849985cdbe2675792b8998639b62662ae6989984d5ba26639d6a8998f55a2263913317151adc6226613cae600f84cc75a56133b519684cc78152133ad19704cfb46541331d1f604cc3135013315c97f8cc23c57e330c936f8ce3da53e331e1f778cf0ba55e3315a1678cebea51e33158d7b8cc547d6e333d216b8cdf8fd2e330b43738cc280d4e33a081638cc256d0e3316db7d8cc541d76330ca76d8cc5c4d36339181758cc2ccd56331ee3658cc769d16331fa7798cc756d66331cdb698cc241d2633) (ReplayFast.packedGroup 6 0x1f676302c5c5d0c0b15b77d02c5edd740b1d776d02c23dd340b09f77502c7475540bef096502c72dd140b88f97902c2fd5640bd4056902c2cdd240b0be97102c5eed440b1fbb6102c21ed040b095b7e02c5d6d780b08db6e02c7c9d380b15a77602c249d580b1ea76602eed85180b1d437a02c5c4d680b0b330bf1750163ad29405c3bcb90163df2a405c202b1016114ae804c202fa015f00bd8055c02c5ad4fdbdd805cfc4a601736f29e68f402f2015500bbe696ccc720162d6a8805855abc0162b427daad802c3005a00be1994802c2c95c00b1f255002e0015800b1e41369f60016a17efff98eb2affe63bcedff984aba7fe6176eeff98b4fabfe62f3ecff9ca3ca3fe7bef23388fbfcfdbe56ff3e9f96bfcf86652ff308c973fcc53254ff30b2563fcc7c950ff3dbf97dfcce62577f33389430076fe63ee29bf98eb4bafe747f2abf98528b2fe616ce8bf98f8bbcfe614aeb3f98aabb4fe63dae93f985ebb8fe62c6ebdf8d1fcff7e587f3ddf941fcc779d0c01fdf984aba18037bf3df790504777e7cbf29df98bcfae7e3dbf3169f56fcc2b7d9bf3c0f946fcccfddebf3090b5afcc257dabf30c734afcc5ad57a91e5f98ad0a97e6bbcec5f9dcfca17e63acaf9f98b4fbc3e373f345016cfccc56533f329e10ea17a7e63b92a9f98fb3b27e62e2e89f98adbbc7e62f6eb1f98ebbb47e611ee91f984fbb87e63ceea1f9853bb07e64b1281f98eb4bfbe70ef2bef9e67cb7be79df29ef9bf6fbbbe62b42aef9bee3a07c39df30ab5477cee12569f1f6f98600adbe62adad6f985faa5be7c2f2e6f9f1bca9be63b92c6f98514a1be62c52faf98fb3aebe62e2edaf98adba6be62f6eeaf98ebbaabe611eecaf984fba2be614eef2f9fa7cacbe64b12d2f9d5bca4be799f2e2f9843ba8be6fdbec2f9c440a0be62e26fcf98ad0af3e65f12dcf9e074a73e63e6eecf9b467ab3e702d244bee67cf4ca519f316b540347d3e70ef22588da7cfe124549dd4f9cc7ca53e709f2e4f9f3bca93e617eac4f9f0bcb8de309f3b8f97c7cc2fd5fcf1b8f9e3bcb63e6da7ed778cc7cc7a35d1f3158d547cc79dd91f38479053b623e7fcf21e76f87cf7de528f1b0f98436b43e639d690f997b7b83e618e6a0f98439be12381f30893407cc214dfef30c5310b06fde642c2df798485a7de63a16ef798639abde612e6cf798fc5a3de61656f7798f39adde63bd6d178ebbcf1de52ef3f3a973bcc7a354ef3158d046f71de63d1a1d1ec3bcc2c95f6f321615dbcfade5b6f31d0b4dbccaf35f091eb798f9294bdb56f31ef965bcc2be516f31cb779bcefc242d6db3798a5ab4de62d6a9379bccf821dbc6f3e19951bcc2c9586f31f2541bcc3135faf30c015ebcc55b5baf3b8014ebcc7595daf314e556bcc73959af31de746bcc255deaf30bb75abcc5a7daaf3179f4abcc547dcaf3947952bcc242d8af31d0b42bcc31cdf2f309735cbcc7e2db2f30b2b4cbcc79cdd2f31deb54bccce2592f3b17944bcc21f5e2f31fb5568c6c5e62b1ad179fc24a45e76d52221ef0bcc300542f3164160bcc790502f30c4d4f887f9e61802be798bc6b79e708f29e79f0ccbb9e63e92ae798592b39e63e4a8e79db3cbd9e63c829f10db3cfe9e5acf333894b3ccc565ccf314db533ccec458cf31cdb433cc5f1ccdfdfa79da3cae9e7d4f2da79d53ca69e612aef3a8f53cc779de751aa79ea3cb29e612168a798e85bc9e618e6b27984b9b49e63f1692798f39b89e63bd6a279f9d4b09e6180282798ab6bf1e629cabc798b72b71e6176e9c798b4fbb1e62f3eac79d1dcb31e748f28c798b17bd1e784320c4eda3cc7595e751d479a37fa51e63cdee4798f8f8858348f31e73623cfe124b2f984798600be1e62adab87984a0b61e63b9298798414ba1e61852a8798514b21e62c5288798fb3bc1e62e2eb079844bb41e62b6e90798bdbb81e63aeea079847bb01e613ee80798620bfee63a3abfb9e1dcb7ee63e929fb98592bbee63e4aafb990b0b3ee612168fb98e85bdee618e6b7b984b9b5ee63f1697b98f39b9ee63bd6a7b992c4b1ee7477287b9fc24beee6572ebbb9e5dcb6ee6396e9bb99d63baee62d4aabb9da1c87cdb9773a3b945dcfe125e7732b9759dcc72dda7733ac749dcc7cddc7730845745c68ee7f0924b3ee1dcfff6507731e3d7edcc21f57b730c7d6edcc2cdd3b73b76976dcc7cdd5b738f3966dcc57251b730c937adcfa2e56b7316856adcc21152b731e4572dcc72dd4b731ef962dcf8ae50b7396b97cdcc7d4d7373e9b96cdcc256d337309672b7f7a6e63fb6a9b98a83b26e6194e89b98433bc6e72972b1b9845bb46e73d7291b98f1db86e63ab6a1b98ffdb06e68bfe81b98b5bbfae6c3febeb985a2b7ae67792f848cf5cfc565dd7315a1575cc5b1d9d73d2a9475cd5fe5ed731cdb5b5cc5addad730c0722ff65ae62b4ee6b98ed3a9ae63f4ec6b984ada1ae63ab6fab98e6daeae62b42dab98b6da6ae612f6eab98a83aaae63ef6cab98ffda2ae63a76f2b9a2ffacae660aad2b98b5ba4ae6c3fe08b6f15cc7b65457308b7615cf0d850573095b7e5cc5b6d7973097b6e5cc541d39730867765ce52e559731da7665cc7e9d19731d5b7a5cc736d69731f7b6a5cc74ec60a994b98649b92e63ea6a4b99ba3b12e63ef684b98a7dbe2e63ab6b8b9846db62e63c7698b98eb39c5fbd17308f1545cc324d91731565445ce5005e1731507585cc741da1730b07485cc256dc1731d5b505cc5d6d8173163b405cc531dfe7315a75f9cc55edbe730c3b4f9cc7a65de731699579cc280d9e730a1150b463ce611e2f7398ea2adce62d4ad7398ad2a5ce79a72e7398f6ca9ce6116ec7398ae2a1ce63b8afb39f99caece62b4edb398fd3a6ce612b6eb398e6daace612f6cb398e9da2ce65b021698f99cc324d66731f53699cc280d26731e99719cc25ed4673157b619cc75ed0673095b7e9cc756d7a7308db6e9cc58ed3a730967769cc741d5a73166738bf734e768728d398e5bbd4e63df2b5398478b54e62b429539e31cb94e612b6a53984bdb14e66b92))))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xc025ffe2a00962ec20c8effe2f7f157f8b167f4d8077f163c0a9fc58fd9bbf162ec2afc58f47b3f16161e8fc5ff3cb8de3ef8be1990b5f6df17c332d7c5841c8263b2f8bbdc519c479f164dca0892d3e2c7e358f8b6daf43e2c284df78b16135de2ecf15b78b1fa34de2e8a15d78b1d4755e2c26bd978b095b45e2c21c5e78b14c704466cf161426d3c58b09a4f178ac2e3c584e1a8f162c5ec3c58498857d3078b1dc3276f7f7165a0e81c4dee2c224dbb8b1d0b4ee2c5c2ddb8b097356e2c2dcd9b8bd78546e2d60fdeb8bf1055ae2c5e6c55c9d5c58be3896032b8b1d6912c4797163ad2c184d2e2c2eed8b8b1f7b42e2f5315f38b1d8336266e717c792d9c5e9b4b1b23338b090b74e2c742d538b0c7364e2c25cd138b089b78e2c77ad638b6daf68e2c284d238bb5610b0978717b68ab918d0e2c75a5838bf14160c2607164b02c140ff62c266d7d8b179b6f62c31cd3d8b0b737762c73ad5d8b170b6762c858468f18ec585c6bab13ed8b090b5b62c742dad8b170b4b62c31cdcd8b09735362c2dcd8d8b089b4362c77adf58b179b5d62db6bdb58b16134d62e8a141425eac58b5aaab162b42cac5e962a2b1642c2f2c5daa0acb1642726daee962c242d258b1d0b7162c31cd458b09736162c2cad058b1e737e62c77ad798b25b96e62db6bdd6019cc58498bb3164bd2acc58b52b3317d48a8560c662c23c5e98b0c935a62f75642ac9d4c5f542855b3298b08f17262c324d498b47df6262ea315098b17917c62c7915718b16456c62c7d4d318b15097462c2ec44d41a8c58478b2316192688c58ab2bc3163b8ab0c58ae2b43163ea690c5e070b83162a12a0c58501b03164c1a80c5e8cc893c3fe8b08935fa2c2b35be8b84454fa2c8585de8b090b57a2c742d9e8b170b47a2c31cdee8b09735ba2c2dcdae8b1ceb4ba2d60fdce8bd78553a2fc4158e8b179b43a2c21b5f68b1dc35da2c58cc6f61db458f92afde3368b08bd75a2e0d15568b0c7365a2c2cad168b089b79a2c2555668b085569a2c584d268bf84971a2c2e85468b287961a2c5f0d140183458439bf5163f56bd458fb5b751613d69d45fc24bb51654e2ad459917b35172d528d4584aabd51610dab545905eb55162f869545af38b9516115aa5458f92b15163fda85458a8a8de5bf28b08935ca2c5ad5b28b0acd4ca2c2795d28b565154a2c7dd5928b0b2544a2c31ade28b0a6b58a2c31cda28b167348a2c7dadc28b09eb50a2c7c6d828b099b40a2c5cadfc8b0aeb5f22c326dbc8b6daf4f22ff905dc8b086d5722c284d9c8b08554722c58cdec8b08ad5b22c54543ec5d645ac47a59161136e645864da991618e6c6458b39a19163d96fa4584f5ae9161336da45842da6917550a0a78f522c55b5548bc7716522c26a5148b09397922c2d743b71b2458fc5873a3a48b090b4922c742dc48b0c735122c25cd848b1f8b4122c79cdf88b1deb51dc6f11611e2dc458649a71162d4aec458522ab116188a5046e622c226d188b8341054d7d11614beb44585c6b5116117ad044ca22ccac51481e4458502a91162ff20c0ee222c7ffdff3184458ec6b0c13f08b1f4f5c22c593db08b0b8d724266117908ae8458407aa11613f2098ee422c77e5108b1ef905577c117c33217bed822e78a4fde1d045c720a4117f092a728f022c2e35408b0c3967c27011749b2a858c022f86642cfdff858fe8822e37f0b1f396fc2e31042c259f8585fbbbe17bce2af858f02a63e39f0bf78547c2c76d52f09f7858b92ade16114a9184ebc2c77ad8a0997858feaaee13cf0b1fc353c2c2f0d8f0b089343c2c598df70b0c63129d6ee163d2adb85e0c2a6e1610eeeb858ae4aae17e70acb858ff1a2e163bf263def9c2c2fdd670bde7169c2c7815270bd58571c2ee615470b172561c2c7be5070b0af97ec2dd14d7b0b16b76ec2d651d3b0b0c3176c2d2d1d5b0b4a4766c2eba251b0b15a17ac2cbe256b0b7dcf4fc4756173c529585e77cb9616156aa585fc24b161614ee85858f39be617bcd288f8dcc2dfb7db30b91854cc2e1015d30b1e7754c2ff9e5930b0c4d44c2fdbe5e30b0a7758c2c78f5a30b15a1539464616144ae1858a92a8617bd728ac0e0c2c7d55030bda857f42c2acd7d0b09b36f42fba153d0b16b542427ba161002ae858fb8b3a163ffe8e85d642bda162d6ab685dc8cb5a162ca296858aa8b9a1612aea6858b6bb1a163bae86858febbea16126eba85f6a4a41a3b50b16b5614266a162b4216e8f542c30f42ad1aa858449b2a178ac28a858f31bca1614c6b2858ff6b4a1614a6928584e6b8a162b0aad60d142e0c141125c285ce42a0a17090afc85f242af217090adc85d642ae463390b1fff7642e32143fadac858fffb3217a20a1e16c642e1215e90be4855a42f8665a90bd1054a42c24dd7231e4858efca9216117ac4859c3cae213090b1f677c42c5c5d7231b885cc42b62162b423b14cc42c2005d10b1f715442ee465910b1e514442c5545e10b09575842c2c05a10baf054842ffc15c10b15a15042cb2e5810b4ebf4042ca4ec431dff058ad0afc165972df059472a7c163caaef05b1a087fb35e0b2d796782e6c151e0b16637b82c7fb56e0b15e56b82c21552e0b080d7382c79b54e0b1ceb6382c5bad0e0b0c737d82c25cd760b099b6d82ed584b07d9b058449bac161426ab05844db2c1615368b058639bcc1612e6b3058f35b4c16133693058b75b8c163c1aa305963c825b3860b0acd5e8260c163cc6fd058531b95837a0b096d6e82c73ad3a0b16eb7682c31cd5a0b09736682c27ad1a0b0a9b7a82cc425b281b5058e75b54162dd695058639b941612e6a50584f5b14161536850598848284bf20b099b5c82c766db20b0c734c82c25cdd20b089b5482c77ad920bf1054482cc4248d5df1058ef5ac4179482583ee882f86643a2d9105855ab84162d6aa1058ad09f73b820be961050960416d75e08e6ff02c7f8d7c0b1db56f02f53e53c0b1f617702fdfe55c0b0c016702c55b51c0b0c937b02ec0156c0b1dc96b02c20a52c0b0c297302c58a54c0b) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x87e58447bef963db2bbe58efcb6f962d6a9be585c6baf96117aabe59dc1b2f9615be8be58ad0bcf9662b2b3e58f2db4f962ab693e585adb8f963eb6a3e584adb0f963ab683e58badbf79611b6bde5f7a0b77962a0e9de58ffdbb7961276ade585d3b37963df68de599ddbd797cbcab5e58bd7b57962ff295e5e452abd83cbcb0ba952f2cb4bd8bcb1ee942f2c90542e95f9e58fffae79763cad9e58fdfa6796137ee9e5f4d2aa79618fec9e58f02a27962ec2f1e5ca9282a3b63cbdee568f2c26cd23cb172570f2c229543cbe19960f2e359503cb80457f72c5efd7dcb91854d8077b9611269ee5d572bbb963e86aee58bb6b3b9639da8ee585e7bdb971acab6e58bb0b5b963fc696e58b47b9b963db2a6e58efcb1b962d6a86e585c6beb970482bae5844db6b9618e69ae58439bab97f0927860d572fa69595cb8a254572f8665e5cb1fcf5972e0115a5cb1d694972c7b65c5cb17bf5172fba9585cb1cf94172c7a95f9cb17f95e72cc125b9cb0a6f4e72c2d15d9cb0ba95672c224d99cb1e954672c5ad5e9cbe1c55a72ea695a9cbff654a72fe125c9cb1f955272c21cd89cb0a734272c79cdf1cb1d735c72cef25b1cb0c734c72c59cdd1cb09735472c2dcd91cb15854472c7e2de1cb1f4b5872c252da1cb1d9b4872c5fadc1cb1ce95072c5fa581cb0a534072c5ca4d10dff658fb8afd96aff2df658ac2a7d96130aef658504abd976ecacf658639a3d963f16f765e8a09b3fb6ecb1f716bb2c224d2ecb1e4b73b2c5d2d4ecb1ecb63b2c266d0ecb32897db2c5fa576cbd159062c76d9611269b658fffbad97b8caab65f5d2b2d962e868b658fa1bcd961186b3658a61b4d96398693658edfb8d962edaa3658e76b0d963f7e8365c6b2bf5961366bd65d6b2b7596151a9d658fc6bb596cb4209ded6b2c5d859acbf5650b4763597c3320a7efab2c77e56acb15a16ab2cc5652acb1e6172b2c7e854acb1e5b62b2c556d0acb0b5b7cb2c7d6d72cb095b6cb2c756d32cb175b74b2c236d52cb16b564b2c2e3512cb65a178b2c22f562cb1fdb68b2c2ced22cb16bb70b2c25ed42cb150760b2c219d02cb14bb7f32c2eed7ccb1f7b6f32c7fed3ccb093b7732c2e9d5ccb1efb6732cdbb51ccb08137b32c277d6ccb23016b32c226d2ccb0c9b7332c2a6d4ccb169b6332e22950ccb0c737d32c59cd74cb09736d32c55cd34cb17f97532c201554cb08736532c5fcd14cb16cb7932c5bad64cb08ab6932c21bd24cb08af7132c25b544cb09556132ccf9d04cb15cd7e32c779578cb1e257fc27719611269c658fffbb1962cfaac658f3eb31962afa8c658f5fbd1962b7eb465cdd2b519613669465c232b919788caa4658bb08223b88cb1d696c3261196151af8658fc6ae1964f060adeec32cc56530cb1e617432c7e8550cb1e5b6432c556d10cb0b5b7832c7d6d60cb095b6832c756d20cb175b7032c236d40cb16b56032c2e3500cb1fdb7fd2c2ced7f4b16bb6fd2c25ed3f4b150777d2c589d5f4b086767d2c52ed1f4b0bbb7bd2c7ded6f4b1ffb6bd2c24ed2f4b0ba773d2c7bed4f4b3b8363d2c8c050f4b0adf7dd2e2295774b1ea56dd2c5fe5b3499ba5f0cc82efbd74b1fff55d2fa695974b93a545d2c21fde74b09bf59d2c31fda74b0c4d6b1264e97c332e3a5c022a8e962f7ec3a5ced2a0e962e4afda58452af6962b42dda5c56089a233b4b8a2576d2c75a55b4beea566d2c29951b4b1ea57ad2c5fe56b4b31596ad2c7e852b4b1e5b72d2c556d4b4b095b62d2c756d0b4b16277cd2c2eed734b1f7b6cd2c76d5334b85c512f37a69613668ec4d4d2c242d934b1d0b44d2c31cde34b097358d2c7e2da34b1e7348d2c77adc34ba3b950d2c7b65834b1fcf40d2e1805fd4b31595f52c7e85bd4b155b4f52c756d4b89eea5eb52aba96151acea58426a3a97cb8af6a58b5aada96164ae1c4eb52c57252d4b0c397352cbf754d4b59876352c56850d4b31597d52c7985754b1fa16d52c7d85354b1e5b7552c556d554b0b5b6552c7d6d154b095b7952c756d654b175b6952c236d254b16b57152c7f6d454b0b3b6152c5aed054b097b7e52c219d794b14bb6e52c2eed394b1f7b7652c7fed594b093b6652c2e9d194b1efb7a52c8c05694bab256a52f03a5294be5c57252fe115494b158d6252c777d094b88a57c52c7f3d714b1ed96c52f8295314b0af97452f2115514b0a6f6452c2115245188a5c662bc2966a02b0a58422b42975ec290a5ea62a5313c14b86015052c78f5814bc7254052e3315fe4b203d5f92e48a5be4b1fcf4f92c7515de4b0a6f5792c2ea59e4bed594792c7ba5ee4b0aaf5b92c7e2dae4b09314b92c31cdce4b17715392c74c5d0a1c7258b42a1c96108afb25d7b0aec9614dedb25ea62a6c96aff2eb259a8087f3b564b0b256592c7c95164b21617992dd09d664be1c56992c242d264b1d0b7192c5635464b0c736192c25cd064b1ddf7e92c7e2d7a4b1e736e92c77ad3a4b4b3f7692cae5d5a4b0aaf6692c27a51a4b08457a92c97a56a4b09316a92c78a50ac195258fffb949610fea5258acfb1496107e85258626be497ac4ab9258592b64963e4a992590b0ba4961216a9258e85b2496b30e89258639bc49612e6b1258ad0b44963ec291258fc5b84961656a1258f39b04963bd68125d1dcbf896572ebe25e8bcb78962b1a9e25d23cbb8963e5eae2584f4b38963dbe8e258ea7bd896108ab6258f14b3fc3ac4b784d60226589611e2e6258fffa9897144ac6258f04a18961212fa258bebae896106eda258a9ba689639aeea25854baa8963f66ca258b02b85e3144b1fff7912f3095644b1db76912c2ddd244b14f77112c2bdd444b15f76112c79dd044b0bf77e12f79c5784b0b376e12c31f5384b08397612c7815584b0c4d7f02730963ffe8c25f412bd09610feb4258ef7b50962b3e94258b9fb9096137ea425863fb1096107e84258547be0963c0ab8258626b6097db329825fb009de3bd04b38e55412ee625904b9a694412f0095e04b1e9f5812c7e7da04b0c5f4812c747dc04b1e055012c7ecd1f89) (ReplayFast.packedGroup 6 0x85756eac295d9bab1e6f46eac53bdebab16ef5aeac57bdabab0bef41ca6575610e6e5d58eb9a975618e6c5d585b9a17561656f9d5844dae7562fd6d9d5dbca8284b33ab2fdd74eacc56553ab1e6164eac7e8513ab1e5b78eac556d63ab0b5b68eac7d6d23ab095b70eac756d43ab175b60eac236d03ab1fdb7f6ac2ced7dab16bb6f6ac25ed3dab0867776ac52ed5dab0bbb676ac7ded1dab1ffb7b6ac24ed6dab0ba76b6ac7bed2dab2301445279b561002a6d58449b1b57e1aa86d58fa1beb562986bad58e61b6b562f269ad5861bbab562edaaad58e76b2b566bea8ad5b2d0bcb566ddab2d5844db4b56193692d5854db8b562d36a2d58f4db0b5618e682d58b39bf35612e6bcd58ab9b735616e69cd58439bb3562fe6acd58ac5b33562d968cd58b75bd3561156b4d58f05b5357f09294d584b6b935675eaa4d584aab13563caa84d58ae6be3563bcab8d58ac0b63563fa298d58f90ba356f342a8d58b74b23563c4a88d584ec8c83be1abc285586ac2b5da1abd9951a8764357deaa80d4f06ac56dd41ab1d77606ac27dd090980d58fffbfd563f7ebf558febb7d562bde9f55859faf213deab881557aae35959eabe19947aac307dcb89f7558fffadd5710aad755e3aaa5d562b6ee7558af7a9d57c3320c1ee3aac7ffd0eab99557daac5c5d76ab1db76daac75dd36ab0b7775aac53dd56ab0af765aac27dd16ab15f779aac2fdd66ab0b3769aaf79c526ab962571aac84e546abe30161aaffb1506ab9e697eaacd1e57aab0c7d6eaac20e53aab160576aacf9e55aab097366aac73ad1aab0aeb7aaaff8156aab166b6aaac55ad2aab0c7372aac59cd4aab0aab62aac5bcd0aab15ab7caac586d72abca556caac593414ed99558fffba55712aaa9558acfb2557c3320c5ec4aac7ffde2ab845558aac7efda2ab087f48aac7f5dc2ab083750aac77bd82ab0b3f40aac5cfdfcab09bf5f2ac31fdbcab0a8f4f2ae5895dcab2139572af8c059cabfec5472ae79a5ecab34795b2acf9e5acab09734b2ac73adccab0aeb532ac59ad8cab156b432ac31cdf4ab16735d2ac2aadb4ab16f34d2ac56add4ab161b552ae515594ab0801452ac224de4ab0acd592ac2795a4abb229492aed265c4ab0b55512ac92e584abb9c5412ae1da5f8ab93155e2ac5605b8ab1efd4e2ac5bf5d8ab1de1562ac788598ab1715462ad1fede8ab0a535a2ac7fb5a8ab15630a86651563ffee4558f6fa91562c9ac455cc12b011308ab80457c2af866570abf0456c2aedf1530ab098f742ac54dd50ab16bf642ac287c9f7d88558fffbc157ff2ab0558528b41562e2e9055862bb815612aea0558b6bb01563bae8055f73487f5bff2bef955fcac56ddbf2b1d774fcac27dd1d89ef958fffabe574f2acf958fdfa3e562bdef795859fa3b136f2b16636bcac20352f2b1fed73cac579410a9a795c3cab1e562ec2168ec3caf6e55f72b16ef5dcac24fd1d89db95dcc4a6e57172aeb95d9caaae563cdecb958f8fbab13172b17ef79cac22fd1d89b395f1cab4e571d8a93958bb085c3bc72b090551cac295d872b14ef558060e563bf2fd95845eaf6563b6add95eccaa76563cdaed958f16ab6562b42cd9598aca365655eef5958aadad65616b6d5958f6ca56563ab6e5958bada9656119ec5958523a1656130ef99584c8ae6563b06306eeccac73ad332b0c7374cac21cd532b09eb64cafe12463f189958fffbc657a82ab195cb0ab4657712a91958b3eb86563d7ea1958adfb06563fbe8195cdd2bfa561366be9584c6b7a562d6a9e958fb8bba569f7eae95c300b3a56111e8e958f1ebda563bf2b695ce4ab5a562b9a9695e54ab9a5618e6a6958595b1a5639d68695844dbea563cdaba958509b6a563a5a9a958406baa561412aa95edbc87953952b0801454ac7dc5e52b0873594ac242da52bf849494ac2825c52b1d2d514ac79b5852b16eb414ac25cdf92b1f2b5e4ac7955b92bc89904aa672561002ec9584b6ab25639d6cc958575a32562dd6f4958639ad2562ce6d49584b9a525610e6e4958ad5a92563e56c495fc24a12567b52f895e44c87953712beb156c4ac2acd312b09b3744ac2895512b1525644ac5c95112b08a5784ae8795612b1fff684ac7efd212b087f704ac26fd412b083f604ac31fd012b24717f8acef257e2bc0456f8ac266d3e2b179b778ac2a355e2b164d678ac79351e2b16b57b8ac31cd6e2b0b736b8aca73d2e2be5c5738ac7b7d4e2b0b2b638ac73ad0e2b170b7d8ac2b35762b09e56d8af3925362bc6c95a4c7ac563ffeab15d28ab2c563f7e8b15841fbcc562d6ab3158f46b4c577232ff98c98ac2005c62b1f71518ac224d862b1fff418ac2b35fa2b09e55e8aec8a5ba2bb4994e8aee715da2b24b9568aeeda59a2b0be1468ac5605ea2b0b095a8ac5c55aa2b1cf54a8ac2155ca2b099d1bf069457f22ac5158edfa14571d8af044fc8ae2455722b8d656c8ae0115322be199748ac58fd522b1e8d648ae8715360189158ff1bc457a22ab1158ba1a3b13a22be115488af3c051d89e1158fb8a84563ad2c115c762a0456187efe1584c6af8570482de15844da78561536ee158639ab85612e6ce158485a38562dd6f6158b5aad8563cdad615e6b0825b32c2b1f71730ac224d4c2b1fff630ac55350c2b1d4d7d0ac2d35742b1e3f6d0ac24fd342b0b3f750ac7cfd542b08bf650ac2f7d142b8815790ac2635642b09b3690ac29b5242b0aeb710ac5bad442b1673610ac25cd042b15ab7e0ad3efd782b170f6e0ac77e5382bb505760ad60fd582b1663660ac9ab5182b159d7a0ac5e75682b16b5046a750563ee294158449b90563ffea41585fab1057002a84158aa6be0563a9ab815849fb6056167e9815845fba057102aa81584d9b2057e02ab700c40af8664157df0158ff1ac0562d6ad01585c6a40562cdae015f880a8057c1f21ceae00ac7ed5fb8980158449bff963ffebfe5edb2b7f97f3ca9fe58b3ebbf963cfaafe584beb3f962afa8fe58ebebdf963d7eb7e58adfb5f96139e97e5cdd2b9f961366a7e5c232b1f962ec2))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb6f58eb5b5bd6113696f5debab9bd62c26a6f58509b1bd62b3686f58e69bebd62c66baf58b39b6bd6179a9af58475babd62f86aaf5e3c2822b395ebaa81457add6fde5eb2c61697a6cbd7cf8aca40e97ac224d25eb0b2b717ac75ad45eb1ceb617ac226d05eb096d7e7ac584d79eb1cd36e7ac2f3539eb17c3767ac25d559eb1fed667ac545410a98cf58bddbd3d67952a240da7ac7ad4f33dd4f58400a53d61902e4f5fbea82f9b49eb08394c7a713d71ac20892c27ac56845761f8f58e7cbc2d371eb33996c28763d616be98f5e640ba3d6e79e77bed47ac224d91eb15ed447ac79f5e1eb157d587ac75f5a1eb9ba5487ac26cdc1ebfdb5507ae65d412bdc0f58439a03d63ce6ff758eb9afdd618e6df7584b9a7dd616e6ef758e75abdd61136cf758ecda3dd62fd6f775b6d7af5d36eebbe756bbac9c5505019775eea0b9dd7988aa775ed40b1dd6db5e87758e75bedd62c26bb758509b6dd618e68574cdbac7a15d6eb588f55bad0abd96eb6daf45bace0e5e6eb09eb59bac57ada6eb1deb49bac31cdc6eb167351bac25cd86eb082b41bac23adfaeb1d9b7cba6f5d7820a1612eebac226d3aeb0c9b76bac2a6d5aeb0c7366bac59cd1aeb09737abac242d6aeb1f6b6abac266d2aeb0b6b72bac28ad4aeb16eb62bae42c5dc0185758be1a0f13f2eb90b105526e5d61426d975f3c28584b32eb089374bac7bb552eb15ed64bac79f512eb1d7d78bac2db562eb14ed68bac5a4d22eb9ba570bac26cd42eb0b8d60baed9d502eb088f7f3ac20e51ce9be758595b79d639d69e75844dbb9d612aaae7584b6b39d612ea1612c73af3205eceb33bb3bdf6d9d63ad2d6758efca59d6117ae675861ca99d62f6ac675f7a0a19d6f30efa7597eeae9d6b30eda758b38a69d62b92ea7599ddaa9d7576aca75fe3aa29d6100af2758597ac9d7c4ead275fc24a49d6f91e7566f13ac21cd44eb0c73613ac552d04eb286f65da7f1d64e1abc75d23ab71d6d81e9c75b805bb1d6129eac75fc24b31d610e68c75d9dabd1d618e6b4758aa5b51d616369475844db91d650de3426d23ac7dc588eb1fdf423af5ed5f0eb0adf5c3af3ed5b0ebf8494c3ac7685d0eb0ba1543ac21cd90eb0a73443ac79cde0eb0c73583ac59cda0eb0973483ac73adc0eb089b503ac74ad80eb1d0b403ac79b5ff6b096d5fdac584dbf6b1ecd4fdac25d5df6b0a0957dadde844421cfb5be47a3ed6129ef7b5bab3aded62a723dc2ebdac7e352f6b315973dac56854f6b1e6163dac2d6d0f6b1f5b7ddac5d6d776b08db6ddac24ed376b1efb75dadf23d5169abb584ecb2ed6f91e094ec5dafb905e76b89614a226ced63ee2d3b58439a4ed63ce6e3b58639a8ed612e6c3b58e75a0ed63a16dc40fedac7d557b6b81b56edac73e53b6b086576dac31955b6b16b566dac2e351b6b99b57adac7c956b6bc0f96adac242d2b6b1d0b72dac28154b6b0c7362dac25cd0b6b088f7cdac7e2d736b0b2b6cdac79cdf56999b5d4daba6d6140a088ed4dac75a5936b08bd44dac59c5e36b080558daf22d5a36b0b2f48dac2765c36b286f50dade5cd836be0f90aa5606d7356afeb58592afad63e4adeb5e07ca7ad61216eeb58e85abad61872ceb58639a3ad612e6f6b58fc5adad61656d6b58f39a5ad62d6ae6b585c6a9ad7f56ad300e35ac2b350d6b09e51ed47ead6117abab5fc24b6ad6765e34aecd5ac2e35d56b88b5555ac75a5956b1df9455ac30e5e56b16b5595acee0da56b08bd495ac2b7dc56b1671515ac5725856b9e95415ac7f7df96b1f8d5e5ac5685b96b1e614e5acc565d96b2fdd565ad661d996b1e5b465ac2d6de96b1f5b5a5ac256da96b175b4a5ac236dc96bef41525ac5aed896b093b425ac2e9df16b1efb5c5acceedb16bc8b54c5ac2865d16b09d9545ae7314eacdc8b5c4ca8253b116bce6904477c2d63ffeb0b5fc9ab42d6151a90b5cf9ab82d63b6ea0b585bbb02d629ee80b5857bbfcd62beebf3585c6b7cd618729f84cf9ac7ffdde6bf735579ac77bd9e6b0b8d479af8664143df7358fffadcd7866ad7358fdfa5cd610fee7358f0ba9cd63faec735841ba1cd639eefb358af7aecd6133edb358acfa6cd6167eeb358b9faacd6137ecb35ff1aa2cd618fef335e99aaccd63d1a9524e99ac7ffd266b0a8f719ae2895466b168d4a2a70cd6171a8335c40abf4d7d46abd35e71ab74d7590a9d35c022bb4d7e08aad35c6b2b34d7c3328d35849bbd4d610beb535862fb54d62a6e95358b5fb94d63d1aa535c512b14d63ad28535f752858fbf26b08015c9af24d5b26b16814c9ac7a055269e935f0cc824db526b16b57bea724d63ffe8935c09abc4d6102eb13584bbb44d63aee9135858fb84d6167ea135c40ab04d63bf2a794c09ac5ad5ec69fe358fffaf8d63f7ede358f0ba78d639eeee358af7ab8d6133e8ec4e71ac7ffd2ea98e35f380ac8d3ec6bf4355b1af18d5ac6b1df94b1afc8d5cc6b1eb7531ac59bdefa9c6358fffa18d7d46afa35fbeaae8d62f6eda3584cfa68d7c332085ef51ac7ffd546b1dc9651ac73dd146be1990efb7c8d62b429234d91ac2005a46b1fff711a648d7a06acc34f11ac7725446b0bc9611ac5f25046b1f177e1ac26dd786b0bb76e1ac55dd386b1f77761ac73dd586b1ef7401a730d63cda8c35ea1a825b3e86b1ded5a1ac2fb5efa9d4358fffa50d77312e4359d8aa90d673f2c4358639a10d61656f835c564ae0d7efaad8358ee4a60d63e2ee83584dbaa0d6176ec8358abba20d63eeef0358e7bac0d63dee8b00e81ac5bad206b0973701ac7cad406b8ac9601aeff55efa98035efeabff563bf2bfd58bb0874dbbfab0c394feae2c05dfab08bd4d426bf562a2ecfd5851ba3b131fab3ddb73b07df563ee2b7d58fffb5f563d2a97d5d9eab9f563fe2a7d58404b1f5616ce87d58fb3bef5613cebbd58ef3b6f56182e9bd58b0bbaf563c2eabd5848bb2f562a2e8bd5f2e2bcf579cd208e6d9eac7dc5a7ab089349eac7ffdc7abf75551eaf835587ab90d541eac77e5fbab08bd5eeaf9b55bbab15054eeac7415dbab) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1f675466c279d919b1de74466c305de19b16175866c785da19b0af14866c27c5c19b9b4d5066f53d5819b1f554066f6d35fe9b1d695fa6ea035be9b1e6d4fa6c25b5de9b0c3957a6c57259e9b17b547a6e2ed5ee9b33bb5ba6c22f5ae9bcaf54ba6fdbd5ce9b717353a6c31cd8e9b14e743a6c27adf69b09d95da6c5685d881db4dd27a8239b369b14b569a67ad3618d6ab4d8535b2d3618e68b4d8b39bcd3613d6b34d864d99f7ba69b15a149a6c7d85c69b16b551a6c2ad5869b7dcf41a6ee6250cd1fd4d8400af5363ffedd4dd2a6a75362ecaed4d8bdbab53612decd4d854fa3536133ef54dc27aad536296ad54d8b5aa55362c3ee54d861ca3e334a9bc14d62a6fa6950a9b1fff7ca6c757d729bff996ca6e3905329ba80d74a6c26d5529b1f6164a6ebe35129bf84978a6c22f5629b7dcf68a6ef9d5229b1e6d70a6c25b5429b0c7314fa705361872814df4d2bf937e49abe4d8bb0b7937dc9a9e4d8f4fb6933dc9bfa4d5726f99359c9b1e5f4726c2dbdec9b17575b26c543dac9b1db54b26ff715e889e64d8f5aa99372b1ac64d8b07a19363ec293f4fd26c323d749b1f616a22769362ade9a4dc5268787bd49b08f15526c7825949b17574526c7ad51f19f24dcae2ac9361802d24d8ab6a49361052e24d8614a89362c52c24d844ba09363b6efc4d85bbaf13629eef5f4ee26c55b5389b0c937626c7ffd589b1f1d6626c2275189b17437a26c554d689b0b536a26c545d289b1e377226c7bdd489b0b9f6226c56fd089b0c1d7c26c21fd709b80456c26f2135309b1f557426f1345509b1eb54426721375faa175ec426c5685e09b17615826c7a3da09bb0454826c2765c09b15c95026cc565809b174f4026c796dff1b16035fc6c7845bf1b605f4fc6c256c95a9ef8d8f4aaea335f1b0ab54bba73e363bf2ec0cc7c6c2005ef1bdd8d5bc6c2f25af1b17c94bc6c7c5dcf1b0bb753c6c55dd8f1bbb8d43c6c77e5f71bb18d0e9b6ee37176adb8d8ad0a6e3731eaeb8d8e9baae36117acb8d8b74a2e363f16f38d8625ace361496d38d8639a4e3612e6e38d8ab9a8e361336c38d8b75a0e362d36fd8dc8a0af6371e92bd74eec6c20053b1b958d76c6c75955b1b176566c6c555d1b1b171f7ac6c56856b1b84f56ac6e2ed5ae01958df4c6b96363aaea58d844fb16363faa858d8fb0be637331ab98d8487b66363bf2b30cccc6c75a46711e98dc0c6aa63639f2c98d8efca26362df2f18d8bb0b4633631b39894c7a74636152e918dcc22b86363e1ea18df1fa8303b831b968d1db860637b51afe8d8ad0afa378d1ade8d8f4aa7a37a88aee8dc334aba377092ce8d8bb0a3a3641c2f68d854bada370c02d68d8f1eaddd32d1b14db7346ee3d54d1b1cdb6ae271a363d2a868dea228e393f51bb2f50b096ea36156ade0ced46c23c5351b0c937546f0235551b174d6546c5335151b09d77946c7d85c519b28d8ec3b4a363a8e928d8593ac903c51b8c8d5146e0a343e1dc28d84eca3033051b15a17e46cc565791bb0456e46c796d391b09d97646c256d591b1e4f6646c761d46818c8d8eb4bd2365c8ab48d8f2db52362ab6948d85adb923629b6a48d84adb12363ab6848d8badbe23639b6b88d8ec3b62362c4e988d8fbdba2362cf6a88d8be3b22374682888d840cbc236e55eb08dfe06b42363c9e908d8ed2b8236c49ea08dcf0687b3b811bc70d4046f9c35fe1b17615f86c2a5dbe1b16714f86c5725de1b33bb5786dc5cd9e1b17f74786f3035ee1bf20d5b86c2015ae1b1e254b86d0a7c101de70d8470a9c36152e8bb4e386c75a50e1bc30d7d86c78f5b619bb0de006a8fd3b61b1f614d86ec435d61bb30d5586c5725961bc3f54586c5685e61b4f4d25b86cc362b42d30dc7a4a4c3781eae30d8ae4b37d3461b08d7430070c370c02830dc686bf43781eab5f4de86c2765ba1b178f4e86c5724d9aded0d8a5aab4362f6acd0dfbea875bb1a1b0ab57a86c7a556a1bde0d6a86e8a058019950df0cc854dbca1b14b55286c5ed52be9c50d9cf88326b0a1b09637c86cd605721b3c896bc27643613b2990dfbe8ba436d37ea90db42fb2436f922890da1c8bc4365f42bd74d886c2ad5a21b85f55a7c644363eaaa934f086c3005421b156d6086c20a5021b0c297f06c58a57c1b15f77afa77837f0928f48cf06c5b65dc1b0c015706c55b59c1b1fff4706e69a5ec1bc60d5b06c20a5ac1b0c294b06c58a5cc1b08975306c2ddd7819c60d99c4a18363ffefa0d8bb0ae836191eda0d8f47a68363e1eea0d854baa8362a1eca0d8547a28362f6af20ddf00ac837baead20d8b38a4837981ae20df222a8836100ac20dfb62a083736ea080efe06e60a42ad9bc0d8a7bb703615ee9c0d8afbab033d81b17610f476b0362ec2f5f4e606d587c2a1d8c0d8eb4bd0363bf2b40dd23cb5037bef2940df2e2b903612e6a40d8515b103629d6840d8b75be0363b36b80de1b8b6037f092980dc2faba036156ac00cd406c73ad901b16eb4406c31cde01b09735806c27ada01b099b4806c2a6dc01bf1055006cc425cf89c00d8fb8a00361126fff58439affd614e6dff58f39a7fd63ae6eff5c720abfd618e6cff58b39a3fd612e6f7f585b9adfd61056d7f58e75a5fd61636e7f5844da9fd611d6c7f58ecda1fd62fd6fbf59884aefd6cdbedbf58b09a6fd61426ebf58ff6aafd76ac2cbf5e2b0a2fd610c6f3f5bc388748b67eb096569fafdd04544193f58efcb5113c7eb15c93aeb68fd7f092b044e1fac276507eb1ed97efac7a5d7beb15976efac78453beb1d8376fac26455beb580f2599737d7f0928df5b82fac113ebebcf85059b6d7d7f092d5f5d1409f4c32bebf7d50bab797d63f1ea5f58a67b17d63b0642cec2fac21cdf3eb1e735cfac75cdb3eb0c734cfac25cdd3eb0b7354fac73ad93eb089b68fa627d611820be0f8fac7d5563eb8e357bea747d63b3691f58bf5b87d66212bd74d0fafdf5416adc1f58a7ea07d62c06fef599d38539b7deb1fff6f7ac29453deb0c57777ac5b5d5deb1dd7677ac7f5d1deb0a374c7a7dbd61126) (ReplayFast.packedGroup 6 0xc76d8a8ba1db61872fb6d855aaedb7020adb6d8b5aadeb336db1f7175b6c282556db090b65b6c742d16db170b79b6c31cd66db097369b6c2dcd26db1f8b71b6c226d46db1deb61b6c5e6d06dbbd6d7eb6c2edd2f89bd6de6b6b75b63eee9d6dda68bb5b7f51aad6d8f1e954039adb080146b6fb9b5eadb0bc95ab6c5f25aadb1f174ab6c26ddcadb157752b6c7bdd8adb0c3942b6dae7df2db86015cb6c74ddb2db1e3d0e74665b63faae96d8fb8aa5b75cdac96dcb36a25b613cef16d84dbac5b612ded16d8504a45b61216e16d8e85a85b62e16c16d8639a05b612e6fe6d85b9af9b61136de6d8ef5a79b62f36ee6db6d7bea335cdb1f716736c305d1cdb15777b36c5c7d6cdb0a096b36ef71471c9966d8fb8b99b734daa66dd936b19b62a2e866d8f7bbe9b6173eba6d8504b69b77b8aec0ccd36c7dc5d4db16175536c7ddd94db0a9f4536c2825e4dbbdc540126c9b61002d26d8fb8a49b768dae26d85e4a89b62f92c26d8bb3a09b63e2efc6d85dbaf1b61412dc6d861ca71b61216ec6dc300ab1b69f7ecc6d8639a31b63c7af46dd922874db68db08016a36f61b528db0b657236c5d9548db15e76236c540508db1f017c36d5c5d70db32110485761b750da986d8ef3ba1b72f8a9478d436c7dc590db1db54436e41b5e0db0b675836c2825a0dbbdc51cc4641b7075ae06ddbd6a81b77312c06d8fb8a01b66776ffada7dfafeb7020adfad8a87a7eb61412efadfee2abeb6f91ecfad8bfba3eb7ed8af7adf222b30336f5b08016bd6c7dc52f5b1d6973d6ef7154f5b216163d6c73850f5b0ae17dd6c2f9d775b0c396dd6cceed375bfdc575d6e4eb5575b583f65d6c25cd175b0b4b79d6c232d675bc1f569d6ddb94f37193ad8411b8eb615cea3ad8402b0eb62b424736c1d6c2b35fb5b09e55ed6fb6b5bb5bb9894ed6e04151d89edad8400ab6b63ee2cdadffa2a36b6117af5ad8a70ad6b62dc2d5ad8a6aa56b61356e5ad8ad5a96b63b56c5ad8639a16b62ce6f9ad84b9ae6b61336d9ad864da66b7cf8af104f4d6c2005535b1f7164d6c224d135b168178d6c7a05635b0a5168d6c5945235b095170d6c5545435b1df160d6c315d035b09577f56c5b5d7d5b1dd76f56c28dd3d5b0c397756e82b55d5bfaad6756c2b351d5b4fbf7b56c325d6d5ba80d6b56fe5152d5b09e57356c21b54d5b152d6356fe4150d5b32e561967eab616aebaad8bdab6ab731ea9aada7d2baab66776aaadc5dab2ab6192e8aadd406bcab6117ab2add456b4ab62b4292adb4dfb8ab7195aa2adf5a6b0ab62c2682ad8a7abf2b61136bcad8b4db72b617ca9cad8639bb2b62ae6acad84f5b32b61156218ec656c208de95b1d975a56c9c35a95b08934a56c270dc95b1dc35256c294d895b0c934256c30cdf15b0b2d5c56c7d4db15b086d4c56c300dd15b0a4565006a2b6f91ec8ad8b4ba22b7215af0ad8ecbac2b6100ad0ad8ad09e4db215b08237056c24a57f09a0ad8a5ab02b62d6a80ad85abbfcb7176abf2dcc7ab7cb6192e9f2d855abbcb62b42600ed796c20059e5b1fff4796f94b5ee5b16815b96c7a05ae5b0a514b96c5c5dce5b0c575396c255d8e5b16d74396c575df65b1dd75d96c7f5db65b0a374d96fa4d5d65b832d5596c52d5965bf32d4596ea4d416adf32d8faaaccb7265ad32dd27a8325b265b0c397196e2ed5465b0ab5508270cb7d69a14f4c196e87d5fa5bd52d5e96c75a5ba5b17b54e96c30e5da5b8bb55696c22f59a5b15a14696f8d05ea5b09d95a96e74342d2dd52d864ba54b61072bef4f296c7dc54a5b08936296c7ffd0a5bdc4d7c96ef0b5725b1ded6c96c2fb5325b0b937496c245d525b16376496c27dd125b1fef7896c5e7d625b14bf6896c76fd225b1fbf7096e3595425b35f56096c7f8d025b089b7f16c2a6d7c5b0c736f16c25cd3c5b08737716c242d5c5b16eb6716e48b51c5b096d7b16c79b56c5b0acd6b16c7b352c5b0b5f7316c28254c5b172d6316c7ad50c5bda2d7d16c5d85745bf8490b47768b618729a2d8bb0ba8b62d1eaa2dc5dab28b62b928a2d99ddbc8b6e2e6b22d85a7b48b613b265b0c916c52d5c45bfc2d5116c5a3d845b0c394116c5ad5df19fc2d841c9aebb785b08016e16c7ffd385bb02d7616c2605585b1dc96616c5d9d185b1f177a16c26dd685b0bb76a16c55dd285b17777216c7ddd485b1cf76216fa8d5085b1fe37c16f60b57fa9b82dddc687edbb05bc82d4c16fc7d5d05b1fb75416f0d05ca99c82d8a5aa20b62b42f02dfee2b5aa3605b1fff6816e2b35205b83cd7016f6f35405b08376016c2bdd005b1def7fe6c267d7f9b159f6fe6c5cfd3f9b1ebf77e6c26fd5f9b0c7f67e6e1f351f9b1fff7be6c9c356f9b778f6be6ea1652f9b0c4d73e6c20fd4f9b15a163e6c7ffd00b187cd9333bef36ef1ebbcd8f26aa163b79bf3cd4de6c76ddd79b17b755e6c2ddd979b08f745e6f0f350399f3cdcdd2acf37c332d3cdcd1aa4f371e6ae3cdfbe2a8f37b59ac3cd8f5abf733079b1f6756427f7377d9abdcdfce6b7737374a9dcdf822bb737590aadcdf0ccb3737346a8dcdca86bd73618beb5cde734b5736131e95cded66b97378b9aa5cd861ca2ed38b9b0c3942e6ec61485d1f9cd8600ae7362adad9cd8414a67361852e9cd8fb3aa736112ec9cd8bdba273611eef1cd8a7bac73617eed1cdc0e6a4737fd9ae1cd841ca873618fac1cdc67a82fa3039ba935043b7fb361872e10cdf66c2195bd9bd6cd4f66c7d9ddd9b08975766c5edd9d9b08f74766c53dded9b0bf75b66c5815c219d6cdcdd2a5b37e08ae6cdd642a9b37c332c6cdcd1aa1b372a1afacd862faeb37359adacdd49a87d7b359b86017566c78f5559b27896566e2ed5a3098acd8449bcb363ffeb2cd8ff1b4b37899a92cd84f6b8b362cfaa2cd8f3eb0b362afa82cd8ebebf336142ebccd85ebb733611ee9ccd8f77bb3362d3eaccd8a9fb33363d7e8ccdfedabd33612beb4cdd27ab5336187294cd8ad0b9337831aa4cdc154aa3d3899b08014266c7dc5f19b1fff5c66ff535b19b0a814c66c2d9dd19b)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x154d7aaec75356abb08176aaec2b5d2abb097772aec75dd4abb1cef62aec2c7d0abb1f1f7caec78fd72bb093f6caec2cfd32bb1f3f74aec568552bbee5d64aee205512bb0a6d78aec73ad62bb0c7368aec21cd22bba15d70aec5d85ef91a15d8a5ab05761872815def2ebf9763ad2be5d8470af803bcbb170f4f2ee9975df19ee5d8592ab9763e4ace5d8fb0a39762ec2f65d8b87ad97761f2d65d8a5aa5976156ae65d8b5a9803b4cbb16b5632ef665410d9865d8a5abe9762f6aba5d8436b6977b32a165ecd2ec7ffdd4bbde9d552ec73e594bb0b25452ef2175e4bb1fbf592ec21fda4bb1e17492ec7f5dc4bb0837512ec73dd84bb0af7412ec77bdf8bb099f5e2ec567db8bb173f4e2ec7afdd8bb09bf562eeb67598bb1d5f462efa175e8bb0c7f5a2ec5d85a8bb0a8f4a2ec7be5c8bb0af9522ec7cbd88bb1faf422ec5725f0bbe9995c2ec9c35b0bb2fdd4c2edde3c98f5e85d8fffaa1763bf2ff98e42ec55b510bbd05d782ec227560bbcf8d40227417780ba905d85bbb8177ef8aa05d8efc8e39380bba99d402ee6675ff3b9f9d5fcec2efdbf3b1df9523267e775b3aef9dedceabe762f7ecf9d850fa3e7618bef79d8a9bade763ebed79d861ca5e762f6ae79dcc7aa9e77176ac79dcc22a1e76131efb9d8a9caee766776d828edcec77e5373bcb9d75cec255d573bd52d05ab72e7773128b9dcd34bce77873ab39d85b3b4e763bce939d8b0bb8e7611cea39dcc7a82f9b873b802541ceef675fb3b163775266f677db3add9d8bcfa7677b1ea168ef6cef69359b39ad9d8faabe3d39b3bd59d46cec783deb3b98f55acefc2d42c3dd59dc2cea5676296ae59d8bb0a9677e3eac59d8bda8543b0b3bd99d7ccefc2d52601b99de7348263bb33b1f5547c66667617eee99d8efc89623533b1fe364cefa8d5133b83cd78cef8665633b171768cec225d233b1db770cec5edd433b08f760cec53dd033b09f77f4ec30e57d3b1761708677a763ee29e9d8449bba763ffeae9dd796b3a763e928e9d8464bda762992b69d8e64b5a76184a969d8492b9a763e4aa69dce4eb1a762e86869d8fa1bea762986ba9d848bb6a76186e9a9d8b1bbaa7613eeaa9d8ff7b2a762f3e8a9d8a5fbca763b7eb29d8fdfb4a761412929d8485b8a7618e6a29d8635b0a761136829d9afabf27614febc9d8fd9b727670de51d2ce4ee7bb5d93bc3ed564ef5275993b1dc9464ec7d9de93b17175a4ec5edde9f1d49d8fb8a52763ffee49dd04ea92763c2ec49d8feba127639eef89d84cfae2761412d89d8485a62763a16e89d8639aa27612e6c89d8fc5a22761656f09d8f39ac2763bd6d09d8fffa42763d2ae09de8bcbfe63413b0801604ec7dc5013bab1d7f8eef4757e3b0bc96f8ec5f253e3b1767778ec2c5d5e3b1f17678ec26dd1e3b0bb77b8ec55dd6e3b1f776b8ec7bdd2e3b1df7738ec28254e3b0c39638ec242d0e3b0c737d8ec7e2d763b86016d8ec78f5363b0c7d758ec73a43a6dab1d8400b2c763aca8b1d8bb2bcc762aaeb31d84b7b4c762e3e931d854fb8c76173ea31d842fb0c761872831d8edabf476bd0e84f4de8ec76d5ba3b6e874e8ef5475da3b0a51568ec315d9a3b0957468ec5b5dea3b0a375a8ef8504126dd51dd08ea54771452e51d8f4aa94762d6ac51d855aa1476d38ef91d861cae4770cd2d91d8eb4a6476c01ee91d85d0aa4763b42c91df08ea2477223af11d85b3ac4763bced11daf438745b223bbdf90fb8784762a2e3080d08ec30e5823b1f71408efe875fc3b0c175f0ec2825bc3b090b4f0ec2c2ddc3b0c73570ec55cd9c3b0af3470ec26adec3b0c6b5b0ec73adac3b1f9b4b0ec7aadcc3b1e95530ee18758c3b1f5537636187777da1e5efd0ef2875743b0b676d0ec279d343b1de7750ec545d543ba1410e8b728763ee28a1d8478bc8761926b21d8504b487641c2921d8485b88763a16a21d8585b087618e6821d84b9bf0762ae6bc1d8579b70763f169c1d84d5bb07618d6ac1d8e75b30763f368c1d8f39bd0763bd6b41d8f55b5077b03a941d8f82b9076110aa41d8b2bb10762ade841d850fbe0763c0ab81d8fd98ff73b03b0c014c0ec55b5d03bc01d540ec5395903b1ce5440ec7e7de03b0c5f580ec7ecda03b1e05480ee8075c03bb17919c46807610faad18e00ec7a55003bdf797ff6fbfb57fdbbbed6ff6c5d5d3fdb175f49807bfb67312afed8ab6b3fb619268fedd3f6bdfb61586b7ed8b61b5fb62cfe97ed8f47b9fb63f66d5a8d3f6cceed8fdb6ea143f6c78f5f7db15a141406efb7bef2dbed8400a6fb6159aebedcb12aafb613cacbed8436a2fb6125af3eda3fdacfb616aad3ede27aa4fb6e7bee3ed8a6aa8fb713ea1cf4e1f6c7ffd07db09ed7ef6c57b57bdb167d6ef6c285d3bdb15d776f6c2f5d5bdb08f766f6c7bbd1bdb153f7af6c7afd6bdb15bf6af6c2efd2bdbc0f972f6c30e54bdb1fb362f6c242d0bdb1d0b7cf6c31cd73db09736cf6c7e2d33db0b2b74f6c26ad53db1e7364f6f47b513db14b578f6c5ed563dbc6b504af747b743da91ed8447b87b618faedf8d0f6c75a583db822d40f6fe125fddbedf95f76c78f5bddb23b70f7467bb61126eeed8fffabbb63fc6ceede676a3bb613daf6ed8af6adbb62cfad6ed8f3ea5bb62afae6ed8ebea9bb6142ec6ed8aeba1bb617aefaed847baebb63ddedaed8b4fa6bb62a7eeaed8f5faabb62b7ecaedfedaa2bb781f2f2ed861cacbb612bed2ed8485a4bb63a16e2edcc7aa8bb62f6ac2edc5daa0bb618e6fced84b9af3b6111edced8fc5a73b61656eced8f39ab3b7751afab4e676c7dc519db1fff7a76e13b569db1e176a76c7f5d29db1cf77276c267d49db0a096276ef715ff3184ed8fb8be3b711dab8ed8ee4b63b63ece98ed8b8bba3b62f6ea8ed8504b23b77b8a2588c476c2005e1dbe9ad5876e65b5a1db14b54876c2eb5c1dbcf6d5076c2d9581db08e54076c579dfedb15015fb6d5c5dbedb090b4fb6c31cddedb0bf357b6c31ad5281cf6d8400a3db736daf76d8640addb616ced76d84f3a5db63bcee76d860ba9db62c2e) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1edf70bec31fd42fb164d60bef589502fb0b257f3ec7c957cfb21616f3ec242d3cfb1d0b773ec31cd5cfb0973673ec262d1cfb1f8b7b3ec2cad6cfb1e736b3ec77ad2cfbc445733ec7a554cfbd179633ec7eb5ac79867ddd1ebe9f63d2aba7dfadeb69f6183e9a7d8eefba9f62cfeaa7d8b5fb29f6157e8a7d853fbc9f6126eb27d85dfb49f62f7e927d842fb89f6143ea27d862fb09f62a6e827d85fbbf1f63beebc7da568b71f7733a9c7d8eb4bb1f61872ac7d8ae4b31f710fa8c7d8464bd1f62992b47d8592b51f63e4a947d90b0b91f7223aa47d8485b11f63a16847d8fd6be1f618e6b87d84b9b61f61316987d8fc5ba1f61656a87d8f39b21f63bd6d63cc43ec324de0fbbbbd583efaef5a0fbb7bd483ec5c95c0fb0af9503ee611580fb97bd403ec29bdff7b4fa55fdecbf75bf7b270d4fdeddebddf7b1f5357dec27159f7b156547dec2115ef7bb7690fa76def7230ad7bde3dea5ef63ebee7bdf7aaa9ef63d1a8534e3dec5ed50f7bb7697ddedf23c3e9dbbbd8e7cb6ef660929bbdf9debaef613b2abbd8fa7b2ef768028bbdc4ca87d7be77b918559def4915a77bcdbd49dec25cdc77b16eb51dec766d877bfdbd41deef6f42c7dfdbd8ad0addc37b7bb7696edec7d3d3b7badbd76deed0043ebdadbd8faab50539b7b1e7346dec312df889f5bd8600ad6f62adad5bddd1ea56f63f66e5bdea9ea96f75d7ac5bd8ee4a16f61052f9bd8614ae6f62c52d9bd8b8ba66f6112ee9bd8adbaa6f63b6ec9bd8bdba26f63aeef1bd847bac6f629eed1bd84fba46f62beee1bd853ba86f63c0ac1bd8b26a06f61872febdcc7cafaf7fc0adebd863ea7af6166eeebdc3bcb3e135d7b156d675ec324d1d7bba3d7b5ef86656d7b1f496b5ec23252d7b14c9735ec2c954d7b1f25635efaaf50d7bf4bd7d5ec7c75757b0ac36d5ec5b0d357b1e3730dc7aaf62cfaaabd8eebb2af63eee8abd8b77bcaf6153eb2bd849fb4af63b7e92bdb743b8af642c2a2bd8a5ab0af6121682bd8e85bf2f618e6bcbd84b9b72f613169cbd8fc5bb2f61656acbd8f39b32f63bd68cbdeb1ea0093e97b08f15a5ec324da97bb4094a5eea2f5c97b98bd525eee8f5897bb8bd425efc2f5f17b169f7e346e2f7747ad8bd8f37b31a3317b0a57745ec2f5de179a8bddd1eb22f614a288bd84abbfea3e17bba3d585ee5cf5a17b1d65485ec755dc17b151f505ee51e5817b164d405ec7815fe7b0c395f9ec242dbe7b1d0b4f9eff815de7b0c73579ec25cd9e7b0c7d479ec7e2dee7b1e735b9ec77adae7bc279048765cf73a7ae73d8f02a9cf7c67ac73ddd1ea1cf61872fb3dff02aecf6cdfedb3d8ae3a6cf612b6eb3d8fedaacf7a67acb3df99ea2cf7e752833cf99ec7a35667b8fc56bbc74cf61802933de920823c3c67bba3d519ec2a35867b164d419ec247dfa7b0c775e9ec537dba7b09df488e674f63c0aed3ddcc4ab4f71a7acd3d92249d7fb1a7bba3d7a9eff8156a7b164d5186754f7747a953d84a6b94f62daea53d84ebb14f62aee853d85bbbe4f629deb93d8b8fb64f6113e993d8a9fba4f63a7ea93d8a5fb24f6397e893dfbe2bc4f71452b13d8592b44f63e4a913d90b0b84f63c0aa13d8485b04f63a16813d861cbf8f618e6be3d84b9b78f613169e3d8fc5bb8f61656ae3d8f39b38f63bd68e3deb1ebd8f63e1eb63d863eb19a3ac7b08014b1efe125cc7ba479531ecae5d8c7ba3b9431ec7ba5f47ba4c104f46e8f62ceada3d8ac6a68f61802ea3d8ab6aa8f63ffeca3dcaeea28f61566f23d84d9ac8f6144ad23d8a92a48f62e4ae23d8452a88f6194ac23df51aa08f7079afc3de71aaf0f727badc3d8414a70f61852ec3d8b8bab0f6112ecc3d8edba30f62f6ef43d8ebbad0f616eed43d847ba50f629eee43d857ba90f613eec43d8afba10f617eef83d9de4ae0f648e2d83d84cda60f63b36e83d8bcdaa0f618e6c83d84b9a20f616e6f03d8595ac0f639d6d03d8ef5a40f62e16e03d861ca80f7c21ac03dfbeea00f62c0affdd863eaff7617d2dfdd8bdda7f763f76efdd84adabf762eb6cfdd8ad3a3f76124eb378fbeef84356fbbf7856beec58152fbb0c7d73eeff8154fbb0be963eec5eed0fbb1fbb7deec256d77bb175b6deec569d37bb092775eec313557bb1e7765eef392517bbb4f579eec21dd67bb0acd69eec2795362993dd8fffb8f7787baa3ddcdd287afb87bbeddd41eefa4d5fbbbe1995eeee2055bbbb8d654eeee68d57b49eddd8fffab7763f7ecddd8feba3776133ef5dd859fad7763ffed5ddc8c2bfe632bbb1f7172eec224d4bbb1fff62eef75750bbb0c097ceec241573bb15056ceec5c1533bb1ee774eec215d53bb0a5764eec7add13bb15b778eec59bd63bb1e6f68eec53bd23bb0aef70eec5bbd43bb15ef60eec2fbd03bb17ef7f6ec5bc57dbb15f16f6ec264d3dbb1d93776eef5755dbb0c39676eebd751dbb4fbf7b6ec283d6dbb1df96b6ef9b752dbb17b5536e79b7715baa6dd8eb7b1b76159a86dd845ebeb77b32abaddfbeab6b7613ca9add8436bab763e4aaaddcda2b2b772baabcdcc56ec7d55e5bb8bb5596ec22f5a5bbbd0d496eef375c5bb0873516ec31cd85bb0af3416ec552df9bb0a1b5c6e6f377f092dcddc26ea737618e6ecdd84f5ab3770502ccdd8455a33761956f4dd8ab9ad37616e6d4dd8b4da53762c96e4dd8b09a93763dd2c4dd8be1979c309bb1f8b7c6ec2cadbdd9b8dd8fffb637610e698dd8eb9ba37647bea8dd8639b237616e688dd85d0bc3761316b0dd8fc5b4376113690dd8bf5b83762fc2a0dd8b09b0376142680dd8be1bfd763fdabf5d84feb7d762bba9f5d858cbbd765d661ce8d7aec7ffd9ebb14b547aed3efdeebb0a0f5baec77e5aebbfdc54baec22f5cebb0ab553aec5ad58ebb8f4943aef7835f6bb1d6f5daec2e85b6bb08734daec5725d6bb33bb55aec31cd96bb717345aec2bcde6bb154b59aec286da6bb089b49aec5e3dc6bb17e151aec584d86bb09d941aec2c65fabb17c304fe6f577c2820c1eeeaec7dc53abb089376aec7ffd5abb9a5d66aec25351abb) (ReplayFast.packedGroup 6 0x1fdb5521c7fed9487093b4521c2e9de4871efb5921c5e5da48723014af26490e2adae243dbfea890e6776c2439386a090e2b42fc4398acaf10e3cc2dc43bfb3a710e3cb6ec438aadab10e16b6cc438fada310e1262f44384adad10e3ab6d4438bada510e11b6e4438feda910e2d76c44384fda110e2a0ef8438a5dae10e1276d8438f7da610f2706e8438a6baa10fc086c8438bcba210f0c02f043de22ac10e2acad043c2b0a410e12ba8500f021f8df5408709b3717e7010fc6fa804384d9bfe0e100abf838bfcb7e0e3b2e9f83eb2285e5bdf07b7fd57c1fbd059f07798747c1d661def072fdd5bc1dba85af077c8f4bc1edff5cf0715a153c1cc5658f071e6143c1dfd9df7070b5b5dc1c7d6db70708054dc1c5d6dd70708db55c1d14059707270d45c1c24ede7071efb59c1e4e0da7079afd0a6b64e0f6ffae3838fc6a73134707080161c1c7ffd0707c9fd7ec1ffa0d7b070b676ec1c7d9d3b0709e776c1c305d5b07161766c1c785d1b0715177ac1c58056b0781836ac1f120d2b07f98305f37960e16b6a5838badb160e174e858391809f23bf307b7fd5cc1f6d35b307ba3d4cc1f8df5d30709b354c1edff593071d6944c1c22f5e3070c3958c1c5725a30717b548c1c5685c30733bb50c1f643583077c8f0a736060f6ffac014ff41c7ffd7d07ae836f41c76dd3d070b777741ee20c15edae838fffb3a0f747a8e83d641bda0e106eb6838ef7b5a0e2e7e96838f6fb9a0e3ffea683dbfeb1a0e3d2a8683e241bea0e3abeba838bb0b6a0e151e9a838ae4baa0e136aaa83c141b2a0e4dfa8a8398acbca0e3cb6b28384adb4a0f450692838ea7b8a0e3c22ec58d141f8df5850709b3614660a0e3ffefc83f1beaf20e1366dc83856ca720e17b2ec83c6068753b59079cfd6641fe20d19071d697a41f120d6907ee036a41c2b65290709d97241c7b654907e5f540417120fc6fa848384d9a4433f1079a695c41c3005b107156d4c41e020dd10708295441c30a5910716294441c225de10714f75841c57dda107e37d4841c2e35c107ac0d5041c20e58107e045059b6020e2adaff038649afc0fcc06df03e381a7c0e2aa6ef03860eabc0fb006cf038faaa3c0f89a2f703f1beadc0e1366d703dbfea5c0e171ae7038bdaa9c0f9f1a884ce381c55b50e070c937d81f8df5760709b36d81f540d36070b7d7581c5df5560708fd6581ed3451607b3037981e3b142abdb3038faab4c0f004a9303f1beb8c0f6ffaa3038eb4b0c0e3bf28303f701bf40e2f6abd038f6cb740e13b29d03d9fabb40e8492ad038ae7b340e2a9e8d0384c8bd40e6c1ab5038fd292ccbaa07be034a81ee40dca07e37d5281c26cd8a070b8d4281ea4d5f20717610a876e40fc6fad90384d9a640e3ad2e9038efcaa40f4206c9038f4aa240e171af103d49aac40e3b6ad103f701a440e3db2e10384ec9c93b4207e37d6081c26cd02070ad97f01e3b15bc05be03861cbd80bbc07e37d4f01c77e5dc07e37d5701c26cd9c070b8d4701ec4357619f603f1bead80e3fc6d60384d9a580e171a8602f301c5f5d4c071e376301fe80c731186038f5ab6673f407e37d5d01c77e5b407ba3d4d01f8df5d40709b35501edff594070c394501c2e35e407910d5901f9435a407c70d0bab6480e3e92e2038464a880e2992c2038e64a080e164afc038f92af00e42c2dc038485a700e3a16ec038639ab00e12e6cc0384c5a300e3f16f4038595ad00e1136d4038f39a500e3bd6e403e201a900fccfa3988e201fe00d0807e67d40127e00f5006b803f33ebb033b007e37d4c01c26cdd0078ec50baf6a00f2006c803f1bea200e171af003f1beac00e1366d0038ad0be8032007b9897001c96254007dffd6001f8df5000709b37ffeea7f57ffbb7fd27df77ff7c6fa9ffd8faabbff6171aaffdf1beb3ff613668ffddbfebdff62f6ac06cdbfec3005affb156d4bfec7ffdcffbba3d53fef8df58ffb09b343fec7595f7fb14e55dfec7395b7fb16e54dfec3275d7fb1de755fec255d97fb0bb745fec79bde7fb1f1f59fec5a7da7fb1e9f49fec567dc7fb179f51fec7e7d87fb151f41fef17f5fbfb0b255efee51e5bbfb090b4efec742ddbfb170b56fec31cd9bfb097346fec2dcdebfb089b5afec77adabfb179b4afec2e35cbfb99c552fee9f143a3dc5fd861ca17f7c6faf9fd8ff1ae7f61366d9fd85c6a67f7221ada4cf4fec27642f1da9fdc7628543b93fb080144fec7ffde3fb0a5158fec5c5da3fb0c5748fec255dc3fb16d750fec775d83fb1fd740fec28ddfdfb1e015f7ef39a5bdfb0c974f7ec30e5ddfbe37d577eff3f59dfb8fd5477ef9715edfb0b575b7ec22f5adfb1db54b7ec5725cdfb33bb537eee8f58dfbe37d437ec26cdf5fb71735d7ec5a5db5fb15a16c8666bf7c6faeafd8ff1aabf61366cafd937ea2bf6ccdef2fda63dacbf67fbad2fd8bcba4bf63a8ae2fd84b1a8bf61426c2fd853ca0bf64c2e089afe7ec2e35c6f9bcfd8b27b73f613b2fa00ce7ec23c5d9fb0c93567eee8f599fbe37d467ec26cde9fb094d5a7ec5d35a9fb08cd4a7ec5335c9fb1753527ec305d89fb16d7427ec275df1fb15775c7ec2dddb1fb14ef4c7ec5c7dd1fb089f547ec54fd91fb1d3f447ec52fde1fb1cbf587ec794da1fb1cdf487ee9df5c1fb0b25507ec7c9581fb2161407ec242dfefb1d0b5fbec31cdbefb09734fbec7e2ddefb0b2b57bec79cd9efb1deb47bef5df5eefbc77d5bbee3b143cbdd77df1bea5df6171ae77de8bc8e3934efb0c3975be71df6149a877d860abedf6176abb7d9b26b6df7c6fa9b7d8ff1aca33d6fbe37d55bec2e3596fbe37d45bec7f8de6fb09b359bee4435a6fb1e5f49bec76d52b19e37d8b38a8df63ffec37ddd1ea0df7aafafd7d85b3af5f63ecedd7d84f3a75f6182eed7d8b0bab5f63c2ecd7d8a8ba35f62fcef57d8e8bad5f63f66ea78eabec7ffd2afbba3d72bee19f54afb1fbf62bec21fd0afb1fd77cbec20dd72fb1cf76cbec2bdd32fb15ef74bec77bd52fb099f64bec567d12fb0b3f78bec5cfd62fb1ebf68bec26fd22fb))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x15734631c2dcde8c7169b5a31c592da8c72b570b096518f6ffae4638eb7a918e2f6ac46399dda118ef91ef8638bc7ae18f48f2d86384b9a618e3de6e86385a5aa18e3c36c863d831a218e2fc2f06385d08b83b60c71fff59e47418f747a9063f1beb818e1366a063dbfeb018e296a8063855abfe8e2d6abfa3dd46b7e8e67769fa3c7a4bbe8e3adeafa38439b3e8ee2e68fa385d0bde8e18e6b7a38bc7b5e8e15e697a38aa5b9e8e1636a7a3844db1e8e2fc287a3f1b4bee8e2c26bba3858cb6e8e2b3a1d22cdd1f8df5d74709b355d1edff59747c48345d1fb435e7471d6f59d1c5685a747315949d1cabddc747e58374fe68e8e141ec3a3841cafff307471fff7ed1f8df57b47c9a36ed1c7efd3b471e1776d1c7f5d5b470b3f66d1c7afd1b47a85d7ad1c7ffd6b47a3836ad1c7c952b47216172d1c242d4b471d0b62d1c31cd0b4709737cd1c7e2d7347089b6cd1c77ad3347ff9974d1f8df5534709b36d307268e112689a3f1bebc68e1366b1a3dbfeb468f39fa91a3de51b868e3ddaa1a38b3eb068e3cfa81a38abebfa8e3afabea38429b7a8e142e9ea38aebbba8e17aeaea3847bb3a8e3dde8ea38adfbda8e16dab6a38b49b5a8ffb6a96a3c0c1b9a8e12bea6a3861cb1a8f31ea86a38bdabea8e2b92baa38447b6a8e67769aa3d5dabaa8e3bf2aaa3845eb2a8ef91e8aa384a7bca8f8546b2a38639b4a8e10e692a38485b8a8fdf1aa2a390b0aa3d38547ba3d4151f8df5f94709b35a3a6f28e1126dca3d591a728e2e86eca38bc9ab28e122ecca3861ba328e2c6ef4a384fbad28e3fded4a38edfa528e2edae4a38e76a928f0306c4a3f1bea128e1366f8a3cd91ae28e6bead8a39b76a628e1136e8a3864daa28e2d36c8a38639a228e2ce6f0a38ab9ac28e10e6d0a38485a428e1256e0a38455a828e42c2c0a3e241a028e16beff23861cafc8f747adf23f1bea7c8f6ffaef23dd91abc8e3ad2cf23845ea3c8ff092f7238ae4adc8e2f6ad72399dda5c8f751ae72384aaa9c8ef91ec723840aa1c8e169efb2384ec8ecbb7647b7fd6d91e63d42d1d9b23f1bebac8e3bf2c794d591c7dc5964708934591f8df5e647be235991c5535a6471d4d4991c205dc6470ad75191c7b5d86471d774191c73bdfa47093f5e91c22fdba4781834e91eb48dda471df949ca6b48e1872cd23f1bea348e1366f523dbfead48f1e02d5238eb4a548fc246e523e241a948e14dac5238b2fa148e39d6f9238b75ae48e2f6ad9238639a648e12e6e9238ae4aa48e6776c9238439a248e13d6f1238625ac48e1536d123fc24a448ef91ebcfcf091f8df5424709b36091c7c950247b0f97f11e19750cc1be23f1beb788fd4469e2384f3bb88e18aeae23c711b388e3bf29a68c711e8e0dec471f255b11c8585ac47090b4b11c742dcc470c735311c25cd8c47098b4311c7e2df4470b2b5d11c79cdb4471deb4d11f99f534d1ea23f911aa88e2a2eca23851ba288f2406b882f911f8df5644709b36911c59c52447d8237111c2c9544471df96111eb6750447b7fd7e11ed08d7847ac236e11c2d9d384716177611f6d3417cdac23dbfeb308f71068c238528bd08e3baeae68da11c3005a847156d4a11c20a5c8470c295211c58a588471f674211c5c5df04708975c11c53dda105d823d1c1a608e3e92e8238464aa08e2992c8238612a208e124af0238f92ac08fc046d0238fb3a408e2e2e9202f011e008d40470a516011c2d9d24058023dd1ebff0f3f86bfc38bf3b7f0e3eae9202cfe1c2005df871f7157e1edff59f87e34347e1e480def8714e15be1c7385af870ae14be1c585dcf87160153e1c74058f870c3943e1e4d0df78786c35de1f2c05b787e37d4de1c26cdd787b7fd55e1c75a597879ec345e1c5685e787315959e1c7e85a7871e6149e1c796dc787155b51e1c2d6d87871f5b41e1c256dfb871d5b5ee1c5d6dbb8708db4ee1c27eddb87150756e1c589d9b8714bb46e1c2eedeb871f7b5ae1c24edab870ba74ae1c7bedcb87230152e1e18058b871db542e1f270df387c9435ce1c5b9db387d4c54ce1e1435d3871ce754e1ebd05f389c9c38ab6a270fc6faf1c384d9ac70f6ffad1c38a73a470eaa2ee1c3c0e1a870e15cec1c38498bc10b0387e37d7f61c26cd7d87b9756f61f1435c6d19ec3f1bebbb0e1366aec38402b3b0e2ff28ec38573bdb0e2dceb6c3dcbab5b0e889e96c3844db9b0e18e6a6c384f5b1b0e2b42b8c2c361ee8f5f587e37d5d61c26cdb5871fe74d61c5d85d5871f8d5561c239d958798c34561c2015e58717f95961c2b9da58716e74961d113dc587588f5161c226d85870c9b4161c31cdf98716735e61c7fcdb9871ecb4e61c27add98717f35661c5b2d998716b14661c7f45e987b8c35a61e930da9871ce94a61c59e5c987172925736930fc6fac4c38bb4a130e18d2f8c3dca0852e3718732596c61f2a643dd198c3dbfeba30eb30ea8c397eeb230e2b4288c398acbc30e3f42b0c38f30b430e3cb690c38aadb830e16b6a0c38fadb030e12b680c38eadbfd0e2eb6bf43846db7d0e3fb69f43859dbbd0e2d76af4384bdb3d0e10ce8f438a5dbdd0e1776b7438fbdb5d0e3ff69743849db9d0e174ea7438f7db1d0e46028743dda1bed0f27066fe6dda1f8df5b68709b34da1edff5d68788a555a1c739d9687df4145a1c5b9de687087159a1ebd85a68709310bb864d0f6ffad140f1a1c200546871f7161a1edff506871e517ea1c25457a871dd76ea1e060d3a870c3976a1d3efd5a87e37d66a1edff51a870c977aa1c22f56a87e5436aa1c5ed52a8733bb77c17950f6ffaa54385abb150f80868543c921be50f7c86b943f021b650e2f2e994399ddba50e4e1aa94398acb250e11e289438649bc50f6ffab14385adb450f245291438badb850e2d4aa1438b22b050e3c8a8143849dbf90f6e821508df21f8df5bc8709b34f21edff5dc8714d75721c7e359c8715a14721cc565ec872fdd5b21e6755ac871e5b4b21c556dcc870b5b5321c7d6d8c8709974321c256df4871d5b5d21c5d6db48708db4d21f7d05d487) (ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x94e38f8bb938e3d6ea4e384dbb138e12ee84e38abbbe38e2eeeb8e38fbbb638e39ee98e38b7bba38e3deea8e3ffeab238fc6fa88e3e1d1bc38e3a6eb0e3845eb438f1ec690e3f7b1b838e1872a0e3f1beb038ffec680e3f380bbf53fec7e37d5fb1c26cdbec7b7fd4fb1c76d57059ef638f92abd8e42c2cf63968c873a31ec7b7fd64167dd8e1002b7638fffb5d8f6ffa9763dcb1b9d8e16caa7638bb2b1d8e2bce87638f2bbed8e2aaebb638bdbb6d8e2cde9b6384b7bad8e163eab638b8fb2d8e193e8b63854fbcd8e133eb3638ecfb4d8e173e9363c0c1b8d8f86c6a363e7348783b86c7e37d41b1c77e5fac708bd5eb1e758dbac714b548826758fc6faed6384d9ab58e10aacd638595a358e3e56f5638455ad58e18e6d56384b9a558e2ae6e5638485a958e1336c5638b75a158e2d36f96390b0af5d372c71f716cb1c224d32c71fff74b1f8df552c783a364b1c241512c7150578b1c741562c7170568b1c7b9d22c7085770b1c295d42c715b760b1c53bd02c70aef7f31c5bbd7cc715ef6f31c2fbd3cc717ef7731c5bc55cc709936731c7a551cc7a3a37b31c75a56cc71df96b31c22f52cc715c97331c30e54cc79ba36331c7c950cc7d0637d31e518d74c715a16d31c200534c7e37d7531c26cd54c723df6531ef18d14c792637931c7ba564c75e716931cecbc4e5d9263f1beb898e1366a2638b25b098e6dda826385b9bf18e195626d4de31f8df5b8c709b34e31c96e5d8c708ab5631c32ad98c7) (ReplayFast.packedGroup 1 0x3f38fc6fabce385c6b738e10029ce38fffbb38fc6faace3fbb1b338e3b928ce385e4bd38e2f92b4e38bb3b538e162e)))))))

private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check : (ReplayFast.runProg 8 (ReplayFast.evenMask 8) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = pos 8 ||| neg 32 ||| neg 36 ||| neg 48 ||| neg 49 ||| neg 68 ||| pos 69 ||| neg 72 ||| neg 76 ||| neg 96 ||| neg 103 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (pos 8 ||| neg 32 ||| neg 36 ||| neg 48 ||| neg 49 ||| neg 68 ||| pos 69 ||| neg 72 ||| neg 76 ||| neg 96 ||| neg 103) :=
  ReplayFast.finish_target 8 8 (ReplayFast.good4_fromStore2 (Replay.init h0)) pr check

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (neg 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  C5SharedInput.rootMap_claims (Replay.init (Packed32Bank.Shared0.bankLink m sz extraU0 extraU1)) _

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (pos 8 ||| neg 32 ||| neg 36 ||| neg 48 ||| neg 49 ||| neg 68 ||| pos 69 ||| neg 72 ||| neg 76 ||| neg 96 ||| neg 103)) (b8 : f 8 = false) (b32 : f 32 = true) (b36 : f 36 = true) (b48 : f 48 = true) (b49 : f 49 = true) (b68 : f 68 = true) (b69 : f 69 = false) (b72 : f 72 = true) (b76 : f 76 = true) (b96 : f 96 = true) (b103 : f 103 = true) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [16, 65, 73, 97, 99, 137, 138, 145, 153, 193, 207] := by
    by_contra hno
    have : (pos 8 ||| neg 32 ||| neg 36 ||| neg 48 ||| neg 49 ||| neg 68 ||| pos 69 ||| neg 72 ||| neg 76 ||| neg 96 ||| neg 103).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 16 : Nat) ||| 2 ^ 65 ||| 2 ^ 73 ||| 2 ^ 97 ||| 2 ^ 99 ||| 2 ^ 137 ||| 2 ^ 138 ||| 2 ^ 145 ||| 2 ^ 153 ||| 2 ^ 193 ||| 2 ^ 207).testBit k = false
      have h16 : (2 ^ 16 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h65 : (2 ^ 65 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h73 : (2 ^ 73 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h97 : (2 ^ 97 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h99 : (2 ^ 99 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h137 : (2 ^ 137 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h138 : (2 ^ 138 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h145 : (2 ^ 145 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h153 : (2 ^ 153 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h193 : (2 ^ 193 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h207 : (2 ^ 207 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h16, h65, h73, h97, h99, h137, h138, h145, h153, h193, h207]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 16/2=8 by decide, show 16%2=0 by decide] at ek; simp [b8] at ek
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 73/2=36 by decide, show 73%2=1 by decide] at ek; simp [b36] at ek
  · rw [show 97/2=48 by decide, show 97%2=1 by decide] at ek; simp [b48] at ek
  · rw [show 99/2=49 by decide, show 99%2=1 by decide] at ek; simp [b49] at ek
  · rw [show 137/2=68 by decide, show 137%2=1 by decide] at ek; simp [b68] at ek
  · rw [show 138/2=69 by decide, show 138%2=0 by decide] at ek; simp [b69] at ek
  · rw [show 145/2=72 by decide, show 145%2=1 by decide] at ek; simp [b72] at ek
  · rw [show 153/2=76 by decide, show 153%2=1 by decide] at ek; simp [b76] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
  · rw [show 207/2=103 by decide, show 207%2=1 by decide] at ek; simp [b103] at ek

end Packed32Bank.L1Data

set_option maxHeartbeats 1500000 in
open Wedge Q7.OrbitH5 CertH5 in
theorem Packed32Bank.L1Proof : Packed32Bank.R3.H2 := by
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
  have b8 : CertH5.Sinz.extAssign p w 8 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (8 : Nat) = CertH5.slot 7 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (7, true, false) (by decide)).mp ⟨i, (coord (q i) 7 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b32 : CertH5.Sinz.extAssign p w 32 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (32 : Nat) = CertH5.slot 31 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b36 : CertH5.Sinz.extAssign p w 36 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (36 : Nat) = CertH5.slot 35 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (35, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 35 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b48 : CertH5.Sinz.extAssign p w 48 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (48 : Nat) = CertH5.slot 47 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (47, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 47 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b49 : CertH5.Sinz.extAssign p w 49 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (49 : Nat) = CertH5.slot 48 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (48, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 48 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b68 : CertH5.Sinz.extAssign p w 68 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (68 : Nat) = CertH5.slot 3 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (3, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 3 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b69 : CertH5.Sinz.extAssign p w 69 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (69 : Nat) = CertH5.slot 4 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (4, false, false) (by decide)).mp ⟨i, (coord (q i) 4 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b72 : CertH5.Sinz.extAssign p w 72 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (72 : Nat) = CertH5.slot 7 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (7, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 7 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b76 : CertH5.Sinz.extAssign p w 76 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (76 : Nat) = CertH5.slot 11 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (11, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 11 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b96 : CertH5.Sinz.extAssign p w 96 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (96 : Nat) = CertH5.slot 31 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b103 : CertH5.Sinz.extAssign p w 103 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (103 : Nat) = CertH5.slot 38 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (38, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 38 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  exact Packed32Bank.L1Data.block (CertH5.Sinz.extAssign p w) result b8 b32 b36 b48 b49 b68 b69 b72 b76 b96 b103


namespace Packed32Bank.L2Data
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def s0 : Replay.Store :=
  C5SharedInput.rootMap (Replay.get Packed32Bank.Shared0.bank) (C5SharedInput.unpackIndex 32 0x3fe).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def code : Nat :=
  0x0

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem check : Replay.Compact.run s0 2 code 0 1 == pos 49 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (pos 49) := by
  have hr := Replay.Compact.run_sound f s0 2 code 0 1 h0
  rw [beq_iff_eq.mp check] at hr
  exact hr

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (neg 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  C5SharedInput.rootMap_claims (Replay.init (Packed32Bank.Shared0.bankLink m sz extraU0 extraU1)) _

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (pos 49)) (b49 : f 49 = false) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [98] := by
    by_contra hno
    have : (pos 49).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change (2 ^ 98).testBit k = false
      exact Nat.testBit_two_pow_of_ne (by omega)
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl
  · rw [show 98/2=49 by decide, show 98%2=0 by decide] at ek; simp [b49] at ek

end Packed32Bank.L2Data

set_option maxHeartbeats 1500000 in
open Wedge Q7.OrbitH5 CertH5 in
theorem Packed32Bank.L2Proof : Packed32Bank.R2.H2 := by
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
  have result := Packed32Bank.L2Data.last (CertH5.Sinz.extAssign p w) (Packed32Bank.L2Data.link m sz extraU0 extraU1)
  have b49 : CertH5.Sinz.extAssign p w 49 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (49 : Nat) = CertH5.slot 48 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (48, true, false) (by decide)).mp ⟨i, (coord (q i) 48 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  exact Packed32Bank.L2Data.block (CertH5.Sinz.extAssign p w) result b49


namespace Packed32Bank.L3Data
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def s0 : Replay.Store :=
  C5SharedInput.rootMap (Replay.get Packed32Bank.Shared0.bank) (C5SharedInput.unpackIndex 32 0x7fe).1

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
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (neg 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  C5SharedInput.rootMap_claims (Replay.init (Packed32Bank.Shared0.bankLink m sz extraU0 extraU1)) _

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

end Packed32Bank.L3Data

set_option maxHeartbeats 1500000 in
open Wedge Q7.OrbitH5 CertH5 in
theorem Packed32Bank.L3Proof : Packed32Bank.R1.H2 := by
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
  have result := Packed32Bank.L3Data.last (CertH5.Sinz.extAssign p w) (Packed32Bank.L3Data.link m sz extraU0 extraU1)
  have b32 : CertH5.Sinz.extAssign p w 32 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (32 : Nat) = CertH5.slot 31 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (31, true, false) (by decide)).mp ⟨i, (coord (q i) 31 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  exact Packed32Bank.L3Data.block (CertH5.Sinz.extAssign p w) result b32


namespace Packed32Bank.L4Data
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def s0 : Replay.Store :=
  C5SharedInput.rootMap (Replay.get Packed32Bank.Shared0.bank) (C5SharedInput.unpackIndex 32 0xffe).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def code : Nat :=
  0x0

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem check : Replay.Compact.run s0 2 code 0 1 == pos 48 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (pos 48) := by
  have hr := Replay.Compact.run_sound f s0 2 code 0 1 h0
  rw [beq_iff_eq.mp check] at hr
  exact hr

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (neg 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  C5SharedInput.rootMap_claims (Replay.init (Packed32Bank.Shared0.bankLink m sz extraU0 extraU1)) _

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (pos 48)) (b48 : f 48 = false) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [96] := by
    by_contra hno
    have : (pos 48).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change (2 ^ 96).testBit k = false
      exact Nat.testBit_two_pow_of_ne (by omega)
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl
  · rw [show 96/2=48 by decide, show 96%2=0 by decide] at ek; simp [b48] at ek

end Packed32Bank.L4Data

set_option maxHeartbeats 1500000 in
open Wedge Q7.OrbitH5 CertH5 in
theorem Packed32Bank.L4Proof : Packed32Bank.R0.H2 := by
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
  have result := Packed32Bank.L4Data.last (CertH5.Sinz.extAssign p w) (Packed32Bank.L4Data.link m sz extraU0 extraU1)
  have b48 : CertH5.Sinz.extAssign p w 48 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (48 : Nat) = CertH5.slot 47 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (47, true, false) (by decide)).mp ⟨i, (coord (q i) 47 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  exact Packed32Bank.L4Data.block (CertH5.Sinz.extAssign p w) result b48


theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 :=
  (Packed32Bank.R0.main (Packed32Bank.R1.main (Packed32Bank.R2.main (Packed32Bank.R3.main Packed32Bank.L0Proof Packed32Bank.L1Proof) Packed32Bank.L2Proof) Packed32Bank.L3Proof) Packed32Bank.L4Proof)
