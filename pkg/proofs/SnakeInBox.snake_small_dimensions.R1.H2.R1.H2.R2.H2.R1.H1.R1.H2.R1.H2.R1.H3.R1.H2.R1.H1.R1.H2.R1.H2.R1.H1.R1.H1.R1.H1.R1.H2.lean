import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
  (∀ z ∈ ([(47,true,true),(35,true,false),(25,true,true),(7,false,true),(11,true,true),(11,false,false),(7,true,false),(38,false,true)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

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
  (∀ z ∈ ([(47,true,false),(35,true,false),(25,true,true),(7,false,true),(11,true,true),(11,false,false),(7,true,false),(38,false,true)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

theorem main : H1 → H2 → OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  (∀ z ∈ ([(39,false,true),(47,true,true),(35,true,false),(25,true,true),(7,false,true),(11,true,true),(11,false,false),(7,true,false),(38,false,true)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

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
  (∀ z ∈ ([(39,false,false),(47,true,true),(35,true,false),(25,true,true),(7,false,true),(11,true,true),(11,false,false),(7,true,false),(38,false,true)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

theorem main : H1 → H2 → Packed32Bank.R0.H1 := by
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
  (∀ z ∈ ([(31,true,true),(39,false,false),(47,true,true),(35,true,false),(25,true,true),(7,false,true),(11,true,true),(11,false,false),(7,true,false),(38,false,true)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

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
  (∀ z ∈ ([(31,true,false),(39,false,false),(47,true,true),(35,true,false),(25,true,true),(7,false,true),(11,true,true),(11,false,false),(7,true,false),(38,false,true)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

theorem main : H1 → H2 → Packed32Bank.R1.H2 := by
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
  (∀ z ∈ ([(31,false,true),(31,true,true),(39,false,false),(47,true,true),(35,true,false),(25,true,true),(7,false,true),(11,true,true),(11,false,false),(7,true,false),(38,false,true)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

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
  (∀ z ∈ ([(31,false,false),(31,true,true),(39,false,false),(47,true,true),(35,true,false),(25,true,true),(7,false,true),(11,true,true),(11,false,false),(7,true,false),(38,false,true)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

theorem main : H1 → H2 → Packed32Bank.R2.H1 := by
  intro A B s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 jall
  by_cases en : ∃ i, q i = (fun h : Fin 6 => (31 : Nat).testBit h.val) ∧ (s i == s 0) = false
  · exact A s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 (fun z hz => by
      rcases List.mem_cons.mp hz with rfl | hmem
      · exact ⟨fun _ => rfl, fun _ => en⟩
      · exact jall z hmem)
  · exact B s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 (fun z hz => by
      rcases List.mem_cons.mp hz with rfl | hmem
      · exact ⟨fun h => False.elim (en h), fun h => by cases h⟩
      · exact jall z hmem)

end Packed32Bank.R3


namespace Packed32Bank.R4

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
  (∀ z ∈ ([(8,false,true),(31,false,true),(31,true,true),(39,false,false),(47,true,true),(35,true,false),(25,true,true),(7,false,true),(11,true,true),(11,false,false),(7,true,false),(38,false,true)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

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
  (∀ z ∈ ([(8,false,false),(31,false,true),(31,true,true),(39,false,false),(47,true,true),(35,true,false),(25,true,true),(7,false,true),(11,true,true),(11,false,false),(7,true,false),(38,false,true)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

theorem main : H1 → H2 → Packed32Bank.R3.H1 := by
  intro A B s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 jall
  by_cases en : ∃ i, q i = (fun h : Fin 6 => (8 : Nat).testBit h.val) ∧ (s i == s 0) = false
  · exact A s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 (fun z hz => by
      rcases List.mem_cons.mp hz with rfl | hmem
      · exact ⟨fun _ => rfl, fun _ => en⟩
      · exact jall z hmem)
  · exact B s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 (fun z hz => by
      rcases List.mem_cons.mp hz with rfl | hmem
      · exact ⟨fun h => False.elim (en h), fun h => by cases h⟩
      · exact jall z hmem)

end Packed32Bank.R4

namespace Packed32Bank.Shared0
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def bank : Replay.Store :=
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 114912858284177) (leaf 132505178595473)) (.fork (leaf 131954818023496) (.fork (leaf 113) (leaf 2)))) (.fork (.fork (leaf 130) (.fork (leaf 469803011) (leaf 638797008801739530532833755139))) (.fork (leaf 9329221763) (.fork (leaf 9866092675) (leaf 10939834499))))) (.fork (.fork (.fork (leaf 10939883651) (.fork (leaf 13087367299) (leaf 10939949187))) (.fork (leaf 13087432835) (.fork (leaf 7147429601283) (leaf 11545476112387)))) (.fork (.fork (leaf 20341569134595) (.fork (leaf 37933755179011) (leaf 37934560485379))) (.fork (leaf 37935634227203) (.fork (leaf 78582687194285503361908741) (leaf 8246941245443)))))) (.fork (.fork (.fork (.fork (leaf 12644987756547) (leaf 21441080778755)) (.fork (leaf 39033266823171) (.fork (leaf 12645390409731) (leaf 39034206347267)))) (.fork (.fork (leaf 39035280089091) (.fork (leaf 79187223900077411688054791) (leaf 91818415939715))) (.fork (leaf 1122313) (.fork (leaf 22541666164743) (leaf 22541666164741))))) (.fork (.fork (.fork (leaf 79791760605864921497911300) (.fork (leaf 110512261177481) (leaf 85221614641283))) (.fork (leaf 85221748859011) (.fork (leaf 94018647187587) (leaf 111610833232003)))) (.fork (.fork (leaf 1155085) (.fork (leaf 24740957888517) (leaf 42333143932933))) (.fork (leaf 42334217805837) (.fork (leaf 80999653353768227677749252) (leaf 81000834017453136398098442))))))) (.fork (.fork (.fork (.fork (.fork (leaf 112711552868493) (leaf 119691183188135269071143044)) (.fork (leaf 43432789794823) (.fork (leaf 43433863667727) (leaf 81604190059559036492267526)))) (.fork (.fork (leaf 81605370651179753903570950) (.fork (leaf 113811198713999) (leaf 88520417992845))) (.fork (leaf 120900256599710839184916616) (.fork (leaf 120900256599719085723467916) (leaf 120900256599719085723467912))))) (.fork (.fork (.fork (leaf 120900256599719085723451528) (.fork (leaf 1204243) (leaf 85222151577731))) (.fork (leaf 85222285795459) (.fork (leaf 98416693764227) (leaf 116008879808643)))) (.fork (.fork (leaf 15944596496389) (.fork (leaf 29139004497941) (leaf 46731190542357))) (.fork (leaf 29138736029701) (.fork (leaf 46730922074117) (leaf 46732801155093)))))) (.fork (.fork (.fork (.fork (leaf 46731190509573) (.fork (leaf 17044108140551) (leaf 30238650343447))) (.fork (leaf 47830836387863) (.fork (leaf 30238247673863) (leaf 47830433718279)))) (.fork (.fork (leaf 47832447000599) (.fork (leaf 47830836371463) (leaf 84023517546408279781031942))) (.fork (leaf 13745439023113) (.fork (leaf 48929945346069) (leaf 84626873552489231146975240))))) (.fork (.fork (.fork (leaf 84628054252200188107210772) (.fork (leaf 84628054252200188107210760) (leaf 84628054252200188107194376))) (.fork (leaf 26) (.fork (leaf 154) (leaf 2080612379)))) (.fork (.fork (leaf 698225385127853240133640929290) (.fork (leaf 10537361555) (leaf 10403078283))) (.fork (leaf 12550627475) (.fork (leaf 14698111123) (leaf 12550627467)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 14698111115) (leaf 51129237069845)) (.fork (leaf 85837127663781805736230924) (.fork (leaf 121508719730843) (leaf 17044242358287)))) (.fork (.fork (leaf 34636696870935) (.fork (leaf 52228882915351) (leaf 34636696870927))) (.fork (leaf 52228882915343) (.fork (leaf 52231030431771) (leaf 86441664369572614550765582))))) (.fork (.fork (.fork (leaf 122608365592731) (.fork (leaf 53330676293663) (leaf 53330676293661))) (.fork (leaf 53330676293657) (.fork (leaf 124805644050563) (leaf 124805778268291)))) (.fork (.fork (leaf 1351717) (.fork (leaf 29140078370853) (leaf 24741763391493))) (.fork (leaf 29139809902597) (.fork (leaf 55528894308389) (leaf 55528088969221)))))) (.fork (.fork (.fork (.fork (leaf 55528894341157) (leaf 55528357404677)) (.fork (leaf 99517413531813) (.fork (leaf 125905692598437) (leaf 125906229469349)))) (.fork (.fork (leaf 126945623585573977877397636) (.fork (leaf 126945623585576176900653188) (leaf 30239724216359))) (.fork (leaf 25841275035655) (.fork (leaf 30239321546759) (leaf 56628540153895))))) (.fork (.fork (.fork (leaf 56628003266567) (.fork (leaf 88859811120682653817520134) (leaf 88859811120685952352403462))) (.fork (leaf 100617059377319) (.fork (leaf 127005338443943) (leaf 127005875314855)))) (.fork (.fork (leaf 127548389367904913555996806) (.fork (leaf 1384489) (leaf 89462576903014139050622984))) (.fork (leaf 89464347826477860678582280) (.fork (leaf 89464347826477860678565896) (leaf 101716168335525))))))) (.fork (.fork (.fork (.fork (.fork (leaf 128154696997159993552978084) (leaf 128154696961127348041973896)) (.fork (leaf 128154696997159993552978056) (.fork (leaf 128154696997159993552961672) (leaf 90068884532266470469812234)))) (.fork (.fork (leaf 90068884532267569981440010) (.fork (leaf 128759233702948603344208010) (leaf 128759233702949702855835786))) (.fork (leaf 59927477723149) (.fork (leaf 90671650296583557193433100) (leaf 90673421238059478307651596))))) (.fork (.fork (.fork (leaf 90673421238059478307602444) (.fork (leaf 130303739076749) (leaf 129363770408741611182047372))) (.fork (leaf 129363770408741611181998220) (.fork (leaf 1433647) (leaf 34637770743847)))) (.fork (.fork (leaf 61027123585039) (.fork (leaf 91276186993368266130636814) (leaf 91277957943850287122169894))) (.fork (leaf 91277957943850287122137102) (.fork (leaf 129968307114532419996565646) (leaf 1450033)))))) (.fork (.fork (.fork (.fork (leaf 35737416622125) (.fork (leaf 35737416622121) (leaf 35737416605737))) (.fork (leaf 132504104607917) (.fork (leaf 106114751733905) (leaf 132504104607913)))) (.fork (.fork (leaf 132504104607889) (.fork (leaf 92487031319406406267060242) (leaf 33538661834789))) (.fork (leaf 29140480991253) (.fork (leaf 33538661720085) (leaf 64325524299797))))) (.fork (.fork (.fork (leaf 64324987297813) (.fork (leaf 93089501971846011145191444) (leaf 93091568025198314593337380))) (.fork (leaf 93091568025198314593337364) (.fork (leaf 93091568007182266614972436) (leaf 93091568025198314593222676)))) (.fork (.fork (leaf 131781917195880447467733140) (.fork (leaf 65424767508519) (leaf 34638307680295))) (.fork (leaf 34638307680279) (.fork (leaf 65424633258007) (leaf 65424633159703))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 93694038668630720082395158) (leaf 93696104730989123407855654)) (.fork (leaf 93696104703966975552176150) (.fork (leaf 93696104730989123407757334) (leaf 132384387839312852956790934)))) (.fork (.fork (leaf 132386453901671256282251414) (.fork (leaf 1515577) (leaf 35737953558553))) (.fork (leaf 35737953542169) (.fork (leaf 35737953443865) (leaf 66524816023593))))) (.fork (.fork (.fork (leaf 66524816023577) (.fork (leaf 106115288719529) (leaf 136902151184567))) (.fork (leaf 106115288703145) (.fork (leaf 136902151184565) (leaf 136902151184553)))) (.fork (.fork (leaf 138001528610971) (.fork (leaf 138001260044443) (leaf 35738221977645))) (.fork (leaf 35738221977629) (.fork (leaf 68723839311925) (leaf 35738221912093)))))) (.fork (.fork (.fork (.fork (leaf 68723839311917) (leaf 68723839311901)) (.fork (leaf 139101174472885) (.fork (leaf 139101174472877) (leaf 1564735)))) (.fork (.fork (leaf 35738356211759) (.fork (leaf 35738356211743) (leaf 35738356146207))) (.fork (leaf 69823350956079) (.fork (leaf 69823350956063) (leaf 106115691372719))))) (.fork (.fork (.fork (leaf 134804600693310393056346270) (.fork (leaf 4362592317) (leaf 4362592313))) (.fork (leaf 4362592305) (.fork (leaf 8657575999) (leaf 4362575929)))) (.fork (.fork (leaf 4362575921) (.fork (leaf 8657575997) (leaf 4362543153))) (.fork (leaf 8657575993) (.fork (leaf 8657575985) (leaf 8657575969))))))) (.fork (.fork (.fork (.fork (.fork (leaf 792320313167227029817276104736) (leaf 12953575613)) (.fork (leaf 12953575609) (.fork (leaf 12953575601) (leaf 12953575585)))) (.fork (.fork (leaf 17248559295) (.fork (leaf 12953559225) (leaf 12953559217))) (.fork (leaf 12953559201) (.fork (leaf 17248559293) (leaf 12953526449))))) (.fork (.fork (.fork (leaf 12953526433) (.fork (leaf 17248559289) (leaf 17248559265))) (.fork (leaf 1109271653573455062324326301856) (.fork (leaf 1597507) (leaf 54431396159491)))) (.fork (.fork (leaf 124807791796355) (.fork (leaf 124807926014083) (leaf 55531042086981))) (.fork (leaf 97926681079912863791333380) (.fork (leaf 97926681115941660810297348) (leaf 117111747322053)))))) (.fork (.fork (.fork (.fork (leaf 125907840344261) (.fork (leaf 112713432342661) (leaf 125908377215173))) (.fork (leaf 136617030286625992707948676) (.fork (leaf 1630279) (leaf 56630687948871)))) (.fork (.fork (leaf 98531217785703672605851654) (.fork (leaf 118211393167559) (leaf 127007486189767))) (.fork (leaf 127008023060679) (.fork (leaf 110514274869385) (leaf 119310502125705))))) (.fork (.fork (.fork (leaf 128107668906121) (.fork (leaf 137826103698209809360273604) (leaf 137825513366366805143617672))) (.fork (leaf 137826103662177163849269384) (.fork (leaf 137826103698209809360273544) (leaf 137826103698209809360257160)))) (.fork (.fork (leaf 99740291233316286277107722) (.fork (leaf 99740291233317385788735498) (leaf 138430640403998419151503498))) (.fork (leaf 1679437) (.fork (leaf 59928820162629) (leaf 44535388872717)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 100344237589254090412032012) (leaf 100344827939109294114947084)) (.fork (leaf 100344827939107644646129676) (.fork (leaf 100344827939109294114897932) (leaf 121509793849541)))) (.fork (.fork (leaf 130305886871749) (.fork (leaf 112713566560397) (leaf 130306960629957))) (.fork (leaf 121509793800333) (.fork (leaf 130305886822541) (leaf 139035177109791426989342916))))) (.fork (.fork (.fork (leaf 139035177055746581992079500) (.fork (leaf 139035177109791426989342860) (leaf 1695823))) (.fork (leaf 44535523106831) (.fork (leaf 61028331806735) (leaf 52232104534087)))) (.fork (.fork (leaf 61029271330891) (.fork (leaf 100949364644900102929465414) (leaf 100948774286038799349235726))) (.fork (leaf 100949364644900102929432590) (.fork (leaf 113813078204559) (leaf 122609439694991)))))) (.fork (.fork (.fork (.fork (leaf 131405532684431) (.fork (leaf 139639713815582235803861190) (leaf 139639123456720932223631502))) (.fork (leaf 139639713752531290929283214) (.fork (leaf 53331750412365) (leaf 101553901283135817486237712)))) (.fork (.fork (leaf 102158438020455122562727954) (.fork (leaf 102158438020456222074355730) (leaf 1744981))) (.fork (leaf 51132995625029) (.fork (leaf 64327672045651) (leaf 46734814781461))))) (.fork (.fork (.fork (leaf 64327135158293) (.fork (leaf 64327403610181) (leaf 48933972254741))) (.fork (leaf 64327403610133) (.fork (leaf 102762974726248130400632900) (leaf 102762089264516544363790356)))) (.fork (.fork (leaf 102762974726248130400632852) (.fork (leaf 102762974708232082422267924) (leaf 102762974726248130400518164))) (.fork (leaf 141452438435198677238186132) (.fork (leaf 141453323896930263275028628) (leaf 141453323878914215296663700))))))) (.fork (.fork (.fork (.fork (.fork (leaf 141453323896928613806145684) (leaf 1761367)) (.fork (leaf 65426915254295) (.fork (leaf 65427317907539) (leaf 52232641470487)))) (.fork (.fork (leaf 65427317907479) (.fork (leaf 65426780905495) (leaf 103367511432038939215151174))) (.fork (leaf 103366625961301253300994070) (.fork (leaf 103367511432038939215151126) (leaf 103367511405016791359471638))))) (.fork (.fork (.fork (leaf 103367511432038939215052822) (.fork (leaf 135804653084887) (leaf 142056975131983386175389846))) (.fork (leaf 142057860575698924233867414) (.fork (leaf 142057860602720521998090390) (leaf 1777753)))) (.fork (.fork (leaf 53332287348761) (.fork (leaf 53332287332377) (leaf 66526963769369))) (.fork (leaf 119311441764553) (.fork (leaf 136903762043081) (leaf 136903762026697)))))) (.fork (.fork (.fork (.fork (leaf 142662397308512430458568856) (.fork (leaf 1810525) (leaf 53332555767885))) (.fork (leaf 68725987057749) (.fork (leaf 53332555767837) (leaf 68725987057741)))) (.fork (.fork (leaf 53332555702301) (.fork (leaf 68725987057693) (leaf 105181121517887267174711324))) (.fork (leaf 139103053717709) (.fork (leaf 143870437670901272314216604) (leaf 143871470702081848601378972))))) (.fork (.fork (.fork (leaf 143871470702081848601313436) (.fork (leaf 1826911) (leaf 53332690001999))) (.fork (leaf 69825498701911) (.fork (leaf 53332690001951) (leaf 69825498701903)))) (.fork (.fork (leaf 53332689936415) (.fork (leaf 69825498701855) (leaf 105785658223678075989245982))) (.fork (leaf 140202699579599) (.fork (leaf 1843297) (leaf 53332690051153)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 70925010329693) (leaf 53332690018385)) (.fork (leaf 70925010280529) (.fork (leaf 106389051217826615441096736) (leaf 106390194929471084095537184)))) (.fork (.fork (leaf 106390194929471084095471648) (.fork (leaf 106390194929471083827036192) (leaf 106390194929469984315408416))) (.fork (leaf 98) (.fork (leaf 226) (leaf 876496006111077417330701516834))))) (.fork (.fork (.fork (leaf 15504023779) (.fork (leaf 15369789603) (leaf 15235309731))) (.fork (leaf 1193447346517305449837751713954) (.fork (leaf 1876069) (leaf 59930430972003)))) (.fork (.fork (leaf 64328477483107) (.fork (leaf 57731139264581) (leaf 57731139264549))) (.fork (leaf 64328745918563) (.fork (leaf 59930162520133) (leaf 64328209031237)))))) (.fork (.fork (.fork (.fork (leaf 55531981545509) (leaf 107598678076773038304034852)) (.fork (leaf 134706081079523) (.fork (leaf 130307497681093) (leaf 130307497681061)))) (.fork (.fork (leaf 134705544192197) (.fork (leaf 125909316706469) (leaf 1892455))) (.fork (leaf 61029942616163) (.fork (leaf 65427989127267) (leaf 57731273482311))))) (.fork (.fork (.fork (leaf 57731273482279) (.fork (leaf 65428391780451) (leaf 65427854876743))) (.fork (leaf 65427854876711) (.fork (leaf 56631493189671) (leaf 108203214782563847118569510)))) (.fork (.fork (leaf 131407277777123) (.fork (leaf 135805726941411) (leaf 131407143526599))) (.fork (leaf 131407143526567) (.fork (leaf 135805190037703) (leaf 135805190037671))))))) (.fork (.fork (.fork (.fork (.fork (leaf 127008828350631) (leaf 146893563953245979992965286)) (.fork (leaf 66527500754985) (.fork (leaf 66527500738601) (leaf 108807751488355205487820872)))) (.fork (.fork (leaf 108807456308923179341512744) (.fork (leaf 108807751488355205487591464) (leaf 108807751488355205353373736))) (.fork (leaf 136905372803303) (.fork (leaf 132506789404873) (leaf 132506789404841))))) (.fork (.fork (.fork (leaf 136905372803301) (.fork (leaf 132506789388489) (leaf 132506789388457))) (.fork (leaf 136905372803273) (.fork (leaf 136905372803241) (leaf 132506789159081)))) (.fork (.fork (leaf 136904835670185) (.fork (leaf 138004616012003) (leaf 138004750229731))) (.fork (leaf 68726792429645) (.fork (leaf 59930162339885) (leaf 68726792233005)))))) (.fork (.fork (.fork (.fork (leaf 110016824881924623630630956) (.fork (leaf 139104396091621) (leaf 132507057823949))) (.fork (leaf 132507057823917) (.fork (leaf 139104396091597) (leaf 139104396091565)))) (.fork (.fork (leaf 132507057627309) (.fork (leaf 148707174039094307952623788) (leaf 61029808201775))) (.fork (leaf 69826438094895) (.fork (leaf 110621361578709332567834670) (leaf 140203907735783))))) (.fork (.fork (.fork (leaf 132507192058063) (.fork (leaf 132507192058031) (leaf 140203907735759))) (.fork (leaf 132507191861423) (.fork (leaf 149916247450678124873580752) (leaf 149915694034844014924660912)))) (.fork (.fork (leaf 149916247450678124873384112) (.fork (leaf 149916247450678124604948656) (leaf 149916247450677025093320880))) (.fork (leaf 67627817787491) (.fork (leaf 67627952005219) (leaf 67627683438675)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2007157) (leaf 68727597867109)) (.fork (leaf 68727597867093) (.fork (leaf 68727597867061) (leaf 66528306045013)))) (.fork (.fork (leaf 66528306044981) (.fork (leaf 66528305913909) (leaf 68727329300565))) (.fork (leaf 68727329169461) (.fork (leaf 139104933028069) (leaf 139104933028053))))) (.fork (.fork (.fork (leaf 136905641205973) (.fork (leaf 139104664461525) (leaf 139104664330421))) (.fork (leaf 151125025727869210456785108) (.fork (leaf 151124878140404171691163828) (leaf 151125025714356761367576756)))) (.fork (.fork (leaf 2023543) (.fork (leaf 69827109511271) (leaf 69827109511255))) (.fork (leaf 69827109511223) (.fork (leaf 66528440279127) (leaf 66528440279095)))))) (.fork (.fork (.fork (.fork (leaf 66528440148023) (.fork (leaf 69826975162455) (leaf 69826975031351))) (.fork (leaf 113039213253971786519461942) (.fork (leaf 113038991888536552793096246) (leaf 140204444672231)))) (.fork (.fork (leaf 140204444672215) (.fork (leaf 136905775440087) (leaf 136905775440055))) (.fork (leaf 140204310323415) (.fork (leaf 151729562424653919393988822) (leaf 2039929))))) (.fork (.fork (.fork (leaf 66528440393833) (.fork (leaf 113643749955258445950812216) (leaf 113643749955258445145505848))) (.fork (leaf 113643749955257345633878072) (.fork (leaf 152334099125940578825339064) (leaf 152334099125940578019901624)))) (.fork (.fork (leaf 152334099125939478508273848) (.fork (leaf 122) (leaf 250))) (.fork (leaf 8523849851) (.fork (leaf 935920755438411884356153589818) (leaf 1252872095844639916863203786938))))))) (.fork (.fork (.fork (.fork (.fork (leaf 2072701) (leaf 68727732084845)) (.fork (leaf 68727732084829) (.fork (leaf 114852675792886373586534460) (leaf 139105067245805)))) (.fork (.fork (leaf 139105067245789) (.fork (leaf 139105067180253) (leaf 139105067049149))) (.fork (leaf 153543024963568506460930236) (.fork (leaf 2089087) (leaf 69827243729007))))) (.fork (.fork (.fork (leaf 69827243728991) (.fork (leaf 69827243532351) (leaf 115457138711701987074490430))) (.fork (leaf 140204578889967) (.fork (leaf 140204578693311) (leaf 154147487882384119948886206)))) (.fork (.fork (leaf 70927023611969) (.fork (leaf 70926889394241) (leaf 70926620958785))) (.fork (leaf 141304358904001) (.fork (leaf 141304224686273) (leaf 141303956250817)))))) (.fork (.fork (.fork (.fork (leaf 4210947) (.fork (leaf 4235779) (leaf 4243715))) (.fork (leaf 4268551) (.fork (leaf 4276483) (leaf 4301323)))) (.fork (.fork (leaf 4334095) (.fork (leaf 4342019) (leaf 4366867))) (.fork (leaf 4243717) (.fork (leaf 4210951) (leaf 4227337))))) (.fork (.fork (.fork (leaf 4276489) (.fork (leaf 4309257) (leaf 4243725))) (.fork (leaf 4210959) (.fork (leaf 4260111) (leaf 4210967)))) (.fork (.fork (leaf 4227353) (.fork (leaf 4260121) (leaf 4276505))) (.fork (leaf 4325657) (.fork (leaf 4342041) (leaf 4210971))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4243739) (leaf 4292891)) (.fork (leaf 4342043) (.fork (leaf 4227357) (leaf 4243741)))) (.fork (.fork (leaf 4292893) (.fork (leaf 4325661) (leaf 4342045))) (.fork (leaf 4210975) (.fork (leaf 4260127) (leaf 4292895))))) (.fork (.fork (.fork (leaf 4210983) (.fork (leaf 4227369) (leaf 4276521))) (.fork (leaf 4309289) (.fork (leaf 4210987) (leaf 4243757)))) (.fork (.fork (leaf 4309293) (.fork (leaf 4358445) (leaf 4210991))) (.fork (leaf 4210995) (.fork (leaf 4276531) (leaf 4227381)))))) (.fork (.fork (.fork (.fork (leaf 4243765) (leaf 4276533)) (.fork (leaf 4358453) (.fork (leaf 4210999) (leaf 4260151)))) (.fork (.fork (leaf 4227393) (.fork (leaf 4260161) (leaf 4292929))) (.fork (leaf 4358465) (.fork (leaf 4227397) (leaf 4243781))))) (.fork (.fork (.fork (leaf 4276549) (.fork (leaf 4211015) (leaf 4260167))) (.fork (leaf 4211019) (.fork (leaf 4227405) (leaf 4243789)))) (.fork (.fork (leaf 4309325) (.fork (leaf 4342093) (leaf 4211023))) (.fork (leaf 4260175) (.fork (leaf 4227409) (leaf 4260177))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4292945) (leaf 4309329)) (.fork (leaf 4211027) (.fork (leaf 4276563) (leaf 4227413)))) (.fork (.fork (leaf 4243797) (.fork (leaf 4276565) (leaf 4342101))) (.fork (leaf 4211031) (.fork (leaf 4260183) (leaf 4276567))))) (.fork (.fork (.fork (leaf 4227421) (.fork (leaf 4211039) (leaf 4260191))) (.fork (leaf 4227425) (.fork (leaf 4260193) (leaf 4292961)))) (.fork (.fork (leaf 4325729) (.fork (leaf 4342113) (leaf 4211043))) (.fork (leaf 4276579) (.fork (leaf 4358499) (leaf 4243813)))))) (.fork (.fork (.fork (.fork (leaf 4211047) (.fork (leaf 4227433) (leaf 4260201))) (.fork (leaf 4276585) (.fork (leaf 4309353) (leaf 4227437)))) (.fork (.fork (leaf 4243821) (.fork (leaf 4211055) (leaf 4211063))) (.fork (leaf 4227449) (.fork (leaf 4260217) (leaf 4276601))))) (.fork (.fork (.fork (leaf 4325753) (.fork (leaf 4358521) (leaf 4211067))) (.fork (leaf 4243835) (.fork (leaf 4292987) (leaf 4358523)))) (.fork (.fork (leaf 4227453) (.fork (leaf 4243837) (leaf 4292989))) (.fork (leaf 4325757) (.fork (leaf 4358525) (leaf 4211071)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4260223) (leaf 4432411)) (.fork (leaf 4465183) (.fork (leaf 4497955) (leaf 4530727)))) (.fork (.fork (leaf 4563499) (.fork (leaf 4424077) (leaf 4440461))) (.fork (leaf 4424081) (.fork (leaf 4456849) (leaf 4489617))))) (.fork (.fork (.fork (leaf 4506001) (.fork (leaf 4538769) (leaf 4424101))) (.fork (leaf 4440485) (.fork (leaf 4407719) (leaf 4424105)))) (.fork (.fork (leaf 4456873) (.fork (leaf 4473257) (leaf 4506025))) (.fork (leaf 4555177) (.fork (leaf 4407723) (leaf 4440493)))))) (.fork (.fork (.fork (.fork (leaf 4407727) (.fork (leaf 4424117) (leaf 4440501))) (.fork (leaf 4407735) (.fork (leaf 4456887) (leaf 4407743)))) (.fork (.fork (leaf 4522433) (.fork (leaf 4424133) (leaf 4440517))) (.fork (leaf 4424137) (.fork (leaf 4456905) (leaf 4473289))))) (.fork (.fork (.fork (leaf 4506057) (.fork (leaf 4538825) (leaf 4407755))) (.fork (leaf 4424141) (.fork (leaf 4440525) (leaf 4407759)))) (.fork (.fork (leaf 4456911) (.fork (leaf 4424149) (leaf 4440533))) (.fork (leaf 4407767) (.fork (leaf 4456919) (leaf 4424153))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4473305) (leaf 4424157)) (.fork (leaf 4440541) (.fork (leaf 4407779) (leaf 4440547)))) (.fork (.fork (leaf 4473315) (.fork (leaf 4407783) (leaf 4424173))) (.fork (leaf 4440557) (.fork (leaf 4424177) (leaf 4456945))))) (.fork (.fork (.fork (leaf 4489713) (.fork (leaf 4506097) (leaf 4555249))) (.fork (leaf 4424181) (.fork (leaf 4440565) (leaf 4407799)))) (.fork (.fork (leaf 4424185) (.fork (leaf 4456953) (leaf 4473337))) (.fork (leaf 4522489) (.fork (leaf 4407803) (leaf 4440571)))))) (.fork (.fork (.fork (.fork (leaf 4489723) (.fork (leaf 4440573) (leaf 4407807))) (.fork (leaf 1204235) (.fork (leaf 11274616843) (leaf 11275427880)))) (.fork (.fork (leaf 1597451) (.fork (leaf 1597579) (leaf 13422911560))) (.fork (leaf 13691347020) (.fork (leaf 14228217940) (leaf 14362435670))))) (.fork (.fork (.fork (leaf 1925259) (.fork (leaf 16107266160) (leaf 1990795))) (.fork (leaf 1204259) (.fork (leaf 1335443) (leaf 11274616851)))) (.fork (.fork (leaf 11275493416) (.fork (leaf 11543928876) (leaf 11678146606))) (.fork (leaf 12215017526) (.fork (leaf 1204283) (leaf 1532051))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1597459) (leaf 1204291)) (.fork (leaf 1597587) (.fork (leaf 13422977096) (leaf 13691412556)))) (.fork (.fork (leaf 14228283476) (.fork (leaf 14362501206) (leaf 1204315))) (.fork (leaf 1794195) (.fork (leaf 1204331) (leaf 1925267))))) (.fork (.fork (.fork (leaf 16107331696) (.fork (leaf 1204339) (leaf 1990803))) (.fork (leaf 16644202616) (.fork (leaf 11274616867) (leaf 11275624488)))) (.fork (.fork (leaf 1532067) (.fork (leaf 1597475) (leaf 13691543628))) (.fork (leaf 14228414548) (.fork (leaf 14362632278) (leaf 1794211)))))) (.fork (.fork (.fork (.fork (leaf 1925283) (leaf 16107462768)) (.fork (leaf 1990819) (.fork (leaf 16644333688) (leaf 94569274638376)))) (.fork (.fork (leaf 11274772520) (.fork (leaf 11274838056) (leaf 109962437656616))) (.fork (leaf 11275034664) (.fork (leaf 11275165736) (leaf 131952670539816))))) (.fork (.fork (.fork (leaf 11275231272) (.fork (leaf 12550783022) (leaf 1597499))) (.fork (leaf 1597627) (.fork (leaf 16107659376) (leaf 13423370312)))) (.fork (.fork (leaf 13691805772) (.fork (leaf 1597531) (leaf 1794243))) (.fork (leaf 1597547) (.fork (leaf 1925315) (leaf 16107724912))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1597555) (leaf 1990851)) (.fork (leaf 116561923440716) (.fork (leaf 13691084876) (leaf 13691150412)))) (.fork (.fork (leaf 136353669906516) (.fork (leaf 136353804124246) (leaf 16107921520))) (.fork (leaf 738238467) (.fork (leaf 1275109379) (leaf 1275125763))))) (.fork (.fork (.fork (leaf 2348900355) (.fork (leaf 4496384003) (leaf 4496449539))) (.fork (leaf 9060786307) (.fork (leaf 13087318147) (leaf 13087334531)))) (.fork (.fork (leaf 13087563907) (.fork (leaf 955748349207967563039883952259) (leaf 1089541))) (.fork (leaf 37934023614467) (.fork (leaf 20342374440963) (leaf 77524764762243)))))) (.fork (.fork (.fork (.fork (leaf 90718904295555) (.fork (leaf 108311090339971) (leaf 81923079708803))) (.fork (leaf 90719172731011) (.fork (leaf 108311358775427) (leaf 90719709601923)))) (.fork (.fork (leaf 108312969388163) (.fork (leaf 117273036364967636236304517) (leaf 1105927))) (.fork (leaf 21442020302851) (.fork (leaf 78624276406403) (leaf 83022322917507))))) (.fork (.fork (.fork (leaf 109410601984131) (.fork (leaf 83022725570691) (leaf 91818818592899))) (.fork (leaf 109411004637315) (.fork (leaf 91819355463811) (leaf 109411541508227)))) (.fork (.fork (leaf 109412615250051) (.fork (leaf 117877573070759544562450567) (leaf 92918464454791))) (.fork (leaf 110510650499207) (.fork (leaf 110512261111943) (leaf 92918464454789)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 110510650499205) (leaf 110512261111941)) (.fork (leaf 118482109776551452418818180) (.fork (leaf 1138699) (leaf 14844279480323)))) (.fork (.fork (leaf 14844413698051) (.fork (leaf 23641312026627) (leaf 41233498071043))) (.fork (leaf 81000833945388945089052676) (.fork (leaf 81000834017446539126980612) (leaf 86321394720901))))) (.fork (.fork (.fork (leaf 95117487743109) (.fork (leaf 112709673787525) (leaf 95118293082253))) (.fork (leaf 112710479126669) (.fork (leaf 112711552835717) (leaf 112711552966797)))) (.fork (.fork (leaf 1171471) (.fork (leaf 25840603750407) (leaf 87420906365063))) (.fork (leaf 96216999387271) (.fork (leaf 113809185431687) (leaf 96217938927759)))))) (.fork (.fork (.fork (.fork (leaf 113810124972175) (leaf 113811198697607)) (.fork (leaf 113811198828687) (.fork (leaf 79724190736521) (leaf 14844816416771)))) (.fork (.fork (leaf 14844950634499) (.fork (leaf 28039358603267) (leaf 45631544647683))) (.fork (leaf 46732801187861) (.fork (leaf 46732801122309) (leaf 117108525670533))))) (.fork (.fork (.fork (leaf 117110136348821) (.fork (leaf 117110136283269) (leaf 122108149311589196837830788))) (.fork (leaf 122109329903209914249134212) (.fork (leaf 122109330011296305306026116) (leaf 1237015)))) (.fork (.fork (leaf 47832447049751) (.fork (leaf 118208171532423) (leaf 118209782210711))) (.fork (leaf 122712686017380005652349062) (.fork (leaf 122713866609000723063652486) (leaf 122713866717087114120544390))))))) (.fork (.fork (.fork (.fork (.fork (leaf 48929945346057) (leaf 48929945329673)) (.fork (leaf 48932092846089) (.fork (leaf 3959660571) (leaf 2080595979)))) (.fork (.fork (leaf 3959676955) (.fork (leaf 3959644179) (leaf 3959644171))) (.fork (leaf 6107127819) (.fork (leaf 6107389979) (leaf 10671595675))))) (.fork (.fork (.fork (leaf 12550643867) (.fork (leaf 14698127515) (leaf 12550660251))) (.fork (leaf 14698143899) (.fork (leaf 1015176725534081272640691126410) (leaf 1286173)))) (.fork (.fork (leaf 15944730714125) (.fork (leaf 33537051025429) (leaf 51129237069837))) (.fork (leaf 51131384569883) (.fork (leaf 88521223397525) (leaf 86322065875085)))))) (.fork (.fork (.fork (.fork (leaf 121506572230805) (.fork (leaf 103914386186381) (leaf 121506572230797))) (.fork (leaf 124527476834463938610626700) (.fork (leaf 1302559) (leaf 88521357615255)))) (.fork (.fork (leaf 87421577519247) (.fork (leaf 105014032031895) (leaf 122606218076311))) (.fork (leaf 105014032031887) (.fork (leaf 122606218076303) (leaf 125132013540254747425161358))))) (.fork (.fork (.fork (leaf 106113677910161) (.fork (leaf 106113677893777) (leaf 1335331))) (.fork (leaf 54428308889603) (.fork (leaf 54428443107331) (leaf 54429248413699)))) (.fork (.fork (leaf 124806046703747) (.fork (leaf 124806583574659) (leaf 55528357437477))) (.fork (leaf 29140078338053) (.fork (leaf 95119098552453) (leaf 99517145063557))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 125905424130181) (leaf 99517413499013)) (.fork (leaf 125905692565637) (.fork (leaf 126945623549545180858433668) (leaf 1368103)))) (.fork (.fork (leaf 56628003282983) (.fork (leaf 56627600613383) (leaf 96218610196615))) (.fork (leaf 100616656707719) (.fork (leaf 127004935774343) (leaf 100617059360903))))) (.fork (.fork (.fork (leaf 127005875364007) (.fork (leaf 127005338427527) (leaf 127550160255335989672951942))) (.fork (leaf 127550160291368085226799238) (.fork (leaf 22542605918217) (leaf 57727112241189)))) (.fork (.fork (leaf 57727112241161) (.fork (leaf 89464347826477860678582308) (leaf 128104984289417))) (.fork (leaf 128152926073696271925018760) (.fork (leaf 1417261) (leaf 90673421238059478307651620)))))) (.fork (.fork (.fork (.fork (leaf 130304812884139) (leaf 130304812884109)) (.fork (leaf 129361999467265690067828876) (.fork (leaf 129363770408741611182047396) (leaf 129363770354696766184784012)))) (.fork (.fork (leaf 91277957880799342247591950) (.fork (leaf 91277957943850287122169870) (leaf 105015105904783))) (.fork (leaf 131404458746027) (.fork (leaf 131403384938639) (leaf 129966536164050399005032590))))) (.fork (.fork (.fork (leaf 129968307114532419996565670) (.fork (leaf 129968307051481475121987726) (leaf 129968307114532419996532878))) (.fork (leaf 106114751783081) (.fork (leaf 106114751783057) (leaf 132504104607919)))) (.fork (.fork (leaf 106114751766673) (.fork (leaf 131177380490087439629828242) (leaf 131177380490088539141456018))) (.fork (leaf 1482805) (.fork (leaf 33538661834773) (leaf 64325524299813))))))) (.fork (.fork (.fork (.fork (.fork (leaf 134702322573477) (leaf 134702859460773)) (.fork (leaf 131781917195880447467733156) (.fork (leaf 1499191) (leaf 30239992635415)))) (.fork (.fork (leaf 34638307581975) (.fork (leaf 93696104730989123407855638) (leaf 105015642841255))) (.fork (leaf 135801968418983) (.fork (leaf 135802505322663) (leaf 135801968320663))))) (.fork (.fork (.fork (leaf 132386453901671256282251430) (.fork (leaf 132386453874649108426571926) (leaf 132386453901671256282153110))) (.fork (leaf 35737953558569) (.fork (leaf 35737953542185) (leaf 66524816023605)))) (.fork (.fork (leaf 132990990575935767857922200) (.fork (leaf 1531963) (leaf 67624059232283))) (.fork (leaf 67624193450011) (.fork (leaf 67623924949019) (leaf 67623924883483)))))) (.fork (.fork (.fork (.fork (leaf 138001394393243) (.fork (leaf 138001260109979) (leaf 1548349))) (.fork (leaf 106115557138605) (.fork (leaf 106115557138589) (leaf 106115557073053)))) (.fork (.fork (leaf 139101174472861) (.fork (leaf 134200063987519584241811612) (leaf 69823350956087))) (.fork (leaf 96114251522628260181950494) (.fork (leaf 106115691372703) (leaf 140200686117047))))) (.fork (.fork (.fork (leaf 106115691307167) (.fork (leaf 140200686117039) (leaf 140200686117023))) (.fork (leaf 4362592289) (.fork (leaf 17248559281) (leaf 54430456635395)))) (.fork (.fork (leaf 124808194449539) (.fork (leaf 124808731320451) (leaf 1613893))) (.fork (leaf 55531042021381) (.fork (leaf 117111478853765) (leaf 125907571875973)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 117111747289221) (leaf 136617030250594996665729156)) (.fork (leaf 98531217821732469624815622) (.fork (leaf 113812943986823) (leaf 118210990497927)))) (.fork (.fork (leaf 127007083520135) (.fork (leaf 127008023109831) (leaf 127007486173319))) (.fork (leaf 137221566992414602499211398) (.fork (leaf 119310502125765) (leaf 128106595147973))))) (.fork (.fork (.fork (leaf 128106595147913) (.fork (leaf 128106595131529) (leaf 59928820162573))) (.fork (leaf 130306960629963) (.fork (leaf 130306960629901) (leaf 139034586759936223286427788)))) (.fork (.fork (leaf 139035177109791426989293708) (.fork (leaf 100949364581849158054887438) (leaf 100949364644899552838074382))) (.fork (leaf 122609439695047) (.fork (leaf 131405532717255) (leaf 131406606491851)))))) (.fork (.fork (.fork (.fork (leaf 131405532717199) (.fork (leaf 131406606491847) (leaf 131406606491791))) (.fork (leaf 139639713815582235803861134) (.fork (leaf 139639713815582235803828366) (leaf 140848787191137255437123730)))) (.fork (.fork (leaf 140848787191138354948751506) (.fork (leaf 51132995624981) (leaf 64327672045589))) (.fork (leaf 121510330785941) (.fork (leaf 134704470319301) (leaf 121510599237781))))) (.fork (.fork (.fork (leaf 119311307415701) (.fork (leaf 141453323896930263275028676) (leaf 141453323896930263274913940))) (.fork (leaf 135804250415303) (.fork (leaf 119311441649815) (leaf 135804116164807)))) (.fork (.fork (leaf 142057860602721072089546950) (.fork (leaf 142057860602721072089448598) (leaf 53332287348821))) (.fork (leaf 66526963769431) (.fork (leaf 136903762043093) (leaf 142661511833270045606740120))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1794139) (leaf 138003542139035)) (.fork (leaf 138003676356763) (.fork (leaf 138003407855771) (leaf 138003407790235)))) (.fork (.fork (leaf 121510330736797) (.fork (leaf 139103053717661) (leaf 139103053652125))) (.fork (leaf 122609976598687) (.fork (leaf 140202699579551) (leaf 140202699514015))))) (.fork (.fork (.fork (leaf 144476007398866557538582686) (.fork (leaf 70925010329689) (leaf 70925010329681))) (.fork (leaf 70925010313305) (.fork (leaf 70925010313297) (leaf 106390194929471084095537232)))) (.fork (.fork (leaf 6913040483) (.fork (leaf 7181475939) (leaf 7718346851))) (.fork (leaf 6778806339) (.fork (leaf 6778806307) (leaf 7181492323)))))) (.fork (.fork (.fork (.fork (leaf 7718363235) (.fork (leaf 6913024067) (leaf 7181459491))) (.fork (leaf 7718330435) (.fork (leaf 7718330403) (leaf 6644326435)))) (.fork (.fork (leaf 15772459235) (.fork (leaf 16309330147) (leaf 15369789635))) (.fork (leaf 15772475619) (.fork (leaf 16309346531) (leaf 15504007363))))) (.fork (.fork (.fork (leaf 16309379299) (.fork (leaf 15772442819) (leaf 15772442787))) (.fork (leaf 16309313731) (.fork (leaf 16309313699) (leaf 64328209031205)))) (.fork (.fork (leaf 130307766132963) (.fork (leaf 128108474425541) (leaf 128108474425509))) (.fork (leaf 134705544192165) (.fork (leaf 146289027247455171178430628) (leaf 61029808365607)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 135805324288227) (leaf 128108608643239)) (.fork (leaf 1908841) (.fork (leaf 136904835915977) (leaf 128108608430249)))) (.fork (.fork (leaf 136904835899593) (.fork (leaf 128108474212521) (leaf 147498100627510491568734376))) (.fork (leaf 1925227) (.fork (leaf 67627280851043) (leaf 67627415068771))))) (.fork (.fork (.fork (leaf 67627146567723) (.fork (leaf 138004481728715) (leaf 138004481728683))) (.fork (leaf 1941613) (.fork (leaf 110016824881924623630630988) (leaf 1957999)))) (.fork (.fork (leaf 69826438291535) (.fork (leaf 69826438291503) (leaf 110621361578709332567834702))) (.fork (leaf 140203907735727) (.fork (leaf 140203773452495) (leaf 141303419363565)))))) (.fork (.fork (.fork (.fork (leaf 141303419363561) (leaf 141303419347177)) (.fork (leaf 149916247450678124873580720) (.fork (leaf 1990771) (leaf 67627683438643)))) (.fork (.fork (leaf 138005152948451) (.fork (leaf 138005287166179) (leaf 138005018599635))) (.fork (leaf 138005018599603) (.fork (leaf 64328208916533) (leaf 112434676557187077582389332))))) (.fork (.fork (.fork (leaf 139104933028021) (.fork (leaf 136905641074869) (leaf 134705544077493))) (.fork (leaf 151125025727869210456785076) (.fork (leaf 113039213253971786519593046) (leaf 113039213249465437307715638)))) (.fork (.fork (leaf 140204444672183) (.fork (leaf 136905775308983) (leaf 140204310323383))) (.fork (leaf 151729562424653919393988790) (.fork (leaf 151729562420147570182111414) (leaf 136905641238713))))))) (.fork (.fork (.fork (.fork (.fork (leaf 152334099125940578825339096) (leaf 152334099125940578825207992)) (.fork (leaf 152333840858011647692439736) (.fork (leaf 8389615675) (leaf 8523833403)))) (.fork (.fork (leaf 8255332459) (.fork (leaf 8255332443) (leaf 8255332411))) (.fork (leaf 17114833147) (.fork (leaf 16980599027) (leaf 16980599019))))) (.fork (.fork (.fork (leaf 16980599003) (.fork (leaf 16980598971) (leaf 17114816755))) (.fork (leaf 17114816747) (.fork (leaf 17114816731) (leaf 17114816699)))) (.fork (.fork (leaf 16846315755) (.fork (leaf 16846315739) (leaf 16846315707))) (.fork (leaf 16846250203) (.fork (leaf 16846250171) (leaf 16846119099)))))) (.fork (.fork (.fork (.fork (leaf 68727732084797) (.fork (leaf 139105067245757) (leaf 139105067180221))) (.fork (leaf 69827243728959) (.fork (leaf 69827243663455) (leaf 141304358985975)))) (.fork (.fork (leaf 140204578889919) (.fork (leaf 140204578824415) (leaf 140204578824383))) (.fork (leaf 2105473) (.fork (leaf 141304358969537) (leaf 141304224751809))))) (.fork (.fork (.fork (leaf 4309251) (.fork (leaf 4227341) (leaf 4325659))) (.fork (leaf 4260137) (.fork (leaf 4292907) (leaf 4309291)))) (.fork (.fork (leaf 4227373) (.fork (leaf 4292909) (leaf 4260143))) (.fork (leaf 4292911) (.fork (leaf 4325683) (leaf 4358451)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4211007) (leaf 4292927)) (.fork (leaf 4325697) (.fork (leaf 4292939) (leaf 4309323)))) (.fork (.fork (leaf 4325715) (.fork (leaf 4342099) (leaf 4243805))) (.fork (leaf 4292957) (.fork (leaf 4292959) (leaf 4243811))))) (.fork (.fork (.fork (leaf 4309347) (.fork (leaf 4260207) (leaf 4227445))) (.fork (leaf 4243829) (.fork (leaf 4260215) (leaf 4325755)))) (.fork (.fork (leaf 4407683) (.fork (leaf 4440451) (leaf 4473219))) (.fork (leaf 4505987) (.fork (leaf 4538755) (leaf 4440453)))))) (.fork (.fork (.fork (.fork (leaf 4407687) (.fork (leaf 4424073) (leaf 4473225))) (.fork (leaf 4424085) (.fork (leaf 4440469) (leaf 4407703)))) (.fork (.fork (leaf 4456855) (.fork (leaf 4407707) (leaf 4440475))) (.fork (leaf 4489627) (.fork (leaf 4522395) (leaf 4538779))))) (.fork (.fork (.fork (leaf 4440477) (.fork (leaf 4407711) (leaf 4456863))) (.fork (leaf 4522399) (.fork (leaf 4473253) (leaf 4456871)))) (.fork (.fork (leaf 4440491) (.fork (leaf 4489643) (leaf 4506027))) (.fork (leaf 4424109) (.fork (leaf 4555181) (leaf 4456879))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4555183) (leaf 4407731)) (.fork (leaf 4522419) (.fork (leaf 4473273) (leaf 4440509)))) (.fork (.fork (leaf 4456895) (.fork (leaf 4424129) (leaf 4489665))) (.fork (leaf 4407751) (.fork (leaf 4440523) (leaf 4489675))))) (.fork (.fork (.fork (leaf 4506059) (.fork (leaf 4489677) (leaf 4538829))) (.fork (leaf 4506063) (.fork (leaf 4538831) (leaf 4407763)))) (.fork (.fork (leaf 4522451) (.fork (leaf 4522457) (leaf 4407775))) (.fork (leaf 4506083) (.fork (leaf 4555235) (leaf 4440549)))))) (.fork (.fork (.fork (.fork (leaf 4473319) (.fork (leaf 4424169) (leaf 4473321))) (.fork (leaf 4456951) (.fork (leaf 4522491) (leaf 4555259)))) (.fork (.fork (leaf 4424189) (.fork (leaf 4456959) (leaf 4489727))) (.fork (leaf 1138707) (.fork (leaf 1335307) (leaf 1138723))))) (.fork (.fork (.fork (leaf 1335435) (.fork (leaf 11543085067) (leaf 11543863340))) (.fork (leaf 11677319179) (.fork (leaf 11678081070) (leaf 12214951990)))) (.fork (.fork (leaf 483339) (.fork (leaf 1531915) (leaf 1138747))) (.fork (leaf 1532043) (.fork (leaf 548875) (leaf 1138755))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 13422362635) (leaf 13690830859)) (.fork (leaf 14227767307) (.fork (leaf 1794059) (leaf 1138779)))) (.fork (.fork (leaf 1794187) (.fork (leaf 876555) (leaf 1925131))) (.fork (leaf 1138795) (.fork (leaf 16107044875) (leaf 942091))))) (.fork (.fork (.fork (leaf 1990667) (.fork (leaf 1138803) (leaf 16643981323))) (.fork (leaf 16644137080) (.fork (leaf 1335315) (leaf 11543085075)))) (.fork (.fork (leaf 11677319187) (.fork (leaf 12214255635) (leaf 483347))) (.fork (leaf 1531923) (.fork (leaf 548883) (leaf 13422362643)))))) (.fork (.fork (.fork (.fork (leaf 14227767315) (leaf 14362001427)) (.fork (leaf 1794067) (.fork (leaf 876563) (leaf 1925139)))) (.fork (.fork (leaf 16107044883) (.fork (leaf 942099) (leaf 1990675))) (.fork (leaf 16643981331) (.fork (leaf 11544059948) (leaf 11678277678))))) (.fork (.fork (.fork (leaf 12215148598) (.fork (leaf 483363) (leaf 1531939))) (.fork (leaf 1335355) (.fork (leaf 1335363) (leaf 13422362659)))) (.fork (.fork (leaf 13423108168) (.fork (leaf 14227767331) (leaf 14362001443))) (.fork (leaf 1794083) (.fork (leaf 1335387) (leaf 876579))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1925155) (leaf 1335403)) (.fork (leaf 16107044899) (.fork (leaf 942115) (leaf 1990691)))) (.fork (.fork (leaf 1335411) (.fork (leaf 16643981347) (leaf 100066832859176))) (.fork (leaf 12550733864) (.fork (leaf 13087604776) (leaf 112161460944936))))) (.fork (.fork (.fork (leaf 116559507521576) (.fork (leaf 117659019165736) (leaf 14698217512))) (.fork (leaf 15771959336) (.fork (leaf 16308830248) (leaf 136350717116456)))) (.fork (.fork (leaf 11543207980) (.fork (leaf 12550766636) (leaf 11543273516))) (.fork (leaf 13087637548) (.fork (leaf 109962706092076) (leaf 112161729380396)))))) (.fork (.fork (.fork (.fork (leaf 117659287601196) (.fork (leaf 14698250284) (leaf 11543601196))) (.fork (leaf 15771992108) (.fork (leaf 131952938975276) (leaf 11543666732)))) (.fork (.fork (leaf 16308863020) (.fork (leaf 136350985551916) (leaf 11677425710))) (.fork (leaf 11677491246) (.fork (leaf 13087653934) (leaf 109962840309806))))) (.fork (.fork (.fork (leaf 112161863598126) (.fork (leaf 117659421818926) (leaf 14698266670))) (.fork (leaf 11677818926) (.fork (leaf 15772008494) (leaf 131953073193006)))) (.fork (.fork (leaf 16308879406) (.fork (leaf 136351119769646) (leaf 12214296630))) (.fork (leaf 12550848566) (.fork (leaf 12214362166) (leaf 13087719478)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 109963377180726) (leaf 116560447045686)) (.fork (leaf 117659958689846) (.fork (leaf 14698332214) (leaf 12214689846)))) (.fork (.fork (leaf 131953610063926) (.fork (leaf 12214755382) (leaf 16308944950))) (.fork (leaf 136351656640566) (.fork (leaf 548923) (leaf 1531971))))) (.fork (.fork (.fork (leaf 13422362683) (.fork (leaf 13423304776) (leaf 13690830907))) (.fork (leaf 13691740236) (.fork (leaf 14227767355) (leaf 14228611156)))) (.fork (.fork (leaf 14362001467) (.fork (leaf 14362828886) (leaf 1794107))) (.fork (leaf 1531995) (.fork (leaf 876603) (leaf 1925179)))))) (.fork (.fork (.fork (.fork (leaf 1532011) (.fork (leaf 1925307) (leaf 16107044923))) (.fork (leaf 942139) (.fork (leaf 1990715) (leaf 1532019)))) (.fork (.fork (leaf 1990843) (.fork (leaf 16643981371) (leaf 16644530296))) (.fork (leaf 13422362691) (.fork (leaf 14228676692) (leaf 14362894422))))) (.fork (.fork (.fork (leaf 1794115) (.fork (leaf 876611) (leaf 1925187))) (.fork (leaf 16107044931) (.fork (leaf 942147) (leaf 1990723)))) (.fork (.fork (leaf 16643981379) (.fork (leaf 16644595832) (leaf 112163608428616))) (.fork (leaf 116561655005256) (.fork (leaf 117661166649416) (leaf 13422518344))))))) (.fork (.fork (.fork (.fork (.fork (leaf 14698479688) (leaf 13422649416)) (.fork (leaf 15772221512) (.fork (leaf 13422714952) (leaf 16309092424)))) (.fork (.fork (leaf 136352864600136) (.fork (leaf 13690953804) (leaf 14698512460))) (.fork (leaf 15772254284) (.fork (leaf 131955086458956) (leaf 16309125196))))) (.fork (.fork (.fork (leaf 117661971955796) (.fork (leaf 14227824724) (leaf 14698578004))) (.fork (leaf 14227955796) (.fork (leaf 15772319828) (leaf 131955623329876)))) (.fork (.fork (leaf 14228021332) (.fork (leaf 16309190740) (leaf 14698594390))) (.fork (leaf 15772336214) (.fork (leaf 131955757547606) (leaf 14362239062)))))) (.fork (.fork (.fork (.fork (leaf 16309207126) (.fork (leaf 1925211) (leaf 1794155))) (.fork (leaf 1925339) (.fork (leaf 16107044955) (leaf 1990747)))) (.fork (.fork (leaf 1794163) (.fork (leaf 1990875) (leaf 16643981403))) (.fork (leaf 16644792440) (.fork (leaf 16107044971) (leaf 16108052592))))) (.fork (.fork (.fork (leaf 1990763) (.fork (leaf 1925235) (leaf 16643981419))) (.fork (leaf 16644923512) (.fork (leaf 16107069552) (leaf 16309420144)))) (.fork (.fork (leaf 136355548954736) (.fork (leaf 16643981427) (leaf 16644989048))) (.fork (leaf 192) (.fork (leaf 64) (leaf 96))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem bankLink {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (neg 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) bank :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 39 1 [38, 35, 7] (by decide))), (sz.lift (by decide) (m.upC 39 1 [38, 55, 7] (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 55 0 (by decide))), ⟨extraU0, (sz.lift (by decide) (m.pinC 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pinC 0 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 2] (by decide))), (sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [1, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 8] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 16] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [4, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [4, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [8, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [8, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 5] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 33] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide))), ⟨(sz.lift (by decide) (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 6] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 10] (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide))), ⟨(sz.lift (by decide) (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 3 (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 11, 19] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [7, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 20] (by decide))), (sz.lift (by decide) (m.upC 4 1 [0, 12, 36] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 5 (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [1, 13, 21] (by decide))), (sz.lift (by decide) (m.upC 5 0 [1, 13, 37] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [13, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))), (sz.lift (by decide) (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 5 1 [7, 21, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [2, 14, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [14, 22, 38] (by decide))), (sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [7, 22, 38] (by decide))), (sz.lift (by decide) (m.upC 7 1 [6, 5, 15] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.sepC 8 (by decide))), (sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 24] (by decide))), (sz.lift (by decide) (m.upC 8 1 [12, 0, 40] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 25] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 41] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 25, 41] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 9 0 [13, 1, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 2] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 26] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 2, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 0 [11, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [14, 2, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 11 0 [10, 9, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 11 0 [10, 9, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pinC 12 0 (by decide))), ⟨(sz.lift (by decide) (m.pinC 12 1 (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [13, 8] (by decide))), (sz.lift (by decide) (m.upC 12 1 [8, 4] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [8, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [4, 28] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 12 1 [4, 44] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 29, 45] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 46] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 6, 30] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 30, 46] (by decide))), (sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 14 1 [12, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 0 [14, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 0 [13, 31, 47] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 15 0 [11, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 17 (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 25] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 21, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 1, 49] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 17 0 [21, 25, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [21, 1, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 25, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 26, 50] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 18 0 [22, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 26, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))), ⟨(sz.lift (by decide) (m.sepC 19 (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.upC 19 1 [18, 17, 27] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))), ⟨(sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 21 0 [29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 1 [17, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.sepC 22 (by decide))), (sz.lift (by decide) (m.upC 22 0 [20, 18, 30] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 22 0 [30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.sepC 23 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 23 0 [22, 21, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 0 [22, 19, 31] (by decide))), (sz.lift (by decide) (m.upC 23 0 [21, 19, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 23 1 [21, 31, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [19, 31, 7] (by decide))), (sz.lift (by decide) (m.upC 23 1 [19, 31, 55] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 23 1 [31, 7, 55] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.upC 25 0 [24, 29, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 25 0 [24, 17, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 0 [29, 17, 9] (by decide))), (sz.lift (by decide) (m.upC 25 0 [29, 9, 57] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 25 0 [17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [27, 18, 58] (by decide))), (sz.lift (by decide) (m.upC 26 0 [24, 30, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 26 0 [24, 30, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [24, 10, 58] (by decide))), (sz.lift (by decide) (m.upC 26 0 [18, 10, 58] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.sepC 27 (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 31, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 11] (by decide))), (sz.lift (by decide) (m.upC 27 0 [31, 19, 59] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 27 0 [31, 11, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 31, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [31, 19, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 1 [20, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 21] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 21, 13] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 61] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 13, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide))), (sz.lift (by decide) (m.sepC 30 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 14, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [30, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [29, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [29, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [27, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [23, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [15, 63] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [30, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 23] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [29, 27] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 23] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [29, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [27, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))), ⟨(sz.lift (by decide) (m.sepC 32 (by decide))), (sz.lift (by decide) (m.upC 32 0 [40, 48, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 33 0 [37, 41, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 37, 41] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 41, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.sepC 34 (by decide))), (sz.lift (by decide) (m.upC 34 0 [38, 42, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 42] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 38, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 1 [34, 33, 3] (by decide))), (sz.lift (by decide) (m.upC 35 1 [34, 43, 3] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 35 1 [43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))), ⟨(sz.lift (by decide) (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 37 (by decide))), ⟨(sz.lift (by decide) (m.upC 37 0 [39, 33, 53] (by decide))), (sz.lift (by decide) (m.upC 37 0 [39, 33, 5] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.upC 37 1 [36, 33, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 37 1 [36, 33, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 1 [36, 33, 5] (by decide))), (sz.lift (by decide) (m.upC 37 1 [33, 45, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 37 1 [33, 45, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 1 [33, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.sepC 38 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 38 0 [39, 34, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 0 [39, 54, 6] (by decide))), (sz.lift (by decide) (m.upC 38 0 [36, 34, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 38 0 [36, 46, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 1 [36, 34, 6] (by decide))), (sz.lift (by decide) (m.upC 38 1 [36, 46, 6] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 38 1 [34, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 0 [38, 37, 47] (by decide))), (sz.lift (by decide) (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))), ⟨(sz.lift (by decide) (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))), (sz.lift (by decide) (m.sepC 41 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 41 0 [40, 45, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 0 [40, 45, 57] (by decide))), (sz.lift (by decide) (m.upC 41 0 [40, 33, 9] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 41 0 [40, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 0 [43, 33, 57] (by decide))), (sz.lift (by decide) (m.upC 41 0 [43, 33, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 41 0 [43, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.sepC 42 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 42 0 [43, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 0 [40, 46, 58] (by decide))), (sz.lift (by decide) (m.upC 42 0 [40, 46, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 42 0 [46, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 0 [34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 1 [43, 46, 58] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.sepC 43 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 0 [42, 47, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [41, 47, 11] (by decide))), (sz.lift (by decide) (m.upC 43 0 [47, 59, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [42, 41, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 35, 59] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 35, 59] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.sepC 45 (by decide))), (sz.lift (by decide) (m.upC 45 0 [47, 41, 37] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 45 0 [47, 41, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 0 [47, 41, 13] (by decide))), (sz.lift (by decide) (m.upC 45 0 [47, 37, 61] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 45 0 [47, 37, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 0 [47, 61, 13] (by decide))), (sz.lift (by decide) (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 45 1 [41, 37, 61] (by decide))), ⟨(sz.lift (by decide) (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))), (sz.lift (by decide) (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.sepC 46 (by decide))), (sz.lift (by decide) (m.upC 46 0 [47, 42, 38] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 46 0 [47, 42, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 0 [47, 42, 14] (by decide))), (sz.lift (by decide) (m.upC 46 0 [47, 38, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 46 0 [47, 38, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 0 [47, 62, 14] (by decide))), (sz.lift (by decide) (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 46 1 [42, 38, 62] (by decide))), ⟨(sz.lift (by decide) (m.sepC 47 (by decide))), (sz.lift (by decide) (m.upC 47 0 [46, 45, 39] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 47 0 [46, 45, 63] (by decide))), (sz.lift (by decide) (m.upC 47 0 [46, 43, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 47 0 [43, 39, 63] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pinC 48 0 (by decide))), ⟨(sz.lift (by decide) (m.pinC 48 1 (by decide))), (sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [32, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))), ⟨(sz.lift (by decide) (m.sepC 49 (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 33] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 33] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 57, 33] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide))), (sz.lift (by decide) (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 33] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 33, 17] (by decide))), (sz.lift (by decide) (m.sepC 50 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 58] (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 34] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 58] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 58, 34] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide))), (sz.lift (by decide) (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 58] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 54, 34] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 34] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 34, 18] (by decide))), (sz.lift (by decide) (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [50, 59, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [49, 59, 19] (by decide))), (sz.lift (by decide) (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))), (sz.lift (by decide) (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [50, 55, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [50, 55, 35] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 55, 19] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 51 1 [49, 55, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [49, 55, 35] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 55, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [55, 59, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [55, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [55, 35, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 1 [59, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 1 [53, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 53 0 [49, 61, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [49, 37, 21] (by decide))), (sz.lift (by decide) (m.upC 53 0 [61, 37, 21] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [55, 49, 61] (by decide))), (sz.lift (by decide) (m.upC 53 1 [55, 49, 37] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 53 1 [55, 49, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [55, 61, 37] (by decide))), (sz.lift (by decide) (m.upC 53 1 [55, 61, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 53 1 [55, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))), (sz.lift (by decide) (m.upC 54 0 [50, 38, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 54 0 [62, 38, 22] (by decide))), ⟨(sz.lift (by decide) (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))), (sz.lift (by decide) (m.upC 54 1 [55, 50, 62] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 54 1 [55, 50, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 1 [55, 50, 22] (by decide))), (sz.lift (by decide) (m.upC 54 1 [55, 62, 38] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 54 1 [55, 38, 22] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))), (sz.lift (by decide) (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 0 [60, 48, 40] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 57 (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 61, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 25] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 49, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 0 [59, 49, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 0 [61, 49, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [61, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 41] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [61, 49, 41] (by decide))), (sz.lift (by decide) (m.upC 57 1 [61, 41, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 58 (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 50] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 62, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 50, 42] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 50, 26] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 58 0 [59, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [62, 50, 42] (by decide))), (sz.lift (by decide) (m.upC 58 0 [62, 42, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 42] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 50, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [62, 50, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))), (sz.lift (by decide) (m.sepC 59 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 59 0 [58, 57, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.pinC 60 0 (by decide))), (sz.lift (by decide) (m.pinC 60 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [61, 62] (by decide))), ⟨(sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide))), (sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 61 (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 57, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 45] (by decide))), ⟨(sz.lift (by decide) (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 57, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 53, 45] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 45, 29] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))), ⟨(sz.lift (by decide) (m.sepC 62 (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 54] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 46, 30] (by decide))), (sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 46, 30] (by decide))), (sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 63 0 [62, 47, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 0 [61, 47, 31] (by decide))), (sz.lift (by decide) (m.upC 63 0 [59, 47, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 63 1 [62, 55, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [61, 55, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [59, 55, 31] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 0 0 0 (by decide))), ⟨(sz.lift (by decide) (m.conC 0 (by decide))), (sz.lift (by decide) (m.bitC 0 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.conC 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 2 (by decide))), (sz.lift (by decide) (m.conC 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 4 (by decide))), (sz.lift (by decide) (m.conC 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 1 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 2 0 0 (by decide))), (sz.lift (by decide) (m.bitC 3 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 3 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 3 0 3 (by decide))), (sz.lift (by decide) (m.bitC 5 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 6 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 6 0 1 (by decide))), (sz.lift (by decide) (m.bitC 10 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 11 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 1 (by decide))), (sz.lift (by decide) (m.bitC 11 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 11 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 4 (by decide))), (sz.lift (by decide) (m.bitC 12 0 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 12 0 1 (by decide))), (sz.lift (by decide) (m.bitC 12 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 0 0 (by decide))), (sz.lift (by decide) (m.bitC 13 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 13 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 0 3 (by decide))), (sz.lift (by decide) (m.bitC 13 0 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 14 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 0 1 (by decide))), (sz.lift (by decide) (m.bitC 14 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 18 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 0 (by decide))), (sz.lift (by decide) (m.bitC 19 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 19 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 0 0 (by decide))), (sz.lift (by decide) (m.bitC 21 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 21 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 0 4 (by decide))), (sz.lift (by decide) (m.bitC 22 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 24 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 0 2 (by decide))), (sz.lift (by decide) (m.bitC 25 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 25 0 1 (by decide))), (sz.lift (by decide) (m.bitC 25 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 25 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 0 0 (by decide))), (sz.lift (by decide) (m.bitC 26 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 31 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 1 (by decide))), (sz.lift (by decide) (m.bitC 31 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 31 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 0 0 (by decide))), (sz.lift (by decide) (m.bitC 33 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 33 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 34 0 0 (by decide))), (sz.lift (by decide) (m.bitC 34 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 36 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 0 0 (by decide))), (sz.lift (by decide) (m.bitC 37 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 37 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 0 4 (by decide))), (sz.lift (by decide) (m.bitC 38 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 38 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 39 0 0 (by decide))), (sz.lift (by decide) (m.bitC 39 0 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 39 0 2 (by decide))), (sz.lift (by decide) (m.bitC 39 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 40 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 0 2 (by decide))), (sz.lift (by decide) (m.bitC 41 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 41 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 0 2 (by decide))), (sz.lift (by decide) (m.bitC 41 0 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 42 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 0 1 (by decide))), (sz.lift (by decide) (m.bitC 42 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 45 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 46 0 0 (by decide))), (sz.lift (by decide) (m.bitC 46 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 47 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 0 1 (by decide))), (sz.lift (by decide) (m.bitC 47 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 47 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 0 4 (by decide))), (sz.lift (by decide) (m.bitC 48 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 4 (by decide))), (sz.lift (by decide) (m.bitC 49 0 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 50 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 51 0 0 (by decide))), (sz.lift (by decide) (m.bitC 51 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 51 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 51 0 3 (by decide))), (sz.lift (by decide) (m.bitC 53 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 53 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 54 0 0 (by decide))), (sz.lift (by decide) (m.bitC 58 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 59 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 1 (by decide))), (sz.lift (by decide) (m.bitC 59 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 59 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 4 (by decide))), (sz.lift (by decide) (m.bitC 60 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 60 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 2 (by decide))), (sz.lift (by decide) (m.bitC 60 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 61 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 0 1 (by decide))), (sz.lift (by decide) (m.bitC 61 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 61 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 0 4 (by decide))), (sz.lift (by decide) (m.bitC 62 0 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 62 0 1 (by decide))), (sz.lift (by decide) (m.conC 6 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 7 (by decide))), ⟨(sz.lift (by decide) (m.conC 8 (by decide))), (sz.lift (by decide) (m.conC 9 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 10 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 1 0 (by decide))), (sz.lift (by decide) (m.bitC 5 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 7 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 1 1 (by decide))), (sz.lift (by decide) (m.bitC 7 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 7 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 1 4 (by decide))), (sz.lift (by decide) (m.bitC 17 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 17 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 1 0 (by decide))), (sz.lift (by decide) (m.bitC 19 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 19 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 2 (by decide))), (sz.lift (by decide) (m.bitC 19 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 19 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 1 0 (by decide))), (sz.lift (by decide) (m.bitC 21 1 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 22 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 1 0 (by decide))), (sz.lift (by decide) (m.bitC 25 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 26 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 1 1 (by decide))), (sz.lift (by decide) (m.bitC 30 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 31 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 1 0 (by decide))), (sz.lift (by decide) (m.bitC 33 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 35 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 1 (by decide))), (sz.lift (by decide) (m.bitC 35 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 35 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 4 (by decide))), (sz.lift (by decide) (m.bitC 36 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 37 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 1 1 (by decide))), (sz.lift (by decide) (m.bitC 38 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 38 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 1 0 (by decide))), (sz.lift (by decide) (m.bitC 41 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 42 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 1 1 (by decide))), (sz.lift (by decide) (m.bitC 43 1 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 43 1 2 (by decide))), (sz.lift (by decide) (m.bitC 45 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 45 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 0 (by decide))), (sz.lift (by decide) (m.bitC 48 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 50 1 0 (by decide))), (sz.lift (by decide) (m.bitC 53 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 53 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 1 0 (by decide))), (sz.lift (by decide) (m.bitC 55 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 55 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 1 3 (by decide))), (sz.lift (by decide) (m.bitC 55 1 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 57 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 1 1 (by decide))), (sz.lift (by decide) (m.bitC 58 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 59 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 1 (by decide))), (sz.lift (by decide) (m.bitC 59 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 59 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 0 (by decide))), (sz.lift (by decide) (m.bitC 60 1 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 60 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 1 1 (by decide))), (sz.lift (by decide) (m.bitC 62 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 8 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 19 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 19 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 41 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 42 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 16 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 19 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 19 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 21 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 22 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 28 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 44 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 52 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 19 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 19 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 37 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 44 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 55 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 21 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 19 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 55 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 19 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 32 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 55 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 32 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 41 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 55 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 8] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 8] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [16, 32] (by decide))), ⟨(sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))), (sz.lift (by decide) (m.sepC 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 3, 5] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 17, 33] (by decide))), ⟨(sz.lift (by decide) (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))), (sz.lift (by decide) (m.sepC 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 6] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 10] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 10] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 18, 34] (by decide))), ⟨(sz.lift (by decide) (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 7, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [2, 7, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [2, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 7, 19] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 3 1 [1, 7, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 19, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.sepC 4 (by decide))), (sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide))), (sz.lift (by decide) (m.upC 4 0 [0, 12, 36] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))), ⟨(sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 1, 13] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 13, 21] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [7, 13, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [1, 21, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [13, 21, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 6 (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [2, 14, 22] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 2, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 14, 22] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 6 1 [7, 14, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [2, 22, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 1 [14, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 7 1 [6, 5, 3] (by decide))), (sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 24] (by decide))), (sz.lift (by decide) (m.upC 8 0 [12, 0, 40] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [13, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [1, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [13, 1, 41] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 9 1 [13, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [1, 25, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))), ⟨(sz.lift (by decide) (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))), (sz.lift (by decide) (m.sepC 10 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 0 [14, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [14, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [14, 26, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 11 0 [10, 3, 43] (by decide))), (sz.lift (by decide) (m.upC 11 0 [9, 3, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 11 0 [3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [13, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 4] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [14, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [4, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [28, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 12 1 [13, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [13, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [14, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [14, 44] (by decide))), ⟨(sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide))), (sz.lift (by decide) (m.sepC 13 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 29] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 5, 45] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 29, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 15, 9] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 5, 29] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 5, 45] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))), ⟨(sz.lift (by decide) (m.sepC 14 (by decide))), (sz.lift (by decide) (m.upC 14 1 [15, 12, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 30] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 46] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [12, 6, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 6, 46] (by decide))), (sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 15 1 [14, 7, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [13, 7, 31] (by decide))), (sz.lift (by decide) (m.sepC 16 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [24, 0, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 21, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [21, 25, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 1] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 25, 1] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 17 1 [19, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [21, 25, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [21, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))), (sz.lift (by decide) (m.sepC 18 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 22, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [19, 26, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [22, 26, 2] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 18 1 [22, 26, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [22, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 19 0 [18, 17, 3] (by decide))), (sz.lift (by decide) (m.upC 19 0 [18, 17, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 19 0 [18, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))), (sz.lift (by decide) (m.upC 19 1 [23, 3, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))), ⟨(sz.lift (by decide) (m.sepC 21 (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 21 1 [20, 29, 53] (by decide))), (sz.lift (by decide) (m.upC 21 1 [29, 5, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.upC 22 1 [20, 30, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 22 1 [20, 30, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 1 [18, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 23 1 [22, 19, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [22, 31, 7] (by decide))), (sz.lift (by decide) (m.upC 23 1 [22, 31, 55] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 23 1 [21, 31, 7] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 25 (by decide))), ⟨(sz.lift (by decide) (m.upC 25 0 [24, 29, 9] (by decide))), (sz.lift (by decide) (m.upC 25 0 [29, 17, 57] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 25 1 [24, 17, 57] (by decide))), (sz.lift (by decide) (m.upC 25 1 [29, 17, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))), ⟨(sz.lift (by decide) (m.sepC 26 (by decide))), (sz.lift (by decide) (m.upC 26 0 [24, 18, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 26 0 [30, 18, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))), (sz.lift (by decide) (m.upC 26 1 [24, 30, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 26 1 [24, 18, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 1 [30, 18, 58] (by decide))), (sz.lift (by decide) (m.upC 26 1 [18, 10, 58] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 0 [25, 31, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))), ⟨(sz.lift (by decide) (m.sepC 28 (by decide))), (sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [24, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [20, 12, 60] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 1 [24, 12, 60] (by decide))), (sz.lift (by decide) (m.sepC 29 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 13, 61] (by decide))), ⟨(sz.lift (by decide) (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [30, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide))), (sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 32 1 [36, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 1 [40, 48, 0] (by decide))), (sz.lift (by decide) (m.sepC 33 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [41, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 41, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 49, 1] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 33 1 [37, 41, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 42, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 1 [35, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [38, 42, 50] (by decide))), (sz.lift (by decide) (m.upC 34 1 [38, 50, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 1 [34, 33, 43] (by decide))), (sz.lift (by decide) (m.upC 35 1 [34, 33, 51] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 35 1 [34, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 1 [33, 51, 3] (by decide))), (sz.lift (by decide) (m.upC 37 0 [39, 53, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 37 1 [36, 45, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 1 [45, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 38 1 [36, 34, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 1 [36, 34, 54] (by decide))), (sz.lift (by decide) (m.upC 38 1 [36, 46, 54] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 38 1 [36, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 1 [34, 46, 54] (by decide))), (sz.lift (by decide) (m.upC 38 1 [46, 54, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 0 [40, 45, 9] (by decide))), (sz.lift (by decide) (m.upC 41 0 [45, 57, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 41 1 [40, 45, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 1 [40, 33, 57] (by decide))), (sz.lift (by decide) (m.upC 41 1 [43, 45, 9] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 41 1 [43, 33, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 42 1 [43, 34, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 1 [43, 34, 10] (by decide))), (sz.lift (by decide) (m.upC 42 1 [40, 34, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 41, 47] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [42, 47, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 41, 59] (by decide))), (sz.lift (by decide) (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 44 (by decide))), (sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 1 [40, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [36, 60, 12] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 45 1 [41, 37, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [41, 61, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [37, 61, 13] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 46 1 [42, 38, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [42, 62, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [38, 62, 14] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 47 0 [46, 43, 63] (by decide))), (sz.lift (by decide) (m.upC 47 0 [46, 39, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 47 0 [45, 43, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 47 0 [45, 39, 63] (by decide))), (sz.lift (by decide) (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 52] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 56] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [49, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 52] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [50, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [50, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [52, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [56, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [32, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [49, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 56] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [50, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [50, 56] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 32] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [52, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [52, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [52, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [56, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [56, 16] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 33] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 17] (by decide))), ⟨(sz.lift (by decide) (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 18] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 58] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 51 (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [50, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 35, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 1 [49, 59, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [49, 35, 19] (by decide))), (sz.lift (by decide) (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 52 (by decide))), ⟨(sz.lift (by decide) (m.upC 52 0 [53, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 0 [54, 48, 60] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 52 0 [48, 60, 20] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 36] (by decide))), (sz.lift (by decide) (m.upC 52 1 [48, 60, 20] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 53 (by decide))), ⟨(sz.lift (by decide) (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))), (sz.lift (by decide) (m.sepC 54 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 54 0 [50, 62, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [50, 62, 22] (by decide))), (sz.lift (by decide) (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 54 1 [55, 62, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 1 [50, 62, 38] (by decide))), (sz.lift (by decide) (m.upC 55 1 [54, 53, 63] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 55 1 [54, 51, 63] (by decide))), (sz.lift (by decide) (m.upC 55 1 [53, 51, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))), ⟨(sz.lift (by decide) (m.sepC 56 (by decide))), (sz.lift (by decide) (m.upC 56 0 [60, 48, 24] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 1 [60, 48, 40] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 24] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [49, 41, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [49, 41, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))), (sz.lift (by decide) (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [62, 50, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 59 1 [57, 51, 27] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [61, 28] (by decide))), (sz.lift (by decide) (m.upC 60 0 [62, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 0 [56, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [56, 44] (by decide))), (sz.lift (by decide) (m.upC 60 0 [56, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [61, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [61, 56] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 52] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 60 1 [61, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [61, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [62, 56] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [62, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [62, 44] (by decide))), (sz.lift (by decide) (m.upC 60 1 [62, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 1 [56, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [56, 44] (by decide))), (sz.lift (by decide) (m.upC 60 1 [56, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [52, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [52, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [44, 28] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 29] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 53, 29] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 54, 46] (by decide))), (sz.lift (by decide) (m.upC 62 1 [63, 60, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 54, 46] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 54, 30] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 63 (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [62, 59, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [61, 59, 31] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 0 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 0 0 (by decide))), (sz.lift (by decide) (m.bitC 12 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 19 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 0 2 (by decide))), (sz.lift (by decide) (m.bitC 20 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 21 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 0 2 (by decide))), (sz.lift (by decide) (m.bitC 22 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 22 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 0 3 (by decide))), (sz.lift (by decide) (m.bitC 24 0 4 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 30 0 0 (by decide))), (sz.lift (by decide) (m.bitC 30 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 0 2 (by decide))), (sz.lift (by decide) (m.bitC 36 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 40 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 0 4 (by decide))), (sz.lift (by decide) (m.bitC 45 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 45 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 46 0 2 (by decide))), (sz.lift (by decide) (m.bitC 48 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 48 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 54 0 1 (by decide))), (sz.lift (by decide) (m.bitC 57 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 57 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 58 0 1 (by decide))), (sz.lift (by decide) (m.bitC 60 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 0 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 1 (by decide))), (sz.lift (by decide) (m.bitC 0 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 4 (by decide))), (sz.lift (by decide) (m.bitC 1 1 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 2 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 3 1 0 (by decide))), (sz.lift (by decide) (m.bitC 3 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 9 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 1 1 (by decide))), (sz.lift (by decide) (m.bitC 10 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 10 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 0 (by decide))), (sz.lift (by decide) (m.bitC 12 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 3 (by decide))), (sz.lift (by decide) (m.bitC 12 1 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 13 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 1 0 (by decide))), (sz.lift (by decide) (m.bitC 14 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 14 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 1 2 (by decide))), (sz.lift (by decide) (m.bitC 18 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 20 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 1 2 (by decide))), (sz.lift (by decide) (m.bitC 20 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 21 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 1 4 (by decide))), (sz.lift (by decide) (m.bitC 22 1 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 22 1 4 (by decide))), (sz.lift (by decide) (m.bitC 24 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 24 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 27 1 2 (by decide))), (sz.lift (by decide) (m.bitC 29 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 30 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 0 (by decide))), (sz.lift (by decide) (m.bitC 31 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 34 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 1 1 (by decide))), (sz.lift (by decide) (m.bitC 36 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 36 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 1 2 (by decide))), (sz.lift (by decide) (m.bitC 37 1 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 38 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 1 4 (by decide))), (sz.lift (by decide) (m.bitC 40 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 40 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 43 1 3 (by decide))), (sz.lift (by decide) (m.bitC 46 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 48 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 4 (by decide))), (sz.lift (by decide) (m.bitC 49 1 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 50 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 51 1 0 (by decide))), (sz.lift (by decide) (m.bitC 51 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 58 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 3 (by decide))), (sz.lift (by decide) (m.bitC 60 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 61 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 1 1 (by decide))), (sz.lift (by decide) (m.bitC 62 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 8 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 16 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 21 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 26 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 28 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 32 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 44 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 21 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 28 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 35 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 42 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 21 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 22 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 28 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 42 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 52 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 26 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 37 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 19 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 32 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 37 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 28 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 35 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 55 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 28 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 32 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 41 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 32 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 37 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 41 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 52 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 55 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 41 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 42 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 37 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 44 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 35 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 35 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 56 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 41 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 41 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 41 0 55 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 41 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 42 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 42 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 42 0 56 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 42 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 44 1 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 44 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 44 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 44 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 52 1 55 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 52 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 52 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 52 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 55 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 55 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 55 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 56 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 56 1 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pinC 31 1 (by decide))), ⟨(sz.lift (by decide) (m.pinC 31 0 (by decide))), extraU1⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
end Packed32Bank.Shared0


namespace Packed32Bank.L0Data
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def s0 : Replay.Store :=
  C5SharedInput.rootMap (Replay.get Packed32Bank.Shared0.bank) (C5SharedInput.unpackIndex 32 0x3000100410000003).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def code : Nat :=
  0x3800140008001a

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem check : Replay.Compact.run s0 8 code 3 10 == pos 36 ||| neg 72 ||| neg 103 ||| neg 104 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (pos 36 ||| neg 72 ||| neg 103 ||| neg 104) := by
  have hr := Replay.Compact.run_sound f s0 8 code 3 10 h0
  rw [beq_iff_eq.mp check] at hr
  exact hr

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (neg 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  C5SharedInput.rootMap_claims (Replay.init (Packed32Bank.Shared0.bankLink m sz extraU0 extraU1)) _

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (pos 36 ||| neg 72 ||| neg 103 ||| neg 104)) (b36 : f 36 = false) (b72 : f 72 = true) (b103 : f 103 = true) (b104 : f 104 = true) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [72, 145, 207, 209] := by
    by_contra hno
    have : (pos 36 ||| neg 72 ||| neg 103 ||| neg 104).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 72 : Nat) ||| 2 ^ 145 ||| 2 ^ 207 ||| 2 ^ 209).testBit k = false
      have h72 : (2 ^ 72 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h145 : (2 ^ 145 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h207 : (2 ^ 207 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h209 : (2 ^ 209 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h72, h145, h207, h209]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl
  · rw [show 72/2=36 by decide, show 72%2=0 by decide] at ek; simp [b36] at ek
  · rw [show 145/2=72 by decide, show 145%2=1 by decide] at ek; simp [b72] at ek
  · rw [show 207/2=103 by decide, show 207%2=1 by decide] at ek; simp [b103] at ek
  · rw [show 209/2=104 by decide, show 209%2=1 by decide] at ek; simp [b104] at ek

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
theorem Packed32Bank.L0Proof : Packed32Bank.R1.H1 := by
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
  have b36 : CertH5.Sinz.extAssign p w 36 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (36 : Nat) = CertH5.slot 35 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (35, true, false) (by decide)).mp ⟨i, (coord (q i) 35 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b72 : CertH5.Sinz.extAssign p w 72 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (72 : Nat) = CertH5.slot 7 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (7, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 7 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b103 : CertH5.Sinz.extAssign p w 103 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (103 : Nat) = CertH5.slot 38 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (38, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 38 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b104 : CertH5.Sinz.extAssign p w 104 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (104 : Nat) = CertH5.slot 39 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (39, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 39 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  exact Packed32Bank.L0Data.block (CertH5.Sinz.extAssign p w) result b36 b72 b103 b104


namespace Packed32Bank.L1Data
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def s0 : Replay.Store :=
  C5SharedInput.rootMap (Replay.get Packed32Bank.Shared0.bank) (C5SharedInput.unpackIndex 32 0x1800348a0a440245871103114088b02000422801143f081f0a0785c3708170a03850ec206c2816161984098500c287a103a140d0bc3508150a02841c85832101214110b00420f8283c140e08360a0b05c06083a0a0d0502820c828241601041e050702818106814140be02041c0506020202c1008000a1ff983fe01fe437f20bf803f90efce0df805f90cfc827e007e43df3077c037c86be415f005f21cf9e0cf804f90c7c047cc01f03ef20f7981de06de416f203781d7906bce0578197904bc805e079e41cf3033c0d3c829e404f038f20c79f811e021e400f03f7307dc03dc86ee60bb803b90edc836e016e43373826e006e43d720eb806b90d5cc157005721cb9065c025c862e7822e002e43e701e73039c0d9c82ce603381d39069c814e064e41273804e078e41c7206381a39051cc047038720c39021c041c800e7c3fb01fb207d81bd982f600f643bb306ec02ec8676413b003b21ed9c1db00db21ad9056c016c873660cd804d90c6c8236003643eb3c1eb00eb21b580b5980d6075641ab302ac0cac8256402b03cb20e59c0cb034b20a59012c0e2c8316604580859002c87e603e640f33f86e602e6407303b3306cc02cc86666099801990f4c83a601a64353382a600a6439320c980499044cc01303e320f19038c0d8c82c6780c6074641a300a330c8c048c804661e180e19030c86860286404338706030640832081800190ff4c1fd00fd21be905f401f4877a7c1bd00bd219e809e9807a07ba41dd303740d7482ba405d039d20ce9c09d031d208e900740fb483da607681b6905b480da075a41ad3c0ad032d209680169879a039a40cd30d340534809a438d018d20469c10d000d21fa907d403d486ea60ba803a90ed4836a016a43353f04d400d487aa03aa606a81aa90554c055039520ca902540c54822a700540f9483ca40e5036520b2980ca074a41a52052819290494f00940f14838a018a61a280a290114c3850185204290414001487f2707e403e486f24179007921dc9837201724339209c801c90f64f83b201b243590159301640e648332604c818c90464803207d241e9381d206d24169203481d4906a4c0a903292094900a40f2483927819206924149004930e24062481126084800490fc483e201e24371382e200e243b120d8805890cc4c131003121e890744034486a27f82a200a243910191302440444802261f080f09038486c202c2406138742034240a12190809090084c3c101c1206090d040504808278702030240810101300040ff883fc607f01bf105f880fc077c41be3817c067c413e201f01ef10778c0de035e20af101780e78833c7c09e031e208f000f187dc03dc40ee30db805b880dc43ae01ae20571c32e012e201710f380738819c61a700a710138871c031c408e3c10e000e21fb00fb181ec06ec4176301d80ed8836c40b60336209b1c03603d620eb103580d5882ac602b01cb10658812c062c41163f00580f9883cc01cc61b300b310198c3a601a6205310c980498804c70f180718818c4346014620231870c030c40862083000310fe8f07e803e886f402f4603d01dd106e8c0ba033a209d100e80f6883b4703680d6882b4405a039a20cd181340634411a200d01f5107a8f81d406d4416a006a30ea806a8815461950095100a88794039440ca386940294404a21c500c510228c10a000a21f9107c803c886e4782e400e443b201b2302c80cc88264601901e91074881a406a44152380a4072441922049008910048c3e201e2207110d88058880c47f0e880688814406446091001110f08c1c200c221a110508010887047060802088204400203fc20fe181f806f8417c203e01de106f0f02f00cf08278007861ee00ee10370c35c015c202e10e700670813870c700470803843ec01ec2076186d802d8406c21d600d6102b0f86580258402c03cc307300330869860a6002610e3083180118410c3801807e841f4207a01ba105d0c07403b420da102d00cd082687806807a841d400d430d50055080a861ca00ca102508228002843e4383c801c8436420b2003210e90c1a400a4219210490009087887e0e2006210d100510c044038420c2181080208400421fc00fc103e0e1bc00bc101e08770037040b830ce004e0807043d801d8206c1e1ac00ac101600e60c1980098218c18230003043e820f4007410da0e0b4003410ea0835001504328304a000a0879041c800c821a41f05200120871003106044008410020c3f001f0207810dc005c080e070ec006c08160433001302018187a003a040d021a800a810140f0e40064081204110001021f0183c001c0436020b0003010e80e0d0005010c808240004043c030700030086804140004021c01ff).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x19a10a0047b561cee0e17054746b56081e0a17055b4735616260e928a6ac10240a8a0e8a886ac61041c791f55859e8122c1fa60bd30d004755609160b0b02858748417a60fcb07078162c0a2e0ece8a2ac3d041e6214d907b547e560962049b02ad87da40b611d9584f1837f41cd119958755811ac0b560a6b05dd83d9c37c91c958a1883a3a292b0b3d0594861c2212b04cf07678285c0a2e0e4f0707844a22a2b0e8b0ab083d1a222b0ec907c2838141d120aa90e0ac2b6c1db605ab05358159c08f61be58de882c9227cb0fff08f2838fc1e460fde88f2c3ffc09460ea307bf46b960a2e0e0e8972c5ea4169d1ce58200812c40a7a0f0b0755813ac0836049b02ad8136c14760ffb06e38289c0b4e056707f384114098e09c707d582dac1f360bdb04fd83b9c14f61f450a12816c41e0a0f710e1283a2c14ba0e4505f182f2c164a09f5024c8120c08420539079e810a40a0204630cdc4709614c619188a12c10040a7a0f0b072e829143ed214c507458121414c60de9059a82d0409fa050107e0876a2298b053d05f18711417951f458258814f41e160a1d070e8632435a20e8b02d882f8c17961f690e22c27d409320b2d0c744411609620f0b0f34862142bf20b9d021e828741c3a18c90745816c417c60bcb021687da2310b04b1078582fb4087a0e5d052e816c41d161ac9053186fe41cd60dfb059a82934089a0f7105258396c16d60be68dfcc296c1bce134907b8457e6080204b1078585ce430120e5d052e86b440b620e8b0d648298c3372050104e485da42cf20dfb07358296c26111679829e82cd41c6a1c5907ba8292c14420f7d0518810541ee20b7b05358116a3373040102c4837a41fb6043b073582dac14b60bfb07b881504166917398200812c41e161e19052281314158a0f850722863240b620e730745810f414c61899059a838d41eea04f50c6c8380417220e4107e883dc41c620f9b0a6cc3eac1c3518d98200814f41ffe05010acc8716414960f7d079e810540b06057b05e183eac0a4d1c59829e8279c1bce0a6b073582dec1fb60415027e837a22b33053d070c83f2413d20f3d07ed83df41cd60de70525462661bf60bfb073582dac14b60de7021d83dc432330a4b04ec837a23c3304b109f4816c41c3a0f0507c883dc41f360fab07dd82de4164913e9829e83c2c1cba1f69021e828741d160be305e58126413ea18e9855c83a0c0ae51f69872e810222ed30401059083c840a011d69876483e141d7119698571816141fd11e69851e8397437511a69856185b2224d30a3d0ed483d1c17c605ab07fd827d22f530517074746ea61c7a1251051e476a61e1610a90f48814f421521bd1021e83d1c0b560ffb06e3864a22153053d05b383d9c1f560a6b020382f1c3253140904fa444a6167a050b091482c2a34530ebb07dc448a61fa60af302de450a6091e0e8f050b8145c099e0b4f0a5044f260ada0f6d06ff45726167a0ad5026a82c542b6116c9826183cf2359304b1078583c14090a1d908c64c29141c8a1f908fa4c3c1416491749870b8273c0995134987268292a3a930f6d05b6827fa32930ab705db8285c162e04cf07a787682389304cf06e78273c1d1e0b3d024586a241e260a130289816f40b160433078e8132a35130b3d024582d8c09c605bd0844c162c1eba1eb08b84c39740b611b0985358146a261305610782838741f220f708884c15b4083d1e09859e82b5409aa0b150e04c2e540b79140986f183cf23013053d0785810f4143a0e8b05f18391409321f0105e582a0c0ae516f182ca8155235e304b1078583e7430a21b7102d58126c0ace18d08db8c12c41e160a1b072382e9c16620f31029682dc429220ff28e38c13dc1fee16908c38c39a420e30b4902de47ec6096218b1078546ec61c2e0dd689d8c64c43b630595026a456c61f2a05bc8cd8c3e8c1ca60a4a8f58c3bcc08260a2a8d58c2a14149512b18200814f41dca048c8c58c3fb4083a1d908f98c2adc0b6e1b31850b8145c099e0e8f0c18464c6156e05b7050b8145c099e0e8f0ec0470c613a205008a18c145c0b6d183182c987e041d251fd1827685f46142a0ad48de8c3c2c1c56052b07454574609620f31059882dc42da309f102d846b4609620f0b072e8297431a305b1028e83a2a3ea314010ec045d461c460fc302de44d4609620f0b024d8159c0b620e8b020e8154c32c11251852e87e4238a30e4f0285451461f660eac8c28c11741f3a1f91825883c2c1c3a0a1d0ec8c16c41d16059b05b58139a3d230a1d074545a46091604dd0f1044a4608961c9184e583a2a2923044b058e462460b560f868848c2cf416ae048f02c983a4c3c220e6906fe8290c0b791e11872c829a22c230f8b07314684609aa0ad507498164c088609fd02de47f86142e048e8bf0c2e7429c21981051e477860b560ffb077a46786091e0e8f050b8145c081e04cf05a78708229c30b9d057a46386083a0fed0fb0c16c40aba0e8a8db0c12c41c12050902d8455860b5605668cb0c15341c7a0e8707d58131a34c30f0b026682a1c1d0e05ab07d58159c1f4e0e8b075983fca3b430b3d08d08122a33430a170267446861616050b07b9813cc0b160dd302de45286167a048b05858142c17a60fd308a08162a3a430b3d05858142c1fa610c08f10c3b341b9a054b074e44886148a05b08e10c7b040915142182458123c1d1e0a17028b8103c099e0b4f0fa04570609e60f428ce0c13cc0b7911c185b1816f23d83050b096086b061f96058a8960c2cf41616050b06e9843061f0605bc8fa0c2c2c26820e4b02c544d06167a0b0b028583bf422830b7302de479061e160f8702b383cb41f3a0e8a8a20c3fb41d15184182d583d1a20830a1302de47e06167a048b05b18138c34011d8182c987a041d25198187a3816ac1ff51e81850982cf4091605bd02b18144c0b15188182898138c0b151f0187c283b2409311b01859e8164c1d260f630709816f222030b3d02918108c0b791a0182de8104c0b151c01853583a6a2803048b0795812ac0b15) (ReplayFast.packedGroup 6 0xb3d024582d8c09c61cf48c95c122c0b160b3305b98382a345714bd0b3e448ae1562048b026e813c41e960a9c8fe5c3c142f97041d07b846f2e1b8e0bc707e3816ac14d60b6b050d83a6c0ad61b6c8965c12c41e160add020e83fb429aa05b08ba5c792c09611b4b87a382b1c3a9705ab05358126c0a361b6c8f25c126c1f0e144b02d84492e1f2216d307984512e15a214628c25c3aac08d605ab053583d1c27170f670ec5c38f430160a3c8cc5c159c23170ac70c4547a2e1b8e0bc702d5829ac1e8e148b87b38622e1c7a0a3d0f85c12c41e160f9d022e863423a170b8b07454542e1dc605930f6a864f23c1704b105f882f82341704b1078586f443999140b853587ad2301704b10c7083c2a3fe71bd1071e86f4435a20a3c8ef9c12c41d56046b02d5829ac1e8e0e9b071e828f41c3a17088c79c3dc40b6110f3859883cc413a20a51028044dce15da1a7302678668c142e04f30e28459ce21ea0ab68d39c2bb43da61da1097285a0a30e705510798441ce34d2053c8fd9c744c0a7917b387a382b1c0b560a6b07558146c226511b3874b8115c142e0f1702078133c171e18308c59c7a0c212110b385f686f4a3e6704b10755811ac0b560a6b050d83a6c20651133820083cc416620e510e18448ce1c4e0f2702d5839ac21051033879882cc415a21fc28de9c1434173a0bdc8ee9c3a4c3f4605928ce9c3a4c310205928f69c734c091516d38b0683f6235a7048b0f298734e081e0e0f050b8145c091e0e4f076783a4c0b260b0b02858392c35811e53859e84a4c142e04cf09c982d3c1e9e0517058b83a3c176e1a1089c9c2c2c0a161c210f49872541d251e93859e82b54362604d48949c2cf4156e0e4f056a813541616050b0d89c2ff41c8605bc8e89c380c160605b88c89c10041e620b31052885c72342704010754816a41b920b8902804404e1d26186302c945f8e175e1769053744f8e37a2199502b38139c0b560b6b050d85db235c7048b026e86e8c1d2605930eaa8393c0a9e0a17070b8103c099e04f707fb860c43eaa09cd05a583a7238c70ad105984518e08ba0aac8c31c2b8c1ec614bc8fd1c138c16c614bc8dd1c5084285219e10b6e4568e1c060f3c8cd1c2cf4099e0ecf050b8145c091e0e0f08e08164a31470a3d0bf083d1c2f8605190ef044c8e080204b105d38399c0b560b6b07558126c1e3605b1079882cc420470b910e1847f0e08a205b08be1c12c41e8e09c702d582dac09360a7b0fa4816c22d8704b1078583fc40a8a151507ee4630e09c20b11074b8115c142e0f1702078133c171e14010b414790e26060ad305054690e0a7a0f0b02058282c1ea60553079e8371c178e05ab053583d1c1ece1c9107ee47a0e142e1af48b41c440430611a83856d8276c0b560e6b07558420e09360b1b0ec645c0e1ea60a0b0981c2e9c1cce05ab05b583aac0936127c8b01c14f43dfa05ab050d82e9c37ba0f3d05e383f1c14d60b6b0cfe477f60a7a0fff0986467f61d36056b0ec647bf60a7a0eab024d8371c3b1a0f3d078d86f7416d60e668bbec151c168e05ab07d58286c17560a9b0ec6479f61ca214548b3ec7b7416791a7d8e3e812c224fb0f1b0ec6471f6093612210c3ec3c2c0ace0fe705e583a2a377b0f670280829ac08d515bd87ff84232337b0b13054c446f60b2a09ec8f5ec122c09ba054b054e44af60b561a288e5ec16541ea914bd859e8122c0a260a130e7a45cf61fd2103d02c944cf61b8e135d05e3454f60b2e0b108c9ec138414e9113d87718164a3c7b053d07ff8370c15fa0f3c8e1ec14f41e1604530246440f637620a8e8feec38f433ba0a3c8deec14f41e160b9307c983fca33bb041d07f6858b23dbb05bd0b6ec103c1c1e0a17028b8123c1d9e1401054947d7615a205b08baec3aac08d6135d82d5829ac1d36145c8caec2cf4152604930a0082c8c29e9125d827083b8c0831145d850d83d1c3ada0e3c8fcec275c17ae0f69054c44e761d2e0f97050b82c5c099e0b370ff645a761c221a9d874b8115c142e0f1702078133c171e1d808b8ec3b440a011b1d8a8e83e641d1215b48a8ec2b6c13b605ab073583aac09360b1b0db6470760a0a0e1d073083dc2203b0b0d051e47fb6280204e48bf6c39d416191bed85d38399c0b560b6b07558126c1e361b6c8b76c159c1ece04e702d5829ac16d60a1b023585db60b361b6d8798877d416611d6d8ae8828f22adb0ba708568119a22db0f0b05f6838f41e8e0ac702d5829ac0ace04670fd6c102c14161bad82598154c1d151dad859e8122c0b460ba3024947ab616ae04d7050b8145c081e04cf074787d42215b05ab053582b1c1c7a0a3d070e828742c59192d878583ffc1d960fe28b16c12c41e16049b02b387d82285b0e3d0c28828f2205b0b3d024583bf41c960e3289e6c12c41e160dc705e3816ac14d60f47074d83d9c399b0e3d051e83874143a1f608fa6c3d741455174d8a3a8123a369b09c507e28389437a2199502b38139c0b560b6b050d8166c3b19144d87a382b1c0b560a6b07558126c0a361d8d8200812c41e620b310228839443de91a8d82588126c2dea1f948a46c3b841ea21f948846c2b6c1c4e15b50761816a2261b0f3d0761854361b8e05ab0713444361bb20f3905ac458361c360fab079d448360a8a0b248e06c3e243fea0aa9059c82d623feb053d07c482f6408fa05a88efac100409620a5107c887bd60a0216f587a8816c235eb04cf0ec044bd614d604668e7ac162c29eb05bd0d7283b3a21eb0a17020787cc22eeb0ab7050b8103c099e14010f98465d62e920a8e88bac2cf43c220e690294841c224eb052902de471d61d660e8a8a3ac285c17ad187585ab8285c146d1fb5850082ac40922059105d8871c22b6b053d02d482c0c15511eb587b386f422d6b0b3d0245874d40b1604cf07678285c0a2e048f0707841041d251d35828983a4c091e0a17023b815dc1baa123587ae81032386b1d4909e4828542de11035855b8165416a917d58ed8867543b621ad509d845756142e040e8ceac2adc23ab)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x40102588286c173627010220870743eba05309780c3c1c1e1a1e409380c100409620aeb050d82eec1e8e0ba7025083f741fe60ac1070e814c40b620ed909064d8060a060e949300c14f41e160ab302d983a2c1ca60f3c9600c437c1b8e0bc707e3816ac14d60b6b050d83a6c0ad6167e89ffc122c0b1614bd091a467fe14361fb7028d47bfe0a7a1a5b078546bfe37961a7e897fc2adc2baa19308a7fc146c2cfd18ff8bba8155221ff0f0b071e84a4414791b7f826783b3c142e051702478383c2e8e10128b3fc15b4286d1a7f8839846fa24ff0f850f73471fe1c0a1b1d07448656c1e7a0aa9022282ce4212e047d0925816c2237f053d078586fb43796040b05058134c16a60f3d025985bb41d151b3f829e83ecc2aae0dd107f98286c09a605ab079e83c1c1f0e0503078685142207f053d0569815441fe60f3105d983ecc14360e1b0b01816ac1f560a7d078383a1c387a04cc886fc14f41e16179b05058102c0b660ab3079e8394c1d16056707b38139c0b560a6b05b58286c08d61c368bcfc3b8c32791b9f8258844cc08ba0a1b070d816ac1f56049b07cd816c408a216568a4fc14f417ca047d02a647c7e22da1a428b8fc10040962053d078583ffc1d160ab307f983d4c13860a950501816b413ea187d05e082bc41c8a0de089f7c138c32ea0f128af7c2acc1d1519ef827685bc223df0b5307f947bbe1e160a0b02058154c38e91cef85688718c08ba0a1b0c48812b22edf04b1078583ac408a2041d079883f740a360b5d06e5829ac08f605050592461be0a7a0f0b0755811ac0ad605ab053582dac174e0f6707e3841cc1416040b07a98154c333518af87a983cf2215f04510fe547cbe142a05950f4781552265f1c4f0884816542c9e0515070a81564245d1a2f85b683fba245f0a01055882cf43ba613730bea8123c151e04a505d283fe413f20bf9050b8385c0aae0bd702078143c1cae0dd702de81324142615c1071083ca424ba1eeb05d087a6a2c9f108f02aa839942ce51c4f8ea4870d427920ab7075b816dc2ce60a17070b8145c154a0fa50c4747a3e156e0eb702db8285c1c2e05170c47c103c3891108f82ca815542e1f0ab70aea86522261f0b570b3b8135a2a1f0b13054c85d341d251e0f8aea8123a2c1f1fe107494683e093605670ff94703e1c7a0a3d07f68107434d51ff7874d82b1c29151bf782358700430951df78594816f22bef18730cfbc286c0a3605ab05358159c158e1bd10fee453de0936059b02d582dac1e8e04e70de8828f23aef192b02de455de1c7a175d0da5445de16ae1b31026b459de142e0517026783a3c29b51477828183cf230ef0f990554441de0a1a15868fdbc16ac14d6049b02b382b1c341515b7852e82f2a336f110d0298446de158205308f5bc3aac08d605ab053583d1c1d360f670d05442de1ba21c5b0aab45cde138a0fc505128389437a2199502b38139c0b560b6b050d870de0b36143785988495c1e6110378200838ac138a0fc505128389437a2199502b382d9c0b560fab050d83d1c16b61bd30fc882b443ed2053107708755e088205008aabc15e41ba20b3088abc3e8c1da60a4a8b2bc15841e0a0f70892bc100409621c630811816c220af0a1b028d816ac14d6049b0cc54765e08021a870bae86a5c0b560a1b087946a5e093605670db68146c14d6118a884bc10040a7a049b054d83a6c0b560fab05358286c15b60b3b02dd811ac0a761d270e06877f42b7a0b03070182e240a020ed107188136417711ee7825883c2c1d9211150b1385c9c13ba0ddd08b382aa415b61c1502d581414160a1dc688b3c10040a7a0f8905c4877f41c060a03095381414160a0ad907ac869f43f6605ab02dd8286c1f560e3105d585c72254f04010cca82c940a020bbb076884af22e4f1a8709838141432b51d27829e816a41d521a1307c486d1a2c4f04b1078583e141d921115086383aa40a0a0b05056d816ac3b8f049b06ed828ec1d76056702d8815a41d1604d1078c83b2c1f7110c78e0a86654342517478ba882cf2368f056b05e482dac1f8e0f3c8ca3c2cf416ae0b0f0eca4591e1dc604e10b9e4491e1d2e0457050b83c5c081e0b8f0d8045e1e14020ab1075081684142115878f34877cc36951187850082ac409221c868d43c27141f8a13e28e43c28041562059105d88156435c51707878a8385c096d13078903816ac14360adb05dd83cc415520ad905924481e0962049b075d816c409a21d690a8e8496c1eb20aa88efdc27e4212a1ed30a14876023df7147b050d8386c0b560fab07838159c1d0e0ee70ebd870f40aa20f4c8ebdc12c41e160f9d022e83a2c0b621ab1022883f541599147b825883cc4166204510b6845eee178e04670add44eee2ada13cd0addc41cc141519bb874b82e5c08ae0a17028b83c5c081e04cf02db82e3c3a761dad054f87d42267704ed0bea474ee14020b3d04f2837941ea91e3b82428298c14951a3b829e83c2c1b8e05670ccd460ee1ffe0ba70233816ac14d6049b02b38141c158e0b0d0ec547b6e280214da8b6dc3ffc140e0f47080e4736e0a261f4c8a6dc674c091518db874b8115c142e0f1702078133c171e1d1b0c184656e164a199505dd8752c08f51a5b85a98566a24b70f850f8d4716e143605ab078383e1c1e1a04ac8bcdc399c3b360b6b078d4766e38c613228acdc134c33370e8b025983cf23d370b1307f087e7235370a770f0d839da39370ab10245810ac14120f448f8dc2c94332a047b0d848644a3a370b3d0511847aa323704930511865723c370a17070b82a3c3fd5121b874b8115c142e0f1705c787fae081e04cf0a0082cf41526059305c1847ae164605bc8f75c3f84337916eb82d28299416ca0f6509ce8384231d704010785869ac3ad60e8b05a886ef23ad704010785851ac1f3a0a610dde83a2a34d704b1095583c2a38d71eab0258451ae09620f0b07ce811741d1605670273816ac16d60b9b02cd863ca3d57049b02ad810240b6112ab87ce811743b2114ab825883bc41be20ff1096583f723657) (ReplayFast.packedGroup 6 0xbe317384f66608023a99191488a624b330a251f0c4e6660b62045d10cc4c6660ac210ae90ccc12c40b620a450e354da6608020f811b644ea6616d23d291a94814024533040102588166448e20f8102b0814040b620a450d464fc660802053d078583ffc1f0223c8958cc13bc0a3e11090f5b85da40ab231190d6983bb41fdd311987fc829ba423304ef1ef44f86608020e2b0295827141f8a1bd102b382d9c0b560fab07a382d6c5fd20edd0d35863ac7fd3045108db4bfa608020bdd0fd882b440812053102608755a7bd327c902ac8147c16da26710bf183fe462e2051f05f78107c33ee26710c6d84c3c3ba60e69024782a24142e09d702078eda40ade117507f087a6c1d4a05109db4c286409d2356907378630c08ca16469ab4c10040962059917d48130415822069029582714144a1bd1029882d9c09ce045107d582dac34d60b5b02cd8be440b6120698ffb8f2a4381d2fa98200812c40a020f8102208eaa408ba0f9d0fd886b2428d6052b0e0783d1c098e05ab07d58126c1f3621309d54c53dc61521ff7051e8f2a614d609c7029d812ec16d60a7b16b84c2a609620a250de8814c40ace0ad102d5816c4173610ae9194c783c22e93d29820081304739135298200812c41f0204410520842bc0b620ad10298810941b8a0ee89514c3c541ea932298200812c4098209e10280816c41f0210ae9414c100409820de11fe4c140415a237c98220814c24f93055907f783bb47e120bee91e4c11041c820b350566815f42c2139c98200814f40b822f7090e4c3f3415da04ef1d644db261c820a349364ca5c4167d3ac993f881564175e0eef1784839e40aca04a505d283c4445e20f6f1b248287c66920bef099787cbc4e213349972482f3c52920eff057f813fc16da15f694a4c4cbc093e051f0afb83fba5c931f2f05f74d92617aa049f050f8ce240b2a2791058a82804156230490750816842d393049850082ac4091616b505e981244152205911b484ce26179e0fef05f68147c61120b6d02a885134369a0f3107ee8286c1c3605ab07d583c1c1f360e87095883d34169a09d3021a8d4442c59308985b686d342aed3f098b3985f425e13137313844dc26159e1d809384c3c44093e0a1f050082ac41ef20491054881644179e0f6f028f82fbc6c1205210d694d8263da61c870d1783fbc0b2a144d05f686d341fba059d07d682bdc1dee2009850b8385c091e0acf0fa849fc65be226f10237814fc17be043f1af84b7c64de2059e9af8c377c147e36f115784a7c6150e0e8702d583eac098e1a0e9b78c3f3c4de30ff9072c8e94255e33cf11528829ba45e305210bea4f3c61d320e65022c839642e1e09df1a38814843b613f7187b38f9c25ee30ac104fa816b41e06192c95b8c16ac14d60f47074d84e2a5ae30e0505bc81544336e0b2494b8c3f842a1d31718bc38636c165d3e718de887fda5ce30e8b05428455a4ce3046b0a0586fda54e30e8b08ab83cf244e30fff02ac829641c7d3471943883a7a48e31e690c208739250e30fff09f28bec41e3d3fb187a4877da5f630a01059e82aac46620f09024483e7c16be0f5f056f82af4173e0e5907fc83ea41eae04d7056b8385c0a2e0b17078783a3c1e9e059309878122c14be09e3072582c2c1cda0aed07768157c1cbe0b790b9b8b4c2466309ef058f894c25a631f330a268a1424a630a9f05bc8f8c252630aa10bc34c4c630ea04789098c42bc0b613e31870f828041562049102c8811c417620a6f072c83fe460620fef0d1786d3440613031877686b8a4063144d1de88107c15420aed0d694ef46080204b1029e83c2c1ffe1f330e07848cc22662851050d8386c0a3605ab07d5829ac0936055b07c38371c0ace0427023d8141c161a0b9d07ee83fb4083a0e8b02d882b44295612cb05928523416ea05750280861f4095a047302c683a341e7a0e490f1e82ba43cf93a51855086b4a54a30aa107fc86b4a44a30a37071b8285c1c2e048f05678536a50a30bed0dcf83f7240a30fff02ac83aba5f230bd102044de4608c20e1093c8c67bc211e0e65097f4ce4609163891073684424345e132f097f8165433de0b150b5a82f4c6d233c91050b83ddc091e09cd05a58164a79230b3d057b8103c3382046c9c48c6f2c2a3a16ed10f082f544fc221111388c3fbc0aa20f31028d829ac0a0e0fff0bf64d4460a0a17ca9288c2cf415aa04d5070a8702242230eed0d7182854174a09f905b78749c5fc20e6f089e82a3c1c2e0e5706eb813dc1b9a0fd30264849725fc304b10e3f814f24fc31d970bae8107c15da1373025282e9413f20b6f0c89867dc3e5e0fee90f0c2fbc20ee12ff1c708765c5f421577020f82dbc17da0aed04fc8461c1fdd38e1973083fbc1dda1dfb05b7849fc0ade1cd5058983f84091e0a8f050b8385c08ee0577020787ed41baa1e09022a838325cc30f0b02a885df4289a0bed079883f74143605ab024d87bec13a60e8b0b1683e742edd3fa187b686bfa5f4319ff0f5b8644a4f430a8507b84ee861fe6047d02054ce862b460a0a91d0c50b43fee0f470263829ac0b560fab07758121c0ace0f9b077383c340a7a0f0b12c085d2c156605b3074583cf4143a0b050cd84c2860962053d07ff8f7045b820ff3026982d4c45820ec515e0816ac15d60a1b05cd83d1c1c4e258104e1869ac1406050307ee890840b621f91054d82f2c1f5604169210c100415a205ad02988291c08820a6b025083d6c0982040895e0c14f41b8e147717804f70608162dc185d383e9c14ce0e6702d583eac1cd60b6b078383e6c13d60f1b0786896042e9522c18200814f41e163e41024d82a6c1d36059b02d583eac14d60b6b05758286c173604fb02238121c09ce2581078683a2c34d60ab31e4083cb27c8304010258814f41e163e8107458159c16ce0f6702d583eac14d60aeb050d82e6c09f60447024383c344b0205b10d3582b44289604ad0701817041d292581820083e440a621c1d0560812827d030401029e82acc1f3a2c8102d583dec5e023c8182e08d8025903))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xac10298811440b620b61022e828d4171a04ac9916c8e842cfd222d853782f3c1e2224751be6490b617da3435121a838f2605b3755074f480b6165637cc9fe6c3ffc73aa04de9be6c3db41ffe2e0d078f81564163e09ef1ae64b7363f5a0f0a9ae6c2804167a0def1a468bd341e120489024082af40abe0b9f055182a8408d20f57076b8385c1e2e04b707db876c409da0f150e5e4bd3614020ab1059e811c414e20a9f078082ec4083e0a6f02ca82a8c15421ead099d88634689a0a17055b8123c1eaa09fd07fe8164c16ca0e689a26c2cf4091604dd02078133c28021f510c98874d4151e0f5502c58385c13fa0bfd07fe83fdc139e0e69024e82e940995218d9e468285c081e04cf0a0087d4432620a8f0b8383d52791b0f37055b8a8a2691b04f905848e23635fe17690755811ac0ad605ab053582dac174e0f6707e3841cc63a93d0d878583a6c0b360a6b05b58a7542f763cd5027386eb25c1b0a01055883ffc15020e810750816841f420e7102b882abc1d5e05af0580812bc40a2052f0b7582c2415f23f75027683cbc17da26f5050883a5c08ae0a17078b8103c099e0b8f0880876024deb0521072a82954289a0fdd02ce828340aee0b77050b8385c091e0a0f1b844fdd676ea052105508fe84085d3b75859e828441d2e059705cb8115c142e0e17028b83c5c081e04b702db82e3c22020ad502c98572413fa0f14913ac2cf41cd20a6907a4849d248eb04f9103a4e1d60816260105054c1d67742053c903aca4d436c2253497dac14f4150e0f4705d38aad41fb933b585e38700469693db582b38139c0b560b6b07a38166c36c2142c90dac14f41e160ff305058380c15662a70955ac3fcc14160e0305168527c1e7934b5825883c2c1b8e0bc702d5829ac1e8e0ba707b383f7408ba0f9d02d883a2c150a05531c1a83fca4a6b1e8b08398fb52526b0e9b02cd829ac16d60bc70bdd8a75409ce2600951ac2cf43c223fb107344f0d61d0a0a33071c4d0d617da1f1e921ac4bd4158d383587f6810040a7a0e7b054383d1c15ce1c0f07ee8292c145a054d07a68150416fa0fd507f24e75671aa0ede94eac2f1c65a931d5850587bfc08153ed58ab684eec285a040b07a3855844c0132d58233841cc08153cd5829e82f1c315e17ba926ac43fc081538d586f98c35251ab17690b3f4c3561f5e0b091baa4fd560aa20b7907984dd56155609ef058f837bc1e460e1f054f887241e220bcf050f83dbc175e365490aac12c40b620ad10e354d956554a110910f282a3409de049f028f83bbc083e17371e4a8156414de0ff9055082de41e160fff0a2687ccc22661c0f050d8146c0b560a6b02b38141c1cea1ead0586839a417da28511ad2839bc1f3a1d0b16a24f2561ef21a830a2687ccc22661c0f050d8386c0a3605ab07d5829ac0936055b026d8371c0ace0fe706f583a1c1dce05070200812c40a7a0f0b07ff8e794161a0b9d07ee8ede41fda041d02ba82dd41d1605b102a2856dc08e61cef04f083b8414e60f3d074681404145204490f3e861dc1ec139e5878582fb47c0a35a490f2c107c093e051f0500812c4156204910548816441f620471077783c0417620fef0b9b815641dda30311528839e40aca09f905fc829bc16de339105cc83e641ba215570b7682f140ade0e6f050d8386c248e05ab07d58126c1e0e0f8707cd83c344f4a045d0f85816c41fc20f911bc883dc24f4b0f0b085b8d694155a0495053987a446d4935a58b9b83f741e8e0ac702d5829ac1d56049b0a7f4da961fde0bef050a863fa554b0521133c813bc14020ab10248816441dde051f024f82ec4083e110902ac8fbe41fde3dc50200812c41ffe0e7505bc82c34140e0e07028382c1c0b560fab0535839ac1d56049b02ad8159c1d0e051b076386f446f8a0fdd020e8ede40b6204c11fe44df160962045d056e816c4610a045102984f71609620f0b028682fb43d5a2605025483fe41cd23b0513c2816ac093605670de882de4448a045d07ce816c41d16045105c58b5141cde319907cd8116c1f560a6b070d8161c610a053096a2c2cf436fe101302a482d24091e0a8f07478285c1c2e051702078113c169e1d769122c3f74098e0ac707d5829ac1f360eeb028d812c44b0205b105688a2124f0b0401025882bac14360b9b054383d1c490a0fdd04e2828941c4a1bd112c082d9c09ce0fab05b582d6c0b3605b105688102409822b789242cc21416f2288582a8814c2610b04010560810c41c5a0501072082d32760b0f0b0755811ac0b560a6b054383d1c15ce0e9b07b386f441fba3e0587ce875ec13a60e8a9302c12c414de17e307bc82c841d560bab0235816ac1f560a6b050d82e6c150e0f4707f582d6c1d360f670de883f7408ba1e0b02d88d3e408a204350298838b416993ef987768c0c40aca12ff0cdd8782409aa0511020783fd42c1d34f9825883c2c37a23b7907ee811741f3a05b10745811444f413b79973c812c256f30f4707ee83f14144a19950bb48a5e24af30b570aea845da52f3040105758286c6f9204a0973cc10743eba12ca933cc3bbc093e2119158c82db417da0559028f87adc33fe1769053783fe4083e0ab102458f56463723fd918ec8d6e4080a0a0513644d6e60ade0e6f0e6a87ab4465131b98200812c44b321c0f0ffb83d1c098e31390535816ac1f560a47024d8376c1f360bdb077382da46332352902d88140408ba0ad102608170438d604ad056285b0c0a620f8d0f1d4c4e6080204b107a38131c0b560fab024d82bec1f3609fb04ea8c6646d3205b102808117415a204c110cc4ff660802052b051286f440ace05ab077d82a1c1e8e04a705ee8fc6434d63fe902804c766080204b10ffb850b414d60f4702638161c0b560fab024d8376c147609fb0553815a47e320501026082b041d82335902988114473313359821282b1416313d59820083c2c173a10b314f8840dc29ee0f470263816ac1f560ddb07fd83e1c1d4e056707cd82f6c13f60aa707738f6647e320501026081704158239c904fa849a44332) (ReplayFast.packedGroup 6 0xb65025282e941bf20ef905b782b4c0aa22d7305b1838540b260ad507aa83a3c0a2e0df708de4b5ce167a04dd02de8100c47660e6f0771844f4091e0a8f07478285c1c2e051702bb8143c1bae0df712888284c172a21b304f683d541e6a05b51b3181064175a0ba907a148ece0a7a0e05180e816ac1e0e0dc702b388d8c1e7921b38245813744a221dd305098123c151e0e8f050b8385c0a2e04cf06e78113c1bee053304f684fbc21112f33859e8137414d20e6905448994c44ea2a3507a4816f416860a4302a183d5409aa25531fe98123c1d1e0b8f16e98285c0a2e0f17055a82bdc1bee04570508827b417ea0a6c9fe9c124c1d260a650a008133c142e0fd707c7840b41c712dd3824782a3c1d1e058f05c78285c1c2e0517058b83c5c0a6e0577057b8133c086e0e770227837dc166e04570a0089d4c14ea102d071c8119416212753826e827b414da1c9b09ff838341d0a041102724954e1d6a049305478385c086e0ff70f5e848ac1c712653859e82b4c7626359302de82d0c0a520a4307aa83ad40b6a0493024782a3c142e0e1704eb8395c1bae0ff7027482b2424560fe89ac9c1374177a0b6305a4839bc1c0a3c93070b82a3c0b261feb02558285c17ee0a9c9e49c13741fee0a9d05c58154414720b3b079d816ac1f561a3b07d383fca762704dd11718984c142e09f70247842440956251104f6816541eaa0e15025a852f409252613859e8137413ae04cf06e78500431662511054783a3c1c2e0517072b8375c1bee33e302de83ff4237a0f5499f1c2cf4091604dd025e82d0c0a520543056483d5409d20ee3055a83fa432d20f2502c58736c13d922e39bb18285c099e14010b4182a3c1c2e0e57073b8abb44cc60ac89bb1c2cf414ae0a7702478abb44bd923638524828e41e760abb07d582dac1f4e0b87050589db41fe52e63870f8b18a6cc70b951e764998e09c2179f0a85839dc1eca0e170a9e4b18e711a306306f78e18e14de0aa111514c18e14020ab10750816841f42042f0797814bc142a0aa3135182d8c09c60b3d1b6e852f40b7a0b950706815dc40120b769351c6a6c08e93aa385ab847544af132a387b788a8e163e0a01055883ffc0b020b81024882a441d220bcf05d783c7c153e0f0105d883fbc605a0df314e182f547ffa3e23057c8d7b44247388d05374f88e2eea0af9029e82cf41ffe0def050a87f441eaa041f024a839d46dba0b950586816f4140e050705de816ac14d60f0706e38159c08ce0f0d079e893b40b6611ee94e1c2fbc16f20b3d06f98b9b47d060fcd06f78ba0c14de0aa30f568c60c1cd20a691c4182dbc1652224307b283a9472860a17052b83f5c091e059308098651c1bfa3c3505644e50e1e160a370527829e41e6609f3185082b2c37da16ed08f783a2a44870b3d15c18285c081e04cf02de852543ea20dfd05478486c1c2e0b11054b82b8257070497074b8123c16220ae105f482d24202604ab0d154c60e1df2388305b74fa0e0a1a286c9741ca4d46906107306e383f1c0b560b6b050d815ac51a93483978185da45801388387d98c28458021bed0de586cfa5e070eab0235815ac0b560a6b05b582e9c1ece0fc71c3a4d40e0a7a0fff079e8543413853103829e83c2c60ea0f53053e83ef41566054d051683f741e8e04c702d583eac0ace0ee707458121414953ffd857c837bc5dfa0a6f148e8a8742ed20fef099e81564142a1073157e8b0042202041f137e8103a5dfb0e5905518abf24dfb0a170276840d255fb0a01059e88df415ca09e506f28117c097e0bbf07df8bdf450da05be97bec3afc1eaa0ab719f6816da56fb17870b75846ca46fb0a01055883c4409220a9107488164408e20a7105d783bbc143e3fbd02548a47478fa286d05f74f1f62eea0def150e83fbc3fa217e3020f8415c5e393fbd8537837bc723a0bd50bba810041e162cdd0546867dc59da25dd020f84ac47e7a0565077c8630c16de0e6f1faa82b4c0aa221ed07028c0740a620e4102d58134434c20a8b09a84fcf60a7a0b3d073a8efb46dba05950c1d829a41eaa0e1502de8100c14860b2902a182dbc5fba1091050b82bdc14da059d051e85b6c098e05ab07d58371c0ace0e87079e87bbc4eda307497eec169414ca0f650a0084e74162204cf05da8285c091e191a92eec13741f9a36dd1288827b413ee33ed06fb4db76081e0e0f050b8145c091e0ecf0a008774a59bb0fef050a87f441eaa041f024a8fdc414d6053b025d8121c148e046707868c3b416b20b6f077c8cc741cde309d02b781664653a3bed05ca839a41512269d02d582eec1e8e16db071e83e7408ba0ded0d6482c94170a359d053283d941e56139d028886cac1bea1a9b07da4d6763ba622510547829e41c2e0f33027b83fcc14a60bcc934ec159c49da048511364ca76173a0a3d025683d1c15a205ab0c5182bec1da9309d85a2838a462621e10978ec59fc38c6049b0a7b86bc421a9331d87718138424361a9b023a837d41421391d9fd682fba523b0eab0235815ac0b560a6b05b583d1c174e241c950ec61bc7a1a19f70bb487632583b0bd505d78a1b2483b0f6707e3841cc6ed9301d850d82cec174e053107ec812e41fe53bed85ab84754261d33ed850b8145c099e0e8f0f6d4d7b615460dee92f6c16f415920a4307718124a43db04010dfb867dc0aa23f5508db8140255db0b3d05b183ff41f693ced85098103259db0f0715b88121a49db0f0b074582acc3c8130ed9fb88374414d60a470a284ddb649aa0a0a93b6cadb41f6612b095b6c14f41e16307507a9829f41d66144102a64e5b6145e0aef022f83cfc0afe202c9736c3c44179e0baf07b78287c093e202c9136c3c2c1bb20bd907c882d4c2bde174a9436c88b409520f111fd6c2f3c2ada13cd0f5b867fc6f9a142d1eda8fdc41e8e04c70535816ac1f560a47059382fac09360afb07fd837ac13f60ee7165682be464592cad85f682be42f66242d119682e742e3e055310da878ec098a0a8518ec8a0a442a9232d8200812c413aa31b91b4c814040b82)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0xaef022f83cfc097e0bbf07df811fc14fe0e7f02bf82dfc16120559075f8ecac4e560df305958c2ac1eda2e8b05ea8e5b45d0638629855c2be44e5520ab9d9589cac16560aa1195149cae16123d2a9d95c2db44a560b2b02928f4ae7f9a0fff181683c7a4a570f6f050f82de416120f11054f8127c175e0fff111583c7c1f5e302c9115c37cc0a3e314b05e783bbc601604ef07d783ffc1e3e0b1f11388a52c17aa050d101682fb4676a0ad3029e83c2c5f6a05ab024d82bec0ace09d516a583eac1bd609fb074383b9c3af60fdd0563829ac08ce0a0b07f982acc78960e8b053e83ef462061ab10566814d41ca20b6096a5c131c1f4e0a0b102583fca5297228b05f74c52e1dde224b05e78b07444e20faf07ff83c7c163e268a9125c2f3c60153c4b829e83d1c158e05ab05358371c08ce33a09025c14f41e160e0305598d40c1d160a7d07de812c41fda0fdd022e828b40b62054d0d588161c14d609e69745c12fc651605be9345c2ac408e20bef1945c2ebc45170eef04f782be45cc60a8d1305814840a7a320b02548790c26063d0b070182fcc6a060e7d16854f42e15a60ff29685cfd540aa2103f050d8386c0b560fab071d83cec16b204389305c37bc44160aa31905cc02c14dd220b850082ac450160ea102d0815c456f9280b9af98848a6017186f1e8685da426061d8d050d816ac1b8e056708398b7342e0616029af9c2804156204dd024882a441d220591053883c04176217751d518db745e66) (ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xa1f139582c2415f20f1105e782a7c1f5e0fff17b583abc157e0bff07bf8a1ac0952396a97b5c387c60d60a6f072c8d1ac0a5e0fff14b583abc157e0bff1cb5c89c44155296b850082ac47f560e1f072c82a8c68d60ea102d0839c4155e29310b7586a7268d704ef06f7882ac50d70a6f1835c9cac1656388c9fd5c2cf41ffe0ae5075e828bc1c5e) (ReplayFast.packedGroup 0 0x139583db4175e0eef07b78147c093e)))))

private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check : (ReplayFast.runProg 8 (ReplayFast.evenMask 8) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = pos 8 ||| neg 12 ||| neg 26 ||| neg 32 ||| pos 36 ||| neg 48 ||| neg 72 ||| neg 73 ||| pos 76 ||| neg 96 ||| neg 103 ||| pos 104 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (pos 8 ||| neg 12 ||| neg 26 ||| neg 32 ||| pos 36 ||| neg 48 ||| neg 72 ||| neg 73 ||| pos 76 ||| neg 96 ||| neg 103 ||| pos 104) :=
  ReplayFast.finish_target 8 8 (ReplayFast.good4_fromStore2 (Replay.init h0)) pr check

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (neg 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  C5SharedInput.rootMap_claims (Replay.init (Packed32Bank.Shared0.bankLink m sz extraU0 extraU1)) _

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (pos 8 ||| neg 12 ||| neg 26 ||| neg 32 ||| pos 36 ||| neg 48 ||| neg 72 ||| neg 73 ||| pos 76 ||| neg 96 ||| neg 103 ||| pos 104)) (b8 : f 8 = false) (b12 : f 12 = true) (b26 : f 26 = true) (b32 : f 32 = true) (b36 : f 36 = false) (b48 : f 48 = true) (b72 : f 72 = true) (b73 : f 73 = true) (b76 : f 76 = false) (b96 : f 96 = true) (b103 : f 103 = true) (b104 : f 104 = false) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [16, 25, 53, 65, 72, 97, 145, 147, 152, 193, 207, 208] := by
    by_contra hno
    have : (pos 8 ||| neg 12 ||| neg 26 ||| neg 32 ||| pos 36 ||| neg 48 ||| neg 72 ||| neg 73 ||| pos 76 ||| neg 96 ||| neg 103 ||| pos 104).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 16 : Nat) ||| 2 ^ 25 ||| 2 ^ 53 ||| 2 ^ 65 ||| 2 ^ 72 ||| 2 ^ 97 ||| 2 ^ 145 ||| 2 ^ 147 ||| 2 ^ 152 ||| 2 ^ 193 ||| 2 ^ 207 ||| 2 ^ 208).testBit k = false
      have h16 : (2 ^ 16 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h25 : (2 ^ 25 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h53 : (2 ^ 53 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h65 : (2 ^ 65 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h72 : (2 ^ 72 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h97 : (2 ^ 97 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h145 : (2 ^ 145 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h147 : (2 ^ 147 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h152 : (2 ^ 152 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h193 : (2 ^ 193 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h207 : (2 ^ 207 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h208 : (2 ^ 208 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h16, h25, h53, h65, h72, h97, h145, h147, h152, h193, h207, h208]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 16/2=8 by decide, show 16%2=0 by decide] at ek; simp [b8] at ek
  · rw [show 25/2=12 by decide, show 25%2=1 by decide] at ek; simp [b12] at ek
  · rw [show 53/2=26 by decide, show 53%2=1 by decide] at ek; simp [b26] at ek
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 72/2=36 by decide, show 72%2=0 by decide] at ek; simp [b36] at ek
  · rw [show 97/2=48 by decide, show 97%2=1 by decide] at ek; simp [b48] at ek
  · rw [show 145/2=72 by decide, show 145%2=1 by decide] at ek; simp [b72] at ek
  · rw [show 147/2=73 by decide, show 147%2=1 by decide] at ek; simp [b73] at ek
  · rw [show 152/2=76 by decide, show 152%2=0 by decide] at ek; simp [b76] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
  · rw [show 207/2=103 by decide, show 207%2=1 by decide] at ek; simp [b103] at ek
  · rw [show 208/2=104 by decide, show 208%2=0 by decide] at ek; simp [b104] at ek

end Packed32Bank.L1Data

set_option maxHeartbeats 1500000 in
open Wedge Q7.OrbitH5 CertH5 in
theorem Packed32Bank.L1Proof : Packed32Bank.R4.H1 := by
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
  have b12 : CertH5.Sinz.extAssign p w 12 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (12 : Nat) = CertH5.slot 11 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (11, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 11 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b26 : CertH5.Sinz.extAssign p w 26 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (26 : Nat) = CertH5.slot 25 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (25, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 25 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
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
  have b48 : CertH5.Sinz.extAssign p w 48 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (48 : Nat) = CertH5.slot 47 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (47, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 47 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b72 : CertH5.Sinz.extAssign p w 72 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (72 : Nat) = CertH5.slot 7 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (7, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 7 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b73 : CertH5.Sinz.extAssign p w 73 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (73 : Nat) = CertH5.slot 8 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (8, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 8 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b76 : CertH5.Sinz.extAssign p w 76 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (76 : Nat) = CertH5.slot 11 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (11, false, false) (by decide)).mp ⟨i, (coord (q i) 11 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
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
  exact Packed32Bank.L1Data.block (CertH5.Sinz.extAssign p w) result b8 b12 b26 b32 b36 b48 b72 b73 b76 b96 b103 b104


namespace Packed32Bank.L2Data
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def s0 : Replay.Store :=
  C5SharedInput.rootMap (Replay.get Packed32Bank.Shared0.bank) (C5SharedInput.unpackIndex 32 0x6000dfe82ff407f83bfa0dfd817f067f413fa01fc1efd077ee06fc1afd057e80bf073f4348b067e027e863f411f8148bc01f83efa0f7d03be0dbe809160b7c037d0ebe835f015f70cbe04be805f43cf8388a0e7d819f0311434fa0a7c0445f013e0e3e831f4080008fa087d801f07ef41f7a07bc1bbd05dee03bc08450022876f036f43f0b02de07c281e143378137bc3708170a01bd0f5e075e80e161d8406bd0d5e82af00af70e5e065e812f41b08317a08bd802f07cf41e7a073c1b3df82cf00cf43a7a0d3c053d0c9ec1278027a05850f1e0cc2838f7031e0d1e828f40478387a0c3d810f020f4007a1fdc0fdde07dc1bdd05ee80f7077741bbb02ee0cee8277403b83dbb83b701b74130a1adc0add016ec39b819ba04dd0c6e046ef803707d741eba075c1b5d05aec06b83aba0d5d00c20f428157707420cae81a1412b802ba1e5d86a103974150a065c0285e1a5c1c85064282970121404bb0e2e062e8221408b8010b8217001743f3a1f040f9d03cec1e08373a070505ce0d82fe039c1d9d06ce82c100c140b3b0cce04ce806743d381d3a1d05c1a080d3a1a9d054e014e872760c9c049d044e802707c77800103c740e3a1b1c0b1d018ec3a383bf20d1d028e0c8ee19f8091d008e8787027e41c3b00fc030e868741438043be1c1c0c1d0f7c83be010740df3040e0d7c8007415f03fda02f9c1fd80fda1bed05f601f6877b60dec05ed0cf6827b073e7833e007b43dda0eec06ed0d76c15d831f208f901760e76e0cec00f90fbc83de01de436f305bc01bc813b43af01af3f02bc0cbc825e402f03cf20e79819e069e431da08ec00ed053ce1f6c0f6d03b6809e071e418f30db6023c82db400f03f73c1f700f721bb905dc01b6875b60d6c056d01dc876e065b704b606dc816e402d83cda0e6d866e026e403721eb80eb9f035c033686ae4157005721a6d829b009b438da0c6c0cb9c0970317208b902360436801b61fac00b907d687ce01eb786eb02eb4075a0f3807390d9cc167006721d390ed6069ce0dac05390c9c816b066b4135b00d60f5683ab40d58355bfc1558055a1cad06560256824e601381e39071c818e068e41473862b022b4015a1f2c02390796c38700e5a0c390d96021cf0596041c80cb400703fb20fd981f606f6417b203d81dd9c3a581bb205d90cec04ec807661ed80ed9036c834b06b67c0a58325a092d056c016c873660cd804d90c6c8236003643eb383d6004b40eb21e2c1b5905acc3ab01ab2055907160cacf04ac0316868b402b03cb20e5981960696414b202581c59c1458045a0c59022c042c801660f9807990dcc82e600e67e1d980d990e16830b01664333304cc00cc87a641d300d32042dc35301532029904160016872660c980499044c802607c6787f303f341e32071807cd0de6c36301632031905e60e8ce03cc1dcd06e6834601464323302e6048c804643c301c33e06181a19050c8086070641833020c0ce68206400303fd383fa01fa437d20be803e90ef4c1bd00bd219e904e604f4f00f40f7483ba40dd035d20ae980ba0073439d20ce804e9c31d011d200e90fb407b487b3607680ecd0db482da00da7f03660eb486b341598059a05698733065a412d20ccc04cd00b4e1e680e6903348633029a4119b01340e34831a4019808d3c10d000d21fa90fa607a681d361b4c0b4d01a687530353702a60ca68253402983c9a0e4d819303ea4349a0a4c024df0e26062681ea43750175203a9876a01134109a0da8004d0fc6e05a819a904d487aa03e340f1b07540dc681aa417183553c1550071a02a90e540ec6832a604a80d8d0c54822a002a70f94079481ca4365016520329874a034a40b1a0528198df824a026340252018c1e290714c3d181d1a06290d140514808a70e140614810a410500052068d86a302a34051a1c8c1fc9e0fc807c9064686f202f2407930ee40246837241118011b87c303c340b92070c19c904e4c03903d920ec90d860364f86b202c34061a1d0c0ac90164c3990199204c90c640464e00c80d0d0fa483d201d240a1b0c86048686d241690021bc3c181c1a060d0d0601a4875260d480549050680830652704a400a48703418183c920e49819206924149202481c49ff0624022481034109000921f8983e201e2437120b88080d0006e03881d8906c48162066243feb04c400c487a241d100d13c35101fea0a8903fa0144872260c8804890dfa82fd00fd704440044877d43e101e12070986c202c2406121d080d09f02840c84837d40be833ea09f5807d07bd41dea06f409090d7ae0af402f500848782073d419eb027a0c7a823d401e83eebc1ee80eea1b7505ba01ba8382606081a09050480820702706040eba810241ae80aea1975825d0202400121ff00ff1f805d079d41cea067407f10df8c17e007e21df106f802f8867c704f800f8869d414e804ea06f186bc02bc405e21cf00cf1e04f018f10478871d031d408eb043a003a803c43f683ee383dc03ed40ee21b700b7101b8c0f68376a1d7106b805daf815c065c4076a1db40db502dac12e002e21e7107380338e1a700a710e38831c011c410e30cda003887ec40f60136bc03683d6a0eb5035a0dd882ec603b01db106d886ad016c70cd804d8806c43d60156a0eb181ac06ac4056a1cb40ab1fc056039620cb1065a025a812c618b008b10c5a802c022d4016b87cc07cd41e6a07341b350398c166836620b3101980e98f06980298864c4066812620131874d078c41a6a0e300535c146004621c3106180218820c6003019350fe883f401f47c37a017a203d10ee806e88174619d009d100e8824d004d43da3878d038d40c6a1a340a35011ac38680da20c350d680568f021a01688734419a009a20835800d07f541faa18d008d1c01a03ea20f5103a803ea86d461bd40bd501ea82d400d47e1d501dd506a88154065441bab04a800a8879441ca00ca21a51c14a004a21c51062802288214600501f9107c881e406e4782e400e443b220d9005d502c8c3320132201910cea04eae01d41ed5076a87a401b541d2303480d4886b5415200523e1c900ad5016a8324073540923066a026a8224401203e2383c401c44362218d40b11046ac062001aa1f5507aa03aaf0daa05aa80d543a201a22051186440244402221e100e11c3aa80c220d550d0802aa82846195409550108805507047f8795039540caa1a540c110208c14a8102200110ff0012a83f870e2a03f086f8417c018aa03e181150215400aa1de00de1e05e019e104f0807807b843f2b0770037083e5435c00f2b86e502e5415c202e01ce10670c09c0072a1d9506ca02caf86380238401c21f60199507b0c1328032a1e95074a034a86a5703b0054a80a5436c016c21d6183580158432c21c940c95e0494089504b08025005843cc30f8a0730819841e2834c382980098438c20c6004610430c00c00e2a1b1507d003d0fc1628374203150e8a068a82e860514191501d08245004543c2b8385076840c2a0da01a1502d0c3340134201a1050a0f50f0750010a81a843540382a0aa180a803054082a08140015c39403fca0ca107f204508028607e41f21079081c806f97c36401642032105f201f2874860d201de506f281790679704f200f281484324012421ee5804803b940dca1ae40ae5e02e41ce50f108388018843443051001108708419c809cb86390239401ca1f640f650210c0ec836ca082105b201b2fe1d640d65001087f00159432cb04b200b28799407801cca0665c34c814ca02650e320632877060dc005c10ce082700070787b00119410ca00640ec10360c3f481f4a07a50dd205d2e1ac003a5056080b007304198302600c60823043b481b4be05a419a504d2806907a941d4b0352006087d041e800e821b41c168006821aa5055201528729601401e410720819003297812902294148200a41f250792c0e48364a02410e200620e04400b2501928210074941a4b00200292864941248024bf0f120fc0838940c481f02078186e002e0407021d800d8102c0e19801a250512808907094184b021204c08209400483f8bc1f880f8a1bc500c00f4083a0606800bc501e287710371702e20ce282714038835021ec583b102a0405021c8006c5f064002408220401003e021ac582b100b14398a0cc404c5c3188118a00c50fa2078081c061b000f4503a282c000c07874003404368a0b4403450480c02003a8a0d450f000300e05441a010ca28251005143c8b072203228280404003803ff).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2dc98662879b26b9308290eae49726111a0a729ce4c74b42a5a09be98e4c26743baa15d50f8a8d0226d931fc7051385eec3cf61d170a8b8c38279931d170b4b82a5c3bce099d0ee98cd2415461e230a9187f7417661fe304b682dca6693099d0ee98330c2d861fdd05d9857b44fe129498b76873c262931d6d05b94852615160b4a9f24c56a42fd12e4984f08231414da1f5104844a926133a1dd50aea8325458930c550fee4d1263f8e0a270bdd879ec3a2e15171d304fe263f861d5c97c4c7a742ba60c9d0636858cc10461e250fac8ed042de61d7d04c94e626172617f294c4c93042a2d318999048753a43130c01063085e843b0136898fb5879924d1308550b6a4ea262ce215d30fd6821b46e121cf117048232c11e6170b0aa5828ec14e20c8d05a94dc262ce215d30f4487bb418e216331ef08552a5a13099d12048c7c24a131d150b464e426174e166712c84c4263a320b290fee4f8263b7a1fdc9704c59c459e215d29304c5a1c7413087b06234a8262f760ca69904cadc4441308550aea4f0264e2229b10e8c4d0262caa1fdc9204c309c2c4e0a7b0abd8779c2b0e289097f8c550c3ac60a7293f8c294c2c4617f295f8c2b1414e533f1840087a743fca080c96f8c300413aa09b50550823043b0131f185968775418020b2d13b84dbc6112a1d809378c3004133a15b50b5a83304177a2eb09678c7eb410da3b909278cce4439e138f18fe38309c61e317bb053d8745c3bce29709bb8c77544ee32a911db8c2a543b012b718fe38309c2f760a7b0e8b8d5c63bce2cc092b8c54c42e013971853d8309a52e31da317608568a42e3099d13888746470e23bb10b7e8a9c613aa0bbd0fee489c6118227b09e38c7d242c221e509a38c2cb448e317150eea4e1c6180227110e8c8eec413aa1df50b6089ec62e421d809dd8c3004133a0c55052a8f6c63fba08a90ec04d6c62ba6080b0605858ca53630c0104ce82ca43a522eb18fee87da43b0126b18600829843f421d809958c22b474a122b1860082e8c2e6e098f0f8f82d7c3afe0aff05ff8733c2d7e1d85053087e84115a3a510ec048cc63d3a15d3042e831742c6525318f2787a0c3fbd29318fff82f9429ae0bf70e7782e7c18be1e5f0eaf8f0c46fa122319a188300278630c010b4f8d0c67b0217670abd831842f42097b0ec04ff46177617bb0bbd4df463a7221d10b4f4ef462ce20a710638828247ba31e890e784b7462ce215d30b7682bb453a31cf10b36858ca43a30c01063085e843b0226d185dd831ec12f617bb053d855ec13ce17170bb38e3467c022cc09468c2eec18f6097b0bdd829ec2af609e70b8b85d9c598133518b818780c3fb93d518bb387f725aa320010ec04d5462ce215d30465874ec39e21633043682d8c6bc1365185768fe424ca30af30f324e94612f62b0105dd831ec2f760a7b0b0b85c5c74c138518b0b87b4a50a3089305664c14639da14ed1fc8c59c42ba60a6d06368ee4639e2163319c8c7b2c2b1608ba9ec8c7f842fe12d918ff885fc26b230c6d0b19496463ba6081d13d04a646133a15391388874642b4608a91b8849a4610e63a918479858ca5523099d0aea8775412aa26609648c5c2c3d35349184ce82a1c13ce28918ed18c2462b4627110e8c826f46e2316fd0fee49c462a7215189d88c7ecc3e852b118aea877542b461da3057e87af43fb925118bdd8279a722309e70ef385eec14f609670e8b8245c7341261185dd831ec12f632118bdd829ec2af62c118b0b85c5c2ece30e09c08c21b43f5a30118e7887bb42c653fe18b38855243a921cf093f0c574c14361d3b053a88f8615da16329ef0c5c2c3a752de18f45824ea6bc30a8d0b4e8326c1116165a98f0c326c3cca088b0bb54bb8611160c9a9b70c2a2c3cb526e1853d8301a75c315d304c68226c1936170b0445874ec2c761633058982d4a61c3099d14b08774a7ec317bb0e8b4bd86152a1dd49bb0c25242f9a09650ec682dca66c30ca505f6825227ac31ded04a44b586133a09d30f6982f8c7241296184e987b4c17261f9305d98278c3fb92661864a87f7274c3099d0ee98274c3da615e305f18a084176524618ee98578c2ae61e4c9830ca6843ba5206184ce8274c3da60be3151049e86189a0a4d0f3985db267431e6511d0c589439e13da18bf887604180e25a1853d831ea734331210ee94a68613ce1de70bdd829ec3a2e09171350c274c3da615e31a904ca863ba609670eb385eec14f609e70b0b85c5c2d4609d30f698578c7c4137218ee98279c3bce17bb053d8259c3a2e091719104d48617260bb29290c7e4c3bf939218fc987f7252430cc30fee4c4863da62e211f10c27cc17652e2184ce8274c3da609e31510c73f43fb9322184e98b0847843167305d94b086133a09d30f6985af450431d930fee4c0863ff60c070bdd829ec13ce1d671c608768a578315d30f4d874ec3e9a2dc18a76858ca6b8309c505d94970610da168c9ce0c7eb42c6529c18b858296a63831f19056187f727d831e230fee4bb06133a1dd3066185b0c5d012ac184fd859426583166d0b4e48b06668215a29e60c5a442fe12cc18ed18e3042b4524c18f3d8289a71831e2304ce8774c3fba08c317a0c548c176537418a9189d062d860bb29da0c20943b521f5899a0c26743ba609230e9187f7411860bb29ca0c2d142f92159898a0c30047f020a7b063d8759c488217e70abd827ec448316510f2887a44688308110ec049106133a1da30ad182b0c408309230fee4fe063ce216fb0603859443ca21591050885fc2470317d910404f606133a1f03048187f724b03099d0ee98768c2b460ac30f618ba063fba162305d949a063ce216fb06038271c3bce16510f288768c142217990bf8829243bc920818412876a42ab12f018600826743a520b291c004ac062af617669980c20042ce21cef060f85c0439e20c8b1480c2a2c159531018b56831fc7c031dd30f058542c176526018f388774c2b8a1dc504b285fc4176615910e918576270031fdd1400c7604600317671000c55ec12f5) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x25158e8b8b302722b08010f4e82b244c2921158545878ea7c2b1dd30ab9859cc10992615840087a74199217e90fbb4885616461ea29e0ac791c10f60b169a0ac2ecc3fba3815937c85c5a502b099d04f38779c2f760a7b04b38309c3fba16550b6a4cf967c4a09b491f2c5eec17753de58ec08b796164637249af2c7714176525e58ec0854843c420ad898f2c55b42fe121e58ee9873dc111e158f0ffb891c43f8e0c270bdd829ec3a2e1de71f008568c3b461d2313a0483962f7609671c784bd963e3216d89bb2c7f1c2f7609670e8b8f80471e1236593e48579a7acb087b054b4b5962f761fc71104495962fe23965844b855ec2c0d31658fff825fc2e9e09830f6f4d9963d860bb29332c748c2d453a658511825d254cb1d190b13855ec2b0d3c658bdd8591a58cb087b04634d1962f760a869232c2a1c70cb17bb0fa34a196100208410fc0821e27f4b2ea50ffe875726f4b0b43066282662774b1dd304e987b4c3bc635209ed2cdf143c5d2da58be48573a6b4b0b451ec249696754a1dd29cd2c774c13a61ed304f18d4827d4b1f19056c4ba963d3a0c190b3e85fa2754b09f30ef982f32654b173b1ad848a962da209089e52c5d0413ea1e210ec0492962a4615a304f385eec3c4e0ca70fea8ac926e4b0c010f10854842bb12b258af685bd2664b39c91c948f4962e2a26889692c8824624a220916128c822524b17bb04b34c4963f8e21259fb08f8027c4b1da31712c5c9c6c4b087b0af3498961766152304d14a896598232259fb08585a444b318911048b09612ce34258bdd87f1a484b0b230ad14e0962e16154b06384c0963d860b729012c2e24124a163297e2c5f243e9d37c58be48733a4f8b1e710bc4821243bc933c58b4e88f166dc2092a9ee2c26743ba60be30af18ba02738b170b0f954a7163dc617b898e2c774c13a61ed310308578c13e61d6705d98cb1614f617169162c550414e228990ec54d3163ce20a4d159482132518b09d3103085f8c17c609670bdd82c1c150e09a90e8c4cd162c2e15170bdd879ec177609671a224e5162ce215d3064582a2c1596173b0e78858cc2e8a0a251ec24c9163ce21dd30f56856b41099344584c38f022488b08010b808cc043e161ced13948222c105537858b388232c3f9627690e784ce162b8609bd0e8c4f61616160c8b0b8582a2c16d6173b16fc4c616137a09a890c2c270c10b13e858f54821625d0b39710ef34da163f5217e89342c2d142f9217e91942c58ac3c56170b0445876ac18d63885859c85ee2510b170b05b54c2162e160b0a9042c7d143cc93f0585b982eca5e0b0a730b2d8222c15753b0584ce85da4621133058e8b85c5c2f760a7b0b0b8759c59513905843585f6c3dc60c789082c748c2c461ee89702c58cc7bc20a5a9302c31e410d60c6b0b858222c3a76176b16fc4d0163b5208251ffc4e016133a1f99052c826f43d513ff985a285f242fd227f98b15824ac2e160a8b0e9d87dac5bf335b10f324d7e63ffe31f90a6785a0c3c9d31f98fff87a0c2b061dde977cc2da42ed23db0937cc29ec3acd3af9857b8314c3c1d32f993d48245a45f30ba10ec04f3e62f7617a6967cc7ca43fb934f98400859c43d3a15d3058582e2c129608cb0fe5828ac3d560a1b0aad8536c10761d3b0add8a4e42cb6095b04458562c2b9608ab0ff582aec29d630b912dc873c4118a09091adc858cc15da1e25041185bcc3cca09750fac855f414421d790eae859a42e021d43192c4d6e6168633e892dcc20043d3a15d30b76858944ed224b90b1983314168615990e9a825042e7a170106108cea249731e9d04118d4e42de530b98b3887a742ba60c6d05368ff245ba216330e788208c2de627691a9cc25d43eb2174d18744a4e62ce215d314b48e0e44db208ed064e831b414da3fc90b19873c4104616f30aa689da2707316710ae985eb4193a16ed0576873c42c66382905a18fb643d16081b0e9a87c342e1a0909053985f2c2b1609ba9f6cc2f2c3d7625c9048449b66100216710ae98be645f1216ed05768b74439e216331c1482d0c64b2170105d48ed626eb3150504128799276b3336916ac8206c3d160bcb17244b5663d3a1d35049a8e46410ea0a730b10874f42b620b15048485bac15161dca992cc20043f921599055585aac3d16158b05e58306c12121e410e9a4be66100216710ae98f7a42c4a16a50f52820943c4a3fc90e7887a4c2c660c9d05a18c0643a6a0935043a831d461320a010ba8831043e6209090fd88572c5133088b0ea54c26610021e9d0fff85c04543239190539874f43aba0b150bbe82bac2c062519844582b6a72331e9d0b5d87aec15161e8b0b7582aac162a173d0acc4a8663d3a09590534826643aba0aab0e9e87a2c3d760a72980cc206c18361e8b0ac582f2c3d7616ab04848cfa614e61db90acc4f7a62ce226e90e78829b4118a1f5104848572c1116176b0b82879924dd31e9d0ae985bb44ed20c9d0636858cc104616f30fac825d461d31cf905be8264a7ed316710b128b92439e127698b7682e2276d31d2b0f558eca266d3080104d0856842e012d698ed48209415f125698f618771414b12969854e85bb4775121698ee98259c3ace32a10bdd829ec2c2e17170f698274c17263c209a34c7ff4485124698eae85ff410312869854e8cea414b608230b858286c12e927a9853d8779a7753169d1b2882a72675315d317548d6443d3a2ea91ad88327414b6170b050d8556c79512ea98f4e82cec2e76088b05458586c16b63ca99fc4825d25953099d0f698bca413a538a98f35857e2515335b104158222c16753f2990308568a5e530be3042987f724e53173105c44eca6163215589594c2c242fa1332984f38779c2f760a7b0e8b8245c74c139298496874b410fd312984ce877542baa0c951a044d8a63b4626298ad18330c7d812a298f388774c135a15ad05e64b0a63c2e087b0ba3490a62ffa1d5c9c14c59c42ba608c506628ee427f9316250f128fe426f9308c50f3249f2610f60a9705b94af262ce215d30fc2821143cc9) (ReplayFast.packedGroup 6 0x2ea4979ec548c1545373d97f6826724e7b3275044e4ecf62e0228750fa94ccf66a7a1670919ec5c2c14760b52969ec7d2c79a9353d846588e84727b15d30e9d856ec2de616329f1ec30c418e12e3d8b9d85c0415160c8a9d1ec222c2b952a3d8f12858ca647b16710ae9829143d321ece9a1ec7ffc48a9243d859187b62707b0885054285b3a607b0a8b058d480f66f5a16509feec2c8c13b12fdd8600820743a421e5505568775267bb1d75042a87ac412912ddd8eea82154155925dd8f08876d273bb099d0ee98298c12c609789f6ec300413ce15e70bdd821ec17760c4712f68760279bb0a59044c8d37617220a50926ecd0943ff538dd9e7c87f1a51bb154b0ba585c2c3d16155b0a9589c524ebb26b11e044ed762e1638a895aec215413a9335d948082d6a46bb099d0ee98548c3c46341492aec2964783a1da294aec556c75da0b5a90aec3004133a0815050a8267c13863b1c952ec79c43ba61e110ed18279c2bce17bb043d87fec2e4e37ad0f56876b42b69379d8600879c43b221e490528859443dea08110e908e6b24b3b2de10a954e67614a2299d8bf3855ec13f5219d844c87e627d3b0b91044c4ba7618021e710508820442fe21d810ec88755413e92c9d860082674102a0a1504da4a27615f61e50984ec7a2c2a55209d8f08856d27e3b1e11052c4bc767ec208469b8ec216429b21de49d8ec784467c92b1d8af38e82410b1231d84b385d9c2f76157b0543825ec7eea1d18988ec2ecc158626649f0ec270c3b452e1d8f4e87ffc14061f3d0eae4a8763d3a15d3043182032783b3a090af34b0762d3a201d054e490763d3a15d30bd187e8c16a5201d843687eb464e92fed9df687f726fdb17910e748576277db09670eb385eec14f609e70b8b8f804134525ed8654824442cb129ed8f18873c263db1e9d052f82d7c3ab92eed861085c026ddb0b0b06458ebb62e160a8b0565889b245db15e51bd687fec180e17bb053d8279c3ace376d04e182c8c1345376d84ce878fc133e1d3f0fee82c8c158609a296b6c78441386165892b6c3004133a1cfb04f3859442b4609a31cd6822f42a421fdd16da881d244db154b052d8b1b67fea169c9a36c2c8c17220a510e7d85eec40db1d870b2387c6413b137ad8f3885d243e9217f095d6c7fec140e17bb0f3d8211c3f0e0899052c4e6b618021d811fe887982435b17510e784fab63b2217f09756c73ec3df617bb0f3d8745c2b8e2c8c9156c2944795b1cfb04fd85eec2af609670e8b85f9c598120ad8f328302414e12f2d85a087e626e5b0c0104ce8329c12ce1fdd060a828543de92d2d84ce8760c3fba29250e734a4b62ea2312d849885c02425b170b0aa5829c25c5b0b9105918268c686a15d89516c761c2c8e3ea49116cd734785b1fd90be48ba92685b0c010f388750414221e610bf8854843e4a26010ef249f362b5217a90434822bc14de26010e92877926b9b162b0a9585c2c3d160b0b10e6c232c2e96300c9766c226418b136cd8600879c43ba61d410428828443cc209950bf885f441242336105d98771448c21de5042c87c9411313b4d8ba2829b43dc2090891a6c30043ce21dd30bf182b4c17260c5305d987ce4138a09790ef2879e417a21dd10b54879842fe21ec30490878843a421e491bb04c1362fe20bb305c982fb42fe5378d8f38829442b2217f10ae28779411b21f9896c6c754c14160a85179a82d242dde0ad70b6f821dc761a17530fa98544c2ec62a0d11984f2362fea0a9c9646cf8043bc9348d85da85fd2491b0c010bbd8211c3cc20b410b2c4fc362f761cfa9786c21ec15f5370d8b858556a4e1b0b3905dc4ec361476153b0b858562c161608cb0fa58c0324a1b1dd30e8b85a5c7c020bb30a91857b42e4a17f29306c774c7c0226249506c74ec2e7608bb0b8582a2c2b16154b06458a0363d96300d85388a25418e13ff59de882a725feb0a3b1cba878ea4feb15d30bd685a7414b61e5b0b8582a2c3a761e3b1cfac5d4c3ea631f58a8982d8c2c653ef586008259c2ece17bb0abd873ec150e097b1e7ac79442ca2151911388746271eb099d0ee98310c14861ea29fbac300410c222f89bbac2eec18f6097b0bdd829ec2af609e70b8b85d9c4b012575863688f8272eb170b05458796c2d3a0a9d0536831b464e926758ae987ffc3ee60a22993ac59c42ba608cb0e9d8c04268eb0c6d16e0491d62d3a3051054e4a1d61616170b051d481d62ace1d67043d829ec3c8e178713aa4aed6133a1dd30b5e859cc18252db584ce82c5c2e2e1f17043d829ec3cf61e470eb387e1c63821ed89d5ac59c42ba6155b05ad85c2c15160a5b056585cec516b169d054e829b418da3010979ac74b43fbd3735912a87d1a4e6b1fff0b158736c2fd2081905148200a5a6b099d0ee985af4118635210a694c4d6191217f0909ac57b42fe53e358f388774c3d860bb30452877942b8a1d990bf887e4413b134359e328279a486b099d0e8b85c5c2f760a7b04f38759c408215a293eac31ec77ab32c51f004af563b4a1fa505328f7566b623d850e9d822ec2e16158b0aa587b2c79a93ed5852d89b543cb536d58a968553a4dab170b054582c2c11960b4b1e6ac20042ce20a7106388234439a22f14986ac5af43fb920d59caa8279c5eab17bb05dd886224eab0c010ee9854843c4237250f6c822946cca1f1892aacda543d39395590c4831ec12f60a7b0abd85c5c2ece3e0111604e9562ce208cb1b8a8de1244ab17bb0b0b4f1563e220a311bc24d1563f521700922ac58ac39b62ea504018306240ab0821040c4fe5617da1d231cc44de563aba08031dcac556c2e161cda99cac5d143ea21e650fd88d65617721779059c4e6563a9629958445831aa632b0b450f4c48656124a1e649f4ac28f43ef208789b4accc541629269585148b2542fd20b79059c48a563b0a32b113584b2563d3a0a290bdc828f4183128958400859c429a21f51178ac5c046e2b0a310e7849c563d3a3fa5060c4ac564aca0bb2998ac5cf42c7a0c189e8ac31b414e52d158bdd8d45612ce))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2e8b1ec28568c3b46322b1b1585eec5996222a9b15c2eec12ce206114c48cf4a64571d851115ccda42e9d3c2b8400859c47b9609610eb082d843aae1d3717458d6c43a760b3b0b858222c3e5609ab18994f72e3ba6334b0bab87bdc3e3e0b331ec28ba2c6d962ecb8ec289b2a6d973acb1365ccda4189d3acb8ad18768c599617bb05dd886ca59970c0104ce82a1c3f8e16e70e8c8546448e215d504de85bf415422f010ae14cd2e75a61e9d0ae985b943d0a1d851c25825742f461fa306318733c16de3369058587c2c2e16088b0435825ac2f7215e90b7c4e12e10021e9d1ad88f6143a760b3b045d85c2c1116158b0aa58272c3e56086b0bed820ac3d96248b066485b243f3a29c49745c279c47ca24329345c300439f61fc70b28877542baa0a950f9087602491708010b3887a7466d21f8f1085821c4126216310b80873c42f0208411da689814720a094f049e8de0c2b32178e9085c20042ce209b10a6887d442e021cf10ae082e2439da22250ea74d02e6b623d850e9d822ec2e16158b0aa58a0325fe71e9d0ae98facc12ba17a30fd18318c3a6e17370f8f875fc173a0c5d05ff822b47ee6154b0ea585c2c11160b0b0465879ac18d624f31c798c6ca49e723731c79c7a1416de1ef9144a87ee27ee732730638829c446e61d850e678becc7ce5237391a98568c638a16170a8b85eec3cf6096705138a9227ce716710f4282dbc4ce70c710fa88a9ce2c621cf09939c8ac4452a0c7105388becc601a0b0b0b858d0f47b4a377510c44bece10021fff046582b2c2e160a8b0b158736c687a0c8b04018590440aa170098d9ccac4431121b384b38f74a7d6735b113fc8f6143a760b3b045d85c2c1116158b0aa587cac13561ecb1f9982584172e300c9f99c20042ce22fd30eb082d843aae17d7045b822b46266353384f385eec1776218912194c4ce3ba615a30ed18770c1286175913298595c18ae1d230f6182b0c486a0bb29219c279c3bce17bb053d880ce12ce0c2719e94bf4e73a63bd3146949f4e435a17009de9c76146ea52bd38f18831c267a73771060048f4e39da0ccc9ee9c568c40c215170f3d8c74a73a73ed304878c03263a70a2710c48a9227da728d304568eb4c3dee300c9d69c8d4c2b4631c5168a8585a79a71ec3056188d7269a726b11a484934e2d860cc311ae4a34e3b1e300c9869c3004133a17290f948bac26ea73915180649d4e2f761ffb1bd64ad4e4aaa1d3499a9c76a43ab123539b908cca472223bec9aa9c31f43ab9255384ce8745c2e2e17bb053d8279c3ace29210ed14994e100216710ab082d84133122538ae985dac2c7630e30f324914e3d3a1d3b0b9d85c2c1516162b05ad8c84c10320c190b2b85ea46b9123938414830627b273213148982a2c3ad61f6b0b9d8c58a63271e9d0ae9821cc3ac6267c9b49c20042ce20a3b0a9d85c2c2b160b0b046587d2c39e20a7106388c24e2ea225709049c7a742ba6162b0a9585c2c3d16155b0e9d824ec2c661f530ba98758c2e261d5c9489c3064105208010f4e8306410321fc90bd482ea477c532138645824ac16b60c191a09c20a473c5241384f08de92702708010f4e8306410321fc90414821a43f523be390fe8757257c71d230b6c4cf8e168a1e650fb582a2c125625e38be48306273c71e9d18fe8757263c7097b10c44878e1802099d05dd8789c194e09670ec087f543fba09910eaa8788c13e924e38f4e8296c4efa1e5a9871c53cc2ea520e38468873c27ec70a3b0f1d85c2c151632750fb58df2266c70a890bac48d8e2ce215d30ec4824945c0a089c9cb1c84b43a7529638b6182dca62c715d30b1985494198a1e649b31cd30c64c61d370ebb8c30a64c708010b3887a7473460b0104a882d443c0229830b1d824ec11161e8b05758326c2a560c190a71826343d1a173d0bd687452734708010b3887a742ba630c30e80875842ec216010eb88a60c1476163b0f1d824ec2a76170b044582a2c3d16158b0ab58286c3a36155b0e9d82bac19361f6b048d8796c2a561f4b060c8206429c63bc30fd685eb42c6637c30ace82df412fa20230579853b43cca33f10e8a87ae4131920238fff82a742aea17f49be1c7a744f870a290eae4ef0e3d3a089d1ce1875742e7a0a8d040682d3418e139c38ae9821a42f522ac30579853b43cca33f10f5c87a32558715d30b198549441093cc386148e3f43ab934c39c8a854ac3d16093b14c14c30e668639829061c59c410da1fad100e873c4466209251c9e4cd0e100216710f4e8574c2fca1fe50aaf8a60c1476163b0f1d824ec2e16088b054587a2c11961d3b064d87dac2a560c190a7182634151a0a090f5c87eb4630537838f088794439f609fb0bdd855ec12ce1d170bf38f804640539839cbe8a60e29c61f5298c1c73c4432a16329f41c7a742ba617530fa987d8c16c61d5d0aad82d6c2e160a8b052d85cec7522089c9841c574c2c56152b0b8587a2c3a76093b0b198544c2ea52303860885a443b012d038ffd89444180e1607053d855ec3ace089719014b80e112e29709b01c5eec4a2926039f868594274071de50bdd87b1a64073d8114b84880e4dc21d669e01c761c2c8e2f649a01c2eec12f617bb0abd8279c2ece3d810ed14bff63d3a162b0a9585c2c3d16155b049d890743ab92dfd8fb1820a43ea6259d060c4a7f6198a163298fecb3f4100121fd8fad85c042b16098a9b7ec58ac2a56170b0f4582c2c45fb08cb0ba58f35259fb0c19040c87f2471fb0c690b804a3f63d3a0a1f058f8af2416d61f6b13bec5c2c1516155b0495878ec3aba367d040c4d5f63ec61f531cbec28ec2a76170b0ac582c2c11962d3c9b3ec75f42ea5267d844e875746e1a0a5a993ec7a74677a170b0aa5828ec483a1d5d05ad87d6c1516158b1dde4bef63d3a1fff1bca49ef62c4a1f589ddec2b2c13163cd499dec7a74161608cb0aad8f3543aba1f4b120e8c6f62b16153a90dec7e6c10b6170b04458552c3e160ccb1e6a4caf639a222c4915ec7a74687a170b05858232c2ab63cd50eae85d2c613a) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa0b06428799416d6176b0fb585c2c11160a8b05858556c18d60b4b049589c543a5a38b7840087a7418e20a710b2085c0410422c9512344ecde71ae09e70bdd82eec43122ad6969bc8b1c744e2188929bcdc9c46a615a312c08c89463893e378b8582a2c16160b4b1c2b4e8de7fae0b0b0f8585c2c11160a5b0f25826ac7bad38378f4e820a418320c3d0f4c4ff5e70ae154b05a585c2c1516164b0f558796c7baf2189156b8ad5c13de39d796818a75e5c2e31d78e7d827ec2f76157b04b38745c2fce2970956bce35c13ce17e70bdd855ec3ff609fb18cb4e35e2b4624250ee1874bc7eaf1d590bac8dd5e17520a9093abc2ea42e013b579b018d24256af17ad16f34cd5e6aae09bf0ec782ffc7ba935578f4e8574c3e5a2e9704ae85e8c18c616bf0bdf8915c74af167105858322c2e160a8b0aa582b2c512d24579fcb8e15e10020a710638873444ae13f978ea58222c18d60ad10fdc4ee5e13ce1de70bdd829ec12ce1e871f4b4d65e39b61edb0b8587a2c45f9319786008f45c3ce13e9793588c05a5d2f16711ec28d6c43a7608bb0b858562c2a961ecb1f8b8303c2c1e28978538831c43c6220e29f8bc20042ce20a7106388f354167e15310f1889f4a7a2f37ad0f288594413221d911ec887602622f16510e7a827527c2f15090fe84b85e18021e711bd68f1c43ca21651118185fc2782f0bbb063d85eec14f609e70b8b8a5c2602f27111869874627fcf09670bdd8df9e13ce27a693f3c30043e2a08a919638275247cf0c01177c826725bcf0bf5047687c724bcf08010b388aa9c75ce2ce704a885dc43cee1d771b134eb9e2ce21f71061b874dc5c4e15d69673c59c42ba62f67062285bdc143e0b1f15dd8327a5ecf3b670ec7876144a4d3b678f4e8c59c3b3a085d0b7f822fc3d0a1d850ab78f19c3e9d31678f4e8e69c3d0a1d8510938a19c173a0c5d0b5f8733c78cf0ad11ae6829c47f36386798428552a50cf3d851ad8874ec2e16154b1c5d4de9e4312314093d3c568c49a61da295d3c3004133a09e70ef385eec14f60bbb14d34e69e17fe340a94d3c259c184e1dd50aea87c54112a1fdd04aa87602554f20a704df8327c116e17770ec782ffc2dfe3dd49453c568c6e821da29053cff1c744e3b2710c44dc9e598e1dd29393c5b0c7c413b2784b08565c172e0b570b1b85cdc7baa1dd69293c2c3c2d1e27f91c8a4c49e732a1fb89093c2dbc2cde2e2785688d89e72c635b09313c871c13393a2784ce82eec12f634030bdd855ec13ce16170bb38568c13a62ec70f694ff1e458e17850eab82edc3dee1e1f0f8f8f75417dd3dc784ce8274c3da628470613829ec3bce21c78ad18768c5d8f1cfd186a4db1e180227110e8c85ca4658f0aa10ec048b1e3ba62b471663c259c3ace17bb053d8279c2c2e17171fa3c568c3b4609d30f69859cc7c412b4784ce8fe1c2f761d171f238245c2a2e0a7b0f3d8779c144e2b109f23c274c3da639a114238ba142b452a478fff827fc126e157706478547c11fe3dd5055f4a11e133a1dd511c3857527f0f099d0fe38585c3baa15d504e987b4c470f15bd0f7e87f725b0f1e9d0be48d014687a1719061e8c652430f1fff0b068c81c13fe09370a9b855dc191e151f0e8f8797c12fe08ff0eff8d6c47b0a08ad0e9d822ec2e16158b0aa587b2c4a0e300c9183c8a54655617bb04b38d81a4a0f1fff0f508981c656233690a67887ac6c0f344919e94981e3ffe1d8519b48533a640f1e9d0fff8e9ec2aba1f570a6b85edc11de1cef05cf8217c2abe179d052e87d7c6b6227f90456874ec16761f3b045d85c2c11161e8b0ac58552c3e561cdb04d585cac3d9608031b3d8293c62f61ea111b98ba2c2dca1e850ad18768c10de1dc304a18d5ec2b9e2da50f4c87fa43b5217189abdc326462820b1919a985cba62f7167111dd87a1440b6086e9b3dc8a543b0a23729d3dc59c42ba63ddb0bc283114148a155705ab876dc2dee081f050f82c7c193e08ad1f1d88eec57771d851edd8213a477731b311b94f6ee3d3a1e850bd78fcec7176154b0ea585d2c2e16088b0f45879ac2ab60c6b0a958b25447361d5d1a5dc31f42cfa16f89c5dc200414e20c710a688c4b27e771e9d058587c2c1316170b04458562c2c56086b04b587d6c592a1d5d04348206418fa16f89f1dc7a8446e62e8b0b7287a143b0a15a30ed185ebc109e1dc304a18cda416161f0b0b858222c3e5609ab19a9874bc62821ecf0be48c8f27bb71e9d0ae98926c2cba17830fc18210c186e16370f3b8787c14fe1d9d042e85bfc115a3e5b11b98ba2c2dca1e850ec2855bc3e9e295b19b482c2c3e16170b044587cac135633530f578c504185e2fc50f4c4a56e6b9a2a9b134d830ba7cb716710f5088a543e9e3ad30f42855bc6b9a3f9b05858322c2e160a8b0aa582b2c40b7267305384fe6e3ffe239b04018736c3db6170b0f458873247370801040c830643f52259b861485c0273371f2b045585c2c11160b0b04658752c6019269b8ad18f34c3b452a9b8fff8bf1418321e990401894641155249b8400859c4563609510aa8875dc6b621d3b138dc5c2c2a960870958dc30045fe61ea11b95832dc116e0a9f0fbf8763c17fe35b11ec2874ec167608bb0b858222c2b16154b0f95820ac13561ecb107582cb410fe33690b6789bac515621eb1a4885eec3ff637ad1a8a8779c2fce0a7b0abd87a1c13f63cf490f5c759c7dea2eeb853d8301c6f5926eb8400859c42d0a1f6f0e98821c429a21f510b80873c42b821ced05c4483ae5d1615a30ed18770c12862fab0b728f5ac66d216ce9eb5c89ac17760c7b04bd8ddd42f760a7b0abd854bc39f60a870b8b85d9c58d6334105d7489ae6a2a17bb13454b1ae3ca21651057082c442b321f5905e4856a412312fab84ce8cda42d9e28ab195585eec12ce1d1719e989604104e1627043d855ec2e0e15870e8c85464532209bd1869826a265570c01054387f1c2a321dd50aea82a8476e128ab85dd825ec2f76157b0bb38d2426e571dd304568f0ac2fae08370487875fc3a66) (ReplayFast.packedGroup 6 0x53418600879c43ba61d210490827d4154e16a7043d879ec100e0b170e8385fc4176617ed065282522c2831e8904f65050610020b0b0f5585c0417520b58bb20c267413861e112ec09d104ed020a51134f8788c16461cfb057d910042f76087b055e8b27ae883099d05c887644cf0227a704d18788c11ea4401065e82af4136a0b27045385eec2af61d8705238bb32cf031e7104f38579c2f76087b0ffd8761c188e17f1044c8571414b15d818600879c445fe4681052887944172209910ec88e6b416822d6d062c85714113217f10fc3879ec140d4e8192718c8faed0309c30f088e6741345468184238311c2f76087b04b38579c577e1e2304d150a062ba676010f768a7f43cc94c8184e187844136a0b270b9387c9c114e17bb043d829ec2af61d170af387c1c148e260d0f54877142cb157018f3887fec7d5a372cbd80c270c3c2209b5059385c9c114e17bb043d855ec3ff61d87057d8291c6f5a7e00b280c21b42fc20c2904e885502d2030b450f32524062ac60ad2b880c552c2c566800b080c242c2c160bb2bf00c78442d8a3cdcb700c7944182230febb00c59c42d1209890ec48dafc11395a018400859c42ba616890e78828242ea2089d0b8082bcc2a6209ecba00c30643b721f52b200cc2fc4725440184ce87f745a5a3fe6b400c20644bbe0c18b800c58ac3e560b6b0bf48a67c12b21e649bffc59c42ab60b5b0b8582a2c14b60acb1b8f822726bff16710aad82d6c2e160a8b05b582b2c67412eff8ee98241c3a2e09490bf682eca65ff35cd12f148bfe13f63a7f0abd8780c2fce27a69c7fc231451ff086d04844c3fe18021e711e388594413221d911ed04edfe2ca21e5104c888dfe18221d809ebfc259c3ace17bb053d873ec180e319698bfcb3042b46096718108d9fe2f761cfb18cb4e9fe39f609fb0bdd855ec12ce17e715df4d1fe3ff60c070bdd829ec13ce1d6715df4fefe133a097b1468855ec2e063d5095dfc26744f4e17030fee4f6fe3ea21cf096dfc556c16b61f5b0b8582a2c2b16154b05658bafe1316300c9b5fc59c42ba60c1d043687eb4404a1cf09e5fc59c42ba616330f36853cc3c121e64985fc59c42ba6162b0f15824ac2a56170b044582a2c3d161d3b05cd87dac3cb6093b0fa985d4c3ac616330479853cc113a1e650f04879b2647f16710ae9858ac1256152b17fe85c2c15161e8b184187e6c3ed6093b05e987d4c41260c73043987994113a35df8ec4827b24bbf39cf04004e77e11160c6b05dc4c77e478a0a9c90efccb7c2ce13edf852d8796c6dbf170b05458232c1696300c996fc232c3d3630df0e784b37e3ea20a709a6fc7644129124df853d8245a71bf0a090f364a37e624e0a70986fc78c447a520df8e68829c4131a2ee10ea549d7e10da08d10f464ad7e2e221f5899afc274c4c4e1ed29eafc77842b312d5f85858322c2e160a8b052d8c57e2e76215f8b4e8fc7c15392e5f8e9d8d97e3cb62c5e932fc556c16b6170b05458296c78bf173b162fc5a74153a16710ae9853b439da29d0902fc270c3b462e25104e4de7e2ce216090f0485662573f16710ac482a42473f08010b38873c4633e08cb0fe08e092533f17c918ca4c67e2ce20a910e788792c11160cca934fc270c3c222a5d1cce8768a453f16c305b6876d2593f1d8706238bb32493f082519a94e27e2ce215d31ad88a2d2413f0a8b19524fc7e2ce238110ae94dc7e3dda1cf0938fcd6c42d3a35b116e882a72463f167105858322c2e160a8b052d82b2c2d3a0a9d05368a5225c3f09090e784d87e2ce215d30a7885e143f0a084506228291416ae1db70b7b823bc103e0a1f0b0f82c7c2e3e157105b885f4c3fa6264f04428f9bc46de0c9f0e85874e46ddd31ef8638829c47ddf15310a6885c026ddf16ef1cd7895bc49de0a2d0a96824b43bde3d250bf7493be7b76336f0ef78fdbc746e17ee9fb7c7cb472de1d1712a985eec3f26385099b7c22b44775236f85058ae3c3cca28850aad495be41ca1fc69cb7c7cb46e4e30e1197c8c80a7cdf1e9d1f678a0bc193e1d0b1edd85bbc695e31af05858262c2e16158b0b1582dac3eb608190f32875742f521d2f051c8861c414e1def0f9685fbc746e39af84bd8ac04782d31af8e9c8b8bc1832081911578556c2e16154b05b5888ba455f08011e6187a72595f09670fee4d2be3a72212f058587c2c2e16088b0b1587cac16d60a5b0f25826ac706e1e650f678861c6eea1def105387cb47bae17ee9097c28a418322e2f8495854ac15161e8b0fb585d2c445f1e6510c3877bc414e1f2d1c2b85fba505f0a0b0f3282dac3ed6170b05458556c12561e3b19c789c52479f0ad105384f73e10021d590bac82084152139cf8638829c4104216410b804fb3e145a1d390e96824b42a5a0c9f0b77877bc3a1623bb0f4e87a142f5e3f3b11cd858ac3c56170b0445879ac2ab6083b063587f6c629e159d051485a4c177215b10f7c4c53e3d3a1d5d0f71821a449ee1fb89327c27bc3a722d8f0ff98742c193e0c850f3282dac3ed6170b05458556c12561e3b138a8ae3c3a5a338e95c7cd1a43d39338f8f4e8a3f4167a1f5296c7cc63c2ddd358f8b968c18442d22a2516b04c63e3ffe397704828e3dc3a5a0c9f0f4285ebc125a152d1f9d897dc3cca151d058e87874421e170b0625858ac10d61ceb0bf58736c13b6239b164a8200c687a3c2d0614857843e862b529087c7a742c961eab0f3587bac14361ddb041d8ecdc5fee0869057c85be412621e7d0abe875641922097497fbc20043ffe16930b7c87be410421da90fca8324474c935f79a5d87a724bef0b6b0bb587dac2e16088b0545879ac18d61fdb04958b2543dc6239b0fdc85ee43bd224f78ad882be271ef3dbb064f8282c3cca0b6b0bb587dac2e16088b054582c2c2ab60c6b05a5824ac716e27149cbbcd6dc145a3c77064f87cb4115a17ef0ef78221451a23a36993bc296c7c6e1e5a9e3bc282c190a1e6505b5853ac2e16158b0b2587aac12b63b3705fa85a74153a17ad0476877bc165a17ee9adbcb4dc193e)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xc58b2b8c20043d3a32633b388938c647e0c19040c985c62f520ba90eae87d6c2b16098b12cd5d9c610025c710f4e599c6164667b104d18279c2bce17bb043d8591c188e16d904b282162b8e330bf060c82064167a162905d48ecf288e31e9d12718c8fc103217a916df87572a0e314f70fec93ec415160acb1ff095ec29f630b5b15c78c84aaf6342b12dd859ec62eca3e011e0a85b62b76373b112718c8fc4bc573b195c785ff42ab61d5b05ad87d6c64fa170b044582a2c2b16154b0ecd8296c10b60acb0b9d8262c14e20c713af09680446dd6eb1a7489aac4ed633e01270855ac664260a8b05658ff84856262b0b558c5f9c8d22157b0ec88ab02c5634e81148950ac63ffa2dfd3200572c6431215deb658c3004133a1dd327489b80489c23e010e7d82bec2df609fb06218290c2c861e430bae873743dfe17bb043d829ec2af61ffb0b238329c188e1727057385f9c914238f504d782ff43b06645104fa87d5414aa237f04da564c63ffe1e1b052d8f232e26308731e5f544c618020c050502822842dd15e318600879c4133a1dd33dc882f7414c616630f318258c15661cff0fae82b742ffe50613a289b80489c253610e7d82bec2df617bb043d829ec3ff608870ec387d1c194e17a70f33877ec3c0e1707062385d1c2e4e0ba706138319caaa217df04c1854643a321f050ad482f2483a2221516f8822642d8217151f8e826a473ba1fd10b0882c242b6941d18600879c43d3a081d04a187c8c1386092f27b0876bc17b24d510ec087ba417020c11056085b04140a1eb504ea82d1410aa1fbf3ea885fc43fda1ff12e70855b42bea57610f5f82c4429c60b53063e8744cb6a2170b062587cac7abd5b518b3887ffc11961eab0eed873c4184627bcbea8c79c43b220c490afa53546180209912e1055546aca217df060082074130615190aea82754112a17150b9a87604155a1ea3045085dd41859565186008207416ea17df052a8215413061d810e8c87a8c158216c1045a877542c9a0aacba28c59842fbd545198de87d2ac8a30c010f3887644132217f10ec087fc42c220a5904da828bc3d2a0bd9065f82d143e0a14e32bb087d4af7231dd331c89078417664e910b3087fdac723099d0ee98577418860a43283087a8cab2309830aef596463bda1ef4a2c8c594478e23eacacc8c2c8c172209f5065382a9c2f76087b0e7d8201c80216e918b9385ad29d231d172c4885eec39f63c70a348c79c413ce17e70bdd855ec3ff609fb1e3885fc285231e51178685c9ab923167105388f35471bd74918b388574c2c66087330a082272b1231e710e8b8225c2f76157b0e7d8581c7d5a1650af88c574c14761e3b207095d842e160a8b0f12858943f361d3b0f2d827b4fbc21632a188c548c42697d11859182e4413ea0aa70f53821ec2af60b8704a39a282b2231e4b04d590b0292234fe127088279c17ce17bb0f3d87fecdc2315c72df053846514e1dd2bb08c73ec13f617bb0abd8259c3a2e17e720b08a5c2e4233c171fba9d0442f761cfb04f38b85c72ca2970ba08c7fec3a2e2e1714ce8a5c2f0231da50fd282994681548118f328f61416d636df0fb5500463ce20b910f9298f02dfc30bd92ef053f863a2e08970bdd855ec3d8e16072df0cdeb43bc96be18662823143cda273ca9f0c5d8cc5c163e18bdd873ecdc017de18b3682272bbc308253cb05b786138a1de304bc5d7862ba60cc50462858cc3cda37feacf0c7574d3c308e30fa9527862a7661e10ac587d2ac3c32bd31b4950786b4c2506120b08e3449dc31d171f869b182adc31d0b0f418734a8dc31617048b85eec14f60bbb0ffd85bec9b4162e1847190b862c6615130eae573863fe208892bb0855b43ea614e30f5f5138617760c7b0bdd829ec39f60c071bd69b802c1c308b11eb0503863c7657610545875246d114f61859182e4440d957618b38828ec3c76170b05458232c3ed63fe119d054d86150e1e8721b0c5eec14f60bbb0ffd85bec632d7561846087942aac316c104d459586164e5e610b935e5863cca3d850fb58852471757161860085c843c420918a0b0c26742a065ba0af30c5eec10f615e73c305d98639f609fb0bdd855ec2fce7860ad30c259c3ace17670bdd829ec2af61cfb0603825ecef416c618b8b8225c14f6157b063d8581cef41786184b38745c7c0257a0a430c5394575a37aca830c279c2fce17bb0abd82eec3ff609fb3bd0cfdd4632d57a184ce8268c3b461f7d2dd0c220c3fb96ba184b38759c2ece17bb053d855ec39f60c0704bd936867eea2e16bad0c3004133a1fff0f64827242b920a8f0407853dc39ee1e1105c88270c16460c590f6c8f194108d56a18600879c4133a1dd30fc885e442fe21d811f6e854442cb20aa90b6087f74136a229f0fba82ecc2fe616530ec982e12d1431f192450c2e447fb970a18f088270c593a7740a050c574c2c56152b0b8587a2c3a76093b0fa985d4c16261f130b198758c5ff97321b0808774aa6431e710ee987c94114a17f10ffd8581c2f76157b04f38225cf243366504d15648618020a510b2887504735a152116f28b8b43c8e1ec3043d94d04124e1fd4b310c3004e0420a510b2887504735a15212c108b792c4430c0135e082672f8431ffb0bf857086154209f4b610dc08414a2165104088e6b411d237252c10cb8b42c8e17991d015c08639f61efb04fd8bab42f761e7b0abd877143ff616470e8b8571c2fce3e3513065af06fb827641040a82854f60163c18bf88584414a17dc1860082674ec820815050a82a0411ba4c80a2e0c5d9439ca1ee50af28bab414a171c18bd487572a3831d7d0eae587063f5a2f05044e5fb06100215d3396099b042c6616d1171e59b06100215d33e60853b42dc22e3d0b195cb062ce260c10ae958b0691821670a160c2a443eb17cc18b388574c29da1ced0b19874ec1176170b0ac58272c3d962e1ea460c232c3f9650c185c4873c2c18314ed0e768ee42fe831ffb1a3f85eec3c0637e6bba0c7844ec8214e51bd687fec575a17bb05918279c1345) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x69d913fc85ea452260a3d0eae5a766680a17c905a282ce43cca17b914ca85daabdb308270aca821ec178d76d98b389f7a4141e08ad342c9e56415ee1e8526ac8552c3a960b4b0ba585c2c11160a8b0f4582c2c11961eab0ed58556c3a760c6b0fb5854ac39e20b390b1287994fab27758a7accb0a43cf17759840087a742ba61f45043c858cc14520c290eae85c042f5217c315af5f566100214d10f5c9ddc29ab30a710638830c488b2170b34ac5e5663b52082524cc5a566100216710f4e9b16439e2239f066582b2c2d96088b054587a2c13560c8b0b959c404ffd214d10b8082ea44d0a2735058c821f416b16c598b188af4c15ee3af92c2c87b4a88b30b0b04658a252b0b337350b025a1662ce2097105368b37c2ba6154b0ea582d2c2e16088b05458592c3a561eab0e9d8572c15761e5b172485a74113a1f51058c905a42c661e250e798fd5aab33080105388a4b418e179998b388552c16d620aca4ccd3a642e16154b0b1582dac14e217e90f5c879929d3316710465879ac39e2163116b48d734bbc20cb90bf45ca6643125f28a94cc59c4d6320971053685a74113a2cdf0ae98552c3a96170b04458592c3a561eab0fcd874ec2b960abb172487d44163241690b198789429da1cf30eac8dd5cb7d16b198b3887a7439e21625308c82b7c57a61e310e768552c2e161eeb0e8d87a6cc5821ff5046685c4461be51198abe85e52c233172d2bf4829bc2c621da91ae69778418e217e90aa5832e42e161e6b16b45286611960ccb056585b2c2e16088b054587a2c2a9609ab064585cac10020a71063887d44ffd20a6f0f428d63c7dde0adebff4c58c43b5208251a0288e7c765157e98f428cc146e4e3329166056fa62ba60adf04f68d63c39e61e851da0829bafbd308010b388574c2f5a3ed510de85a74113a62e904658332c1596170b044582a2c2a9609ab0645829c418e238570e68823443d12170104f688e7c17521e250e7987d62c5d34f690aa58752c2e16088b0e8d874ec19360abb34748a87415a21e8cb474c59c42ba614ed0e76858cc39e22bf10468830d42b194f698b38829c418e208d11ee851da62ce215d31f6a85a74113a1f6d373487cb43b3e3a570a76873b470ae154b0ea585c2c111608cb0e9d8572c15761cf10b198234482d30ac515f8858d412116e698f388774c2daa1fc706138289c2f760a7b0f3d82fec194e17a70e8b95c043bce15170b7a82bc43fe21da30a9182ecc2f66167339608274c3b3e1e85055885f3280d308ad3fd4c774c2daa1fc704138309c144e17bb043d829ec3cf61d1705d387b9c3bce151732d482b943c7209d30af182ecc2b862f3cb2d4c774c3b4615a31f0a8bd02d3535d2905fa918a4d9520a8b05658796ca5522b8f0aad87d6c2e16158b0aa58bafaf5530b2d042a8882471ba0bccb954c8624632d52a98fa99d124647e0c193f4482062d9530b5b0f1d934a2e9536e290eea992a63f8e17bb05dd962a63ff63196b454c2eec12f617bb0abd87f1c2ece2a48bf94db8a43ca15f2993689dca4e4523196bb94c7fec180e16070bdd829ec2af609e70eb38225c71a1532985b28deb43c0a2c650403574a65fea3ab52694cae3c3ea575298f389b8a44d161e510b2885eec142216913e105c4a618f63bd51bba584a6180215d5189487c8450016e298e7d85bec2f760a7b05dd880ca8c5315a13be45e8a63ab21f730b195a8a6184e4a29853d85beae4531cfb04fd85eec2af60bbb0e8b85f9c7c02317eba14c79442ca20a1104c887644a051582986008575454920a551400540a618023da10f38500a6165a2d24bfe4c3004133a0815060a82752ef9308010f4e8574cc5922b8f0fa9828ec2c761e3b049d8bfd42e16088b054587a2c161608cb0fe5874ac3d561dab0e8d87a6c3bb61d3b063582aec3cb6152b0b8082f043b8215c10be087fa4ba925649044e87574f2925c49151e8fd8ac59308010ae987ffc2ab61d5b05ad87d6c756a170b044582a2c2b160a5b051d832ec105609ab05ed82b2c1656173b04c587d4c16a617010bfe82fa43b8215c12ea482274aa9208f3058c8308c16b15d498b388307414da3fc92860555262ba6089d2e248ea42f2931e9d058c8eda4828223810b52879f4167257610fdc97c443da21ff50566559263d3a1fff0ace820a416323b6920a0878941845524985a487fdc98927c4996df8ae3ab8930cc505a1829ca989360493dc45d12610020a3b049d85c2c3d160b0b0a95830641032162913ab58126d3c20a3b049d854ec2e161e8b0ac582c2c2a561f4b34005ee2649c6323f060c82064fd121cf7051c90e26164667b1330482e44487a16470f238251c2f76087b0abd8279c124e1ea7121287f5429aa09f4bf44c2004c2e21e9cb744c203cb5121d393d4495dc2cd134f710f5099422f5131ea1394456a263bb21fd90bec9d682e51308010f4e87ffcca1215490ea4856947fc208cb066582b2c3d961d39330485c2c11160a8b0ac59882439ee1e1b0ecd8296c147609ab05ad822ec2fea1f530ba99f4243aba1d7d0f3e87d642b825910be84c574c3ec61d630f36858cc11e6171cb284c74e4c41276090a7b8270c3c220c5904238311c2f76087b0ffd82bec9c1337ad0f285d826d8121cf73304c2e44487a16470f2385eec10f61cfb0403880f2c4132b8f0fad8562c13163368b604d73c466d267f1058585c2c2ba61fff0f958786c3b360a5b04ed828ec2fea1f530b4e821cc3cda17430be48de7acfe316710f4e8574c3ffe46f10fa985d4c16c64ef10b858786c14b659310bfa823cc2d3a1633170482cec2e7616250ac48222c151609ab05ad875742f521e7d0fac53bc63d3a15d30aad874ec85c146f18fff828ec3c76170b05458232c3a76091b0f2d85fd442bd5cf199b48574c16160c8b0b8582a2c16d61d9b052d828ec2e761f530ba98758c3ec616331e5f823cc11394f718e9c95dc2eee327570bf455dc6a0e209c33338873dc2fb2437105a4995c417fa6d710ed150dc639ca3e01178e82162dae315e7043d8311c3c22) (ReplayFast.packedGroup 6 0x1dc70ed38279c2c2e0c970a8385b1c154e1fa70f4b8301c2f0e15270ea39df9417fa17032af28737c2e5a7285053793c14d9ca0bcebbf2c79c43ba637270ed18568c17e60bb30b61859cc3faa1cd30629827343d9a1ef5059182924154955e585fe85c0c3c06152d1b7e83064edca0bc90fea91b9483cb1e711bce85fc41422378d10ce5db9618320bc9397291b96179e38131489829bc3a4a08aeb972c270c6e7a08591b8e82262f9cb1e7905e885aa2d9cb172d3d829ca14115e0a6f0ed4820642c56170b0e9587aac76d20b190eac82c443b860a510b288efb4ed02234d05cc8db32f6cb1e710ee985f643fb208af05e7951946f5a666504b287c94114a17f105d9828443d86616504b385eec108e0a590a6c8efb2c2cb4e851c6895ce42bce0a51043d82364188e2568b332d09949d0a38d104f382f9c2f761e7b0b4b8571cf489426584b38559c2f76087b0f6387a5cf48954658ffd8301c2f760a7b04f38759c9d0a2cc0b832dde943ff60c070bdd829ec13ce1d6727d2d3a1471a177a5b85282ff43c064e8504b38559c16ce17670bdd821ec3cf6157b0e7d87b1c190e08c70f4b8751c12f60b492f52966963d423196b4d2ccda42a5a0c8b1ec282a2c3b4a0acb16af57a968d4a1cdf0b968deb43bca1d4521a251a962a5a08851b7e8deb43ce21dd30ef2875148a4a68a50f6285b14138a17f105e782ecc191238130bb98f64ad14b5c45252252296164616d8b852d8d1439be0b4937129e49471a209e705f385eec3cf616970ae38774c6f5a59050ef28548c6b8153258ae9914942d3a0a9d0fd6880746e12170b170482dac4ca145258ed28f752f24b09670bdd87b1c13ce1da30ad18774c6f5a1de50eb98bd02dc4b1dd305829fd14145a0ad120628b6fc6dfa73d905388552c3a960b4b0b858222c15160b0b0e9587aac3b560c6b0fb59b714179e67c504b385eec13ce1fe70b0b8768c3d860ac305d98784c17261cd2b3e2dc714cb8a0be70f3d9b842d78b16710f3289a54ec0222bd0e78830a410da2508b6e2c5f24168a22bd0b71831e2cb8b1da30ad1896041286334127ec822bae38b08010f3887a743ba61d450a72879944d2a1d5d115e8f0b418520bcf058c85c044b0215c50ee2831a413ce0be70bf882ecc103217bb0f3d82e4c17da087d04438551c3e8e16970ae3970142fe540c58f5097ca2fe8b1dd325a28259c2f761ec70ff38585c734a09d30f09825ccb7c14b4598708245c14f63570b1a2c5cb4a009434585fe87a0c6bf21e0327428221412ce15670eb382d9c2f76087b053d879ec3d8e161706438231c3d2e0c070b8b8751cd90a5c4525229e9162fb21fd930c2822ba948b708513fc822bc18326d050be482f3ab88b09a50ed2859c42ba617393ac287964da0a0bcf0be48c84c18320a8b0b15878ac2a560acb0595832ac3ed6173b0b858222c3d1617190ed5831ac2e96299f19ca873c4184a0925194287ecc2c657585845797214104a0a6ea2c2cbef42b52083d10208f00a930b0c0105a0875042cb16185b68282f3a830b27f91ec288e6abd0b0bb33742c2e4c86214e8599a882672ed0b1dd30b0b8785c2f76087b0e8b8311c4ad20bb2b942c774c2e4a0c5305d98578c15a55c858629944c2d90b1dd30bf182b4c17260bb304e296f82f10b098b04348562c3eb61d5cb842c20047b0a27f9060c8206418522756b782caf8c17654f0585a289fe4702557058ed482062ce0b096d0af18a58af60b1e710ee99b41412ca08a50f9282ecc2fe215e30f618c522da0b1e710ee9877942b8a1dc50bf88fe54176559058f388774c3bca1ec504e28c132c20b0c0104ce854643a321d690ab48f6c2ec0b09d30f69827f47c114605b5d09c842f40b09c33ba0568162ba6169d054e87eb447c152059ad88574c2d3a2575054e570163ba60b930b1182fcc3a461de5045785b142fb2249f0b9c944c414dd5005a59c90fe2c00b0c010ea08bcb2fff3099d0b5e87af464894ff984f3930e43bcd57f98eea82a54b05147f98f388774c3c8a094506599e7e2e7f3099d054385b9c670943f98f388774cb0f26cf93eec87914128a0cb3217c9e7e61802099d0f77976e47ba615a304b38559c2f76087b0fe38585c118e0a170eea857543da60a95057e876043caa0aa106509f0e285f321890f775f3e613861e1112ae5b3e680f21dd2a67cc3004133a15d30ee9911e4d372178505db87bdc183e1e1f0f8f82ccc19660c4f04e7822e4168a5eb904b38559cf172231d0bdd821ec165e0bc90e7d82a1c164e16e704f38585c190e0bd90b82854643b4615a304e98a3142b5216fd04a1826f43b8615630f80823042d8215c30f74831442af20b11047a87ad4175a54790545856ac2e7616bb0fac8d6c414e62a3caa3cc2eac14d63884a23ccfdd4189e3ad2ac3cd41e443121edf0f778eb4aa0f31dd32fdc901e63b6669b8bfdcc787cbe515fb984ce8774cdfb20b332edc9f6e43dde1da304b385eec3f8e16e70eea891c43d7a15c2bedcd36e4bb732353121987bba9b7315a310308585c2f761d171b1587bbc62fd69b98ee9822e4dfb208370459874e4da721edeaf5ccd2442f760c173e5c829ec3bce1da30ad1881843c2e1517043d879ec2e0e0987381c5f2e6133a1e87048b854643da62d611654827f42aa578b986008259c463a17bb0e7d82a1c13ce16170a8c8568c518a1cd9046083142ae731cfb04fd85eec2af609670bf38910296730bbb04bd85eec2af609e70b0b85d9c7e516d39860082674744e218917458568c6c5617bb0fe38585c4d163f870aea877543da60b650ab382d9c15fa0a95043d879ec3b0208c7050b8751c3caa0aa1065085ce4f87308050aa9570e639f616fb261cc5eec14f60967048b8b5828873224106005e0e618021e710fb08238418a1703984ce8fdd43a32299118c25ff6652d2231f1f6f5bf663a723ad2a7eccd734733673d905e782d142f92299f2408825642fd173d98ed287e94681563d986298301287b31d39169b5f7663c722536aeecc21ec2e0d6dd98f4e82d147ff2))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1598add6c552c1696170b0545874ec3cb65204a1d6c55ec12f63f74aed6c76943f4a0c6505328d6c47b0a1d3b045d85c2c2b16154b38d6c7b2ca35b0c7135e6829c2835b08010405876943f4a0c6505328d6c47b0a1d3b059d85c2c1116154b052d820ac5bce3f910f1889da410e21f113a56c7e042e0154ad8e82874c415f20871055c87992d15b17930537522b6d7c21e64b856c2d14dfc150ad8e82874c418e140ad92d085c5afe5b1ee1115257cb62a861ce3053953cb613d21d39329655cb62c5a2b56b396c25642e31472d8f4e8ae3c4e2a6ca90ba982064a65b0b3d28e058cb613c208c504845f4b610022b8f205083064103216411a2a594b62ba643cd0fef8bcd4141636ed39e685c2c129608cb0aad874ec571e366326168752c16961f4b044582a2c2b160b9b0fb58796c2a76169d1c4f85d4ce2621f52a616c200418e20a7135e69c0b42e02164127e6902844e29702d8400859c4146208210e7882064141233c4a7e6c20042ce20a010b2087cc44e2a1e8918ef5af36100255cd0b385cf36e202226d19ae8ae3a879b1d533d66829bc3d0a46cd04969c732ab9b2bd31849873c28b9b154b05a585c2c151608cb172f5c736100273d91b769bb342e16154b18f75bb3611961d3b180682d2c1516365ea366db65415bd7acdaa6682b7c125a1d3106388552c1696170b05458232c3a761e5b1ad88b17aa99b08010b388574c3ba65d950ab287d94f61a598d0fd285d143e8a0b4505e7969342e160b0b0465874ec2b7632750e78858cc2c62177305d987b0cb29a1e5b054582d2c12561fb10a6887ae46d0a1700aca6c3274153a0bad0516854b439be15e305b982a5c10f615e70f0b85a8c29a61dc3048985bcab49b08010f4e8552c2c56086b052d9e954b09a1fb10498858c4728a1701061485fa47d2a343cac26c20042ba61dd30568853443d720ab90e6f85fa42e5a1fa90b8087c2c191636ed1ca28222c151615b104b585cec3df21633048985dcc3dda0bb3064e8578c3d860bad28ca8534ab31b080120c289fe47b0a628d0b858552c10d60b6b2f868799429a235b10b8082cec3f52088b0bf489cd412d616b91afb58a3610021e6b0e9d8d6c490221e650bb587dac11160a8b063582d2cbe1a14d10ad885c043f5217e90b5c82be2be1b08010fd8824c42e020c290bf487de417717b0d8b388574c2d4a1da5051283094104a08af2cba9f83439e21f512886829c444da0b4b0b8582a2c3a761e5b1960858caa21b0a2d0a969603439bd7e0d840087a7411960ccb056585c2c11160a8b0aa5858ac10d6096b064582eacf4aa269517de8d0f42cfa0c7d061485c0412621fb10b5c827e2b01b08010f388774c3fe21f510bf89f7d4cdea09670ab385eec10f60c970f4b8fe54e8ea0bb30e9d85eccce0a170b1ca29bbd429bd7df584008574c3ba609e70af385eec10f61697054b8fe54176617b33382858cc728a14df0e9d85c2cddeb154b04e587ec4769a312cb37ac7a74133a15d30ee999dd42e16155b0e9d858cc2f66166d05d982e4c3a460bed0b5185fcc128616970bdd8585c29a62d350ab187f7414e61fbd0b5d8757415160a290535831e2ceeb099d0ee98552c2c56086b0bed87ec429f217790bf489cd4592a1fb90be487ef43dc60bcf0fee85ecc623959758400859c43ff60807060385eec10f60a7b0b0b87a5c3ace4eb50e7887d44e8ea1d3b0b9d85c2c1516154b043582dac19160bab0fd88ce541262259aba3ac574c3ba616330bd997a12f0eb40750ffd8301c2f760a7b04f38759c71a140758b38879c4fe6a16a5051283094104a08af12128279c2bce1de70bf385eec10f60a7b0abd82eec3b0e164704b385a5c188e091704fd93ad439e21ff10bf8830042b221651052893f543a821f1912f253ad6133a15d30ee98232c15961ecb0b8582a2c2b16154b0b15821ac19160bab045d8e2ecf4aa26950b19828b42a5a2fbd0bd98737c3f7a0bb30fee82e4c17c614d2bf9adbcd4c46a08aeb79ac59c42ba61da91a0292154946a161d058e974d42fd2162b13fc85c2c2e8a1f4533ca574d610021e9d0514830a45f7a0c7d043e958d42e8a1f450f5c832e4667a35f70b85825ac2a96088b0fd887c2c6259563584008f6143cca170105b5824c476b94a35b9ec926642e8a4810b11ac2674f7aa7a5512128279c2bce17e70bdd821ec2af60bbb0b238259c2d2e0c4704fd9bf54179e3ff91e1691612dfab443927eac774cbd0a0c010f61926147bc97bd58b38879c42c5635cd13fc85c2c2c3a174505a28232c39e20bcf0644858c4ae7240d4a2eac59c43ce20bfd27428234c12ce15670eb385eec10f60a7b0e7d8325c2a0e0c07242a822bcf4aa162b0495854ac6b9a170b054587a2c11961d3b0f2d85d2c6b626d550b0e93d549e0a418505e785d1439e20c890b18903562fe262c1050882c4414a14f558b38879c42ba61dd30512830942c661cf10bd987fc43ea20bb30bf887ec417da5e54b6aac59c43ce215d3272a82894184a16330e78859b43fe21f51064e85fc43f621f6d2f2ac564418620948a72ad3c14830a0bcf0ba287d14a4a97a558f4e830641032239b05149e212a4ab15d30ee9858ac1256170b0545874ec64ea1e5b0b19832742ee60bad181282eca90ab16710ae9820943b52340520c2820642e8a1f450b1585c2ccf2b08cb0e9587aac3cd61d3b0e7882c642c6616310eac87dcc2bf15d9584429b656f6ca70650fe28259416ca51152742906543ff617bb04f38e342a32b0b731eb28785a832b099d1c688279c2bce1de705f385f9c2f76087b053d879ec2af60bbb0ec38591c3c4e0ca704738311c3ef609170ae3827ec61c20a2d0b968737c6dfa7d1505e79fc54115e771514895fc56133a1d2505378e04cee2b7b150fee820f42f9222bcbd8ac7a743f7a1f930f11855545f7a1dfd0f1e8f922fa2b5515044c823646282342d052855456f9f21fd518cb90794c00a0bc910f1820f44579511584b38559c3ace0b670bdd821ec14f61e7b0bbd873ec2bf60b07042382d1c3d8e) (ReplayFast.packedGroup 6 0x1fdd15e082b3417c617b30e988734cd15a0bb2b141c30043d3a083d051e8878ca5320b410ea08de34115d44838aa5942b4a35a0a6f250c822bc16460b910e929b082fe07172d056f57c0e17fa4e8504b38559c3ace17bb043d829ec3d8e1e47060385c5c6f5a46cd2a818556c3eb6170b0ac58262ce2015503b88182c2c2e16162b3a4e830648c060818b881dc4042e1608cb28d685d2c3d16152b060c820648c06341305e75180e3d3a27cd13e15680ebf5a471d0fef8793c3a16580305fe93a14183208190eb38977c14f645cd0b8b9765415bd5803b2968745c2e2e08970bdd829ec2af609e70eb38581c3b4615a31bd6826743c461fdd05619aff68a3a0bcea5fec7a743ea6532d0ba958ff63d3a0915051e82a32bbfb27f51f415b7f6100216710f4e8574c3ffe16330e8982d4c3ec60c0305ca821f42d9a09751c9e87f0415121e2506485dbf6122a16e30ac659bf63ed22710a37ec74e4faf97afd8e9c9f9f2b5fb1d392c7e85a7ce5fb3d8104b38759c2ece17bb053d855ec39f60c0704bd9caa2c9fb1d130b19513f6165a2688bc7ec5d8c16a558fdbf3e85a7ad1fb1f530ba982c4ce92150fd8f188af4c39da154b164882332defb16710ae9825c411a2086d053882274169609ed057982a2c3ed617450f3250df62a2a22bcbebed85f42eca1ce50f72857947c022ead0b8b8225c14f6157b24bec31ec2c0e517d90c48b85ac2fb39af2b5e8e75afcfb26d1394c579f63d3a15d305858322c1316170b05458562c1476173b0fad8ae3c3ea617530fb182d8c85c15c7d8fb187572d8fb08d11c7f531f62e2a085531ee85b52c8fb15d31c4f9a6a417ea7ded0b8582c2c2ab62b8f21f68758c2c661e2519f153ef6145a4bbcbbdec74b4153d57bd90c49f6f2cf7b1d2d0fbf51ef61802099d0ec08c614e2c14bbd8e9682a7c3efe1d3910e88b492fb7b2f613f5e576f610020c010f4e826743c2a0c95054a87f743b021fbd04e0875742e0216290a6885502fd7b312930948759c5dd61650bb5ec7f6414ad56bd8e9c8e6bc431146bda65e83002f57b08010b38825442aa21d510f5b85adc3f620b450be48e77c3a954cbd8aea877543caa36f0b25ed78f4827a0855389e822543e2a1d39305e542f62a5a1dd6b05ec30043ce2099d13d38fdbc5a4a09e70af3855943eca1d850f42856142f76087b04438591c12ce08e70b838311c3fba1ea90f11894842a420ae916b69228429c24f60b89ed17742daa0ae512b7504f6a47a092d05eb578f6739233251c9487f1c104e0c2712b785eec10f60a7b0eb282394ebb9523d8e9c89e9c4da2218915d3570f62aae361f0427530f617760c7b04bd8cac42f760a7b0abd8b04493b9483d8600879c4133a08950f8a820c43b021fdd0f11877f41142172104fa87cd42e6a0b3505b9822245dfe17f0b1eec7f1c104e0c270bdd821ec14f675dd84b38f322abbb1fc714928d1228bbb08550b6a967763f8e29251b64527762a5a092d059f54776430e335712f35077618aa09f4bf6ec32148e595edd8bdd829ec12ce76dd8ef38d8a2adbb08930bb759b76150e5e9d0f435eb7613860c591e0e8f87295bb1fc72f4e8309aa5bb08ad280258b76164609d91a1a8568ab9bb775d12b789e9c13ce15e70ef38ee5c2f76087b053d8259c2e0e1e87138887464febb27e71dd8826a4112a09d4bbaecf87413ce1de70bdd829ec12ce1e8713ae52d764a2215a2b9aec746461a61518b1aec232c3a76271ebeaec774c2e5a26a0b6aec5a74153a1fad04369cb02cabb0acb0f2d8f17af2bb169d054e82bb4ccb9495d8aad82d6c2e160a8b052d85cecb4095e5d86458a4045abd4e5d8e688bbb2ecbb6ba120b0559762ed21fdcb32ec5bb45c11465d8508895a2f4bb1e9d0b2e87d3c2ade1eaf1b7e85f64ae09425d91e79f1762a960b4b0b8582a2c3a761e5b1ad88b07288bb08cb0f6585c2c2b160a5b045d8d6c41539605d8b388552c3a96170b04458232c3a360c9b0e78820344ebd7b9d8f38859243f120c2ca5cec59c415a20a710aa58752c2e16088b04658746c19361cf10406897028b3b169d1b768fb7ab33b15f30ef25a67611821d10a4cec5d9c875a21eaa8ced28a43d0d619d85438c3c43d0d7e9d86329e042bd3b17bb053d8745c3bce4e10ab4ec774c2f4e1d1712d282ecab53b09c312ee5aa763a2e1697054b8271cf609629d8b8582a2c11961d3b0f2d89c7a993b0a7d0eae5d27610ee16df04ef82b5c29be16ef2b8e87a843dde1ff70f4f85b5cbe521e0327428fefc7afd771da0f08793aae3b17f72d8e59c763fb217e8a38ec58acfcda092aad8ec5a7ce63a0bcea58ec2fd4ffb1731d8ffb87a7c2dae1eef20f08793c3fb232ff05fe9dca46f5a451d8f4e82d145b7e399b2408888b42f921fc50eae8750c2b324fd905708d1b4115d561d853d8759c9d09461d979a9e3b429be0bf50bfb85a7c3fbe0ad70b7782f7c13be16df043b82f3c3fee1e9f0b6b87bbc14160a8520f08793c3fb255ed27d882a2c15960c5b0f2d9f7b42e160b0b0aad8ae3c87da0829146e829c418e25a0119f150fb6647e39e2bef6c552c2c560a3b05389f124e80155ed8ae987a8466d25f29058587c2c1916098b05fe85c2c11160a8b0ac582dac14b60a3b065d8216c2e761f5b0ba994bb42c660b45112954bb62ce21e9d0ae982f4c18da0cc517f8822743cca1d5d0ec4969b2f1db6a6d0b778537c10ee15d329b6830cc3a6e0bff050582a14483a0a3b0f1d854ec2e160a8b0ac58232c3cb61f4b163654db62fee169f0fef82b5c13be16df05e787fdc3d3e16d70f778282c150a36ed20f08793c3fb273cd27d89f9b62e160a8b0465874ec3cb6389eab36c574c2c660aed1c9e5e9b683c216cead36c5c4c13d96a6d8b7782b5cc4d9726d847185d8c9de1626d8b6f821dc2d3e6c6cae36cd19454596c6d8bfb82f7c13be14df0ffb87a7c2dae1eef20f08793cbf5a3368a836c2bb42de5606d9aca821c280db1dc104385feb683c2094eafd6c2c2c1916170b05458296c1596173b1c4f5eeb6738a)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1e31186f8233418fa17c10bca5e9ce10021f5104388ed34e4e71dc10ed0549ce10021e9d0e89853b4c8e6170b0f75981cca8e717c121d9591ce100216710aa58272cff661f811da68a7b410e160738e8d87fd457817fb38400859c42f16154b05b58296c14761da1044e82d4c3b820a6d0438873c42b722194a1d9c29f42f297db38f4e8574c3a2617130b198758c3ab965b3a5518556c16b61f5b0b8582a2c2b16154b3b59586cef5262b8f05ad87d6c1516158b3b59c2b2c13165cd2b359c552cfcda0b4abd59c7a74a7c215d2b559cb6fc99a54ab3a7de8e4a2e5670b4b2e6954ace6eca16d4b159c7ffc150a1dfebe59c267416060a830fee532ce2e2a1ed50fe38309c2f760a7b0ffd85bec5c2d48b38ae985a744d220a9cb059c9a2cdc5217bb2c5457cce3e0608a306518240c6e7957339f008745c2e2e17bb053d82a1c3ace3016b999c7ffc3a5a1dfeb199c2e343f9943338af682f32fa670c010b838311c14b20859046087aa2ca671ffb06038581c2f760a7b0abd8279c3ace2e02b099c7a7c2fbe1edf3b19857942dca4632bb19dc8cc2aca17652319d28ccb5a57a338ee982c8c114a7920a519c754ccba57233bb6987f7c3a166fd30ed287e946b623d850e9d822ec2e16158b0aa587b2cb9a60adf3fe99e0442a5a7b130e6f5ff4e3d0a598d05375bf4ecba61f653c6987a14125a0a6f056f92f4c8baa6cd2a5e9c2c5c3e2e6ad3043d879ec179e1e470fc38d0143e3248a104575974e9e260a2d0a96824b439be0adf23668745c2e2e17bb053d8585c3ace4e8516b05db4e3aa60a0b2d6987b945e6a78d2ad69cbcd49e256ad38e8b85c5c2f760a7b04f38759c9d0a269aae69c24b4a3596cd3bc3a93cb299a72b8f3d495d34e3d3a0c19040c828a4e38178d38b72855943eca2dbf21c995e4cbd26772913688ae3c3fbe1e8505378d734c8a627a704f38579c3bce17bb043d829ec3b0e164704b38745c2d2e0c470b938331cca5a425304e197e4c10020c010f3882c8cad4215d90ad485fa417920c290b2c85444122217f10ec083224138208a10b808bbfc2f663944a129c2f3c3e3217c91a0299c74115e15a924525914e29be6bfd134d8279c2fce17bb0abd8745c13f6652d27c997e4e115e6f9384129bcd29f270b2305c894e4aaf2717d90fec822bc179e0b2305c89d904ae725393ac908284414a1439385fe97a4c2fb21fd9045782f3c16460b913d4987f7c9d0a1e0304b385eec39f6256d040882942fd2766932f49d3a4cf5261fdea749c7a1414de35cd3d2a59a4e3fb2764105e75ea4e3d3a15d31d868b6fc2ea61f53047185d8c3aba15131506858ca99271e9d0449942b43a620b530aa58238c2e161d5d0e8d87a6c14fa1ff514285fc4e2a963e3caf89c204c3e5217bca789d07843c9e08853c088b6fcc6257b138fef8742cbb2a172d2802958742e2d631386009428c3aa62b8f25519b78c2eca1ce50af28542c7c022ead0e8b82c5c2e2e1f17044b85eec10f60a7b0f3d855ec108e1e470553831ec3ace1f870e938581c176a319737f194f8c3faa541305c88b794688245c0aa09c3004133a08af044c85f6488e26005041e876043fba235d0f108ba748b816fe385e787c643fb232132bd892284151608af122982b2c3cb6647ca9f1c300413861e111246878848b816de3b47182c2c3e160c8b0b858222c1516154b0b158296c1476085b056585cec14e20c710fa985d4ce8020c31048985f643fb208af05e787a74176a0b9105919a3f4e922516305378544ccc421d5d1bd694ca4107a77a33b945a38e176a79a30a6f9d98c2fb21fd9045782f3c17220b233ba19da8c18e20c3125b18b4b4107a6e62a5b1c267429fa08fd18068232c19961ecb0b858222c2b160a5b051d8216c117668fd053787494a6526c20a8b1c59c43a4a5321053787fc454e56e638f4e8b6343ab97663b88085c2c8c3a164b0e9587aac3a760c99058c9f68ce346099d0538831c4fa5a0a6f2bd1822bc3a4a0b910591998846f5a1ffb040385eec10f609e70f238268c2bb208bd3bd1c53a45a5957a38b388574c88e269a90eb19d1242c6617530a7987dcc66c63dcebed1c9a6c2fce157b04fd95d0c115e69a90471911c2f347083524d19e814179d49a38fec95ec2e347174b0fa58a3743d16158b0a95854ec97fa0818bb51c552c3e96170b0ac5854ec3ea6726d0ba952a8e3d3a15d324f087d4c2ea617130e89875743ac616330e9d85cec1176170b05458562c2a960c8b38d65428e2ce21e710fef8742cf7860b0b06458dbb42e160a8b0aa58786c14b60acb0538831c418627a2304b38559c3ace74230bdd821ec14f617d90fec85dec39f61ec70f238301c2e2e08af05e78deb48d9a3f811a168af4c14a21cf10ac88b642f4474e850fff82ed42fea6c23056f8d63c39be4f690bd682272d847167115e98f6fae84716710f388559c3ace087b053d8541c180e17171bd691b3457a61cf10ff882824f33217f1044e87f143eda34debde1d5b0c878614deb5e1c270c41394bc38f4e878f4706e672d0bf450f0e3ffe0bb53fa08deb4ec820bcf0fec8cbfc17fa27a704f385eec3a2e46cd329685fd43c36091b0b8582a2c11960b4b28d655b0e106a40c327428259c2ace1d670bb385eec10f60a7b0abd85dec39f61ec70f238301c2e2e097b1bd68c65cbe0617d90fec822bc179e342d1a6e5030ee68617d90fec822bc179e7743ab9c95d0eee520b2305c88deb414a26621050894c82e6875a0305fa97ca4ee5237ad3821858342f5a3ed5044e87db4ec86269b35fe5650e2ce238570e768552c3a96170b04458232c2b961cf1046898cb2ec870c0104ce8207413ce1de70bdd829ec2f8e1e2706538259c3a2e0c67048b87f548d9a094d06568e6843da616f50afa87bf43e420b54b821c7a74133a1dd30e6f94014e93a172d056f89a6c13ce15e70ef382f9c2fce17bb043d829ec3cf6157b0b238259c3a2e0c47048b8571c13f65503224185c2c11961d1b0f4d946b43fea0b4b05458796cc5061d5d0fde831f414fa) (ReplayFast.packedGroup 6 0x1fdd1a0282b0c139d55db84ce8774cc5b609dd0aee8310c148609b30f1b87bfc3a1615df0b4185a8c9db709e70bf385eec2af60bbb0ffd827ece5516adb86008215489fa3ca5110458b6e133a1dd3372d8777417ba0a630b3185acc3e6e1f5d049985ffc3a1617df0b4190d6c145a08ad0f968a8343d7e1fbf05689c73414e20b4b05458246ca6b61d3f258e93daaa6b71fff041a8d23286b714d33eadc585c3c2e09170bdd821ec14f60bbb0ffd87b9c2df61de724adc768c6f5a2189170b859443ca26d8b0ae15b96e3ce2099d0ee997c6c3d5a09ad0ad6876b4106e1d0f0fcf87dfc3a161edf0b4196e6c6b9a399b150694bac105e205f051f92c74ef364f6b0f9f9a6e46a6616e50ed18568ce5360ac31f605de6e115a1f2d0f9f856fcd79671ccadcdc28b42a5a092d0f9f856fca00a16e522cd5f66e18020bfb065385e9c3dea17cd059082ac28b37099d1a998768c2b46729b234d87f1c104e17bb043d85e9c174e7ff90fee82bf43f262a28a34ddb26cb6167ff905dd85eec3b4d729b84b385d9c2f76157b04bd886244d156c9b84ce87f74b6160afd0fc987eec179a087b0fd35a26e3a2e17170bdd829ec3f8e0c7b0eb396c2abe377b1b0e8582e3c11be0cb7338dc7f7cbe66404abd8dc26748436511b0b4187c0c12060b8f046f832dc3fba09670eb385d9c2f760a7b0abd873ec180e097b11188c65ae2372231170b5446e3d3e16d70ffb87f7c9d0a1d67053d85c5cc436092d056f9b6542dca15650fb287a148baa0a6eb10dde34c9e25421b860082674c89648ab0ac087b24139215c90ee485e5c3fee681babb58b6fc6b9a399b150694bac29ee0bb52df5822b43e5a0a0f0f079c734d79664eaadf5c7a743ba668eb0f079c734a9d6080f21c4873dcdf2674d33b6c82bdc2ac60a3d0f428757413a62ea50b0b8245c137217bb053d920443ff61f470e8b8271c3bce1fc51bd6830143bca15a304f98d792a5d71e9d05a285f24785a4811275583064aa962fbcaa75c7844f5b964eb8fff82b4414e2514b05a55a3ae3ffe094d3fb5820d49756594b05075fdae101e4b6b050793dae2f5a6bcb22ce55dae145a152d04968283c3c1e4bab25b5c2154494a626b0ee990e2439ee34050412853dcb31a1d4534b582ecc3d86596b958e8768ad2d71e710e8b82c5c3e2e08970bdd821ec3cf6157b042387f1c154e1d270b0387e6444121fd5050882144cb2217f0b135c79c415ee3af90f428c1843da61da312128585c12861cf70bdd87fec3e8e250d0b02830143d860cb10fe2853dc2fe20b450be49c0043fe2170b1aff876acdbb14baba6d5853dc7c3a15e71830821ec3eca0c4710c2536ae3ba60b450be493aac15ee3af90f428c1843da61da30b0b85b0c2f761f470e8b9162c17654eab8b3896634fc1a0c250e7887d44895617e90b15878ac1256152b0b858222c15161e8b0ed5831ac3ed6174b19ca512ae16f214f905dc8e6543f6148ab8600879c4979609810fb08238429c2792b0516824b4a17a0bd71ac795fa42dca156504ab82944c5ba1cfb04fd8795c2f76157b1a028259c3a2e17e712c08295af2572dbf1ae68e66c541a16d72e1592c74b4566bcb0eeb822b4dfb257e90ab28255cc5ba6f930f2b568aee39a459d358582f5c2f5a09570f9695fa43bad5c2b84eb8dd943d3a27a704f38579c2f76087b04b385c1cfc967add052b82d142f92222d240885fa43aba1fc51c1b98b7412b21e56bde5c7ffc69195bcb8ba28a3fad797664b0ae952f2e1802099d0ae99052c102a0c15050a8585415021681046e85b749596099f0f4f9eb2c541a40690acf8fb542f5a4769044e82b8c3eda6e690b1987cb429da1d9ebd65c28b42a5a7fa90acf52b2e106a1e9f10ae8773c168a17c93ba5828b42a5a092d0b6a8567c3b3e1fc704138309c2f76087b053d877ec174e1de71a628568c2bc6569cbba5c7a745b7e35cd1ccd888b4902231ed060c828f497861d2b059585c2c1516154b06458e2eca8f1554b851e951e497860a8b05955652e15a20a7105a59f174a2970a8b30a5c246c2fe9414bbf3e984cafc970c010f4e8267417922ea52c2587572cc970ad110de8fb542f5a0a71044e8552c2e1608cb317482b8c2c6632750a769bdf2e897152d1f6a9e572c8970b8f046f832dc8095584b841e87f743d520c55044a82d0413a9404bbf3e87f7aff171d2d355957e2e3ce21dd304238279c3f3215a305088748c56295b8b8ee98591c3a2e6f04b9c5c578c3d8623650ed150e2e6f5a1e510b289b62e18021e7104088284479821d80a2c5c774c60c215a30e9182fcc39ee0c05057b82094b3197e8b860082674102a0c150b0a87a7c2daa1fc7061385eec14f6569d0ef38568aa51735330ad19a22c89161d170b8b85eec14f61fc7063d96c2a89171dd305d982e4cbe15688b84b385d9c2f76157b0e7d87f1c12f657bcaf85cf71429a616170a8b85eec3cf60bbb051396c2e43123128b585d9accbf5a38bab985c5f8c2b0a09d2b185c550c14e5430b856282422fa171fff26855742e16a60a3d0ba95342e14461f950f3a5542e2afa1f94b285cd54c3ea5450b923a9957414b6165b054585c2c11161f8b058d874ec2b960abb0ffa87a742ba67a7310ef8744c2e2616330eae831b43e8a2ff0b105c59c43d3a1fff2b7999bcc16a608e30bb19d3cc134a55f30b8585e2c2a9609cb052d8736cf4e60c033960821f414fa089d25f9873c47f220ccb0b798222c3b754bf38400878c42d9a08710acd87e0415161da1061585704171155f38f4e8556c993a6072bcf9c7a742ba674f32b798744c2e2616330e9d85cec2e160a8b051d82d6cb3c156f38ba999bce1476163b049d854ec2e16088b0f458562c3a3615cb042587d2c3fea7a7310ef5d3ce10021e9d0ae994dcc11960ccb056587b2c2e16088b05458562c2f16154b04e5827ac13360b1b045d9e9cc3fea163339608744ca8e61f4ca9b9c20042ce21e9d0ae9949cc2c661d3b059d85cec2e16088b054585e2c2a9609cb04f58266c16361ff53d39873c4e582))))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5d178fff827a4aa2e6ae70e8f5545e3ffe5c1704f29c59c942e15ff0a9b8257c12fe14ff0eff9cc843bbe1d170b8b8225c2f760a7b0abd873ec18f6160739545285e3a1608df0fbf832dc3dfe17ff338d5705e3ffe501705c78237c3efe0cb70eff87bfc2ffe68178fef9205e3a727017b97e9f9f2a02f6be7048285614f7cd7fe784ce9ca6c6a66528b344d8768c2b4608c322d35ef9e168a42e72cd35af9e3ffe7de73573825faa7cf17a73ecd8314c54517de78fff96d9cf9ce6ae70aff854dc151e095f0a7f822142a5a092d0eef82afc177e66e705fe8c84c1516173b1ad896b9aadcf17e3257359b9e74a255dd23139711ab5cf08b92cd35ab9e110a72e6a573d7d9c15a572e7845c82d14b57642e78be495e9af9cf088539ec94aead9cf099d2e238585c2f761e2706538259cfece1fdd0b2a85b542e2a1fd50f119ab6afecf0c95227e57d9e3ba60c5305c987ce4176609c53e729b782f6cf1ff726b356d9e145a08b904429669ca6cf2bd52ed69759cfe061cdeaeb3c7cb4115a0b3ea6b3c7a7c3a724f12aab3c22b42b3e7afca2b3c7794180a38650f635a59e2f5a5943044e5c59e3ffe0a8f0e8582e3a82cf16710ae98b17c4e3e0a9d05798d77aaccf1fff0e9c853fa8ccf1fff0e9c854dab4cf1fff0e9c857fa94cf1e710bf887fec2f7608fb0e7d874443ca16c67865a8775298cf0c0b0ed287e94a3b96467859882e2288cf099d0e818320c3fb968678b4187fda90cf09170a8b829ec3cf616fb0ef38289c2ca215a30e7a85752af4f1da51ad889fe43a76173b0f9d8f0b41832170b054587a2c5f7a1f2b043582eac2e562c9516c382ce28b4f1fdd0fc997c2ab34f1e9d0ae987ffcc54e0ba30fd185cdc131e1f1f05af875fc15fe09ff3d539ebf417bd7aa785fe82f7c2d060bff0e968ec342ea562a78fff9fe2cb57615ff0a9b82a3c3a3e095f04bf853fc3bfe1ddf3f43828b42a5a092d055f82efc1802099d26239249c3dca73210e8b82c5c2e2e17bb043d829ec3f8e16170fd3831ec3ace33d3042a913f4192a0a950fee876043f260921319985b4a924f1fff3513858bc168a17c92755875bc3d0a33051d2895774faba46278b0b85eec12ce7106b513db09c2c2e09170bdd829ec17767c278ffd85bec870d6c278fff9711c15ca16e50ab287a143ade5027063d829ec2e2e4ec6a813c2154d28e78c6a013c3004e53657c710c49d4a468827f28abe3c267417761fbb0bdd821ec39f615fb0fe38769c2ff61fa73ede85e8418c269c70fee82f8c192a14d30b6a87734698969c78f38859543f2616d50a6982e343f9a0bcd062482ac29d8f099d0ee982154f18e0bbb0fdd825ec2f76087b0abd87f1c3f4e1767227e832543fba1f930a698578c171a433305d95e31eae8e162b0f1585c2c11160b0b0aad8762c4312729b2ffd9fca415c25dbcaba3c2674f4aa6b47394d89984bff56b478ee987ef43f262fbd0a69828a42bc617e905d9856a42e4615ed129085fcc29ce0a7b04cb5a51e1802099d0e8b82c5c2e2e17bb043d829ec3f8e1fa7063d8759c67a60855227e85d04192a1d810fee824843f261fcd05c68534ab88f2d611c0a9f572988f099d0fff82ff43a060c830fee8259c2ace1d6705b385d9c2f76087b053d879ec2af61cfb0b0b8231c180e17170ea3825ece64217392cc39761c2c5e43878b1c8862487155d878fff82d142f924eab0eb78ca143d0a0c5324805661e3ffe7a55040c875bc2b521e85394298f62fd0f08010f4e826743ffe2dbf1ae68a834a576162f338382ff43a060c833a6983064f4aa08190fee856bc14520c290eb7856a42ace0b670eae87a143a4a087b0f3d831a4118e1d470b8085ce4161608050b859fc4ace0f1fff288382794e6421d170b8b8225c2f760a7b0abd873ec3f8e0c7b0eb38581c8a0e517d049f5141e3ffe4b1d27b582afc115a710790c48cf4aa20f1fff0b1c903ec2dca15650fb287a143ade77fb041a87844940e0abf04569d01a940f1fff0568829c416967c5d05458246c2fea567b23dd5d01efe522189063082eec18f617bb053d873ec160e08470bc3829447d3a3804affdd13f4e9522f550fe35dfee3ffe093f258e9ac2c9ed66f93055f856bc115a0b91357d8862418c217a105dd87eec18f617bb043d829ec39f60aa70a93829443faa0a1128149bbec177e085532c85bbee129a50ad0aa582d2c2e160a8b04658796c95f56afbb454982ca95f7167110c4831842f420bbb0fdd85eec10f61cfb0bfd8541c14a21eb10508940a4191209490e7887db414da089ca07dc7ffce6f6093f258e93dac157e08ad33bdce944abba218937149adee632e220315245cdee3ffe083534bd822b43e5a0abf05df82b44e39a0a7105a582a2c1236567b0bfa5a5ee3ffe667b055f82b4414e20b4b3e2e82a2c123617f5203d959ee11da6a7ab33dce944abba171510c487752d4f708010b388574c15a23ed51d2b829c4113a154b0ea587eb410da170b0445858cc11961d8b0525873c4124a3c55335d501ee3ffe0bbf2cee95eec157e47bb3a2555eee74a221891a3851eee1002167105688fb5414e2154b0ea582d2c2e16088b054582c2c11961fcb0ed58746c3b160a4b063582bac19361f6b19f89af142d4a17450fa2873c464ea3c55044e99aee2e020c2921be99402b5771d39215d5aaee2a2e1ed2a55dc30146e6a1ed2a95dcd734733652eaa15dc79c43ba655db0b22855142eae15f705778247c113e0cb3054f8742c3dde1683281d857bcaa760bef0a968dbf45b7e399b29758273c7c3a09c304f38579c3bce17bb043d829ec12ce170706238309cfc960858aa9dc22b4a00a17150f4287ebc133a5a3b05ae8330c17c61da304f38779c2f760a7b060b8309c122e44fd0aa98534ab477643b0ff7824b4e39a35cd1ccd9be4ca5d60b2f04e789094138636253e99590ee133a44fd140a87f1c2b4617bb0f118b2baa0774fdb150692c749ed60bef045699f6a9fb70a2d0a9682fbccfb750050b7287a143f5e099d1a999ca6c3b4615a312128788c165e) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2569300285fc4db1660e10ec055abe3d421eef0f6f932baf55f1fd92d57c574c168a6d8f0be48dd6418f20a250b8c858cc3f66299ea657ddf3cbe5174af8f7785f7c3dbe70af0b6b8793c3d0650050e6f5c2be13d216d70e6f82f7c2d3e17f704ef85bbc2dbe0ad704968221415be4b2f369791b32965f1d170b8b85eec14f616170eb393a14b88d6d2f8ed88cda416161f0b064585c2c11160a8b0b1582dac12d6173b1ad8940149d0a6a2f0eb382f3c14f61fd9060385c5cef4a1fc536c75a8be17fa4e8504b38559c3ace17bb043d829ec3d8e1617064b87a5c180e17171bd69ec14115e17d93bd287f14e50a3d850537876a45ad20cb90ff45df3e9d0a57cf84b38759c2ece17bb053d855ec39f60c0704bd8c65ac79f5d1704e750f3e939e4dcebee7c775c83c15dcf8b9d95a3adb9f16d720f05373e3dde17df0b6b87b7c3c9e79cf8a9c90782b39f1e9534e7c30443d6949cf84f48277c2dde1edf0bfb9e33afd9f1dd30f0185c0c9d0a3fbf04b38559c3ace17bb043d829ec39f60b07042387a5c180e178718cb93e4cdd0a089905d9980143d863e84bc67c7bbc2dae0ad7043b85a7c2fbe16df05ef874e4e69e574f0f5082214d69d574faf948780c9d0a3fbf1b3f8259ad69f4d673c089e34ae69f1ffb06038581c2f760a7b0abd8279c3ace089727d25553e2fbe5d8f05fe87a0c9d0a09670eb385d9c2f760a7b0abd873ec164e09e7060385c5c12f616ef05ef87b7c10ee0ad704ef9fe3c3bb21eef129885b5c3fb217d905e7822bc6f5a70a124275113e3b8209750b66879f44ce9484fbd1993e4ae09f170b05458296c1596315ebfc7c793c2a5a16df25c78241415ca169f0f7785b5c2fee59a5274952e3e2d3e1eef0b6b85fdc3a7259a526b35763e3a727a8eb6c7c2c14d2014d8f84ce82a1cbdba1e86b2c7c2d142e0a0ad1303687992d31f3b7f06005263ecdfa1fdcb8c7c2e44c5b9518f8400829c49cba0c70bf47c313c10ae5f28b747de0e4ec2209d6bb47c98a4af41568f9ad899572cd1f17bb04b398412f51f16df0a9682f7c2d3e1eef0b6b87b7c2fee09df0b7782b5c10ee41e10f2782214818a2bd5310d5623e3dd217210f7a5223e2c2e1e17048b85eec10f60a7b04b385c1c3bce3017381c8768ace1f0a870f438261c2f760a7b0f3d8259c3bce151719af50c3eec0a099cbe87c58cc158a5f2cb687c322c413e5e5cba87c58ccbe5a1d5cb287c7ffc6bf216cf04c1877fad21f1fff0e9c824e4299d510f8fff9483c171e08df0fbf832dc2d9e1dff054f87bfc2ffe09830a9c9012ad41f0c6526335283e52d229c11a7c5483e3ffe35f923bb857fc2a6e0a8f0e8f8257c12fe14ff0a678761497ee1ff304f29cc843a2e17170bdd829ec150e0c7b0eb389ac48fee0a2d2b7b51fde3ffe32ab055f854b4aded4bf7849c87ffcdbee0a2d261e854b4460e0abeb6fbde7dc18161da50fd283194430e2a46bcfbc7ffce3ee0bbf0f969e3dae3ef1fff0b30887aca6c256f7195882afc2e0a5e76bb7bc7c54acb956f78fff874642a32610511f3875bc2e0a70ad0ad754bde18020a870fe38fe1c3a3215190eea857542ece16c105508b542f1ef59dd042a857544c2226b0b87bc2eec3ff6517d28ce9cd72feef1fc7061385eec14f60bbb0ffd85beca2f947778600826743a1662770f64827242bee1d0f04478563c29ba08f70a9c876143c3216870f438261c10f60a7b0f3d87b9c3bce15170ed199b74dced5e779f6a9175adcef1dd304078570c2ce609d3051687cb4115a1e0f050785c14bb5a4636b13bc3004133a60b7057787e7c2cbe175f054085a0411ba16dd0b27854e43b0a16613ddb541de3ba616d50fe38309c144e6fb78bdd829ec3cf61d170ef38545c7e8d7bb7bfe487f1c104e0c2705138589c2f76087b053d879ec2af60bfb044387d1c182e1d170efd85c1c2e8e09c70ef38545c2b0e15a313888746413521dd33e5b82ecc13e60bf3108287b4c39a61f2d053c859e4140a27c50b585f2de3ce21dd30f19827143bc656e104e987cb4115a155305fc85fe4dbc23e170ef2582de133a1dd33e1b8310c148616430f1b85d74119e0aa30a9c8761413ce15e70ef385eec10f60a7b05dd8329c2e0e17270f438309c4d6227110e8c968dc3c7e51370b82978daa26f0c010aea877546d8e5560af1bc28b43e5a08ad29b3876fc197e46379d2b8fb54d2cd5a3786008b7c4c06e1755044a876042e4209f4be1bc26743ba66fd705318598c2d661eb30f9b87d7412660acf0a9c87614fab656e0b01bc57543baa36c7044a826a2dfaf170523eb53f5e2cc27838bbebc73ec180e4e08b3ebdb1f439e147d7a6eb820dc2e9e15390ec290f5c2a5a2bd53eeb50f5ea5ba1f3ebeebc86f47daa45d733cb5375edd2e715734ab91d5cf5f945d78400859c43d3a15d30fff8e95cdaba35971c2b9a59c2a961d4b05a585c2c11160a8b046587f2c3d36155b0e9d8236c3ed6091b0bfa823b4113a1fad0436858cc39e21e313b008dafc3cca3c550fda85ed42e02393d04668324c121a1e0d0eae854a45c3a0a99195e51d5e18021e710fb08238410ae15390ec29655c3e5a08ad05eb8775c74ae3ed534b38275cec22166106285655e2cc222c6b4abc28b4125a4896b8abc5d5c189e15390ec2859c43ffe166114559065ce4ae1f2d045687fbc17de3a571f6a9d15ae4af16710fff91fe417de21bd1f6a99e5c74ae7457b6ae9a59c70ae154b05a585c2c151608cb0fe5874ec3ed6091b0bfa823b4113a086d0e789d804d20167978400859c4168a2a0d056892044a64a0a710aa58752c2e16088b046587f2c2b960aeb3b009817439e24b9d0b719bdf4d8fa0a4105fa87452832f0a2d0a96933e417dd6e978ee9876943f4a35b11ec2874ec1176170b0ac58552c3d965cd3338b828b42a5a48970bab82ccc189e1fef05f7854e42cc21d8527fc8eb2a912f7f17042b9199cc12f16610ec288b1afe2f43d90e9c85b943b0a1d4f3ff38db52ce2f536726338af5415ca15390aa78313c10ae1d4f1d2895774d9cd) (ReplayFast.packedGroup 6 0x170b04458232c3a561eab0ff58576c163281010b80857043b820bc15780821c411a29500d780c21943d4a1558c780c20042ba608ed15ab927bc835a445d052d8596c2e16088b0e958286c3d361ddb0e9d8572c11561feb0aed82aed1a0281010b80857042f821dc123df825d450d2c50104119f43b1a0308014c80989fd9201d501863290bfb2a031cf10e76b14034a0309e1363e714062ce21cf10b1298b03720308010bc09aafb320317193f3f9b9fc2e01c9018400859c417b24a0f0bc0827842e021cf10b128e953020308010f4e8574c3ffe178137df7b8062c6e7fb8d700fa0056c0216377b00c74e4be51b601f200828b493ba092d05d885ec417ae7f170e9c8b4dc66d26e290b7287a1416161f0b0645859443cde170b044582a2c16221f2b043582dac13560b2b0b9d8d6c4f55e1fcf058c8c50447020aaef200d7eb466d21d394c0088b1c115a7dcf0aa7660063b0a7e8ef400c5d5c3c3e1fef05f7824b43a7208ad2fd68bb2ca009a0018f388774c8efe16450f22855142eae1e1f0b7887fbc2bde1d393e7c8273c125a4eff05f7822b42e2a35333714891c4a00a1da30fe38209c2dca15850bdd821ec3ca209a70efd82e9c18220ab5050685f4418994effbe2e9b43c66d20c4f0ec285c1485fe5cdf05ec9363c3a320bc926bf50bfe1002080b0605876943f4a35b10e9d82cec2e16088b052d820acfefe0a1d39609fb0481ff08d120365fdfe10021f1d1704878c4171208710ae09d2b28eff487f0e9c94dfc2a5a6d0f36bf90dfaa6ff163730be858fa86ff3369042b91bf4129d6d7fb747907829aff655d34bf9b572aaff08252a56595fe2e16088b04658572ccfad697f85458256c17560a6b0ac5853accb1d7e7f8400857048f7d6e7f8400859c42f021f8104209b1f439e21e31043882194174a1698a93fc565413a9627f8400859c42b8208910b80873c42f026c7caa3fc20042b820c910b80878c4d0ff1f810438521fe3a727fbf04569a87c13ae5f28bfdfc775cc2fa083eb7dfc7e0418821d350ac6824f4762147bf840087a742f82444eb5dfc5d5c189e15ef04e7876145156775cbedfc79c43ba6094d0f969037c2f0a16450f22825142a8a1d570bab82edc3dee1cef060f8787c3e3e0cb322ef87a84a7be653f2c5f8313c2a724abeb55fc31043c694abf84ce99c3c744e55df0e8c8785c2a2e3345043d879ec2e0e0a27289b82ef43ba958bfa79f8273c3c7222090fe38289c2f761e7b04b38545c7b8d4f3f8e9c8e89c8ff20bef19b4854b416160c8b0b4585c2c15161e8b0aa5821ac16d6173b0bd58d6c42f92658eb29fc241415ca16e50ec287a14189e1faf04d08568466d20b0b0f858322c2d16170b044582a2c3d16154b0f95821ac16d6089b04d582cac2e76171b1ad88cfc4b07e09cf36c79eabc184a1f511980560fef9f215ef3bef82fbc2a5a17ad0568821c43d1a163105718e512efbf6e291a999ca6c2ca215a3122082c443b863b41059754f7e3bb27ddf3e6f8313afbbf1d85336f99c3c744e488f2aefd4bdc524a3dc6a2efdcb7c189e1d850a9c9877ccdbe510f04e75877ecdbe09cf05ec82cbc2cc252f733878e89ccd1d66df8b3094bdcce1e3a270bdd8259c4eb972df84f482214d9be1dd93e6fc5f64b9bf718f05975b37ec79e1e39246f8e89c431279f905f7854b4d41e5ae6a46fc7a142b0a1faf2b4f98a9a81bf7def04f4874e4cebe0b973f3e5dd7e39b6629d0b6d59d7ef6be475f8a6b9ebf2f6bf08010b389287c120a16e50ab287d943d0a158520af825442aa21d510acb856dccdde7abd0fd88552c2e161e6b16b49427c136d415fb3779127cf53e525f0feb830fc4ade39af235e8300410aa52b30ba087c54c179525fa7cf9f67cb0be64bd39cf830043ce2617d0fb08238429c2163730cf5617e2a7e163f04eb9017cdcb60b1d39ec5017e2fb21fd906579427c2f9d4f9fb6cf9f67cd73e153f0b1f820fc2a5a425cb5cfd92f4a73e739f8b9b985f2a73f46fd0b1b909743bad7d9f84b0985f43dad6d9fa34f9567c98fa1ed6aacfc30043ce27fe70fb08238429c2163704eb992f4c33f2a0d16df8e66c6b9a7cf91ad89daf4b855569f8ed287e94b319469fa63e854faf53f6a9f2d4fc5cdcf5f96a9fba4f9b27cc13e0c010f389ff9c3ec208e111565b27e3fae7fe70b9f5d27e2c1a609f0feb9f9f2893f0b572e1e85f643fb21d2f0f679427ee25237a6b04fcb494be3e09613d7e57c7e9e3e1dd73d7e53c7e3d3a1fff0bd69d47c2c6e1d9d042e854b415a20a710ba587a2c3db608033d2e8835468062188ba8fde87c2a5a0ad11f6a8af5414e2089d0aa58752c2e16088b0e8d8572c193633f10f4685a3415c60a352de58c9d2f43f152d15ea91672d43f256f12385287e18021e712cee8fdbc87b209610470873842b2e0b570feb858dc2e6e09d731778dc9c6b1e08550eeb942f4110a17ad1f6a8af54113a1f6d0f7a8329c154e17bb043d8279c97df0b1716605cfbe2f76087b04f382c5c71a17defa2f797bbc2d6e1ccf052782d3cf3dd65ef8ac5859aa8bdf5eef0fbb5e7be109e1f4f3f7793bba93df089b064d85c2c1116165b31ae5fbbe3f2e5eef8ec2854e4b2ad4eefa3779f9f4addf6097042b59bbe3d422d24a377c776415ca1e390a9c967742f1e510f3177c7a84441142ef95ea9d12af9df554f21e7828b43a7208773a57824142dca15650fb2876142b0a1cdf05ef85a7c15ae1e4f0f6f85f7c3dde16d70bfb8277c2dde16df2b5794dbc3fb27d6f05e754dbeabb61da50fd29ff4afadf622104ce9ab4c8f5e626f2f9489a6c13ce15e70bf385eec10f6157b0ec38269c3bf617070623827ec141a4f93044c98014700a21e3050882b0c2fa2390905de82162c4df1e030b8193a1411a63fbf04b38759c16ce17bb053d879ec39f615fb04238771c3b4e0c070bc38569c9f263197050682264c00a09951a6251ebefd9e0c010f388774cd5a65f29389489a6cee5209e70af385f9c2f76087b0abd8241c3b0e16970623827ecdd0a4f9305d9822648cba))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1fad0e7882c442b821fb5313f858cc131217012b3685abc17020a930ec0825bc16d21d2572f0d71b44e21a5e18b3887ffc16161f0b064585c2c11160a8b0f0d8296c10560acb0b9d85fd46b6208ed044e821b554821cf10f18826252a819ee18bd6beb83ddc316710ed28d6c4123a1d3b045d85c2c2b16154b56a087b2d0dc320e304387eb8765c21da50fd2829946b623d850e9dad38415a2271ad970c574d11c2b4e10568821c42a961d4b05a585c2c11160a8b0465874ec19360abb0f2db850369c308010600854c43a62170104b782e043b020b69052a826444e221ef5150482a1b11c316710ae982c2c1916170b054585e2c2a9609cb044d8296c19760acb0b9d8227439da14ed3474873c42c660c7304689fcb410e215310ed07ed862ce21fff04428268466d20b0b0f858322cda1e170b044582a2c2a9609cb0f0d8226c14b6082b056585cec6b62bd410bfa85eb4113a1ced6920bf9032ac3099d0ee9ba18417460a630b3187acc166e1f3705bb87a3c2e3e1d5f0abf873fc3eba093366309699de8c214d30e6987cb4115a09050b72876143d0a1fbf0f5f82b3c2ede1d310568be98410e2386719b47e986541a35b12d7387f642fb2092f0ed7a098429a61617048b85eec14f60bbb10c48fe0304c31f2d045687efdb9421ebece30c78e47c39ec6184428cda470adcc6185168534de8c316170f0b8245c2f76087b053d82eec3ff61ee70b7d8779cb4ce495af430df6fd20c2159705db9ebf3e0c31e9d06669446411999061e030825843aae7afce030efe843fae0c1f3d7e6fe87df42178505ab9ebf3df43d7a105cb87bdcf5f98fa18b38873c43c6262c0ebd0e28854f42092d699069e863ce215d30ee987ffd6642d6a10b228551439de1e1f0f8f87fbcbb5adca10e9c8313c2cc217051f6a8e95c70ae6d5d0aa58752c1696170b044582a2c11961fcb0ed5874ec19360abb048db6685164217f4ecd0c59c42ba608ed2b96a44842bde6bbf552087eb410da7cf926eb85ed43f6a16330e78826942f4a393d287e82a4c2a1a090d059c8a37bad435a9f5350858dcf5f9a6a1bd7e8267429ae0bd72333976b5b94208570ec2859849fae1cfb0b7d827ececc217bb053d855ec12ce1e870bf38c243b94308851b7e8fb5474ae385736ae8552c3a960b4b0b858222c151608cb0fe5828ac2ab61d3b0add8292c19360abb048d820042ce21e9d0ae987ffd964217f504768227554821fad043685ed43f6a16330e7882494a0da0c93287e822443e220a930eae878342e021e690b148caf4ce3a17e0e590c574d164317ad50a0a44836643e3216990c2f5c3fde7afcf190ff485ba4216370f0f9ebf3fa4317370f8f9ebf3ba43ce215a90827a42a727afd2b77822b43badb5218b82b948410ae7afcf290c74e48ebe5dad0600879c4f5fa14e10eeb822b53c4215650ac29c63c3cae17d92f8d64486bb5a089d052d8796c2e160a8b05858232ce5659e21929b8295d5c431fd93e73738862eae1cef05f7874e4115a50051a99824142dca1d85394d8313c91be17d90fec82cbc488209cec510c59c43d42f7817ea085d5c39de1e1f0f8f87fbc125aebc1062782214134215a119b482c2c3e160c8b0e9c85c2c11160a8b0aa58272c3c36089b052d8792c10560acb0b9d8d6c51f820bef045694014dc5216e50f42859443f5e0b110e98821c43ea21cf10612891131f83a7c1044eae1042f5aaa410bda964c34f831fff0476873b4183a2b9f0bfaaf9046601ebc18400827a43b0a1539255f822b417de170547608247411da1ced0a76830752b82170b0bc58226d06821dc104d882d3522821da0cae0c20042ce215d305858232c3a761cf10b1982345c3821dc164a085c041536178105458772cb795e1c18fff821c43a960b4b044582a2c19360abb048d85fd415c668e8c760f9305758283410b85874ec6b62089d0f2d82a2c1696a940dd60c20042ce21dc10f18826c5b982170b05858232c3a7617010e788d6c42f02089d2de58e8f42cb5dcc18400859c42f1609cb052d87684113a17811ad896f2c49e1e4c18400859c43f5a17ad04369aefd7e821dc10e98878c4136233010e7882d14108208cb056585c2c1516086b05d589c337e8308010ae987ffd0682170b05858232c3f961dab0f4d874ec2c66aa410ae085c043f0208710ea582d2c11160a8b06358246c2fea17b50b66823341526090d059c8a1930683154b54a07f5079c827afcdea0c23b57082089d0bdaaa9035a830801052da9104113a15c114549919b2a830801058587c2c2e16ca40c2a0c59c439da0c1d0e78b2505d28308d104386a50615a20870e4a0c20043b8209b105a685c0522830c410b4678506113aa1418a769a3a415c61632ff20c73c57c8396410468828d410e20b4d0b46739068cce3cad3c1c7d90639e21ced061282e232c8316710ae98d6c55482089d0e76853b439e21633046890c2b5483cf810b38729061116a441041585704c8cdd24184008574c39da14ed15cf8c67c2c961e4b0b858222c13961f0b059d85c042c660ac53f96751063a620870ca20c2a1c524a619cd220c20042f16154b343f876837083167119b48221416161f0b064585c2c11160a8b0aa58296c13360acb0b9d8d6c4113a086d0e78878c410e2150d046673e0610da29ed1b5f7de072f0214d70e779ebf32f03c7810b9b87c7dec01c781d000ab8042a5a17ad0e9cbb804bf5a66b319b49fa3c3b0a93810ff7bba0327031e710ee9a3c05db0282815240bba043c8a15452e6f7b606100216716a809b574caba0a5b0b2da9a041516170b04458566c11961d2b0ae5822ac1576171952809b9fc39e217010e76878c42b8217c13160823343d4a2363043882c34b891ee81af948215c9fae1cfb04fd85eec2af609670bf38ed5b4d0308010b388296c2cb6170b04458232c2bd615cb0ff585f554a02b9010e7885c0439da1e310ae0b1403050308010605831946b621d3b0b8585fac11360a5b04ed87c75020272c1207f85c03490308010b389957448ea0a8b052d8596c1536) (ReplayFast.packedGroup 6 0x15d30bb9858cc3e8a37590e7ba19c6b7161d2325ae6e9c63ce217b339c58e5143ada3134e538c7ffdeaa209370abb8323c3cbe095f6398824b4177ebfb1048282b942dca1d850f4285614299e1d6f0eefb81c5f0e2162f63d8b7ec5df618471841c98413f0e3ff9105d88cda416160c8b0b8582a2c3e56086b05b582cac2e767aaef038c76943f4a0a651ec28cda4b319bfb1d558b2ec3bf631fff5cd88777bdf63d7b120138585c122e17bb053d9f09baf630bbb0bdd873ec3f8e7dbce3d8c86241776097b0bdd855ec2c2e176722339009b97631fff0eef87ffc125a0bbf72d888625f362162f6cd8bfe44299e650f28879711c17b216170a8b856bc2f761e7b04b3b5243cb63097b261e855ec2ece4466fcd8e6ac57363b1312233766c63d420bb10bd8a6ac46bf2446719b48259c3ace176705858322c2d1617bb053d855ec2e160a8b0f45873ec180e097b0f95821ac16d60b2b0b9d85eac6b6243870fff858bc3fb2ad50cd58d5774b8727dbcd558c7ffc3bb21d650572858e4187209393487858bcba2e1ea104428cda4125a0bb105858322c3bbe0bbf0b8582a2c3e56086b05b582cac2e7635b144588e944abba5c470b0b85eec12ce33d2c458c7ffc88ce1d0306418259c2ace1d6705b385eec10f60a7b0f3d82c1c168e161706438231c2e2e1d472b7385ce4b55e5c850eb771cc75c62db313487858e5bc61db318fffb4cc5bea28e310a67b78c56262446733bd74cc63ffe09050b72855943eca1d850f4285614299e1d6f15068d6c4b34e17d90fec856bc2c5e1ddf0fffac4c488cee63110c482eec2f761617201382efddc62093f05c89bbeb626309670eb385d9c2f760a7b0abd873ec180e097b21c3778c63ffeae210b177b8c63c227406d718c7a857462b630c718c560c65622306db18c7ffc3bbebd517318db8a50c6216e5357d618c674a255dd35bd6e8c63ffe1dd975e882c2c3e160c8b0b858222c151609cb05b58786c3b360a5b042d82b2c2e7635b13487822142c720c390b17856bdc8627bcb1fb49b63bc8635fad0b4e9059c3cca08c516e46e0c63ffe0abf0a96aaf443bb29bd175e882c2c3e160c8b368785c2c11160a8b04e582dac3c360a5b041582b2c2e7635b13487859c43ffe08850b1c858bc176a17f50bd6a9404113a42810e7866f463ffedd50f5e8ccda4d21dabd18fffae344120a16e50ec287a14299e1d6f0568b1345cda288d115ea96b9c2a961d4b05a58777c3fb217d90b858222c1516dca10b17856bc3a360c9b048d82efc67e2bed110c482eec12f617bb0abd87f1c2ece44671a4685eb42d1a1e1513446fb463ffe94d11fc0829ec18f60c27235e87754127e1e150bd685a33cda3167113038568416160c8b0b45bed842e160a8b0f458312c2a9609cb0f95821ac16d6089b056582cac2e76171b04388d6c467e216313d57873c410da5bcb0b46828d417c194d18fff95f3c88ce1ddee268df174da1e260744686e3463ffe97514fa88533c6bf2b0d16fa86234615a2170505386c346a5ee499d0bdd82eec3ff6319729b085bec49bef490efa8c7ffc3bbd9f51844287ffc3bbebd510fffb5d4507220bbeeba8d6774441197518fff87a85b6a21ddf223385d9c2af631e2eda8c7ffd16a214cf55a8c7ffc2cc21ddec5a8c7ffc110a2bd50eef88625b9420bbb063d825ec64220bbedea8d5f3c88cddd51b4879745c2c72162ed6a8d6abc168a17c913867d5461802099d0e85a064417ca0815060a8235c39ae1fb70efb853bc15de179f0fcf8297c2cbe0b5f0baf82a042d0208dd0b6ea3e443a72e650df28c5eec3cf61d170a8b9f5735ca316170f0b8245c2f76087b053d87fecd539e651dd288593c3d061d8553c887a7b74a380515428824142dca1e85063787a7dc4a20a2d0f96822b5a0a1e2518b6a8309c14f616fb0ef38768c1286c4510ee787f64168a17c92e8b87a8466d21e51058582b84f759c4518f6188574fd161d9f049697eb466d26b0ad428c7a7ca0ee08ad6028828b5a0a3159f0ecf9b43cf8baec60e028c7cb4a0ed80518b4187a7bff231fd92e8b6fe473f224e91270867e46d562174923486be46fa220b652cc863e463d3e168365c88593c3b0a153953c8c5984ff927bb70fe38309c2f760a7b0ffd8deb44d01cb918442874e57b225077051687cb4115a1d9f0acfa0e47f6c22bd56e506f6463d0a0c6f72c89ff242daa1ea1051687cb4aace53676e508767bcb231fc7061385eec14f61d170ef38768c2b461dd305918548c3e5e0bb30bec9be4c104a1ec319b48d6943b9d819184ce8774d35220c430521826cc2b661e375b4885a0c2bbdb691ab3385a8c13ce17e70bdd855ec17761ffb04fd972c4632d9a918f388774cf9de16834ab085ab43d5a09ad0ad6876b43b6617d7041b859dc121e081f05cf829fc3afe0b7f0af8a5243e9231d19218785463a92309873082652463a725b9b7b08b24451a227e9d7688856fdb942174f0b308a2ac2e0a15d30fff8fb5474ae385736ae8552c3a960b4b0b858222c151608cb0fe587a6c3a760c9b055d8246d8e2217f50bd6b85038e2316710ae9823b4ae5a089d051f821b43f5aaa41102fad38439e21633058885ed42d9a0891054985abc12de1d2504b4b9783da231f2d1d1388625e8218d118482876143d0a158515ea85d3cdcb6dca10bec856fc2d5e1f2d042a890944a227d9ae488c7cfc87ae08ad1a99824142dca1d850ac29166ce536174f0adf976b4dcb61fd90bec820bc488216aefb08c59c43d42a411720885d3c110a3369058587c2c1916170b044582a2c2a96082b0565b30443e7e43d7371485b943d0a165122cd825bc162215bf0e98821c43ea2f640e608fed842b7ef4119104821543f8e17bb29f3790463b0a4abed208c7cb4115a15bf0f9fbed842e9e1d851455b4044da1e7c5d0b82ad3855281d0118b82a7b84147e205f0417a978415a2b4e10438abf843a3aeee0d7f0c2004180216710ae987ffc2a961d4b05a585c2c11160a8b046587f2c3a7615cb048d8796c2fea08ed044e821b55482)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x17bb0abd873ec12f6711af994c84543cb5b3298bdd821ec17761ffb057d8c65b86530953041660ca65d0a38f4fe94fd5443dfdbd298ee987bccb3399d29faa8832dbda531fad66946b4a7eaa217fee694c20043d3a1ceb044d8296c19766d5d044e829cc3a9a0a8d0f46879042a7a0c350e8a6a4a6171e71677094854b4125a0a0f60788783bc253686765c4684a70c52c1298ff98282c3b4a1fa5063282994171e3d850ffb85a0dcc52cb890f42b81c415ede62984568283c66d24524c314ef3242eca1ee538b38f804190a0b17043d8791c118e90297e149ba24914a08352924bcd2439edfc298f4ea10a412260c05057b82c4c3e268fc95fe4a2f243aba1d63302487d4c50ea3368c214f5e252592d2c9054582b2c2f36271f05fab3b25dd92170b051d9e3f320531fd90bec853dc39ee43710f9199ec37f93155b0fad85c2c2b16098b19b49c4031f932b8f0bfe8556c3ab61f5b0b858222c2b16154b061d8262c66d261b306388564c2c62a9c8c5e4eb7255d920b0b0645979f42e160a8b05b58766c14b60acb0b9d89c7c17ea3cbed6e4f57242e160b0b27788cda4c091d5c98ae9858ac14b60a3b044e823cc2c66173b05458322c66d27edcd4e4c59c4571e17fd0ead82d6c3eb6088b05458562c18760acb04c58564c39e233692acc7bb261616aec999b49fe2b9d9315d30b1982bb4113a9ac915c785d4c1476153b0b858562c16161f4b596466b262ab61f5b0b858562c2a96098b5964ccda4b921d2c985ada1e2325931d3b0b9d85c2c15160a3b05adbee2379930bb50ae987fddda92083521c4873dc2fb2ab490ea985a0dbe92cb89048287a142b0a8f49057b820943b5262a719b487c2c19163d85044582a2c3e8a0b4504d582cac2e760b193d1477d26115a1f2d05078783d9e93fb616e5063d263d0a0af7340d820943b5233690ad0958d43e161f4504458e51412d616310afc6ad26171e0c852924bcd26d352336905858322c1316170b05458562c1476173b0fad8ae3d1891ed49840796a256a920b8f0642aa5236a931d530b41953ac29ee5d170f50a7e457f224e1105b2853942dca4fe0d4a4d9a24171dc949c8a48282c3feeb1498fffa51243bbd91498fff8777c3fee0ad7043b87bbc2fbe1edf0aef87a7c2dae94490e9c832153491b649848a82a33ac931e9d0ae99eacc3e260b130eae858cc18da1f45318566927e4920bfd15c797ca43d422dbef924e49243dcae2493c69649269e26e24999b482c2c1916098b0b8582a2c2b160a3b0b9d87d6d98931f534624deacc2ea5f4498fffbae24126dd4499a3a85a732893f5510fef7912666d27b66d224c59c57f12170b0aa5986cc134233690f858322c2d16088b054587a2c13d6099b056585c6c39e21ff50f18bc1837f130b0b0aad8cda499a5ef8997fa974a448ea1753052d8f784fb65d789852d8796c2e160a8b0aada1e263c76fb8995c785d4b77131e9d05ad971f4d951eb89faa8822db571348b30ba972e263aa68b0954c4a4e243b2ec408c9c4f10241802099d0ac0823243d9209c90ae4877242f2e0ab704fb82fdc2a1e1f0f04c78320429bad7090f0c82d243c1e08f70ffba82256312080ed4c4c774c150e1e8737db8261b631309e90442b3a25d11243890e7b85f65bd128391050777a262c1ae6890f50976b4b5cdce89847682fd488ba5fad3359a5a2666d25cd2f344d982439ee486704e987b4c2ac609137144a8a243b2a15d50613829ec3bce26817e78853dbc5135dad3b6c68a262ce23369058587c2c1916168b0b858222c15161e8b04358266c159617ab0b8d87fd4159a30df0e98826c439e20b390ba287ee3d1131dd305b2853946f5a4fe10ffd85eec13ce16171fa3682274e121e19047b953ac29ee1fd92e8b87a85f6c2bf9105078deb449ba2470eb84c2535c812e309050769c263d0e0987053d879ecd576db098ee98779c2e2e15a313938768b1613c4090a96824b4141ee4090f0778c261692152d0ffb85a0c3e5a92090f0c823dc110a95090fec85f6429ee1cf72a7590e232a13d2090f508cda416161f0b064585a2cda1e170b044582a2c3d160b6b044d8296c10560acb0b9d85c6c6b6233f165048203ca9d614f747048585c4ea6a608c704c59c413a6156313af873c4ec026d8ed304c245c2a2e0a7b0f3d85bec3bce0a270f289b19c3b45ca09841a8215444125ed9283b7482657aa5ae6c904c774c150e16870f438261c2f76087b053d879ec3a2e08170ef38545c13a63ba50f09859cc3b45e4098b96a102588130b497aa8610261802099d0ac0823243d9209c90ae4877243b2e1797055b827dc17ee150f0f878263c169268671830a4bc43a721e19047bb4bc515e20b050ffba7184101ef9f10ea28539412ca1dc54f78a77c5c0e2681b19b482c2c7b0a170b0412830943b460cbb0e7b8e5141286ae511e8a8558c13a59df18bec873dcb7161da342b885eec2f3208970e7d8211c3d8e157b0b038de33f3e31dd350f885f6439ee1da30ad187b0c3a460bb30e8b93f842f761f252fc5687c75de20b651bd693f843ff622553eae67bc675f24abb057b6bbc63ce29af13153b81c475f20af70f699159c164a17250b0b9da142f760a113e1066bc63d422681053d8309c44118af18bf19cc2c2d8a4f58e978e8bc429ed92f18543af944130da2f1ffc887f64110afcf185a285f242ce233690ad082c2c1916168b1ec285c2c15161e8b0ed28768c189609cb0f95821ac16d60acb059585cec2f56094356a88e5043d3208090ef08fda42e31c0f18b388241415ca15650fb2876143d0a08f7057b87fdc2d0683710a7b82d15ff221fd90f508cda416160c8b1ec285c2c15160825061287cac15960b2b10f28e51439e2171912098203b06e3e0712cb587b0d4ae217d90e7b96e2d0ae217bb058b97e2c10f615910f2382b634ae3681b0f50ae5c30ae31dd3433882ecb72e31dd3340d8cda416160c8b0b8582a2c16d6173b773887fec2c0e17bb0abd8211c112e08590f61ad9c41765ee718ee9ae9c56ce20bb316b28745b6ce3) (ReplayFast.packedGroup 6 0x1ea14b347ab67ff22e6690a9772b6788128ad98fff857fc2a6e095f05df82d2529b2e8d904f29cc843a2e1717044b85eec14f6157b0e7d831ec2c0e72a958a465366145a1f2d6234693662f8215c10b3a613663a1e097f5c6cfd5443efdd8d9faa8854e42d9de8d9dc188583594e1c8d9b9908745c2e2e08970bdd829ec2af61cfb063d8581c632dff598fff828b42a5ab149055fb29c4e6421d170b8b8225c2f760a7b0abd873ec18f6160713588c65b76b30b2d189476d661802099d0fff856043d9209c90ae485e5c2bee088f05478563c190214dd0f0782e3ce2ce08f70ec2b5c235ab31d530e96a35663ffe846967cc857fc151e1d1f04af825fc29fe0bbf6fa898acd7cb2956934876a56618020bbb0473876043ed21dfce8acc7f1c2c4e17bb0abd82eec12ce15874b946f96616921fff042ab396502d214cee72cc5985ccb20b2d7a2c9b8a4c9527dbcf32cc7a743ffe0abf0bd6bd16568b216850eb78538c15a2f269612c87a34edfa33f10eae8746c3e26233ce12cc226c19360a9b0b858222c15161d3b0b1d85aedac920b52fa2cd6984f965b45986008267443d6d05904eaa21643fba53610a8c874643ed216c10ec088f95ead1885984ce82ef4a6c21d18e82cc30043f8e0c270b1385eec14f6157b05dd87fec2df615871bd68f3d39f33099d0ee9874e55d3209dd0aee826cc2b66175d0edf82a156b320b490aef82155c732d3990aef82cb55bd21ed4e9ccc577c2cc2cd98f1ccf76642bbe21890e6abf666177625111c7a776662bbe0b2d46cc8260d9b33816904676366671ea2e850aea6d666197e0b490aef82155fd32e569046785984180209831c7aaada42bce17e70bdd821ec2af61ffb05e3827ec6f5a1595066087943fd33e5690467859841306832904ea6ba661802099d5a8c82054182a16150bee82bbc3f3e175f054085a0411ba16dd0ecf82d259531aa999cfa8574b953392990f4f8260c2c9e383d40b464a673932164f0642b11a5cad2159f0596b526489f99c99f44c8567d193216610f4f632663d3ef49984ea82cb5a9331fc704138309c2f76087b053d8745c174e1de71f00b26a3d1331e710ee9858343d3e166104ea87f1c104e0c270b1385eec10f60a7b0abd87fec110e1d870e8b85c1c188e1747040b85bec138e1de70ac38deb47c0216510f288568c3b4624250ec88548c576a08990bf882ecc178a1d09232ea7464130a168504d487ba412319d199388874643bca1ee904d4877e412f1b519860082675e8d2d569470c87b2413920c810a6e8783c11ee09830b30824642d0e1587043d855ec178e1627110482cb42b2a2b5cff0cc26146d8dbe1986138589c14f6157b0ef38561c53218e198f388774d403209ad0ad6876b416fe15f10459856fc2e9e3165042a82d24150a16615a0c82cb45d167aa9371495fe43f8e16270bdd855ec17f617a7060b9f66c2b0e17cd637487fe44e21b4198600826743e7eab690bd685eec17760bfb065385e9c12ce0c176c74b3da43b021fdd4fb485a1415620953061668067bfd2166105678313c44627e7ceff4c3004133a1dd346f487acc15ba1fbf056794184a6c2085505a482a141306ade9110482754165a1ebf55b485eb42f760bbb04438789c194e1fd56c74876042d821d19048c87b942d0a24250f746b7a63f8e43610613637a618021e710ee9a59a43c8a15450b78827c419661fef062782d24150a085504c1a2ba4165a6e292bfc8ba2cd1521fc704138589c2f76087b0abd82fec2f4e0967060b853ec2b0ec6e90e8c8b424781215e534ce9fca38dd316e50f7285a142ca215a304c88788c15ea0ab1619462ba61802099d05f785eb556d217bb05dd8221c2c8e1e2706538259c91421fd567b487f75b1d21d810b4a822a53ed209d50b428589c3dd2157b0ac382463b1d3080104e0826443dea1f6d044e8296c2cb63ed50b858222c16161d1b064d85c0467e21cd148a067da62d2a08a91532827539ed31e9d0fde8788c2dea1f6d044e8296c2cb6170b04458746c2ab60c9b19f8ac6a43ab9ab6986008267439f60a870fe38279c13aafd690e8c85b04177af568feb4c3004133a16e50f72879443b460cc10f5ebd5a63b8e1fc7293f755a6190a956985a4a05a3cad317ad2f3ea09a466d23cd51cbe8552c3a96170b04458746c2ab60c9b19f88ae3d635217530fa9b05a616c64ef0c0b4daacc66d2be6985858322c1316170b05458562c1476173b0fad8ae3d98919669d4d49f9f3ccd3b1311ec09ebf38cd30c0104ce87b24139215c90ee4857dc3a1e158f05a4a84a3e4d3155b0bad85c2c3d16089b0b8d8cfc43d1982698ae982b2c3d960a8b0ac5b4b24d952bb89045d8c7d3e8d31ff70bef87b7c1692c4690f779dc7388d309e964a4611a618021e710fff87a0413021f610470873843be20bf10f1b854dc3e6e088105eb9199c2dae45c105a482a1587520b2d0eeb85eb577520c510e7d827ec2f76157b04b38745c2fce3d8116606eea63d420ad5046a8fb54113a1f6d0f7a8329c154e17bb043d8279c2ace4beee1d4f76a43d4216613fc58215bbb53099d0628873ec15f616fb04fd85eec10f60a7b0abd8259c178e0c270bf38f6043baa1da3189487af42b29a9a9abe78f60393537e8b1f0a8768be3530c8550d46c6a63ec6b648e8d4c5d4cfb661f52f0d4d742c3d39a1a9d8548ff85115181a98f4e8226c14b60a3b4d5482273dd530b5b1480bb2a39d531d3b045d85c2c2b160a5b0f658ff8448e9a6a98f4e8574c16a61f53063e8744cea1d9aa985a987d4c18fa1d4d31fe87573e55316710ae98772c3cb6173b0b5d8227439da14ed0e78858cc3da24168f654c59c42ba6155b05ad85c2c15160a5b051d85cec113a1ced0a76873c42c660ac505b1bb4a416a5a8a985a3acca42e8d88a9932f8ae3ddf11b0a9856587b2c1516158b05ad9b2a5a59208bb3ed96fca63d3a15d30fb182d8c3aba1633277887f0c3c4a506ceb94c5eb4bbf99729be599cd73ce537cb318e469ca6735e653314eb61ca6c2fa2d031ec08259c2ece)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8c7050b85d9c82c21eef54c282675b30a1f15044a87f75730a90f90f72874642a3209a90b7e8270c3d45b98584c2a8fe3b30b081d16ee82753d30b15fd167c6a616133a160d0b8aaed6413aa1fef0eca82954bb9e16b1054582c6c3feae4790fd785a14140a1efd0f2963a16133a1eef04c1abc14120a16e50f72826142d0a1faf5c4285eec12ced28505f785c55c90a0c27053d9db73a50b08013e2eb09e415a214e34468a381410e20c4104209f3e43a6209cf19f882d14131ad485863c997bc2d35e4859a38a64143fde14d122e6b5103710b1cfb058382a1c3f8e09e70ed18f87539f20b81044aa381413aa0bef0eca8d1c43fde5dcf723c82a2c16361ff4d782c3004133a0a85530287c041702089566828259c2ace17bb043d82a1c3f8e17fb04638285c2a3209d50afe876551c0a0bef1a3887fbc2d621e532ee78281415161faf058d87fd5c8f1cd058600a381417de990506138589d7c320a7b0abd857942df615873ab087463320b08010f4e8267413aa34710eca87fbcbb9e0a8b064582c6c2b360b5b0b8087fd42a620acd0b8987574107a2c48c702c2004bcba7c5d0568a234480da1700d302c30043b02fff94a0282a1c130e15870bdd879ec2af60b7b04b38299c2c4e0a5504ea85c54133a0bef3e2e82b4410e20c316a0287c543fba1f6904aa826442d41d40597ee82753280b099d0e8c85464cdfad0050bdd8259c3fba0cc313f38309c14f61de70ed1857957bf1d00585838211c3f8e27e704d4a001613863f1cfffcf4565aff2735d1b638259c13aa17bb0afd82d1c3fcea3f8ebfcc2674150e168704c385eec10f61e7b04b3877ec2e8e1f67040b8299d47f209d517ee825543fba0cc32f8968fe63e2a1715060987f4412f1bdf98600826743a321519337e85c843fba1651351489f9babf31e710ee9907843d5a09ad0ad6876b4121e0b9f053f875fc2be2b8d90ea98282d28f2316504ce82a143dbed47943bc85b943dca09850b42825bc2cc290f96a7cbabe4164e17270bdd821ec12ce08270af3827542b461da3057e8a483d5f316b50f5a8270c19864d8f06008267418221d81767c87f7412ce17bb0e7d82c1d39f347bd0b287b3e63ed20955048c8275413525dd90413753e62ba61e150b8a87cfcf8bac2790a7182b4410e21d310b188cfc475c2098d05e98226c2e163550c87cc3004133a0bbb04bd8d00c2f76157b04e18330c160e0a870fe38279c2ece1fdd0ad185bf415fa09192ab0827530ef31edf0b308300592f28d7941bc87604d39e8b79859385c9c2f76087b06538259c2d0e082710b860de618021f01052a82754104efc79043d8330cdd218d798600826743e2a08950ec08295413221ef5065382a9c2f76087b05438559c931da97985098593392f3099d040e82eec3f76097b0bdd821ec2af60a870fe382c9c10ce17fb0fd385d9c3a3215196d3c87f74cdfa176904fe857f4156209d50aea830b42e2a0aaced3cc267419860bbd0b5a6a9e63c4616f4e53cc3004160e0b270b5a87ad413860cc30460826a384f31d1b382782c6bf8f30c0104ce87f1c2c4e17bb0abd82eec12ce158724c787603a8f3f539051f651e63aa667bcf23cd773c3a620a8b0acd8a143f0f30c0104ce820744f4e09e70af38779c574e17bb043d829ec3b0e164706538259c11ce1d170b4b877ec3c0e170706238205c152e0c67055682154669209d5044a87c543b021fdd0b0987da43c46483d048c8dfb43d9a09a9044c85bd43e6a0a58f1dcc9ac5477327d51cd770ee749b20800c1dcc20043f029140dedcc59c43d3a08ed739c9b7f579721fad18c987574187a61c115f885a9439e28fa10448951fb737314e305a282d4c11265478d4dcc9b44b9ba3e012b998745c2e2e17bb053d82c1c150e1d670e8c8546478127f5ccf5cdd9748c0a17650e7287b942bca3e01175685c5c112e0a7b0abd831ec2c0e4da0dd5ceae243ea5dab9851d858ec3c76170b044582a2c11961f9b0e9d82e6c3ed61e5b20b3922b305739cb904498cfc379731e9d043eb52e339731e9d0ae9b86a43ec6163d05898e7041519d4b98f4e831f414fa0b5305b189f8309731f6360b47e2e68dfa5f334394762e63a72701704ef7a2e7eaa20a9ed45cc235c3f6e1df70a7782d7d75b1d0b9faa885ddb21731fff48ec782e7eaa21f5ed05cc7ffc11920c8f7aa88763b7e731fff046482e5c3dee1df7048785c3c191e1e8f6b9cc74e52e7370170bfb79ce62ba61f530ba982d8cc9f9fb39cd9c8765c156e9538cd9cc7ffdea7209370abbb97645fea3ab52fd699acd5ab2247567549773cc5660a5b0b2d82a2c2e16088b0acd85b6db271f539f29c825842b2e9539f2ecb78e3ca73a3d904f4854e5e072b139059bb78e3b273164b0465857ac14360a4b0ff582aed0271b139c89c828ddbc719139d09c8235dbc71a139ff1c85f5dbc718139e91ca20e3fc7379cf0eabb78e65fea3ab52fd699acd5ab2247567549773c14b6165b054585c2c1116159b0b6d8592c119615eb050d8292c3fd60abb691c82a151071d2398bd682a1464ee89d97a1c823b4dbfa0b635354971242d4a0ac55240951fd1f41f4398400859c42faaed815c8085c042f821dc104388234439e215e10e76878d43a1a08ccc41cd142cb9a5f0398400859c412a2155105a882edc3f6e167704bb82ddc1202087704c182a1577b20a77043882d2c15161e5b136885a744d6217ad2014831db77b315d304388552c16965bad0b8582a2c3dd61e9b0e9d8796da892f060d1ecf67654bb2d5d966ecb9764176e1fb70b3b825dc902dcdd98eab8235c2fae0a37240b75766166e0b7772ecfc6a55ab1a5d9846785d3c159e0c4f0b279205bb3b3c4690f2766766aa161e9cf4ecc7a7410fa0a7d0f3a627662f5ad729799485a73a3b379cf0fcb6476613ee151f7aa88327b83b30c010fff87a053a521536ef6cc7ffd9db2095f576cfd54411bdced9efa8ab4a5eaa2fd296c6c85b3c3efe0a9f20f071b67eaa2177ec36cfd54417fdfad9faa885bfb75b30a0b56ac76b67d5b2) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x15a30ec88548c2fe20bb30ff885ecce582a448ec0ac30043ce2099d0ee9827a57cca93e5040a858542ebe159f0f4f8260cff921fc704138309c2f76087b053d87fec3a2e0ba70b7d8779c6f5a3e010f28859442b461da30ec88548c2fe20bb30f84874242ce6164cf9f2c3004133a08c118c264f96133a1dd345b2907855bd2536128308298c2cc61e6304b187d7415ba09330e9f87afc2e0ab51904a685f7c1306fb655454a1b9553cabee544526a79618021d191388874a59dca74290e7d85eec17761d8105b485dbd7dcb08933105996cc761a2dbf264973b962bca1f490ba48deb43b4650290ffd82e641322b9a4c372c24bd15ca92e50af28deb43b461ffb0bdd9cfe315cb1ee51212876bc17b2db64c972c30043a3227115e7282305d74ac8e4de72c26a509ca09d50aea87e3473ba1ce50f628768c94ce15c30ec887b9c5e1a1650c272cdb1c177617bb0e7d9cfe42ca21cf50f517239618021e71040e87c04152a08c105608794439f60afb0bdd821ec17f608870fa382e9c2cce1ee70f74859342b86176d0ed182bc42eca16b105027ed96160eb3290b8376d97114a0825044982d14c4164810c5b2c30043ce2099d0ae98774c3d9209c90ae48563c101e66090b82ad46439ee1ff704c182464150e1e870bdd829ec3ff61d170b7d8779c6f5a3e010f28859442b461d910a9185fc417660a110bd9853dc17b279f305a28a834547a4810df32c3004133a08354b32856043d9209c90ac7b3a95264a0918cb32c3004133aa265453282054182a16150baf8567c3b3e1e9f04c1bd26314cb9eb90f5f87efd5bd217df04c18d1c344cb099d0ee982535334a1ddd05318798c15ba09330b9987afc89c2ade94fc8b3a9560ca17ded232c2c2c1916098b0b8582a2c2b160a3b0b9d87d6da351c8658bb2873943dca5e30d832c30042e2a098304ea829543b020c1172d29b80439f60afb0f7d85eec10f61e7b05fd87fec120e0887056385c9c174e15c765d2874643a52bda575d2c90942eca346ce5d2c79c43dca15650b428568c3d620b750e7a853d43d6a094918f26f6963ce215190e8c8db1c3dd29aa50ab685fc42f8a0b252f1887793cb4b15e51bd68568c3ff61cf55cd2c5eec39f60c50ccd2c3004133a41e1040a830543d3e098304ea9bac42bca4adcd0d2c2c8c1722af911176b2494ed01dea584e18784490c24291164e73a963ce20a870f4385eec14f61ffb0b7d8deb48b21c6a5a8308268c2eca1ce50f72a9293354b0c010f4a82b042c99caa5bb4782673154b09670bb385eec2af61cfb04bd9a63b454b0c0104ce87ffc2b021ec904e4877243a1e088f05478563dda4a0af762528586448ca0c04d252c5794bc61c4a58600826742b021ec904e4857243b92ed250b4282bdb114b0acf0b4285dbb614b1e9d0fff87574772a0c02d052c7a742ba6e1a90fb1858f4187a1d13054687534113a0a5b0b2d85c2c11161d3b055d858cc198a0a72c392f3495e78a0bfd759276c9610aa0b2d0f6a7ac97f1721e4f7012b912466d216e50f729fa4b264b0c0104ce87b24139215c90ee485e5dda4a09830ffb7b497425208f6d692ec7141231cd25860082675124a0be5040a830543bee0aef0bcf87e7db24afb3904cf764963d3e09d50fe3a4714184dc925a7488f803124b0c010f38bd8943ec208e10ef882fc5c28a8125bc1c9170463adbe2584b38759c2f760a7b04f385c5c7c0227a6fb12c79c43ba6d4250b2285514176e1ef70e778307dee8a08355512ba897508a0c4ed512f80943ddeebc519b482fbc52ba2b8f32d987fbc68e20827043d8311d000a09cf24d187f64e20242b10b858938cc6b9d4258f388774cbe5216ad0f56859dc121e0b9f79e285d3d88d2d479041abaf143e7e171577e28cda5c04b0b0b06458262c2e160a8b0ac58296c1476e3c4f7e2ca574571e65b30adf8d1c4165a0827043d85c9c174e5a9d1922820bc2ac61fd96d5c87d4bd78b5e7d41349f17567898bc58f2d8c57be78b09e96afc6cf1666d23cd4e9e2c20d57e72fb38f1e2c5cec3eb62b8f5d5c60f174e5217650e7287b942bca3e01175685c5c112e0a7b0abdb571618f61607170b797162a96086b051d821c43f7208f905a9767163dd60a1b0eedba7643f2a7d0b0576859d3638b0a87109299b73238b17bb053d8745c3bce76b0c0e2c574c3ffed6c505d1830cc14661d370b9b82bfc13fe1539542275b163ffec8c5050ca7315d18a1fff4562857fc2a6e14ff6fa889ac460027cb2c562c260c2daee2c50eab8227d7989e2c5fe6285f5c146e0b373b2e7f3162fbebcc58b6f9564550899cc5f0a2bdd15318ab4c574a28260ce665b4c59498b131413be9f454262ae513898b098372a261316100216710a80823c5168998c58fffba3162a3e09830b77723163ffede4570a2bdd15818a151f0b8f854e54e89c0c58e968a4c4d21ec7450e7fa7d163ffe1e8f0abf857fdea721d3efba2c5e143dee1cef060f8787daf09a7458e96b1d17f68a16610b777ed16100216711498bcd142a0208f1061ba2d17f6721ed6f9a2ee5144d620bbb063d825ec2f760a7b0abd8279c2e2e176772a2ad5141706170f063fbd4e43c7db545d42285ab462022cc0f2a2c7ffc191e1e7f047fa6ce4127db9458b6f8577dabf2df50f4a2c78b42d3e16df056b85bbc13be17f75d6c8537bc28b0b9705ab8535c3fae16374bc28275bbc8bb2450f388774c3ffe17850b2287914128a15450eab85d5c3dee1cef060f8787c123e1d1f044f85bc413e20b330659854e5ef09b2458fffaf11412c217d7051b824dc166e15394f5c6f11756a215396c22b5115888a16ad0feb855fdc77216deea22c2d5c103e171f71dc85bbb888bf8450b3085b5bf08b16610befaa113b08b1e377ecc89ac42bbda8458f388774dabf216450f22825142a8a1ef70e778787c3e3e16f104f882ccc1966e8b90ea98282daf0af785f3c2859843dddd7858af7a5e163a5afb38f3c2ddef43aa68e8505dd87eec12f617bb043d855ec2bf60b07054382d1c3f8e086704f387f9c2ff6) (ReplayFast.packedGroup 6 0x17f505eaac29411a2fbb50e788564c14620a890fb9a67642ae9de7585858322c2e160a8b0aa582b2c14e24f690646822732ceb33f104c6799d613861d290488874644c121658dd3af29d4172e1df70487be2e42fedca75c93a82f9429ae0b9f7c5c85a7b24eb0c0104cea21d4182a0a150e6b87e7c2dba0bb50f4f82a1568ea166140b48593b68ebe4753fe48c495f0e9e47585fe8260c2c9eb87556aa7e1d695ba7fc8dc3ad1bc5434a1f530f9787d8c2fb267f0c43ac2a15f7aa160d49daaced5476a0c010f38be2e43ec208e10e70abed5836a0856d7dac26741306be257eaaa9ed43fba0cc30f8ab75534f6b1e2320ee71ed629c60b52c3dac2ce410f1fbb585858322c2d16170b054587a2c1136173b0b8da0ae3676b1edf0b30a86d3276be5b50f6fa8ed6db9ec1b50f2760ed616c61f63277887a742ba60b630fb1858cc3aba0aed05e18830c113995b584c29cd73cb6ba9b504c18f60412ce17bb0e7d9e0e5836a174f7c5c6a6d618021e7148da87d8411c20bf14092646d7ad6a83c550dac5d3d836b5e7d41348cda472fa3cd50aa585c2c2ab61d3b15c7aaa646afa327ceb5ac27a5d56996b58f4e82d15cb8a170b0e8d8556c3a76b5350eae66ad6140a1ee8f55ac79c43ba6ecb50ed68dd953aaaa3b95f12a72d5537216e50f72855943eca65337c3c672d6130a3e96f65ac79c4133a1dd34f5c87ab4135a15ad7faa820bd7faa9735059385c9c3e4e17bb043d829ec12ce0afb0b438209c2bce1f07779a854643a32972913f3826a43fba089546ea82753de6b16e50f72826142ca21e512bd0830448f799735840087a75326a168504b78538c168a0ad172e285c2c3a36155b0e9dad4d43aba1f1305a9858ec1276153b1d868222c3d16158b06358212c3e960c790438878a4e4e5b5358494831e418d6166b04458562c2c76169b0fa9a0ae416a59935db1a85eec39f60a870fe38279c2a321d19471a8fbd42bca1da36f1a827546d8eca78ef1ac3004112a0cb50ec085c8418a18e35d81a857946921b635860082674103a17a704b3a10d43e2a08950feebf1e43b020955337e857543d0e0987053d879ec2df61de7053382ab5186a0cb50f28831442bca0b210ad1873f418598c358600826743b461ea30af2873f42ca20b210616610d61802099d0b5a87ad419860c110feebf1e43b02095504ea6c0d639f60b070543879442a321d194b94bcf944de1bfd584ce82eec3f76097b0bdd821ec2af60a87059382a9c2ece9dd50e8cb69e53daa1fdcfdeac79c43ba6b7550f56826b42b5a1dad041b87bc42be21d330f9f87b7c2e2aeed504c1859855baac9794eeac7b94130a90f8d6eaf97542f7689d4c6eac26742bfa0afd138887b942b45e5d58afd82a1c3f8e0b270ed387f9c13aa16b52ce78330dfc329094c4eac2674194e09674f6a87f74198616b50b93a2de410f61ee50af3b2a933dab0c55553c7bb56133a174f566aa2b544312223105dd825ec2f76157b5a8a87f1c164e1da70bb3856fc2daa16b53ffc8d02315ab0c01466a8f60412ce17670bdd855ec3f8e0b2704bd87b54b39e1d810f2ab335359ab0b2d666aed4542b7d8cd58600ad4542b7e3471059687f1c104e2ba7371485eec10f60bbb0bd38259c2e4e0ba72ce7821343b021e55151485f344c4e0b210af285943feab1e1135e18817c2e4e15e5043d8a2739eab610505c88980c1775b755c0b4a9d55f172771cf3aac59854aa9a7558600879c43ec208e10e708215c3bae16d70b8a8260dbaaa0cc30b61826757c4a235d0fee8315413eafd5586539cfbc154ddd55b2b0826d33aab0a871092a51035aab1fff52aa827dc29de161f0a8f85c7ce02e16eed2aac26743ba61fff6d2a87b7413ba15dd06218290c146e170f0a7fbf4a43aa6ce550f1fa35642e0a15df276d8e3d417fa09835232ad854119dce55d32a8e3d4134617650e7285794ab226cb0d32ac279c2fce17bb0abd827edc129da558fffb49543b2e08d7049b82cdce02e0ad6d92afe2e415add2558600879c43ffedc950aff8323c151e095f055fb6a543aa6df5141ca85c54feee93950a679ae84f96609d50eeaa9e55b72a16e50ab285a1489c26e01052a8315477621d810e7d82bec12320c110bdd821ec17f61ffb04838221c3af617270f7487b04172215d10bc685fc467ba59ced3cac2a1c3d0e17bb053d85bedc129db95a9b09138477621d18d5cac2674e1ee17bb054387465d30a1518c9cac7ffc190ab5156d9282efb072b1fff049f85c1575b2c09504a694d852b2ab5150fff8533c2d0a9994cacac7ffd6a2a14cf2d309f2cc3a32151974caa66577dca1d6ef4cac26742ed20b6970ca87f743e9217490454940a3c32b1e7104ce8ec1447ce176905dd859ec3fba17bb0f3d876f4177a08a9047d873ec3b4e15a70f28828343a221f090e8485933b52b1fff0effa0a54299e1d856f6c822b4ca1ec731682c92674e64240ad19e960a5788d208ad646cb1cc3b92b099d544aa82e5e92ad4950beeabb63e92b099d05eeab4a3a92ba4957aa8b9256e02e1fded24ac2e3c141ea71538b3876143d069895e5c4822b43feda8958ea9b425411921df70f47a5ce3a12b0bb5404a642562fa2a978f04ac2eec3ff62e16e04ac2fd5f6718095ec0ab44554e2ad9d97b8a820d42e0acd1505679c05bee2b97150567be2e4129d97158642bac559a29a7158600826743d9209c90ae4877242b1eed24f58ac7ffd8cd2b5157e8aa1c95078a17f505fe8786c2e160b0b19b49ea4bfa2b1ebf0fdf913842fbe0b2d042a932cb9a2bd9150e9fbd45775b2b515d854bd854571e155b0fad85c2c2b16154b04c5a5a23b22be915380bb11a3d22b0c0104ce87b24139215c90ee4bb493a22b0c0104ce83054142a17dd0baf85b742c9e0c856d0a82ff5ac2a08355d6cbd85748cab61599b4996cbac2b099f50d287cbdbd4a17d90ee7af9a466d256b0ed0aec854133e6eb10af282d9429ca16e524886c8563ce21dd3041ab11a575b27fc90fe38309c2f760a7b0ffd8745c2df61de71bd68f8042ca2))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb5304e7831f4168a96b55852831e4a8f2a80d0b1e821ac1516170b0565876ac3a36a54cd956c2eec3e8e0967060087a74133ad0ad0fa982d4c12260c7d5852820f43fbac4ad0ec0b99d4139e96b50fd785da41809c4ad8fb499bf4180a16870fd7821ed2d6a0c4740028273b115b0a05060282da42d61d0adcfe68e5f3215bc32d0af7782b61802099d0fffbc4b43d9209c90ae485e5c3a1e088f054787fdc11ee153904c18538c2cc20919054387a1c2f760a7b0ffd8745c2df61de71bd68f8042ca21e510ed182b85ba5a080f6196f025575b217ad7754b8333ba5b16710f388774ca9d6db091e3885b0c29ee17f105d9832242b220a490bb98e0a439eea2a505ec820943cca0b6b32bf85dabe25b1fff4e66854dc12be097f0a7f8533c3bbe690f646687ffc127efc2d0b309ae84f966f22d0eb78224c29c6ee0d05a98234414761e3b237885c2c151608ed10ef8796c2a1a089cf916c5a14133aa79535d09fdddb72a15193b7b82753f85b099d0fff82efdddea1ea153ca9ae84feeee7293e59a3b3429c60ad16de685a143adebbcd0fee85955339a09d5048c8785417929fcd05a982c4dff9a170b0aa5821ac113691f4ffe6c574c3a361d3b4aa667f361476163b049d854ec2e16088b0f458562c3b561d1b06358326c10961f4b5ea66ef363e2a2b5cede6c79c4133a15190e8ca67343fba27e7045487c5417761fbb063d859ec13aa17bb043d829ec3cf61e550ae68273439f60c8704638301c3a8e3c711bd685ce4a05216510ac882925356999cd8600826743ffe1fbd0b2a85da413fa1f690b7e827543ade08954b5a8760552b2162f063d85eec3c220a7b3beb63b36133a0985387ba56d5572a15190e8c85eec3f760c7b0b3d87ca42e521cfb043d829ec3cf61fdd1e3887e9c180e15a704fe87da4a05237ad06069ee742ca19ccd84ce8774d899a09dd04d9878dc119e15df0a9c8260c9db638f4e266f633410ae15396466ba633b19b690f5466b23355e19a8cdc1a6b2336106a0bf55d6c85eb5dd5214e37066c7a742ba681a90b858232c2bd61d3b0beaa4d3411160a4b0ff58326c157668e9044e8796c15161e3b0fa982d4c3a26e48d0b19858f4187aa0a515f8856342a6a1cd10af064d362cb6163b0fa9a623416a5834de53a828fcff59bd4d840082b4410e21dc10ed08310450ca098d059cbb83467e1954d8b198cfc5e3e9a54dcb5a82d141672547905dc82a2c2cd61e5b0ac5a62342d369674f8a6c7ffd2299b14d8fffb7935229b0be50a6b82fdc39de0b9f062f96bf43cbdde4d8fffa9a35d09a495d6746820042ce2d3c53687b09e4f8baf28d3cae9dd7c93de42ef052d8596c2e16088b0b258232c2bd60a1b0f4d874ec2b760abb05eaaf6e467e2ac4d61dc877042dda86e0d626c20042ce217010e68831050772087104c6821b50972bf290e7885d4c1512d9c4cc26c7ffd2099e84d8fffaba35a78a7c5d79469a43dff1a904d8bab857dc15de091f75128747bff1b0c0104ce87ffd8f1a1ec904e48743c111e0a8f0407a6c343fee09830b30ab4938f1b0c0104ce87ffdf31a153704af825fc29fe14cf0eef824fd038a5a6153ca91384f966c7b50a7182b451c0aa28d043882e04107a0c310ec087f7414aa1f6904c8854642d4216e531f082debf31b1dd374c6b7a341366f18cf4c6c300413021e37443a8275be31b099d0ee9b7a3413ba0c430521854cc3e661e3f63528233bbd1baf0d443abcf14129dae8d8fffb3a3612c21d970eab8235c2fae0a3768ec824db4d1b1fff60da825843b2e1d57046b85f5c146e09374262874e564a9f28d851d878ec2e160a8b0465a2f13451b1e9d0ae9b9234153a169d047987eb4403a16330b8585cec14760a8b0fa982d6c6aa5e48d8f4e8296c3cb6170b05458556c3c76650acc46c7a742ba60c7d0e89ac2942c66163d061e859c43f5a089d0e768753439e20a8d15f882a6c151616bad786c2bbd74ea099ec786c267477622a70db86f3d5417221e872514859434e1bd9d94d868233c2c9e0c4f0ba79c05b361b0c0104ce856043d9209c90ae4877242f2e15f70e878223dda49c30d84ce8774c3ffe1ddd05ee82e8c156616b30f5982cdc3e6e1e8f0eaf873fc126617330affab4a43aa6990d60da82b3b321b09e90a9ca2434130617dec486c5f7c2cc2c10d0a71bd835114a0ad1770670437fc1a8d590e9f7f836106a7f7753caa99555fe9ee0d8449874c416a6545104387d837041a1d3f69e2aeb642f5aeea929b0a06a43a32170b05e482c2c1196f2a9054582d2c15361e3b1c2ba150416a608930e89a9033041b0835682ca9e554caa1d190a8cabfd417920bb5237882d4cadba096905b4a4033481b15d30568aa0342c661fad0fa2822746dc25478d406c74ec2e76170b0545821ac175687b4c806c30043ffe46f12270a17d43b02092f05c0ae6e4a2968e04d7fac200418021e9d0ae987efdddea14e305da91bc489c208550fa982d4c13aa0c7d0f0a82255614a1d8104e0a67d42a320b690ab485dbc3b5e0b137dda820942e021f8142fa824bc17b2e5f50b198eb842e76303d19f8797d63f5a0cc518f0856330beb09c31f0e8784490c2c864ccfac7b95114a3e1d049782b452d69f1f58fd687d15a90a1e8cc8fac2b4410e2087904c6823e467e20b390f8d8562c3f55eef58fff8fb5472fa398341babb3d416c6aaf51e6a8552c16967c5d0b8582a2c2ab61d3b41da9852b55eb15d30fff8232c3d96170b0ac58552c3c3608bb0538858cc191a089d0b4e82bb42fe9ecf5840087a742ba60b53063eac2942c7a977504658332c159616cb0f6585c2c11160a8b0f458562c2a96089b0b0d830ec16360beb045d829c418e2518f19f882f5505721cd105468564c2e023a890fb987f042aea5930cbbac20042ce21fff1e6a8552c16967c5d302e85c2c151609710fe58746c3a76091b3b008cfc42fea3c55106f85c0306eb16710f4e8574c3ffe0b0b0f858322cbcbade750b858222c15160b530aa58786c13d6161b061d82b2c3bd60c7d0538831c49ed2) (ReplayFast.packedGroup 6 0x1e710ee9a3a7594ba1d530505acf742e0aad59604aa9c34129a098373aa859843c8a09450b78827c416660cb375eeac0f42bca28ab441e8259c463a17bb05438279c4e221da30ad19cfe43c46bee5178082da43f5d883dcfee85eec69a5b03dc74eb297414163ef54fee85eec150e855d13888ec15e7b99fddc74eb29741416f3dd040eb29743aa60bfb0fa38789c194e1e67060b87f543fda9ed50f29a22b3d7bb8e9d652e8282c2d0af3dddf7287ebb67bb8e9d652e8282c2bdee75504a770f7794ba0c856eee857bc902ddddde52e8282dea29eddd8e96b29735bbb1e710ee9a3a742d5a1ead04d6856b43b5a1db30beb820dc2cee090f0e878207c173e1f9f053f859fc3afe0b7f0f78874cc3e7e0b49652e874b4150a1d390f6fa3a7594ba1d530505b6974147ead59604aad4554e1a31650b30b3d7535ba16855f72825bb35bb8e9d652e8282c51568cdd04b38559c463a17bb043d82a1c13ce0aa70a8c8768d3daa73f95f728bc0416d2096ec66ec267469a617bb04438329d3daa1fdd064aae374c20ad55cdc6ec3004133a16870f438561c10f60a7b0abd82e9c2df61de70b138568c3b4609d50b5e8295439ea164d0ec087d0418a1cf5d86008267439ca1ee50af28fbd56e1aa95d42ae85eec177608870653a7b543fba0c956aae85a1c3d0e1587043d829ec2af614fb05d385bec3bce16270f288594413aa1d110e7a87d043d4616bd0b267557618021d190a8c8eec447ce588ec2aec300411f61cfb054387944d33a1d18d4aeef97417761fbb0bdd821ec39f60a870553859443a329ed504c88bc037cbb099d1e0482a1c2d0e15870bdd821ec2af61d8706538311c2c4e08994f6a87f751e1a0ac3042c769771d3aca5d0ea98282df7a9ca5d8fff82d252172c1d9505cab9b509b21fff474ebf67413d2c05d04ff857fc2aee0a8f0e8f8797c12be1e7f047f853fc157e1dff482eac524115ae8d90ff99cc842e2e0a7b063da3a744312a5550496a2b6320bb09e5746c822b56291c05d8600826751d3af49555ce856043d9209c90ae487724156e15f705fb8543c3e1e088f04c782e3c141e1ff70456874e55252a128d5ceff875a172c6d9436cba2e5c172fad97aa88237c3a72dad90fef7f6778b3a1fff474e857dc111e0a8f0ac782e3c141e7167047b87a0c2a721d854c4a716763ffe8e9d7f0eb7a7413fe15ff0abb8747c3cbe095f0f3f823fc157e1dff0a679a43dbdb28e9d0b30bfd65b529de9dfaa8bd255d172d8d9046f9e9b31d3b160d0a96830043ffecc1d0ff98202c18160a0b0ed287e9418ca0a650b32b07654172ae6d485ca7c742b020ab70afb82fdc2a1e1d0f0f878223c151e098f0ac782e3c7b0a35b10e9d82cec2e16088b0aa58226c14b6082b0e9ca9c558252bf1d0ec287a0c123a1d1d65c487fdc3e5a1e0f4890bbb843c6209b10a98b73037e3bc1294a8eb6d633e3b1fff7f0ea3c75f5b208fec78efe475b63af495685cbd5458db286d9705c8237d3cda69a515ea76c763ffe09ff0aff855dc3a3e1e5f04af879fc12fe1dff36878d6c4f8bae8d90e9d82cec2e16088b044d8296c1056df510fff87cb4177e951daed69fdfc143ac94174a09cb03f23b1fff048e87475223a09ff0aff855dc3a3e1e5f04af825fdbc39911dfa4abd54571b2e8b9046fab073fc3b1fff7e94853fbbc3b1fff560e879fc3bfe3d851ad8ba3643a7608bb0b858562c2f1609cb0f658777c3e5aaa1d05dfbaf452241aa1d8b3887ffc3e5a0bbf4890bed844c0eeee10a678d7e43c6215315576873c43b427f2d049f6b077eaa26816e60ec7ffd703a178505ab827dc29de081f0b0f8547c2e3ef81da40b85bbb703b1fff700e85ab43fae150f060f85e7c18fe1e7f0abf9205c2dbde01d8b8282d243ffeb7ed7ff6c565c156e0bb70fdb859dc12ee157705bb9205c10edb7ed8f4e8574c3ffec30d4ef68797412ba08330e9b85cdc131e1f1f05af875fc15fe0b9d062e827fd0db2241d051d85c2c161679cf0e678cda467799ded8fffb97b411920b970f7b877dc121e170f6b9c8323bcbdb1fff4fd6b07655cdac16d05478747c3cbe095f04bf823fc29fe1dff0fffa7db5bdda09e55c189a43d9e920bbf0f968777bbddbdf510fffaebb5adda73215c1887cb59e920bbeeb76c745c2e2e08970bdd829ec2af61cfb24be6ebb63ffe35f90a678761555db1661682c926754f2a46e10e8c8546559da73210e8b85c5c112e17bb053d855ec39f6d5c4d676c30043ce2099d6dca827543e2a16c10fee85bf43ed209fd54ac8760439a617bb063d873ec160e1ec7053d8f1c4180e17f11bd6938242ca21e110524826a42cf21de4cfb6c79c4133a1dd30fffac525e2da896d1afc8533c3b0a1661682c92674a6c21d190a8c93b84e642a56d05ae82ca411521dbd04dea3c3417760c7b0bdd829ec11f61cfb0f638585c192e0c0727048734c6f5a1d110b8487c257a523f04d2b6c3004133a1fdd062a85bf413fa09d50b60bd5a42f76a958c4b6f3d2595b1f16d8fff8279570621f2d05dfb3d24d21dc16ddf36857dc3a1ece6cdf36fa2e571b2ce6ccf36f6365508a16ced736c765de891ce6de436a99b5f5b2fd297aa8b82e411beb3acd336c3004133a15810f64827243b2e0bf70f878223c190214dd05c79c59d04dadc6d0a9c87a0d638a1e18c136c7fdc2d069c6d6e36c74e54e299c6d8a9c87864150e16870f438561c2f76087b053d855ec3ff60bc70b7d8779c2c4e15950ad18deb42cc23116e436c300415caffad0ac08765c17ee1f0f044782e3c3b0aa714ffd6ff4a5eaa208df724a67eb63ffe1d5353d682e0c2c6e1f0f0f0f8297c14fed8b9047f69eb610021fff58a6b8eb43a0209610ecb8755c11ae17d7051b824dd675b79cf0e9c9c05db3b1e3ad8f3887a743ba61fff78a6b06d5c15a16450f22825142a8a17570afb82bbc123e1d1f062787bbc2a7209830a7185985215ac1ad0f7285a143f5e0ad168569f3e43ea60b5304e7831f52d69c1ad8f4e82b45655a17bb05438211c3a320bc96856a00143ea6)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 5 0xd9fd046482e5c3dee090f0b878323c3d1e1d39513ea5ce3b3fb1fff70fe8535c17ee1cef05cf8317c3cbe1d5f427e85a7bc3fb1fff677e85e1416ae09f7040f8587c2a3e171f513ebe0739dfb1fff4b7e827fc3cfe08ff5e7e65bf75bba9afd05c1858dc3e1e1e1f0e7fa13f413bd9afde97e82e8c2e6e098f0f8f82bfd09fa0bdee97eef3f43fae150f060f831fc2afe84fd0b6f6f3f794ba0b49054287ffd7f7af8fd04b08765c3aae17d7051b824dc166e0ad7427ee89f4902df8fdf0bea95f43ffed0fd0a9b8747c12fe1ddf46be827a5d6f9d0fd8ee9ab775fefa15b30f1b874e5eaf9ff7defbe827a51af9df7dcbbe854e59efa877d0b6b73df71d3aa27d7abe82fbdaf7a1eeecbbee89f43c9e085706279205b0efb1fff55be854dc3a3e097f75beda43d40f9ab7d8600879c544faaddd0a9c8260dbafa1f610470877c43c6e4fd722e08f2b3bafb8e9d513ebd5f4123edfbd05f7635f70afad9d8fabef95f5b3b2a27d0aef90783cafba07d42be695f63ffe179758be615f63ffea27d44be8533c2e9e085706278233c902d897de52e8282d02d1b17d8afb8743dccfa0a8ef0bec774c3ffe8e9d652e8282c156616b30f5987cdc2bfe1d396d2a9d144159eca5d0505a55a3ccfb0c0104ceb29743d9209c90ae487724111e158f0e96874e544faed25474eb29741416e7550ffb689f6133a1fff05f285f7411ae1cd70fdb877dc29de0aef0bcf87e7c14be165f04af82d7c2ebe0b490e9c87a7d1d3aca5d0ea98282dc0fa1d2d5786820d55172b51573aaa9c33c0fb0a85652e681f71d3aca5d0505859855aa9bfbd8fffbffb3bf7befbd0f0fb62e3df7bcfbd0e779205b9f7bf7bd060f9205bef7bd7bd0f8f9205baf7b1e710ee9b29754c7a08350b8ab38f54e7a0a2d0596bf8f5c27a16450f22825142a8a09f106598313c3fde0b490542a61342cc29abd78de8259c2ece3ef5118e85eec2af615e50e7d82c1c150e1fc704f3825ecf9f215a30ed1827546d8ef3e50e7a83143e37bb2bd0fffb297414160bb50bfa8786c1236151b0b8582a2c3d161e6b05a5878ec11d6b8bd138887464c20a275d0ad488f9c165e09cf0fd782f64aafd9abd8b7287b953baa8aa534c78a6759549b2bd84ceb29743aa60bbb0fdd85eec10f60a870fe38279c2ff60c8704638285c4e2209d5052a831542d621fdd0f2982814198622150f746e2f6133aca5d0ea98282c150e16870ac385eec10f6157b05fd87d1c182e1f670b138275477620a55062a85ac43fba1e5305028330c3f5e17bd04498558c16a5a73d8f388774d94ba1d537f1e92acdc27a16450aa28313c16920a854c26859843ffeca5d050587754574e6e290fe38209c2c4e17bb043d855ec177609670b838311c2b0e800504e7bbcd4168a8471138887464165e23e705ec87ebc104a1e65047587a2c2a36348cf09ef29743aa60a0b05a4a49d3fc7bca5d04c182d243a5a0a850627b69739c7bca5d0ea98282c190a0b497c5c9def502d1a63d85a4bb77587ba) (ReplayFast.packedGroup 0 0x652e874b43ffe))))))

private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check : (ReplayFast.runProg 8 (ReplayFast.evenMask 8) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = pos 8 ||| neg 12 ||| neg 26 ||| neg 32 ||| pos 36 ||| neg 48 ||| neg 72 ||| pos 73 ||| pos 76 ||| neg 96 ||| neg 103 ||| pos 104 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (pos 8 ||| neg 12 ||| neg 26 ||| neg 32 ||| pos 36 ||| neg 48 ||| neg 72 ||| pos 73 ||| pos 76 ||| neg 96 ||| neg 103 ||| pos 104) :=
  ReplayFast.finish_target 8 8 (ReplayFast.good4_fromStore2 (Replay.init h0)) pr check

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (neg 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  C5SharedInput.rootMap_claims (Replay.init (Packed32Bank.Shared0.bankLink m sz extraU0 extraU1)) _

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (pos 8 ||| neg 12 ||| neg 26 ||| neg 32 ||| pos 36 ||| neg 48 ||| neg 72 ||| pos 73 ||| pos 76 ||| neg 96 ||| neg 103 ||| pos 104)) (b8 : f 8 = false) (b12 : f 12 = true) (b26 : f 26 = true) (b32 : f 32 = true) (b36 : f 36 = false) (b48 : f 48 = true) (b72 : f 72 = true) (b73 : f 73 = false) (b76 : f 76 = false) (b96 : f 96 = true) (b103 : f 103 = true) (b104 : f 104 = false) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [16, 25, 53, 65, 72, 97, 145, 146, 152, 193, 207, 208] := by
    by_contra hno
    have : (pos 8 ||| neg 12 ||| neg 26 ||| neg 32 ||| pos 36 ||| neg 48 ||| neg 72 ||| pos 73 ||| pos 76 ||| neg 96 ||| neg 103 ||| pos 104).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 16 : Nat) ||| 2 ^ 25 ||| 2 ^ 53 ||| 2 ^ 65 ||| 2 ^ 72 ||| 2 ^ 97 ||| 2 ^ 145 ||| 2 ^ 146 ||| 2 ^ 152 ||| 2 ^ 193 ||| 2 ^ 207 ||| 2 ^ 208).testBit k = false
      have h16 : (2 ^ 16 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h25 : (2 ^ 25 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h53 : (2 ^ 53 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h65 : (2 ^ 65 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h72 : (2 ^ 72 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h97 : (2 ^ 97 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h145 : (2 ^ 145 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h146 : (2 ^ 146 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h152 : (2 ^ 152 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h193 : (2 ^ 193 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h207 : (2 ^ 207 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h208 : (2 ^ 208 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h16, h25, h53, h65, h72, h97, h145, h146, h152, h193, h207, h208]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 16/2=8 by decide, show 16%2=0 by decide] at ek; simp [b8] at ek
  · rw [show 25/2=12 by decide, show 25%2=1 by decide] at ek; simp [b12] at ek
  · rw [show 53/2=26 by decide, show 53%2=1 by decide] at ek; simp [b26] at ek
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 72/2=36 by decide, show 72%2=0 by decide] at ek; simp [b36] at ek
  · rw [show 97/2=48 by decide, show 97%2=1 by decide] at ek; simp [b48] at ek
  · rw [show 145/2=72 by decide, show 145%2=1 by decide] at ek; simp [b72] at ek
  · rw [show 146/2=73 by decide, show 146%2=0 by decide] at ek; simp [b73] at ek
  · rw [show 152/2=76 by decide, show 152%2=0 by decide] at ek; simp [b76] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
  · rw [show 207/2=103 by decide, show 207%2=1 by decide] at ek; simp [b103] at ek
  · rw [show 208/2=104 by decide, show 208%2=0 by decide] at ek; simp [b104] at ek

end Packed32Bank.L2Data

set_option maxHeartbeats 1500000 in
open Wedge Q7.OrbitH5 CertH5 in
theorem Packed32Bank.L2Proof : Packed32Bank.R4.H2 := by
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
  have b8 : CertH5.Sinz.extAssign p w 8 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (8 : Nat) = CertH5.slot 7 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (7, true, false) (by decide)).mp ⟨i, (coord (q i) 7 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b12 : CertH5.Sinz.extAssign p w 12 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (12 : Nat) = CertH5.slot 11 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (11, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 11 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b26 : CertH5.Sinz.extAssign p w 26 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (26 : Nat) = CertH5.slot 25 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (25, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 25 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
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
  have b48 : CertH5.Sinz.extAssign p w 48 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (48 : Nat) = CertH5.slot 47 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (47, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 47 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b72 : CertH5.Sinz.extAssign p w 72 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (72 : Nat) = CertH5.slot 7 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (7, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 7 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b73 : CertH5.Sinz.extAssign p w 73 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (73 : Nat) = CertH5.slot 8 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (8, false, false) (by decide)).mp ⟨i, (coord (q i) 8 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b76 : CertH5.Sinz.extAssign p w 76 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (76 : Nat) = CertH5.slot 11 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (11, false, false) (by decide)).mp ⟨i, (coord (q i) 11 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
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
  exact Packed32Bank.L2Data.block (CertH5.Sinz.extAssign p w) result b8 b12 b26 b32 b36 b48 b72 b73 b76 b96 b103 b104


namespace Packed32Bank.L3Data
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
private theorem check : Replay.Compact.run s0 2 code 0 1 == pos 96 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (pos 96) := by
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
private theorem block (f : Nat → Bool) (h : Valid f (pos 96)) (b96 : f 96 = false) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [192] := by
    by_contra hno
    have : (pos 96).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change (2 ^ 192).testBit k = false
      exact Nat.testBit_two_pow_of_ne (by omega)
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl
  · rw [show 192/2=96 by decide, show 192%2=0 by decide] at ek; simp [b96] at ek

end Packed32Bank.L3Data

set_option maxHeartbeats 1500000 in
open Wedge Q7.OrbitH5 CertH5 in
theorem Packed32Bank.L3Proof : Packed32Bank.R3.H2 := by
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
  have b96 : CertH5.Sinz.extAssign p w 96 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (96 : Nat) = CertH5.slot 31 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (31, false, false) (by decide)).mp ⟨i, (coord (q i) 31 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  exact Packed32Bank.L3Data.block (CertH5.Sinz.extAssign p w) result b96


namespace Packed32Bank.L4Data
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

end Packed32Bank.L4Data

set_option maxHeartbeats 1500000 in
open Wedge Q7.OrbitH5 CertH5 in
theorem Packed32Bank.L4Proof : Packed32Bank.R2.H2 := by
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
  have b32 : CertH5.Sinz.extAssign p w 32 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (32 : Nat) = CertH5.slot 31 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (31, true, false) (by decide)).mp ⟨i, (coord (q i) 31 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  exact Packed32Bank.L4Data.block (CertH5.Sinz.extAssign p w) result b32


namespace Packed32Bank.L5Data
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

end Packed32Bank.L5Data

set_option maxHeartbeats 1500000 in
open Wedge Q7.OrbitH5 CertH5 in
theorem Packed32Bank.L5Proof : Packed32Bank.R0.H2 := by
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
  have result := Packed32Bank.L5Data.last (CertH5.Sinz.extAssign p w) (Packed32Bank.L5Data.link m sz extraU0 extraU1)
  have b48 : CertH5.Sinz.extAssign p w 48 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (48 : Nat) = CertH5.slot 47 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (47, true, false) (by decide)).mp ⟨i, (coord (q i) 47 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  exact Packed32Bank.L5Data.block (CertH5.Sinz.extAssign p w) result b48


theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.H2 :=
  (Packed32Bank.R0.main (Packed32Bank.R1.main Packed32Bank.L0Proof (Packed32Bank.R2.main (Packed32Bank.R3.main (Packed32Bank.R4.main Packed32Bank.L1Proof Packed32Bank.L2Proof) Packed32Bank.L3Proof) Packed32Bank.L4Proof)) Packed32Bank.L5Proof)
