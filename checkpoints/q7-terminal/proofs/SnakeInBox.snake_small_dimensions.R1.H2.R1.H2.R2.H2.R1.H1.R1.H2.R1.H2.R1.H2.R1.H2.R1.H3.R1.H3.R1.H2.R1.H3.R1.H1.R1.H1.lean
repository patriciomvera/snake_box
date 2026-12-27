import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H1_R1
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
section
namespace Wedge.Glued
open Wedge
set_option maxHeartbeats 5000000 in
def Valid (f : Nat → Bool) (c : Nat) : Prop :=
  ∃ k, c.testBit k ∧ f (k / 2) = (k % 2 == 0)

set_option maxHeartbeats 5000000 in
def pos (i : Nat) := 2^(2*i)
set_option maxHeartbeats 5000000 in
def neg (i : Nat) := 2^(2*i+1)

set_option maxHeartbeats 5000000 in
abbrev Assignment := Nat → Bool
set_option maxHeartbeats 5000000 in
def slot (x s : Nat) := 1+x+64*s
set_option maxHeartbeats 5000000 in
def project (x : Nat) := (x-1)%64
set_option maxHeartbeats 5000000 in
def sheet (x : Nat) := (x-1)/64
set_option maxHeartbeats 5000000 in
def near (x y : Nat) : Bool :=
  if sheet x = sheet y then adjacent (project x) (project y) else project x == project y
set_option maxHeartbeats 5000000 in
def cycleOK (xs : List Nat) := xs ≠ [] ∧ xs.Nodup ∧
    ∀ x ∈ xs, 1 ≤ x ∧ x ≤ 128 ∧ 2 ≤ (xs.filter (near x)).length
set_option maxHeartbeats 5000000 in
instance (xs) : Decidable (cycleOK xs) := by unfold cycleOK; infer_instance

set_option maxHeartbeats 5000000 in
def lits (g : Nat → Nat) : List Nat → Nat
  | [] => 0
  | x::xs => g x ||| lits g xs

set_option maxHeartbeats 5000000 in
theorem left {f : Assignment} {a b} (h : Valid f a) : Valid f (a ||| b) := by
  obtain ⟨k,t,e⟩ := h
  exact ⟨k,by simp [Nat.testBit_or,t],e⟩
set_option maxHeartbeats 5000000 in
theorem right {f : Assignment} {a b} (h : Valid f b) : Valid f (a ||| b) := by
  rw [Nat.or_comm]; exact left h
set_option maxHeartbeats 5000000 in
theorem posOk {f : Assignment} {i} (h : f i = true) : Valid f (pos i) :=
  ⟨2*i,by simp [pos],by rw [show 2*i/2=i by omega,show 2*i%2=0 by omega];exact h⟩
set_option maxHeartbeats 5000000 in
theorem negOk {f : Assignment} {i} (h : f i ≠ true) : Valid f (neg i) :=
  ⟨2*i+1,by simp [neg],by rw [show (2*i+1)/2=i by omega,show (2*i+1)%2=1 by omega];exact Bool.eq_false_iff.mpr h⟩
set_option maxHeartbeats 5000000 in
theorem anyOk {f : Assignment} {g xs x} (mem : x ∈ xs) (h : Valid f (g x)) : Valid f (lits g xs) := by
  induction xs with
  | nil => contradiction
  | cons y ys ih =>
    rw [lits]
    rcases List.mem_cons.mp mem with rfl|m
    · exact left h
    · exact right (ih m)

set_option maxHeartbeats 5000000 in
def layer (p : Path) (i : Fin 52) : Nat := if (p i).1 = (p 0).1 then 0 else 1
set_option maxHeartbeats 5000000 in
def Seen (p : Path) (x s : Nat) := ∃ i, col p i = x ∧ layer p i = s
set_option maxHeartbeats 5000000 in
def EndAt (p : Path) (x : Nat) := col p 0 = x ∨ col p 51 = x

variable {p : Path}
set_option maxHeartbeats 5000000 in
theorem layer_eq (p : Path) (i j : Fin 52) : layer p i = layer p j ↔ (p i).1 = (p j).1 := by
  unfold layer
  cases (p i).1 <;> cases (p j).1 <;> cases (p 0).1 <;> decide

set_option maxHeartbeats 5000000 in
theorem layer_lt (p : Path) (i : Fin 52) : layer p i < 2 := by unfold layer; split <;> decide

set_option maxHeartbeats 5000000 in
theorem col_lt (p : Path) (i : Fin 52) : col p i < 64 := pack_lt (p i).2
open scoped Classical
set_option maxHeartbeats 5000000 in
noncomputable def assign (p : Path) (n : Nat) : Bool := decide (Seen p ((n-1)%64) ((n-1)/64))
set_option maxHeartbeats 5000000 in
theorem cell {x s : Nat} (hx : x < 64) (hs : s < 2) :
    assign p (slot x s) = true ↔ Seen p x s := by
  unfold assign slot
  rw [decide_eq_true_eq,show (1+x+64*s-1)%64 = x by omega,
    show (1+x+64*s-1)/64 = s by omega]


set_option maxHeartbeats 5000000 in
theorem forest (h : Good p) (xs : List Nat) (ok : cycleOK xs)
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
          apply (h.2 i j).mp
          unfold Wedge.Glued.near at edge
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
set_option maxHeartbeats 5000000 in
theorem cycleC (m : Good p) (xs : List Nat) (h : cycleOK xs) : Valid (assign p) (lits neg xs) := by
  apply Classical.byContradiction
  intro no
  apply forest m xs h
  intro x hx
  exact Classical.byContradiction (fun ne => no (anyOk (g:=neg) hx (negOk ne)))

end Wedge.Glued

end
section
namespace Wedge.Glued
open  Wedge
variable {p : Path} {x : Nat}
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
def idAt (p : Path) (i : Fin 52) := slot (col p i) (layer p i)
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
def inside (x : Nat) : Prop := 1 ≤ x ∧ x ≤ 128
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
instance (x) : Decidable (inside x) := by unfold inside; infer_instance
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
theorem inv (h : inside x) : slot (project x) (sheet x) = x := by
  unfold inside at h; unfold slot project sheet; omega
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
theorem proj (p : Path) (i) : project (idAt p i) = col p i := by
  have := col_lt p i
  unfold project idAt slot; omega
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
theorem side (p : Path) (i) : sheet (idAt p i) = layer p i := by
  have := col_lt p i
  unfold sheet idAt slot; omega
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
theorem bounds (p : Path) (i) : inside (idAt p i) := by
  have := col_lt p i
  have := layer_lt p i
  unfold inside idAt slot; omega
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
theorem hit {x} (b : inside x) : assign p x = true ↔ ∃ i, idAt p i = x := by
  have eq := inv b
  have h := cell (p:=p) (x:=project x) (s:=sheet x) (by unfold project; omega)
    (by unfold inside at b; unfold sheet; omega)
  rw [eq] at h
  rw [h]
  constructor
  · rintro ⟨i,ci,li⟩
    exact ⟨i,by rw [idAt,ci,li,eq]⟩
  · rintro ⟨i,rfl⟩
    exact ⟨i,(proj p i).symm,(side p i).symm⟩
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
theorem edge (h : Good p) (i j) :
    near (idAt p i) (idAt p j) = true ↔ i.val+1=j.val ∨ j.val+1=i.val := by
  rw [←h.2,near,proj,proj,side,side]
  by_cases e : (p i).1 = (p j).1
  · rw [if_pos ((layer_eq p i j).mpr e)]
    simp [e,col,adj_pack]
  rw [if_neg (mt (layer_eq p i j).mp e)]
  simp [e,col,pack_injective.eq_iff]
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
theorem inj (h : Good p) : Function.Injective (idAt p) := by
  intro i j e
  have a := congrArg project e
  have b := congrArg sheet e
  rw [proj,proj] at a
  rw [side,side] at b
  exact h.1 (Prod.ext ((layer_eq _ _ _).mp b) (pack_injective a))


open scoped Classical
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
noncomputable def rank (p : Path) (x : Nat) : Nat :=
  if h : ∃ i, idAt p i = x then (Classical.choose h).val else 0
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
theorem rankAt (g : Good p) (i : Fin 52) : rank p (idAt p i) = i.val := by
  unfold rank
  have h : ∃ j, idAt p j = idAt p i := ⟨i,rfl⟩
  rw [dif_pos h]
  exact congrArg Fin.val (inj g (Classical.choose_spec h))

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
def turn (x y z : Nat) := inside x ∧ inside y ∧ inside z ∧ near y x ∧ near y z ∧ x ≠ z
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
instance (x y z) : Decidable (turn x y z) := by unfold turn; infer_instance

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
theorem twoSteps (g : Good p) {x y z : Nat} (t : turn x y z)
    (a : assign p x) (b : assign p y) (c : assign p z) :
    rank p x + 2 = rank p z ∨ rank p z + 2 = rank p x := by
  obtain ⟨bx,byy,bz,xy,yz,ne⟩ := t
  obtain ⟨i,rfl⟩ := (hit bx).mp a
  obtain ⟨j,rfl⟩ := (hit byy).mp b
  obtain ⟨k,rfl⟩ := (hit bz).mp c
  rw [rankAt g,rankAt g]
  have sep : i ≠ k := fun e => ne (congrArg _ e)
  have u := (edge g j i).mp xy
  have v := (edge g j k).mp yz
  omega

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
noncomputable def phase (p : Path) (x : Nat) := decide (rank p x / 2 % 2 = 1)
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
theorem opposite (g : Good p) {x y z : Nat} (t : turn x y z)
    (a : assign p x) (b : assign p y) (c : assign p z) :
    phase p x ≠ phase p z := by
  have := twoSteps g t a b c
  unfold phase
  simp only [ne_eq,decide_eq_decide]
  omega

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
noncomputable def extended (p : Path) (start n : Nat) :=
  if n ≤ start then assign p n else phase p (n-start)
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
theorem phaseC (g : Good p) (start : Nat) (bound : 128 ≤ start) (x y z : Nat)
    (t : turn x y z) (sign : Bool) :
    Valid (extended p start)
      (lits neg [x,y,z] ||| lits (if sign then pos else neg) [start+x,start+z]) := by
  let f := extended p start
  have same (v : Nat) (bv : inside v) : f v = assign p v := by
    unfold f extended; rw [if_pos (Nat.le_trans bv.2 bound)]
  have ext (v : Nat) (bv : inside v) : f (start+v) = phase p v := by
    unfold inside at bv; unfold f extended
    rw [if_neg (by omega),Nat.add_sub_cancel_left]
  by_cases a : assign p x
  · by_cases b : assign p y
    · by_cases c : assign p z
      · apply right
        have ne := opposite g t a b c
        rw [←ext x t.1,←ext z t.2.2.1] at ne
        cases sign <;> simp only [Bool.false_eq_true,↓reduceIte]
        · by_cases h : f (start+x)
          · exact anyOk (x:=start+z) (by simp) (negOk (fun hz => ne (h.trans hz.symm)))
          · exact anyOk (x:=start+x) (by simp) (negOk h)
        · by_cases h : f (start+x)
          · exact anyOk (x:=start+x) (by simp) (posOk h)
          · exact anyOk (x:=start+z) (by simp) (posOk (by apply Classical.byContradiction; intro hz; exact ne ((Bool.eq_false_iff.mpr h).trans (Bool.eq_false_iff.mpr hz).symm)))
      · apply left; exact anyOk (x:=z) (by simp) (negOk (by change f z ≠ true; rw [same z t.2.2.1]; exact c))
    · apply left; exact anyOk (x:=y) (by simp) (negOk (by change f y ≠ true; rw [same y t.2.1]; exact b))
  · apply left; exact anyOk (x:=x) (by simp) (negOk (by change f x ≠ true; rw [same x t.1]; exact a))

end Wedge.Glued

end
section
namespace Wedge.Glued
open Wedge
variable {p : Path} {x y z m i j : Nat}
def touches (x y : Nat) := inside x ∧ inside y ∧ near x y
theorem oneStep (g : Good p) (t : touches x y) (a : assign p x) (b : assign p y) :
    rank p x + 1 = rank p y ∨ rank p y + 1 = rank p x := by
  obtain ⟨bx,byy,xy⟩ := t
  obtain ⟨i,rfl⟩ := (hit bx).mp a
  obtain ⟨j,rfl⟩ := (hit byy).mp b
  rw [rankAt g,rankAt g]
  exact (edge g i j).mp xy
def consecutive (m i j : Nat) := (i+1)%m=j ∨ (j+1)%m=i
def label (p : Path) (m x i : Nat) := assign p x = true ∧ rank p x % m = i
theorem neighborLabel (g : Good p) (t : touches x y)
    (a : label p m x i) (b : label p m y j) : consecutive m i j := by
  obtain ⟨a,rfl⟩ := a
  obtain ⟨b,rfl⟩ := b
  rcases oneStep g t a b with e|e
  · left; rw [Nat.mod_add_mod,e]
  · right; rw [Nat.mod_add_mod,e]
theorem different (g : Good p) (t : turn x y z) (hm : m=3 ∨ m=5)
    (a : label p m x i) (b : assign p y) (c : label p m z i) : False := by
  have := twoSteps g t a.1 b c.1
  have u := a.2
  have v := c.2
  rcases hm with rfl|rfl <;> omega
variable (f : Assignment) (idx : Nat → Nat → Nat)
structure Labels (p : Path) (m : Nat) : Prop where
  phys : ∀ v, inside v → f v = assign p v
  spec : ∀ v, inside v → ∀ i, i < m → (f (idx v i) = true ↔ label p m v i)
theorem chooseC (h : Labels f idx p m) (hm : 0 < m) (hx : inside x) :
    Valid f (neg x ||| lits pos ((List.range m).map (idx x))) := by
  by_cases e : f x
  · rw [h.phys x hx] at e
    have l := Nat.mod_lt (rank p x) hm
    exact right (anyOk (List.mem_map.mpr ⟨_, List.mem_range.mpr l,rfl⟩)
      (posOk ((h.spec x hx _ l).mpr ⟨e,rfl⟩)))
  exact left (negOk e)
theorem adjacentC (h : Labels f idx p m) (g : Good p) (t : touches x y)
    (hi : i < m) (hj : j < m) (no : ¬consecutive m i j) :
    Valid f (neg (idx x i) ||| neg (idx y j)) := by
  by_cases e : f (idx x i)
  · exact right (negOk (fun b => no (neighborLabel g t ((h.spec x t.1 i hi).mp e)
      ((h.spec y t.2.1 j hj).mp b))))
  exact left (negOk e)
theorem differentC (h : Labels f idx p m) (g : Good p) (t : turn x y z)
    (hm : m=3 ∨ m=5) (hi : i < m) :
    Valid f (neg (idx x i) ||| (neg y ||| neg (idx z i))) := by
  by_cases a : f (idx x i)
  · apply right
    by_cases b : f y
    · rw [h.phys y t.2.1] at b
      exact right (negOk (fun c => different g t hm ((h.spec x t.1 i hi).mp a) b
        ((h.spec z t.2.2.1 i hi).mp c)))
    exact left (negOk b)
  exact left (negOk a)

end Wedge.Glued

end
section
namespace Wedge.Glued
open Wedge
open scoped Classical
variable {p : Path} {f : Assignment} {n : Nat}
def ind (n x i : Nat) := n + 128*i + x
noncomputable def fill (p : Path) (m n : Nat) (u : Nat) : Bool :=
  decide (label p m ((u-n-1)%128+1) ((u-n-1)/128))
noncomputable def extend (p : Path) (f : Assignment) (n u : Nat) :=
  if u ≤ n then f u else if u ≤ n+384 then fill p 3 n u else fill p 5 (n+384) u
theorem atInd (p : Path) (m n x i : Nat) (h : inside x) :
    fill p m n (ind n x i) = true ↔ label p m x i := by
  unfold inside at h
  unfold fill ind
  rw [decide_eq_true_eq,show (n+128*i+x-n-1)%128+1=x by omega,
      show (n+128*i+x-n-1)/128=i by omega]
theorem extendLabels (b : 128 ≤ n) (a : ∀ x, inside x → f x = assign p x) :
    (∀ u, u ≤ n → extend p f n u = f u) ∧
    Labels (extend p f n) (ind n) p 3 ∧ Labels (extend p f n) (ind (n+384)) p 5 := by
  have unchanged (u) (h : u ≤ n) : extend p f n u = f u := by simp [extend,h]
  have phys (v) (h : inside v) := (unchanged v (Nat.le_trans h.2 b)).trans (a v h)
  refine ⟨unchanged,⟨phys,?_⟩,⟨phys,?_⟩⟩
  · intro v hv i hi
    unfold extend
    rw [if_neg (by unfold inside at hv; unfold ind; omega),if_pos (by unfold inside at hv; unfold ind; omega)]
    exact atInd _ _ _ _ _ hv
  · intro v hv i hi
    unfold extend
    rw [if_neg (by unfold inside at hv; unfold ind; omega),if_neg (by unfold inside at hv; unfold ind; omega)]
    exact atInd _ _ _ _ _ hv

end Wedge.Glued

end
section
namespace Wedge
open Wedge

set_option maxHeartbeats 2000000 in
theorem oddBudget {p k w d} (h : Sheet p k w d) (hk : k%2=1) :
    odd6 (col p 0) = odd6 (col p 51) ∧
    (emptyCols w).countP odd6 + bit (col p 0) = cap k := by
  have a := h.split odd6
  rw [show cube.countP odd6 = 32 by decide] at a
  have b := h.balance
  have c := h.area
  unfold cap
  unfold bit at *
  cases x : odd6 (col p 0) <;> cases y : odd6 (col p 51) <;>
    simp only [x,y,Bool.false_eq_true,↓reduceIte] at b ⊢ <;> first | omega | exact ⟨True.intro,by omega⟩

set_option maxHeartbeats 2000000 in
theorem tight {p k w d} (h : Sheet p k w d) (hk : k%2=1)
    (s : List Nat) (sub : s ⊆ d) (mono : ∀ x ∈ s, odd6 x = false) :
    cube.countP (near s) + bit (col p 0) ≤ 2*s.length + cap k := by
  have m : (emptyCols w).countP (near s) ≤ (emptyCols w).countP odd6 := by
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
    exact List.mem_filter.mpr ⟨hx,by simpa using f⟩
  have := h.union s sub
  have a := h.split (near s)
  have b := (oddBudget h hk).2
  omega

end Wedge

end
section
namespace Wedge.Slack
open Wedge
set_option maxHeartbeats 3000000 in
def mult (s : List Nat) (x : Nat) := s.countP (fun y => adjacent y x)
set_option maxHeartbeats 3000000 in
def demand (s l : List Nat) := ((l.map (mult s)).sum)
set_option maxHeartbeats 3000000 in
def outside (s : List Nat) (x : Nat) := decide (mult s x = 0)
set_option maxHeartbeats 3000000 in
def extra (s l : List Nat) := (l.map fun x => mult s x - 1).sum
set_option maxHeartbeats 3000000 in
def pool (s l : List Nat) := l.countP fun x => decide (0 < mult s x)
set_option maxHeartbeats 3000000 in
def side (b : Bool) := cube.filter (shade b)
set_option maxHeartbeats 3000000 in
def losses (s w : List Nat) (b : Bool) :=
  ((side b).filter fun x => !w.contains x).countP (outside s) +
  extra s ((side b).filter w.contains)
set_option maxHeartbeats 3000000 in
theorem debit (s w l : List Nat) :
    pool s l + ((l.filter fun x => !w.contains x).countP (outside s) + extra s (l.filter w.contains)) =
    (l.filter fun x => !w.contains x).length + demand s (l.filter w.contains) := by
  induction l with
  | nil => simp [pool,extra,demand]
  | cons x l ih =>
    cases hx : w.contains x <;> by_cases hz : mult s x = 0 <;>
      simp only [pool,extra,demand,List.countP_cons,List.filter_cons,List.map_cons,List.sum_cons,
        hx,Bool.not_true,Bool.not_false,if_true,Bool.false_eq_true,if_false,List.length_cons,
        outside,decide_eq_true_eq] at * <;> (repeat' split) <;> omega
set_option maxHeartbeats 3000000 in
theorem countMore (x : Nat) (s l : List Nat) :
    demand (x::s) l = l.countP (adjacent x) + demand s l := by
  induction l with
  | nil => simp [demand]
  | cons z l ih =>
    simp only [demand,List.map_cons,List.sum_cons,List.countP_cons,mult] at *
    split <;> omega
variable {p : Path} {k : Nat} {w d : List Nat}
set_option maxHeartbeats 3000000 in
theorem paid (h : Sheet p k w d) (s : List Nat) (sub : s ⊆ d) (b : Bool) :
    demand s ((side b).filter w.contains) ≤ 2*s.length := by
  induction s with
  | nil =>
    have zero (l : List Nat) : demand [] l = 0 := by
      induction l <;> simp_all only [demand,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
        mult,List.countP_nil,Nat.zero_add]
    rw [zero]; simp
  | cons x s ih =>
    have nd : (side b).Nodup := List.nodup_range.sublist List.filter_sublist
    have one : ((side b).filter w.contains).countP (adjacent x) ≤ w.countP (adjacent x) := by
      simp only [List.countP_eq_length_filter]
      apply List.Nodup.length_le_of_subset ((nd.sublist List.filter_sublist).sublist List.filter_sublist)
      intro z hz
      simp only [List.mem_filter,List.contains_iff_mem] at hz ⊢
      exact ⟨hz.1.2,hz.2⟩
    have := h.degree x (sub (by simp))
    have := ih (fun _ hz => sub (List.mem_cons_of_mem _ hz))
    rw [countMore,List.length_cons]
    omega
set_option maxHeartbeats 3000000 in
theorem cut (h : Sheet p k w d) (s : List Nat) (sub : s ⊆ d) (b : Bool) :
    pool s (side b) + losses s w b ≤ cap k + 2*s.length := by
  have a := (h.capacity.2 b).2
  rw [List.countP_eq_length_filter] at a
  have bound : ((side b).filter fun x => !w.contains x).length ≤ cap k := by
    simpa only [side,emptyCols,List.filter_filter,Bool.and_comm] using a
  unfold losses
  rw [debit]
  exact Nat.add_le_add bound (paid h s sub b)
set_option maxHeartbeats 3000000 in
theorem oddCut (h : Sheet p k w d) (hk : k%2=1) (s : List Nat) (sub : s ⊆ d) :
    pool s (side true) + losses s w true + bit (col p 0) ≤ cap k + 2*s.length := by
  have a := (oddBudget h hk).2
  rw [List.countP_eq_length_filter] at a
  have bound : ((side true).filter fun x => !w.contains x).length + bit (col p 0) = cap k := by
    simpa [side,emptyCols,shade,List.filter_filter,Bool.and_comm] using a
  unfold losses
  rw [debit]
  have := paid h s sub true
  omega

end Wedge.Slack

end
section
namespace Wedge.Slack
open Wedge
set_option maxHeartbeats 3000000 in
theorem charge5_0 {p : Path} {w d} (h : Sheet p 5 w d) (sub : [0, 40, 48] ⊆ d) :
    losses [0, 40, 48] w true + bit (col p 0) ≤ 2 := by
  have t := oddCut h (by decide) _ sub
  rw [show pool [0, 40, 48] (side true) = 13 by decide +kernel] at t
  simp only [cap,List.length_cons,List.length_nil] at t; omega
set_option maxHeartbeats 3000000 in
theorem charge5_1 {p : Path} {w d} (h : Sheet p 5 w d) (sub : [0, 12, 48] ⊆ d) :
    losses [0, 12, 48] w true + bit (col p 0) ≤ 1 := by
  have t := oddCut h (by decide) _ sub
  rw [show pool [0, 12, 48] (side true) = 14 by decide +kernel] at t
  simp only [cap,List.length_cons,List.length_nil] at t; omega
set_option maxHeartbeats 3000000 in
theorem charge6_0 {p : Path} {w d} (h : Sheet p 6 w d) (sub : [0, 40, 48] ⊆ d) :
    losses [0, 40, 48] w true ≤ 2 := by
  have t := cut h _ sub true
  rw [show pool [0, 40, 48] (side true) = 13 by decide +kernel] at t
  simp only [cap,List.length_cons,List.length_nil] at t; omega
set_option maxHeartbeats 3000000 in
theorem charge6_1 {p : Path} {w d} (h : Sheet p 6 w d) (sub : [0, 12, 48] ⊆ d) :
    losses [0, 12, 48] w true ≤ 1 := by
  have t := cut h _ sub true
  rw [show pool [0, 12, 48] (side true) = 14 by decide +kernel] at t
  simp only [cap,List.length_cons,List.length_nil] at t; omega
set_option maxHeartbeats 3000000 in
theorem charge7_0 {p : Path} {w d} (h : Sheet p 7 w d) (sub : [0, 24, 40, 48] ⊆ d) :
    losses [0, 24, 40, 48] w true + bit (col p 0) ≤ 2 := by
  have t := oddCut h (by decide) _ sub
  rw [show pool [0, 24, 40, 48] (side true) = 16 by decide +kernel] at t
  simp only [cap,List.length_cons,List.length_nil] at t; omega
set_option maxHeartbeats 3000000 in
theorem charge7_1 {p : Path} {w d} (h : Sheet p 7 w d) (sub : [0, 36, 40, 48] ⊆ d) :
    losses [0, 36, 40, 48] w true + bit (col p 0) ≤ 3 := by
  have t := oddCut h (by decide) _ sub
  rw [show pool [0, 36, 40, 48] (side true) = 15 by decide +kernel] at t
  simp only [cap,List.length_cons,List.length_nil] at t; omega
set_option maxHeartbeats 3000000 in
theorem charge7_2 {p : Path} {w d} (h : Sheet p 7 w d) (sub : [0, 20, 40, 48] ⊆ d) :
    losses [0, 20, 40, 48] w true + bit (col p 0) ≤ 2 := by
  have t := oddCut h (by decide) _ sub
  rw [show pool [0, 20, 40, 48] (side true) = 16 by decide +kernel] at t
  simp only [cap,List.length_cons,List.length_nil] at t; omega
set_option maxHeartbeats 3000000 in
theorem charge7_3 {p : Path} {w d} (h : Sheet p 7 w d) (sub : [0, 60, 12, 48] ⊆ d) :
    losses [0, 60, 12, 48] w true + bit (col p 0) ≤ 2 := by
  have t := oddCut h (by decide) _ sub
  rw [show pool [0, 60, 12, 48] (side true) = 16 by decide +kernel] at t
  simp only [cap,List.length_cons,List.length_nil] at t; omega

end Wedge.Slack

end
section
namespace Wedge.Slack
open Wedge
def penalty (s w : List Nat) (x : Nat) :=
  if w.contains x then mult s x - 1 else if mult s x = 0 then 1 else 0
theorem sumLoss (s w l : List Nat) :
    ((l.filter fun x => !w.contains x).countP (outside s) + extra s (l.filter w.contains)) =
    (l.map (penalty s w)).sum := by
  induction l with
  | nil => simp [extra]
  | cons x l ih =>
    cases a : w.contains x <;>
      simp only [List.filter_cons,a,penalty,extra,List.map_cons,List.sum_cons,Bool.not_true,
         Bool.not_false,Bool.false_eq_true,if_true,if_false,List.countP_cons,outside,decide_eq_true_eq] at *
    all_goals omega
theorem point (s w l : List Nat) (x : Nat) (hx : x ∈ l) :
    penalty s w x ≤ (l.map (penalty s w)).sum := by
  induction l with
  | nil => simp at hx
  | cons a l ih =>
    rw [List.map_cons,List.sum_cons]
    rcases List.mem_cons.mp hx with rfl|h
    · omega
    have := ih h
    omega
theorem pair (s w l : List Nat) (x y : Nat) (hx : x ∈ l) (hy : y ∈ l) (ne : x ≠ y) :
    penalty s w x + penalty s w y ≤ (l.map (penalty s w)).sum := by
  induction l with
  | nil => simp at hx
  | cons a l ih =>
    rw [List.map_cons,List.sum_cons]
    rcases List.mem_cons.mp hx with rfl|h <;> rcases List.mem_cons.mp hy with rfl|k
    · contradiction
    · have := point s w l y k; omega
    · have := point s w l x h; omega
    · have := ih h k; omega
def regular (s w : List Nat) (x : Nat) := penalty s w x = 0
variable {p : Path} {k : Nat} {w d : List Nat}
theorem pairCut (h : Sheet p k w d) (hk : k=5 ∨ k=6) (sub : [0,12,48] ⊆ d)
    (x y : Nat) (hx : x ∈ side true) (hy : y ∈ side true) (ne : x ≠ y) :
    regular [0,12,48] w x ∨ regular [0,12,48] w y := by
  have a : losses [0,12,48] w true ≤ 1 := by
    rcases hk with rfl|rfl
    · have := charge5_1 h sub; omega
    exact charge6_1 h sub
  unfold losses at a
  rw [sumLoss] at a
  have := pair [0,12,48] w _ x y hx hy ne
  unfold regular; omega
theorem endCut (h : Sheet p 5 w d) (sub : [0,12,48] ⊆ d)
    (x : Nat) (hx : x ∈ side true) (odd : odd6 (col p 0)) :
    regular [0,12,48] w x := by
  have a := charge5_1 h sub
  unfold losses bit at a
  rw [sumLoss,if_pos odd] at a
  have := point [0,12,48] w _ x hx
  unfold regular; omega

end Wedge.Slack

end
section
namespace Wedge.Glued
open Wedge
set_option maxHeartbeats 2000000 in
def miss (w : List Nat) (x : Nat) := ((List.range x).filter fun y => !w.contains y).length
set_option maxHeartbeats 2000000 in
def hole (x : Nat) := 345+x
set_option maxHeartbeats 2000000 in
def threshold (x j : Nat) := 408+18*x+j
set_option maxHeartbeats 2000000 in
noncomputable def counter (w : List Nat) (f : Assignment) (n : Nat) : Bool :=
  if n ≤ 344 then f n else if n ≤ 408 then !(w.contains (n-345))
  else decide ((n-409)%18+1 ≤ miss w ((n-409)/18))
set_option maxHeartbeats 2000000 in
theorem step (w : List Nat) (x : Nat) :
    miss w (x+1) = miss w x + if x ∈ w then 0 else 1 := by
  unfold miss
  rw [List.range_succ,List.filter_append,List.length_append]
  by_cases hx : x ∈ w <;> simp [hx]
variable {f : Assignment} {w : List Nat}
set_option maxHeartbeats 2000000 in
structure Counts (f : Assignment) (w : List Nat) : Prop where
  empty : ∀ x, x<64 → (f (hole x) = true ↔ x ∉ w)
  value : ∀ x j, x≤64 → 1≤j → j≤18 → (f (threshold x j) = true ↔ j ≤ miss w x)
set_option maxHeartbeats 2000000 in
theorem counterOK (w : List Nat) (f : Assignment) : Counts (counter w f) w := by
  constructor
  · intro x hx
    rw [counter,if_neg (by unfold hole;omega),if_pos (by unfold hole;omega)]
    simp [hole]
  intro x j _ h l
  unfold counter threshold
  rw [if_neg (by omega),if_neg (by omega),decide_eq_true_eq,
      show (408+18*x+j-409)%18+1=j by omega,show (408+18*x+j-409)/18=x by omega]
set_option maxHeartbeats 2000000 in
theorem stayC (h : Counts f w) (x j : Nat) (hx : x < 64) (ok : 1≤j ∧ j≤18) :
    Valid f (neg (threshold x j) ||| pos (threshold (x+1) j)) := by
  by_cases b : f (threshold x j)
  · apply right; apply posOk
    rw [h.value _ _ (by omega) ok.1 ok.2] at b
    rw [h.value _ _ (by omega) ok.1 ok.2]
    rw [step];omega
  exact left (negOk b)
set_option maxHeartbeats 2000000 in
theorem firstC (h : Counts f w) (x : Nat) (hx : x<64) :
    Valid f (neg (hole x) ||| pos (threshold (x+1) 1)) := by
  by_cases a : f (hole x)
  · apply right; apply posOk
    rw [h.value _ _ (by omega) (by decide) (by decide),step,if_neg ((h.empty _ hx).mp a)]
    omega
  exact left (negOk a)
set_option maxHeartbeats 2000000 in
theorem incC (h : Counts f w) (x j : Nat) (ok : x<64 ∧ 2≤j ∧ j≤18) :
    Valid f (neg (hole x) ||| (neg (threshold x (j-1)) ||| pos (threshold (x+1) j))) := by
  by_cases a : f (hole x)
  · apply right
    by_cases b : f (threshold x (j-1))
    · apply right; apply posOk
      obtain ⟨hx,l,u⟩ := ok
      rw [h.value _ _ (by omega) (by omega) (by omega)] at b
      rw [h.value _ _ (by omega) (by omega) u,step,if_neg ((h.empty _ hx).mp a)]
      omega
    exact left (negOk b)
  exact left (negOk a)
set_option maxHeartbeats 2000000 in
theorem capC {p : Path} {d} (s : Sheet p 5 w d) (h : Counts f w) :
    Valid f (neg (threshold 64 18)) := by
  apply negOk
  rw [ne_eq,h.value _ _ (by decide) (by decide) (by decide)]
  have b : miss w 64 = 12+5 := s.capacity.1
  omega

end Wedge.Glued

end
section
namespace CertFive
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
end CertFive

namespace CertFive
open Wedge
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x s : Nat) := 129+x+64*s
def digit (x s i : Nat) := 257+12*s + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,12,48]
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

abbrev columns := Wedge.Slack.side
abbrev mult := Wedge.Slack.mult ports
def eligible (x s : Nat) := x ∈ columns true ∧ s<2 ∧ mult x ≠ 1
instance (x s) : Decidable (eligible x s) := by unfold eligible; infer_instance
def satisfied (f : Assignment) (x s : Nat) :=
  if mult x = 0 then present f x else f (slot x s) ≠ true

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

end CertFive

open Wedge
namespace Q7.FiveReach
open  CertFive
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
structure Physical (d t : List Nat) (p : Path) : Prop where
  ord : Good p
  sh : Wedge.Sheet p 5 t d
  num : (p 0).1 ≠ (p 51).1
  dbl : ∀ x ∈ ports, Double p x

variable {p : Path} {d : List Nat} {t : List Nat}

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
theorem Physical.both (h : Physical d t p) (x s : Nat) (hx : x ∈ ports) (hs : s < 2) :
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
theorem Physical.endLayer (h : Physical d t p) : layer p 51 = 1 := by
  have a := h.num
  exact if_neg (Ne.symm a)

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
theorem Physical.conflict (h : Physical d t p) (k : Nat) (_ : k < 12)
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
theorem Physical.present_iff (h : Physical d t p) {x : Nat} (hx : x<64) :
    present (assign p) x ↔ x ∈ t := by
  rw [present, cell hx (by decide),cell hx (by decide), h.sh.seen]
  constructor
  · rintro (⟨i,e,_⟩ | ⟨i,e,_⟩) <;> exact ⟨i,e⟩
  · rintro ⟨i,e⟩
    have := layer_lt p i
    by_cases a : layer p i = 0
    · exact Or.inl ⟨i,e,a⟩
    · exact Or.inr ⟨i,e,by omega⟩
set_option maxHeartbeats 1500000 in
set_option maxRecDepth 4096 in
theorem Physical.forest (h : Physical d t p) (xs : List Nat) (ok : cycleOK xs)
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
          unfold CertFive.near at edge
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

end Q7.FiveReach

end
section
namespace Q7.FiveReach
open  CertFive Wedge
variable {p : Path} {d t : List Nat}
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
def idAt (p : Path) (i : Fin 52) := slot (col p i) (layer p i)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
def inside (x : Nat) : Prop := 1 ≤ x ∧ x ≤ 128
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
instance (x) : Decidable (inside x) := by unfold inside; infer_instance
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
theorem inv (h : inside x) : slot (project x) (sheet x) = x := by
  unfold inside at h; unfold slot project sheet; omega
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
theorem proj (p : Path) (i) : project (idAt p i) = col p i := by
  have := col_lt p i
  unfold project idAt slot; omega
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
theorem side (p : Path) (i) : sheet (idAt p i) = layer p i := by
  have := col_lt p i
  unfold sheet idAt slot; omega
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
theorem bounds (p : Path) (i) : inside (idAt p i) := by
  have := col_lt p i
  have := layer_lt p i
  unfold inside idAt slot; omega
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
theorem hit {x} (b : inside x) : assign p x = true ↔ ∃ i, idAt p i = x := by
  have eq := inv b
  have h := cell (p:=p) (x:=project x) (s:=sheet x) (by unfold project; omega)
    (by unfold inside at b; unfold sheet; omega)
  rw [eq] at h
  rw [h]
  constructor
  · rintro ⟨i,ci,li⟩
    exact ⟨i,by rw [idAt,ci,li,eq]⟩
  · rintro ⟨i,rfl⟩
    exact ⟨i,(proj p i).symm,(side p i).symm⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
theorem edge (h : Physical d t p) (i j) :
    near (idAt p i) (idAt p j) = true ↔ i.val+1=j.val ∨ j.val+1=i.val := by
  rw [←h.ord.2,CertFive.near,proj,proj,side,side]
  by_cases e : (p i).1 = (p j).1
  · rw [if_pos ((layer_eq p i j).mpr e)]
    simp [e,col,adj_pack]
  rw [if_neg (mt (layer_eq p i j).mp e)]
  simp [e,col,pack_injective.eq_iff]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
theorem inj (h : Physical d t p) : Function.Injective (idAt p) := by
  intro i j e
  have a := congrArg project e
  have b := congrArg sheet e
  rw [proj,proj] at a
  rw [side,side] at b
  exact h.ord.1 (Prod.ext ((layer_eq _ _ _).mp b) (pack_injective a))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
def triple (x : Nat) (ns : List Nat) := inside x ∧ ns.Nodup ∧ ns.length=3 ∧
  ∀ y ∈ ns, inside y ∧ near x y = true
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
instance (x ns) : Decidable (triple x ns) := by unfold triple; infer_instance
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
theorem upper (h : Physical d t p) (x ns) (ok : triple x ns)
    (a : assign p x) (all : ∀ y ∈ ns, assign p y = true) : False := by
  obtain ⟨i,rfl⟩ := (hit ok.1).mp a
  let l : Fin 52 := ⟨i.val-1,by omega⟩
  let r : Fin 52 := ⟨(i.val+1)%52,by omega⟩
  have sub : ns ⊆ [idAt p l,idAt p r] := by
    intro y hy
    obtain ⟨b,e⟩ := ok.2.2.2 y hy
    obtain ⟨j,rfl⟩ := (hit b).mp (all y hy)
    rcases (edge h i j).mp e with f|f
    · have : j=r := Fin.ext (by simp [r,Nat.mod_eq_of_lt (show i.val+1<52 by omega)];omega)
      simp [this]
    · have : j=l := Fin.ext (by simp [l];omega)
      simp [this]
  have a := ok.2.1.length_le_of_subset sub
  rw [ok.2.2.1] at a
  contradiction

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
def six (x : Nat) (ns : List Nat) := inside x ∧ ns.Nodup ∧ ns.length=6 ∧
  ∀ y ∈ ns, inside y ∧ near x y = true
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
instance (x ns) : Decidable (six x ns) := by unfold six; infer_instance
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
theorem sixCap {x : Nat} {ys : List Nat} (nd : ys.Nodup) (ad : ∀ y ∈ ys, adjacent x y) :
    ys.length ≤ 6 := by
  apply List.Nodup.length_le_of_subset nd (l₂:=[1,2,4,8,16,32].map (fun z => x ^^^ z))
  intro y hy
  exact List.mem_map.mpr ⟨x ^^^ y,List.contains_iff_mem.mp (ad y hy),
    by rw [← Nat.xor_assoc,Nat.xor_self,Nat.zero_xor]⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
theorem cap7 (x : Nat) (bx : inside x) (ys : List Nat) (nd : ys.Nodup)
    (ad : ∀ y ∈ ys, inside y ∧ near x y = true) : ys.length ≤ 7 := by
  let l := slot (project x) (1-sheet x) ::
    [1,2,4,8,16,32].map (fun z => slot (project x ^^^ z) (sheet x))
  apply List.Nodup.length_le_of_subset nd (l₂:=l)
  intro y hy
  obtain ⟨b,e⟩ := ad y hy
  unfold CertFive.near at e
  split at e
  · rename_i a
    exact List.mem_cons.mpr (.inr (List.mem_map.mpr ⟨_,List.contains_iff_mem.mp e,by
      rw [← Nat.xor_assoc,Nat.xor_self,Nat.zero_xor,a,inv b]⟩))
  · rename_i a
    have eq : 1-sheet x = sheet y := by
      unfold inside at b bx
      unfold sheet at *
      omega
    exact List.mem_cons.mpr (.inl (by rw [beq_iff_eq.mp e,eq,inv b]))

end Q7.FiveReach

end
section
namespace Q7.FiveReach
open  CertFive Wedge
variable {p : Path} {d t : List Nat}
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 16000 in
theorem Physical.sub (h : Physical d t p) : ports ⊆ d :=
  fun x hx => (h.sh.ports x).mpr (h.dbl x hx)
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 16000 in
theorem lower (h : Physical d t p) (x ns) (ok : six x ns) (a : assign p x) :
    assign p (endpoint (project x) (sheet x)) = true ∨
    ∃ y ∈ ns, assign p y = true := by
  obtain ⟨i,rfl⟩ := (hit ok.1).mp a
  rw [proj,side]
  by_cases l : i=0
  · subst i
    left
    rw [show layer p 0 = 0 by simp [layer]]
    exact (atEnd (col_lt _ _) (by decide)).mpr rfl
  by_cases r : i=51
  · subst i
    left
    rw [h.endLayer]
    exact (atEnd (col_lt _ _) (by decide)).mpr rfl
  right
  let u : Fin 52 := ⟨i.val-1,by omega⟩
  let v : Fin 52 := ⟨i.val+1,by omega⟩
  have ui : u.val+1=i.val := by simp [u];omega
  have iv : i.val+1=v.val := rfl
  apply Classical.byContradiction
  intro no
  have miss (j) : idAt p j ∉ ns := fun m => no ⟨_,m,(hit (bounds p j)).mpr ⟨j,rfl⟩⟩
  have ne : idAt p u ≠ idAt p v := fun e => by have := inj h e; omega
  have nd : (idAt p u :: idAt p v :: ns).Nodup := List.nodup_cons.mpr
    ⟨by simp [ne,miss],List.nodup_cons.mpr ⟨miss v,ok.2.1⟩⟩
  have z := cap7 _ ok.1 _ nd (by
    intro y hy
    rcases List.mem_cons.mp hy with rfl|m
    · exact ⟨bounds _ _,(edge h _ _).mpr (.inr ui)⟩
    rcases List.mem_cons.mp m with rfl|m
    · exact ⟨bounds _ _,(edge h _ _).mpr (.inl iv)⟩
    exact ok.2.2.2 _ m)
  simp [ok.2.2.1] at z


end Q7.FiveReach

end
section
namespace Q7.FiveReach
open Wedge CertFive
open scoped Classical
noncomputable def start (p : Path) (d : List Nat) (n : Nat) : Bool :=
  if n ≤ 280 then assign p n else decide (n-281 ∈ d)
noncomputable def middle (p : Path) (d t : List Nat) (n : Nat) : Bool :=
  if n ≤ 1578 then Wedge.Glued.counter t (start p d) n else Wedge.Glued.phase p (n-1578)
noncomputable def total (t : List Nat) (p : Path) (d : List Nat) :=
  Wedge.Glued.extend p (middle p d t) 1706
variable {p : Path} {d t : List Nat}
theorem small (n : Nat) (b : n ≤ 1578) :
    total t p d n = Wedge.Glued.counter t (start p d) n := by
  unfold total Wedge.Glued.extend
  rw [if_pos (by omega),middle,if_pos b]
theorem beforeF {x : Nat} (b : x ≤ 280) : total t p d x = assign p x := by
  rw [small _ (by omega),Wedge.Glued.counter,if_pos (by omega),start,if_pos b]
theorem counters : Wedge.Glued.Counts (total t p d) t := by
  constructor
  · intro x hx
    rw [small _ (by unfold Wedge.Glued.hole;omega)]
    exact (Wedge.Glued.counterOK _ _).empty _ hx
  intro x j hx hj jl
  rw [small _ (by unfold Wedge.Glued.threshold;omega)]
  exact (Wedge.Glued.counterOK _ _).value _ _ hx hj jl
theorem basePhysical (x : Nat) (b : Wedge.Glued.inside x) : middle p d t x = Wedge.Glued.assign p x := by
  unfold Wedge.Glued.inside at b
  rw [middle,if_pos (by omega),Wedge.Glued.counter,if_pos (by omega),start,if_pos (by omega)]
  unfold assign Wedge.Glued.assign
  simp only [decide_eq_decide,if_pos b.2] <;> rfl
theorem labels : Wedge.Glued.Labels (total t p d) (Wedge.Glued.ind 1706) p 3 ∧
    Wedge.Glued.Labels (total t p d) (Wedge.Glued.ind 2090) p 5 :=
  (Wedge.Glued.extendLabels (n:=1706) (by decide) (basePhysical (p:=p) (d:=d) (t:=t))).2

end Q7.FiveReach

end
section
namespace Q7.FiveReach
open Wedge CertFive
variable {p : Path} {d t : List Nat} (h : Physical d t p)
set_option maxHeartbeats 3000000 in
def D (x : Nat) := 281+x
set_option maxHeartbeats 3000000 in
theorem delta (x : Nat) (b : x<64) : total t p d (D x) = true ↔ x ∈ d := by
  rw [small _ (by unfold D;omega),Wedge.Glued.counter,if_pos (by unfold D;omega),start,
      if_neg (by unfold D;omega),decide_eq_true_eq]
  simp [D]
include h
set_option maxHeartbeats 3000000 in
theorem portPin (x s : Nat) (a : x ∈ d) (u : s<2) : Valid (total t p d) (pos (slot x s)) := by
  obtain ⟨i,_,_,l,_⟩ := (h.sh.ports x).mp a
  have b : x < 64 := l ▸ col_lt p i
  apply posOk
  rw [beforeF (by unfold slot;omega),cell b u]
  obtain ⟨i,j,_,l,r,dif⟩ := (h.sh.ports x).mp a
  have ne := mt (layer_eq p i j).mp dif
  have := layer_lt p i
  have := layer_lt p j
  by_cases e : layer p i = s
  · exact ⟨i,l,e⟩
  exact ⟨j,r,by omega⟩
set_option maxHeartbeats 3000000 in
theorem dblC (x s : Nat) (ok : x<64 ∧ s<2) :
    Valid (total t p d) (neg (D x) ||| pos (slot x s)) := by
  by_cases a : total t p d (D x)
  · exact right (portPin h x s ((delta _ ok.1).mp a) ok.2)
  exact left (negOk a)
set_option maxHeartbeats 3000000 in
theorem absent (x : Nat) (b : x<64) (no : x ∉ d) :
    Valid (total t p d) (neg (slot x 0) ||| neg (slot x 1)) := by
  by_cases a : total t p d (slot x 0)
  · apply right;apply negOk;intro u
    rw [beforeF (by unfold slot;omega),cell b (by decide)] at a
    rw [beforeF (by unfold slot;omega),cell b (by decide)] at u
    obtain ⟨i,l,v⟩ := a
    obtain ⟨j,r,w⟩ := u
    have dif : (p i).1 ≠ (p j).1 := fun e => by have := (layer_eq _ _ _).mpr e; omega
    apply no
    apply (h.sh.ports x).mpr
    rcases Wedge.close h.ord (l.trans r.symm) with e|e|e
    · exact False.elim (dif (congrArg (fun a => (p a).1) e))
    · exact ⟨i,j,e,l,r,dif⟩
    exact ⟨j,i,e,r,l,Ne.symm dif⟩
  exact left (negOk a)
variable {r : List Nat} (sub : r ⊆ d)
include sub
set_option maxHeartbeats 3000000 in
theorem uniqueC (size : r.length=4) (nd : r.Nodup) (x y : Nat)
    (ok : x<64 ∧ y<64 ∧ x ∉ r ∧ y ∉ r ∧ x≠y) :
    Valid (total t p d) ((neg (slot x 0) ||| neg (slot x 1)) ||| (neg (slot y 0) ||| neg (slot y 1))) := by
  by_cases a : x ∈ d
  · apply right;apply absent h y ok.2.1;intro b
    have nd2 : (x::y::r).Nodup := by simp [ok.2.2.2.2,ok.2.2.1,ok.2.2.2.1,nd]
    have s : x::y::r ⊆ d := by
      intro z hz
      rcases List.mem_cons.mp hz with rfl|u
      · exact a
      rcases List.mem_cons.mp u with rfl|v
      · exact b
      exact sub v
    have := List.Nodup.length_le_of_subset nd2 s
    simp [size,h.sh.size] at this
  exact left (absent h x ok.1 a)

end Q7.FiveReach

end
section
namespace Q7.FiveReach
open CertFive Wedge
variable {p : Path} {d t : List Nat} (h : Physical d t p)
set_option maxHeartbeats 3000000 in
def regularClause (x s : Nat) :=
  if mult x = 0 then pos (slot x 0) ||| pos (slot x 1) else neg (slot x s)
include h
set_option maxHeartbeats 3000000 in
theorem reg (x s : Nat) (e : eligible x s) (r : Wedge.Slack.regular ports t x) :
    Valid (total t p d) (regularClause x s) := by
  have b : x<64 := List.mem_range.mp (List.mem_filter.mp e.1).1
  change (if t.contains x then mult x - 1 else if mult x = 0 then 1 else 0) = 0 at r
  unfold regularClause
  split
  · rename_i z
    have hx : x ∈ t := by
      apply Classical.byContradiction; intro m
      simp [m,z] at r
    rcases (h.present_iff b).mpr hx with a|a
    · apply left; apply posOk; rw [beforeF (by unfold slot;omega)]; exact a
    apply right; apply posOk; rw [beforeF (by unfold slot;omega)]; exact a
  · rename_i z
    have m : x ∉ t := by
      intro hx
      have := e.2.2
      simp [hx] at r; omega
    have u := e.2.1
    apply negOk
    rw [beforeF (by unfold slot;omega)]
    intro a
    apply m; apply (h.present_iff b).mp
    rcases (show s=0 ∨ s=1 by omega) with rfl|rfl
    · exact Or.inl a
    exact Or.inr a
set_option maxHeartbeats 3000000 in
theorem jointC (x s y a : Nat) (ok : eligible x s ∧ eligible y a ∧ x ≠ y) :
    Valid (total t p d) (regularClause x s ||| regularClause y a) := by
  rcases Wedge.Slack.pairCut h.sh (Or.inl rfl) h.sub x y ok.1.1 ok.2.1.1 ok.2.2 with r|r
  · exact left (reg h _ _ ok.1 r)
  exact right (reg h _ _ ok.2.1 r)
set_option maxHeartbeats 3000000 in
theorem endpointC (x s y a : Nat) (ok : eligible x s ∧ y<64 ∧ a<2 ∧ odd6 y) :
    Valid (total t p d) (regularClause x s ||| neg (endpoint y a)) := by
  obtain ⟨e,b,u,o⟩ := ok
  by_cases m : total t p d (endpoint y a)
  · rw [beforeF (by unfold endpoint;omega),atEnd b u] at m
    apply left; apply reg h _ _ e
    apply Wedge.Slack.endCut h.sh h.sub _ e.1
    have q := (Wedge.oddBudget h.sh (by decide)).1
    unfold endCol at m
    split at m
    · rw [m];exact o
    rw [q,m];exact o
  exact right (negOk m)
set_option maxHeartbeats 3000000 in
theorem missingC (x : Nat) (b : x<64) :
    Valid (total t p d) ((pos (slot x 0) ||| pos (slot x 1)) ||| pos (Wedge.Glued.hole x)) := by
  by_cases hx : x ∈ t
  · apply left
    rcases (h.present_iff b).mpr hx with a|a
    · apply left; apply posOk; rw [beforeF (by unfold slot;omega)]; exact a
    apply right; apply posOk; rw [beforeF (by unfold slot;omega)]; exact a
  exact right (posOk ((counters.empty _ b).mpr hx))

end Q7.FiveReach

end
section
namespace Q7.FiveReach
open CertFive Wedge
variable {p : Path} {d t : List Nat} (h : Physical d t p)

variable (ext : Path → List Nat → Nat → Bool) (before : ∀ {d : List Nat} {x : Nat}, x ≤ 280 → ext p d x = assign p x)
include before
include h
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem up (x ns) (ok : triple x ns) :
    Valid (ext p d) (neg x ||| lits neg ns) := by
  by_cases a : ext p d x
  · apply right
    apply Classical.byContradiction
    intro no
    rw [before (by have := ok.1; unfold inside at *;omega)] at a
    apply upper h x ns ok a
    intro y hy
    have b := (ok.2.2.2 y hy).1
    rw [←before (d:=d) (by unfold inside at b; omega)]
    exact Classical.byContradiction (fun ne => no (anyOk (g:=neg) hy (negOk ne)))
  exact left (negOk a)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem low (x ns) (ok : six x ns) :
    Valid (ext p d) (neg x ||| lits pos ns |||
      pos (endpoint (project x) (sheet x))) := by
  have b := ok.1
  unfold inside at b
  by_cases a : ext p d x
  · rw [before (by omega)] at a
    rcases lower h x ns ok a with z|⟨y,hy,r⟩
    · apply right
      apply posOk
      rw [before (by unfold endpoint project sheet; omega)]
      exact z
    · apply left; apply right
      apply anyOk (g:=pos) hy
      apply posOk
      have byy := (ok.2.2.2 y hy).1
      rw [before (by unfold inside at byy;omega)]
      exact r
  exact left (left (negOk a))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem cycle (xs) (ok : cycleOK xs) : Valid (ext p d) (lits neg xs) := by
  apply Classical.byContradiction
  intro no
  apply h.forest xs ok
  intro x hx
  have b := ok.2.2 x hx
  rw [←before (d:=d) (by omega)]
  exact Classical.byContradiction (fun ne => no (anyOk (g:=neg) hx (negOk ne)))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem pinC (x s : Nat) (ok : x ∈ ports ∧ s < 2) :
    Valid (ext p d) (pos (slot x s)) := by
  have b : x<64 := by have := ok.1; simp [ports] at this;omega
  apply posOk
  rw [before (by unfold slot;omega)]
  exact (cell b ok.2).mpr (h.both x s ok.1 ok.2)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem bitC (x s i : Nat) (ok : x < 64 ∧ s < 2 ∧ i < 6) :
    Valid (ext p d) (neg (endpoint x s) ||| pos (digit x s i)) := by
  by_cases a : ext p d (endpoint x s)
  · apply right; apply posOk
    rw [before (by unfold endpoint;omega)] at a
    rw [before (by unfold digit;cases x.testBit i <;> simp <;> omega)]
    exact bits ok.1 ok.2.1 ok.2.2 a
  exact left (negOk a)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem conC (k : Nat) (ok : k < 12) :
    Valid (ext p d) (neg (257+2*k) ||| neg (258+2*k)) := by
  by_cases a : ext p d (257+2*k)
  · apply right; apply negOk
    rw [before (by omega)] at a
    rw [before (by omega)]
    exact h.conflict k ok a
  exact left (negOk a)



end Q7.FiveReach

end
section
namespace Wedge.Glued
open Wedge
open Q7.FiveReach (middle basePhysical)
variable {p : Path}
theorem phaseTotal (g : Good p) (t0 d : List Nat) (x y z : Nat)
    (t : turn x y z) (sign : Bool) :
    Valid (Q7.FiveReach.total t0 p d)
      (lits neg [x,y,z] ||| lits (if sign then pos else neg) [1578+x,1578+z]) := by
  let f := Q7.FiveReach.total t0 p d
  have same (v : Nat) (bv : inside v) : f v = assign p v := by
    unfold f Q7.FiveReach.total extend
    rw [if_pos (by unfold inside at bv;omega)]
    exact basePhysical _ bv
  have ext (v : Nat) (bv : inside v) : f (1578+v) = phase p v := by
    unfold inside at bv
    unfold f Q7.FiveReach.total extend
    rw [if_pos (by omega),middle,if_neg (by omega),Nat.add_sub_cancel_left]
  by_cases a : assign p x
  · by_cases b : assign p y
    · by_cases c : assign p z
      · apply right
        have ne := opposite g t a b c
        rw [←ext x t.1,←ext z t.2.2.1] at ne
        cases sign <;> simp only [Bool.false_eq_true,↓reduceIte]
        · by_cases h : f (1578+x)
          · exact anyOk (x:=1578+z) (by simp) (negOk (fun hz => ne (h.trans hz.symm)))
          · exact anyOk (x:=1578+x) (by simp) (negOk h)
        · by_cases h : f (1578+x)
          · exact anyOk (x:=1578+x) (by simp) (posOk h)
          · exact anyOk (x:=1578+z) (by simp) (posOk (by apply Classical.byContradiction; intro hz; exact ne ((Bool.eq_false_iff.mpr h).trans (Bool.eq_false_iff.mpr hz).symm)))
      · apply left; exact anyOk (x:=z) (by simp) (negOk (by change f z ≠ true; rw [same z t.2.2.1]; exact c))
    · apply left; exact anyOk (x:=y) (by simp) (negOk (by change f y ≠ true; rw [same y t.2.1]; exact b))
  · apply left; exact anyOk (x:=x) (by simp) (negOk (by change f x ≠ true; rw [same x t.1]; exact a))

end Wedge.Glued

end
section
namespace Wedge.Fifth
open Wedge CertFive Q7.FiveReach
def Fits (r xs d : List Nat) := ∃ x ∈ xs, x ∈ d ∧ d ⊆ r ++ [x]
variable {r xs d t : List Nat} {p : Path}
theorem pick (fit : Fits r xs d) (ok : ∀ x ∈ xs, x<64) :
    CertFive.Valid (Q7.FiveReach.total t p d) (lits (fun x => pos (D x)) xs) := by
  obtain ⟨x,a,b,_⟩ := fit
  exact anyOk (g:=fun x => pos (D x)) a (posOk ((delta _ (ok _ a)).mpr b))
theorem gone (h : Physical d t p) (fit : Fits r xs d) (y : Nat)
    (ok : y<64 ∧ y ∉ r ∧ y ∉ xs) :
    CertFive.Valid (Q7.FiveReach.total t p d) (neg (slot y 0) ||| neg (slot y 1)) := by
  apply absent h _ ok.1
  obtain ⟨x,a,_,b⟩ := fit
  intro m
  have z := (List.mem_append.mp (b m)).resolve_left ok.2.1
  exact ok.2.2 ((List.mem_singleton.mp z).symm ▸ a)

end Wedge.Fifth

end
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
def pivot (x y : Nat) := ((x &&& (y >>> 1)) &&& ((2^7130-1)/3)).log2 / 2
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
namespace Q7.FiveReach.Reuse27
open CertFive Wedge Replay
def leaf (v : Nat) : Replay.Store := .tip (Replay.readBits 40 v)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 72018481422339) (.fork (leaf 72022507954179) (leaf 638797008801739530532833755139))) (.fork (.fork (leaf 4210947) (leaf 4243715)) (.fork (leaf 4268551) (leaf 4276483)))) (.fork (.fork (leaf 4309251) (.fork (leaf 4342019) (leaf 4366867))) (.fork (.fork (leaf 11545476112387) (leaf 37933755179011)) (.fork (leaf 643768717489364360317315907589) (leaf 4227333))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 65] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 1 [2, 33, 65] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 5, 9, 17, 33] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 1 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 2 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 4 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 10] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 34] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 2 [4, 6, 10, 18, 34, 66] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 1 0 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 8246941245443) (.fork (leaf 21441080778755) (leaf 39033266823171))) (.fork (.fork (leaf 21441483431939) (leaf 39034206347267)) (.fork (leaf 39035280089091) (leaf 22541666164743)))) (.fork (.fork (.fork (leaf 22541666164741) (leaf 653673446876986924340606976004)) (.fork (leaf 4227337) (leaf 4342025))) (.fork (.fork (leaf 14844279480323) (leaf 14844413698051)) (.fork (leaf 41233498071043) (leaf 663578176264681548157429039108))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 7] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 19] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 35] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 19] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 11, 35] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 19, 35] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 12, 20] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 12, 20] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 4 [3, 2, 8, 12, 36, 68] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 3 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 3 0 4 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 5 [6, 1, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 5 [7, 1, 13] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 37] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 6 [5, 8, 2, 14, 38, 70] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4342029) (.fork (leaf 668530540958528860065840054278) (leaf 668530539777937239348428750854))) (.fork (.fork (leaf 61028197326863) (leaf 4210959)) (.fork (leaf 4260111) (leaf 46730922074117)))) (.fork (.fork (.fork (leaf 46732801155093) (leaf 46732801122309)) (.fork (leaf 683387635040034771392100712452) (leaf 64327134912533))) (.fork (.fork (leaf 4325653) (leaf 688339998553290462583100424198)) (.fork (leaf 4210967) (leaf 48930482233353))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 5 0 4 (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 7 [8, 5, 3, 15, 39, 71] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 7 [8, 5, 3, 15, 23, 71] (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [7, 23, 39, 55] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 6 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 0 1 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 42] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 26, 42] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 10 [2, 26, 42] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 10 [9, 12, 14, 2, 42, 74] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [10, 26, 42, 58] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 9 0 3 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 11 [12, 9, 15, 3, 27, 75] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 10 0 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 12 [16, 4, 44] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 84114854322185) (.fork (leaf 84118612484121) (leaf 84118612418569))) (.fork (.fork (leaf 698225385127853240133640929290) (leaf 4210971)) (.fork (leaf 4243739) (leaf 4292891)))) (.fork (.fork (.fork (leaf 4325659) (leaf 4342043)) (.fork (leaf 18143888236565) (leaf 51129505521691))) (.fork (.fork (leaf 703197093815532109814848192524) (leaf 18144022454287)) (.fork (leaf 34636831121435) (leaf 34636696870935))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 12 [16, 4, 76] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 12 [16, 44, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 12 [4, 44, 76] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 9, 5, 29, 45] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 2 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 4 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 10] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 46] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 7] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 31] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 31] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 53330676293663) (.fork (leaf 35736342732825) (leaf 53330676293661))) (.fork (.fork (leaf 53330676293657) (leaf 70925010083873)) (.fork (leaf 54428308889603) (leaf 54428443107331)))) (.fork (.fork (.fork (leaf 54429248413699) (leaf 29140078370853)) (.fork (leaf 24741763391493) (leaf 55528357437477))) (.fork (.fork (leaf 29140078338053) (leaf 30239724216359)) (.fork (leaf 25841275035655) (leaf 56628003282983))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 32, 48] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 32, 48] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [12, 32, 48] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [16, 32, 48, 64] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 17 [18, 1, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 17 [19, 1, 49] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 17 [25, 1, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 26] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 2] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 50] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 27] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 3] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 51] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 30239321546759) (.fork (leaf 56628540153895) (leaf 727958917284696619459446849542))) (.fork (.fork (leaf 31339772715047) (leaf 4210983)) (.fork (leaf 4260135) (leaf 4358439)))) (.fork (.fork (.fork (leaf 57728185999399) (leaf 57727112241161)) (.fork (leaf 732911281978543932467369508872) (leaf 732911281978543932467369525256))) (.fork (.fork (leaf 732911281978543928618877485064) (leaf 732911281978507899821858521096)) (.fork (leaf 732911281978543932467369525284) (leaf 732911280207620468745741565960))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 27, 3] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 27, 51] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 19 [17, 23, 27, 3, 51, 83] (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [19, 20, 27, 28] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 18 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 18 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 18 0 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 20 [19, 28, 52] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 20 [19, 4, 52] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [18, 24, 28, 4, 52, 84] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 24, 28, 4, 52, 84] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 28, 4, 52, 84] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 4, 52, 84] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 52, 84] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 4, 84] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 66527500378153) (.fork (leaf 4227369) (leaf 4276521))) (.fork (.fork (leaf 4309289) (leaf 4358441)) (.fork (leaf 4374825) (leaf 32438747504683)))) (.fork (.fork (.fork (leaf 58827026571307) (leaf 95111044505643)) (.fork (leaf 95110776053797) (leaf 95111849812011))) (.fork (.fork (leaf 95115071037483) (leaf 95111044505637)) (.fork (leaf 95111849844781) (leaf 95115071070253))))) :=
  ⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [20, 28, 52, 60] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 2 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 21 [22, 23, 29] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 21 [22, 23, 53] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 18, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 30, 86] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 54, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 18, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 30, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 54, 86] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 95111849812005) (.fork (leaf 95115071037477) (leaf 95111849811981))) (.fork (.fork (leaf 95115071168557) (leaf 742796666782183246296282071052)) (.fork (leaf 4227373) (leaf 25841409253391)))) (.fork (.fork (.fork (leaf 61027123585067) (leaf 61027123585063)) (.fork (leaf 96214716899367) (leaf 747768376060085867642511212558))) (.fork (.fork (leaf 747768376060085868192602570766) (leaf 747768376060085868192602603534)) (.fork (leaf 747768376060022817247728025614) (leaf 747768376060085868192602603558))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 30, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 54, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [30, 6, 86] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [30, 54, 86] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 21 0 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 7] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 23 [21, 31, 55] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 23 [19, 31, 55] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 23 [19, 55, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 31, 7, 55, 87] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 19, 31, 7, 55, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 31, 7, 55, 87] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 7, 55, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 55, 87] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 747768374289135386171611070478) (.fork (leaf 69826437963823) (leaf 4210991))) (.fork (.fork (leaf 4374831) (leaf 26941189365801)) (.fork (leaf 35737416622125) (leaf 62125695688749)))) (.fork (.fork (leaf 35737416605737) (.fork (leaf 62125695672361) (leaf 62126769446957))) (.fork (.fork (leaf 757673105447744466510940487698) (leaf 4276531)) (.fork (leaf 762625470141591779518863147028) (leaf 762625470141591779518863261732))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 7, 87] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [23, 31, 55, 63] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 22 0 0 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 20] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 56] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 32] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 56] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 56] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 25 [27, 29, 17, 9, 57, 89] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 24 0 2 (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [28, 30, 18, 10, 58, 90] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 58, 90] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 762625468075538427215415115796) (.fork (leaf 66528305684533) (leaf 4243765))) (.fork (.fork (leaf 65425170161703) (leaf 767577834835439091427274276886)) (.fork (leaf 66528439902263) (leaf 35737953558581)))) (.fork (.fork (.fork (leaf 35737953558569) (leaf 66524816023607)) (.fork (leaf 31339772715033) (leaf 66524279136297))) (.fork (.fork (leaf 35737953542185) (leaf 35737953542169)) (.fork (leaf 66524816023605) (leaf 31339638497305))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 90] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [26, 28, 58, 60] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 1 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 27 [31, 19, 59] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 11, 59, 91] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [27, 28, 59, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 32] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 32, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 32, 60] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 20, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 20, 60] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 12] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 12] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 66524279119913) (.fork (leaf 66524279119897) (leaf 35737953443865))) (.fork (.fork (leaf 66524816023593) (leaf 66524816023577)) (.fork (leaf 66524279021593) (leaf 70926620696633)))) (.fork (.fork (.fork (leaf 67624193450011) (leaf 35738222026797)) (.fork (leaf 35738221977645) (leaf 35738221912093))) (.fork (.fork (leaf 35738356244535) (leaf 35738356244527)) (.fork (leaf 69823350956091) (leaf 35738356211759))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 60] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 12, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [32, 20, 12] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [32, 20, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [32, 12, 60] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [20, 12, 60] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [28, 32, 60, 64] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 29 [31, 13, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [29, 32, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 22, 14] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 29, 27] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 29, 23] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 29, 63] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 23] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 69823350956087) (.fork (leaf 35738356146207) (leaf 69823350956079))) (.fork (.fork (leaf 69823350956063) (leaf 69823216672815)) (.fork (leaf 70927023349823) (leaf 35738356260921)))) (.fork (.fork (.fork (leaf 35738356260897) (leaf 35738356228129)) (.fork (leaf 35738222010401) (leaf 792339658304644127970357018656))) (.fork (.fork (leaf 792339658304644129069868646432) (leaf 792339658304644129070137081888)) (.fork (leaf 792339658304644129070137147424) (leaf 792339658304644129070137147440))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 63] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 15] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 63] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 15, 63] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [27, 23, 63] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [31, 32, 63, 64] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 16] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 32 [31, 28, 16] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 16] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 24, 16, 64, 96] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 28, 24, 16, 64, 96] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 24, 16, 64, 96] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 16, 64, 96] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 64, 96] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 792339655980340863884071403552) (.fork (leaf 4227393) (leaf 4292929))) (.fork (.fork (leaf 4325697) (leaf 4358465)) (.fork (leaf 4374849) (leaf 4399639)))) (.fork (.fork (.fork (leaf 54430456635395) (leaf 54430590853123)) (.fork (leaf 54430859288579) (leaf 54431396159491))) (.fork (.fork (leaf 807196751205662003570263212038) (leaf 807196751205625974773244248070)) (.fork (leaf 4211015) (leaf 817101480593356629586108497930))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 96] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 2 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 5 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 33 [34, 49, 1] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 33 [35, 49, 1] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 33 [37, 49, 1] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 33 [41, 49, 1] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 35 [36, 33, 43, 51, 3, 99] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 35 [36, 33, 39, 51, 3, 99] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 34 0 0 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 37 [38, 33, 45, 53, 5, 101] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4211019) (.fork (leaf 827006209981051255051862458382) (leaf 827006209981051255601953816590))) (.fork (.fork (leaf 827006209980988204657079271438) (leaf 827006209981051255601953849414)) (.fork (leaf 53332689952847) (leaf 62129856716879)))) (.fork (.fork (.fork (leaf 4211023) (leaf 62128917192783)) (.fork (leaf 831958574674831012416107118608) (leaf 70926084087889))) (.fork (.fork (leaf 4342097) (leaf 50033618231379)) (.fork (leaf 836910939368709852820780105746) (leaf 4211027))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 0 (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 39 [37, 35, 47, 55, 7, 103] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 35, 47, 55, 7, 103] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 55, 7, 103] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 55, 103] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [39, 40, 47, 48] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [39, 40, 55, 56] (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 38 0 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 56] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 36, 56, 8, 104] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [40, 48, 56, 64] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 39 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 41 [42, 43, 45] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 41 [42, 45, 33, 57, 9, 105] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 40 0 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 64327672045651) (.fork (leaf 841863304062557166928214392852) (leaf 841863303177095435342177665044))) (.fork (.fork (leaf 841863304062557166928214507588) (leaf 53332555800661)) (.fork (leaf 66528305946709) (leaf 4342101)))) (.fork (.fork (.fork (leaf 846815668756404478836625522710) (leaf 846815668756404478836625522758)) (.fork (leaf 66528440164439) (leaf 4211031))) (.fork (.fork (leaf 66526426882133) (leaf 66526963769431)) (.fork (leaf 66526426882073) (leaf 66526963769429))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 42 [41, 46, 58] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 10, 106] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [42, 44, 46, 48] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [42, 44, 58, 60] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 41 0 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 59, 11, 107] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 35, 59, 107] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [43, 44, 59, 60] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 42 0 0 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 60] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 60, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 60] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 66526426865689) (.fork (leaf 66526963769369) (leaf 52233044189211))) (.fork (.fork (leaf 67626206978075) (leaf 52232909840411)) (.fork (leaf 50033349713947) (leaf 67626072694811)))) (.fork (.fork (.fork (leaf 53332555817045) (leaf 53332555767837)) (.fork (leaf 53332690034767) (leaf 69825498701915))) (.fork (.fork (leaf 69825498701911) (leaf 69825498701903)) (.fork (leaf 53332689936415) (leaf 69825498701855))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 60, 12] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [48, 60, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 45 [46, 47, 13] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [46, 61, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 45 [47, 37, 13] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [41, 37, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 45 [41, 61, 13] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 42] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 14] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 45, 39] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 45, 63] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 63] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 63] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 15] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 63, 15] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 52232909938767) (.fork (leaf 69825364418639) (leaf 53332690018337))) (.fork (.fork (leaf 53332555735073) (leaf 53332287299617)) (.fork (leaf 871577492225609515379708264480) (leaf 871577492225609516479219892256)))) (.fork (.fork (leaf 871577492225609516479488327712) (.fork (leaf 871577492225609516479488393248) (leaf 871577492225609516479488393296))) (.fork (.fork (leaf 4227425) (leaf 4342113)) (.fork (leaf 4366867) (leaf 876496006111077417330701516834))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [45, 43, 39] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [43, 39, 63] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 16] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 48 [46, 40, 16] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 48 [44, 40, 16] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40, 64, 16, 112] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 40, 64, 16, 112] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 40, 64, 16, 112] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 64, 16, 112] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 64, 112] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 4 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 53, 57, 33, 17] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4211043) (.fork (leaf 4243811) (leaf 4276579))) (.fork (.fork (leaf 4358499) (leaf 4391267)) (.fork (leaf 881482221023039860632889884708) (leaf 4309349)))) (.fork (.fork (.fork (leaf 61029808365607) (leaf 65427854876711)) (.fork (leaf 56631493189671) (leaf 66528037642343))) (.fork (.fork (leaf 62129454243881) (leaf 66527500754985)) (.fork (leaf 62129454227497) (leaf 66527500738601))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 2 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 5 (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 50 [52, 54, 58, 34, 18, 114] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 49 0 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 51 [49, 55, 19] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 51 [49, 59, 19] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 51 [49, 35, 19] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 60] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 52 [51, 60, 20] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 20] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 66528037642281) (.fork (leaf 67627415068771) (leaf 62129722712109))) (.fork (.fork (leaf 62129722662957) (leaf 901291679798411096616602468428)) (.fork (leaf 4227437) (leaf 69826572574827)))) (.fork (.fork (.fork (leaf 62129856929839) (leaf 69826572574823)) (.fork (leaf 62129856897071) (leaf 69826572574799))) (.fork (.fork (leaf 69826572574767) (leaf 62129856700463)) (.fork (leaf 69826438324303) (leaf 69826438324271))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [56, 60, 20] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 53 [55, 49, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 54 [53, 56, 22] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [56, 50, 22] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 54 [53, 56, 50, 62, 38, 118] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 53 0 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 53, 63] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 53, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 63] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 39] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 39, 23] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [53, 63, 39] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 55 [53, 63, 23] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 61030076637231) (.fork (leaf 61029808201775) (leaf 69826438094895))) (.fork (.fork (leaf 70927023743087) (leaf 70926084202601)) (.fork (leaf 62129856913489) (leaf 911196409186092209084383756336)))) (.fork (.fork (.fork (leaf 911196409186092210183895384112) (leaf 911196409186092210184163819568)) (.fork (leaf 911196408632676376074215096368) (leaf 911196409186092210184164016176))) (.fork (.fork (leaf 911196409186092210184164016208) (leaf 4227441)) (.fork (leaf 4292977) (leaf 4309361))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [53, 39, 23] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [51, 39, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 55 [63, 39, 23] (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [55, 56, 63, 64] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 64] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 40] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 64, 40, 24, 120] (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 64, 40, 24, 120] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 64, 40, 24, 120] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 40, 24, 120] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 24, 120] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 40, 120] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 3 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4334095) (.fork (leaf 4358513) (leaf 4391281))) (.fork (.fork (leaf 65428794531939) (leaf 65428660183091)) (.fork (leaf 67627683438675) (leaf 66528306159701)))) (.fork (.fork (.fork (leaf 66528306159669) (leaf 66528306045013)) (.fork (leaf 66528306044981) (leaf 66528305913909))) (.fork (.fork (leaf 69827109511283) (leaf 69827109511271)) (.fork (leaf 69827109511255) (leaf 69827109511223))))) :=
  ⟨⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 5 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 57 [58, 59, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 57 [59, 49, 25] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 41] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [57, 60, 42] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [57, 60, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 50, 42] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 50, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 42, 26] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 57, 63] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 51] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 43] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 27] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 66528440279127) (.fork (leaf 66528440279095) (leaf 66528440148023))) (.fork (.fork (leaf 66528440295513) (leaf 66528306077785)) (.fork (leaf 931005867666333555936184696888) (leaf 931005867666333557035696324664)))) (.fork (.fork (.fork (leaf 931005867666333557036501631032) (leaf 931005867666333557036501762104)) (.fork (leaf 931005867666333557036501762136) (leaf 4227449))) (.fork (.fork (leaf 4260217) (leaf 4276601)) (.fork (leaf 4301323) (leaf 4325753))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 51, 43] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 51, 27] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 43, 27] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 60 [59, 52, 44] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 60 [58, 52, 44] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 52, 44, 28, 124] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52, 44, 28, 124] (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 44, 28, 124] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 28, 124] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 44, 124] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 0 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 2 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 3 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4358521) (.fork (leaf 4391289) (leaf 69827243696219))) (.fork (.fork (leaf 137997233119347) (leaf 69827243630683)) (.fork (leaf 137997233119339) (leaf 137997233119323)))) (.fork (.fork (.fork (leaf 137997233119291) (leaf 4268551)) (.fork (leaf 69827243729007) (leaf 69827243728959))) (.fork (.fork (leaf 69826975227999) (leaf 69826975227967)) (.fork (leaf 945862961526514563876414799934) (leaf 4211071))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 57, 45] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 57, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 53, 45] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 53, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 45, 125] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 29, 125] (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 55] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 31] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 63 [59, 55, 47] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 63 [59, 55, 31] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 63 [64, 59, 55, 47, 31, 127] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 62 0 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4235779) (.fork (leaf 4260223) (leaf 4358527))) (.fork (.fork (leaf 70927023808625) (leaf 70927023808609)) (.fork (leaf 70927023808577) (leaf 70927023743073)))) (.fork (.fork (.fork (leaf 70927023743041) (leaf 70927023611969)) (.fork (leaf 70926621089889) (leaf 70926621089857))) (.fork (.fork (leaf 70926620958785) (leaf 70926084087873)) (.fork (leaf 74225961426947) (leaf 107211310260227))))) :=
  ⟨⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 62 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 62 0 4 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 56] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 48] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 48] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 48, 32] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 32] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [60, 48, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [56, 48, 32] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 1] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 65 [66, 97, 1] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 955748349207967563039883952259) (.fork (leaf 4407683) (leaf 4432411))) (.fork (.fork (leaf 4440451) (leaf 4473219)) (.fork (leaf 4505987) (leaf 4538755)))) (.fork (.fork (.fork (leaf 4571523) (leaf 960700713901814876047806603268)) (.fork (leaf 4473221) (leaf 4571525))) (.fork (.fork (leaf 83022725570691) (leaf 109411541508227)) (.fork (leaf 965653078595662189055595044870) (leaf 4407687))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 5 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 66 [68, 70, 74, 82, 98, 2] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 5 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 75] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 99] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 67 [68, 71, 75, 83, 99, 3] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 2 1 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4473223) (.fork (leaf 84122371432583) (leaf 110510650499207))) (.fork (.fork (leaf 110511187370119) (leaf 84122371432581)) (.fork (leaf 110510650499205) (leaf 110511187370117)))) (.fork (.fork (.fork (leaf 110511187435657) (leaf 119310501748873)) (.fork (leaf 85221748859011) (leaf 94018647187587))) (.fork (.fork (leaf 111610833232003) (leaf 95117487743109)) (.fork (leaf 95118293082253) (leaf 112711552868493))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 2 1 2 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 100] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 72, 76] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 72, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 76, 100] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 100] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [68, 76, 100, 108] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 69 [71, 65, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 85] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 101] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 66, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 78, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 86, 102] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 112711552835717) (.fork (leaf 112711552966797) (leaf 96216999387271))) (.fork (.fork (leaf 113809185431687) (leaf 96217938927759)) (.fork (leaf 113810124972175) (leaf 113811198713999)))) (.fork (.fork (.fork (leaf 113811198697607) (leaf 985462537371051437238592258062)) (.fork (leaf 114912857825423) (leaf 4456847))) (.fork (.fork (leaf 114908697059469) (leaf 990414902064898750246514917392)) (.fork (leaf 990414902064898750246649135120) (leaf 990414902064898750246649167888))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 70 [66, 86, 102] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 70 [78, 86, 102] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 87] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 103] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 87] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 103] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 87, 103] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [67, 87, 103] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 71 [69, 67, 79, 87, 103, 7] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [71, 72, 103, 104] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 1 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 104] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 80, 88, 104, 8] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80, 88, 104, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 80, 88, 104, 8] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 990414902064831194602836918288) (.fork (leaf 990414901474535384244131266576) (leaf 990405230067978467210733617168))) (.fork (.fork (leaf 990414902064898750246649168008) (leaf 4424081)) (.fork (leaf 4456849) (leaf 4489617)))) (.fork (.fork (.fork (leaf 4506001) (leaf 4538769)) (.fork (leaf 4571537) (leaf 85222151577731))) (.fork (.fork (leaf 85222285795459) (leaf 98416693764227)) (.fork (leaf 116008879808643) (leaf 99516339658901))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 104, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 8] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 104] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 73 [74, 77, 65] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 73 [75, 77, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 89] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 105] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 74 [76, 78, 90] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 117108525703317) (.fork (leaf 99516071190661) (leaf 117108257235077))) (.fork (.fork (leaf 117110136316053) (leaf 1000319631452557347465475424276)) (.fork (leaf 101716973527189) (leaf 4522389)))) (.fork (.fork (.fork (leaf 100615985504407) (leaf 100615582834823)) (.fork (leaf 118207768879239) (leaf 118209782161559))) (.fork (.fork (leaf 101717107744919) (leaf 84122774184073)) (.fork (leaf 119307280507029) (leaf 1010224360840251973481186525208))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 74 [76, 78, 106] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 74 [76, 66, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 74 [76, 66, 106] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 74 [76, 90, 106] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 74 [73, 78, 66, 90, 106, 10] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [74, 76, 90, 92] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 9 1 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 91] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 91] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 107] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 75 [76, 91, 107] (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [75, 76, 91, 92] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 68] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 108] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 68, 92, 108, 12] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1010224360840251973481320742936) (.fork (leaf 1010224360840220446634527490072) (leaf 1010224360840251973481320841240))) (.fork (.fork (leaf 1010224359954776731096469012504) (leaf 1010214688548219814063071363096)) (.fork (leaf 4456857) (leaf 4473241)))) (.fork (.fork (.fork (leaf 4522393) (leaf 1015176725534081272640691126410)) (.fork (leaf 4489627) (leaf 1020129090227928585098253926428))) (.fork (.fork (leaf 4489629) (leaf 87421577519247)) (.fork (leaf 124806046703747) (leaf 99517413499013))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 68, 92, 108, 12] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 68, 92, 108, 12] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 92, 108, 12] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 108, 12] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 92, 12] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 11 1 2 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 1 3 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 2 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 78 [80, 74, 70, 94, 110, 14] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 13 1 2 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 71] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 81 [85, 65, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 66] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 125906229502117) (.fork (leaf 96218610196615) (leaf 100616656707719))) (.fork (.fork (leaf 100617059360903) (leaf 127005875364007)) (.fork (leaf 105015642808487) (leaf 128104447402149)))) (.fork (.fork (.fork (leaf 128105521160359) (leaf 129204361732267)) (.fork (leaf 1054795642494563965795006758954) (leaf 4407723))) (.fork (.fork (leaf 97318390292525) (leaf 95119232770093)) (.fork (leaf 95119232573485) (leaf 97318390243373))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 114] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 67] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 91, 67] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 83 [87, 91, 67] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 83 [87, 91, 115] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [83, 87, 91, 95] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 116] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 84 [83, 92, 116] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 85 [86, 87, 117] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 85 [87, 81, 93, 69, 117, 21] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 20 1 0 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 82, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 70, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 82, 22] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 103915728511021) (.fork (leaf 97318390046765) (leaf 130304007577645))) (.fork (.fork (leaf 103915460010029) (leaf 95118829920301)) (.fork (leaf 130303739076653) (leaf 103915459813421)))) (.fork (.fork (.fork (leaf 130304812884013) (leaf 130303738880045)) (.fork (leaf 1059748007188411278803332268172) (leaf 4440493))) (.fork (.fork (leaf 131403384938639) (leaf 131404458745903)) (.fork (leaf 131403384741935) (leaf 1064700371882245078263190896686))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 94, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 70, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 118, 22] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 94, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 70, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 118, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [94, 70, 22] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [94, 118, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 21 1 1 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 87 [83, 71, 119] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 87 [95, 119, 23] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 87 [71, 119, 23] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 95, 71, 119, 23] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1064700371882249584611597336622) (.fork (leaf 1064700371882249584611865772078) (leaf 1064700371365736244199323451438))) (.fork (.fork (leaf 1064700371882249584611865968686) (leaf 4407727)) (.fork (leaf 97318524526737) (leaf 132503030849709)))) (.fork (.fork (leaf 97318390276241) (.fork (leaf 132503030833297) (leaf 102816619602099))) (.fork (.fork (leaf 133602945179827) (leaf 102816485367859)) (.fork (leaf 133602945163315) (leaf 101717107974323))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 83, 95, 71, 119, 23] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 95, 71, 119, 23] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 71, 119, 23] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 119, 23] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 22 1 0 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 120] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 72] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 72, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 89 [90, 91, 93] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 89 [90, 91, 121] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 89 [90, 93, 25] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 89 [91, 121, 25] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [89, 90, 91, 92] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 99517816152213) (.fork (leaf 99517816021045) (leaf 1079557465668652625654730358836))) (.fork (.fork (leaf 1079557465668639113206580805684) (leaf 1079557465521065160616904392756)) (.fork (leaf 1079557465668652625655669882932) (leaf 1079557465668652625655670014004)))) (.fork (.fork (.fork (leaf 1079540540559590555808458506292) (leaf 4424117)) (.fork (leaf 4440501) (leaf 4473269))) (.fork (.fork (leaf 100617327665207) (leaf 1084509830362486425114991837238)) (.fork (leaf 1084509830362490931463398277174) (leaf 1084509830362490931464203583542))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 90 [89, 82, 74] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 90 [89, 74, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [92, 94, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 94, 82, 74, 122, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 82, 74, 122, 26] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 74, 122, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 26] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 2 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 91 [89, 75, 27] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 95, 83, 75, 123, 27] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1084509830362490931464203714614) (.fork (leaf 1084492905179650891422031331382) (leaf 101717107974297))) (.fork (.fork (leaf 101717107875993) (leaf 101716973658265)) (.fork (leaf 136901614280857) (leaf 102816351084699)))) (.fork (.fork (.fork (leaf 103915996946589) (leaf 139100905971885)) (.fork (leaf 1104319288916514748262704726078) (leaf 4489663))) (.fork (.fork (leaf 4596271) (leaf 124807791796355)) (.fork (leaf 124807926014083) (leaf 124808194449539))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 123, 27] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 75, 27] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 76] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 84, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 76] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 76, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 93 [89, 85, 77] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 78] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 91, 79, 127, 31] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 30 1 2 (by decide))⟩⟩,⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 117111747322053) (.fork (leaf 125907840344261) (leaf 112713432342661))) (.fork (.fork (leaf 125908377215173) (leaf 117111478853765)) (.fork (leaf 114912724066501) (leaf 119311307448517)))) (.fork (.fork (.fork (leaf 121510330736837) (leaf 118211393167559)) (.fork (leaf 113812943986823) (leaf 118210990497927))) (.fork (.fork (leaf 1124119076801887445271303995462) (leaf 4587975)) (.fork (leaf 1129071441495734758279226654792) (leaf 1129071441495734758279360872520))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 106] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 114] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 66] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 106, 114] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 106, 66] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [98, 100, 102, 104] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [98, 100, 106, 108] (by decide))⟩⟩⟩,⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [98, 102, 106, 110] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 107] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 67] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 67] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 99 [97, 103, 107, 115, 67, 35] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 34 1 5 (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108, 116, 68, 36] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108, 116, 68, 36] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1129071441495703231432567619656) (.fork (leaf 1129071441200555326253214793800) (leaf 1129066605497276867736515969096))) (.fork (.fork (leaf 1129071441495734758279361364040) (leaf 132506789224649)) (.fork (leaf 4424137) (leaf 4473289)))) (.fork (.fork (.fork (leaf 4587977) (leaf 120410416455883)) (.fork (leaf 129206509478091) (leaf 1134023806189564056888371396682))) (.fork (.fork (leaf 4407755) (leaf 4489675)) (.fork (leaf 4538827) (leaf 1138976170883411369896294056012))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108, 116, 68, 36] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 116, 68, 36] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 68, 36] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 116, 36] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [100, 104, 116, 120] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 2 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 101 [102, 103, 109] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 101 [102, 103, 117] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 101 [103, 97, 109, 117, 69, 37] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 4 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1138976170883411369896696709196) (.fork (leaf 1138976170440675999679115264076) (leaf 1138971334737397541162416439372))) (.fork (.fork (leaf 1138976170883411369896697167948) (leaf 4424141)) (.fork (leaf 4489677) (leaf 4587981)))) (.fork (.fork (.fork (leaf 113813078204559) (leaf 131405532717199)) (.fork (leaf 1143928535577249675704961974350) (leaf 1143928535577249675705230409806))) (.fork (.fork (leaf 1143928535060736335292688089166) (leaf 1143928535577249675705230868558)) (.fork (leaf 4407759) (leaf 114912858317001))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 110, 118, 70, 38] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 118, 70, 38] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 38] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 103 [101, 99, 71] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 103 [101, 119, 71] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 99, 111, 119, 71, 39] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 119, 71, 39] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 38 1 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 100] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 132505178595533) (.fork (leaf 114912858316945) (leaf 132505178595529))) (.fork (.fork (leaf 114912858284177) (leaf 132505178579145)) (.fork (leaf 114912724066449) (leaf 132505178579089)))) (.fork (.fork (.fork (leaf 132505178546321) (leaf 133605092925651)) (.fork (leaf 1158785629363652716748094996564) (leaf 1158785629363652716749034913876))) (.fork (.fork (leaf 1163737993836125587323841855574) (leaf 1163737994057491022557568221270)) (.fork (leaf 119311441764553) (leaf 119311441764505))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 120] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 120] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 120] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 120, 72] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [100, 120, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 105 [106, 107, 121] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98, 122, 74, 42] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 99, 123, 75, 43] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 76] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 119311441666201) (.fork (leaf 136903762043033) (leaf 119311307448473))) (.fork (.fork (leaf 136903761928345) (leaf 121510733373595)) (.fork (leaf 122610245001371) (leaf 120410684874907)))) (.fork (.fork (.fork (leaf 138003407790235) (leaf 139103053766861)) (.fork (leaf 139103053717709) (leaf 139103053652125))) (.fork (.fork (leaf 4563499) (leaf 129207986053219)) (.fork (leaf 1193447346517305449837751713954) (leaf 4407779))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 76] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 124, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 76] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [100, 124, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 109 [110, 101, 77] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [111, 101, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 109 [105, 101, 77] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 110 [109, 102, 126] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 126] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 110 [102, 126, 78] (by decide))⟩⟩,⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 113 [114, 117, 49] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4440547) (.fork (leaf 4506083) (leaf 4555235))) (.fork (.fork (leaf 4588003) (leaf 1198399711211152762293703704676)) (.fork (leaf 4440549) (leaf 4555237)))) (.fork (.fork (.fork (leaf 4588005) (leaf 131407277777123)) (.fork (leaf 128108608643239) (leaf 131407143526599))) (.fork (.fork (leaf 132506789404873) (leaf 132506789388489)) (.fork (leaf 1208304440598833875863278518376) (leaf 4473321))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 4 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 5 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 49 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 49 1 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 49 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 119] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 83] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 99] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 100] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 120, 124, 84, 52] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 51 1 2 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4588009) (.fork (leaf 138004750229731) (leaf 131407411962027))) (.fork (.fork (leaf 138004481728715) (leaf 130307900154029)) (.fork (leaf 139104396091565) (leaf 132507057627309)))) (.fork (.fork (.fork (leaf 139104127393965) (leaf 132507192090799)) (.fork (leaf 132507192058031) (leaf 132507191861423))) (.fork (.fork (leaf 1223161534459014884902752075886) (leaf 4588015)) (.fork (leaf 141303419363561) (leaf 1228113899115946189564484649072))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 51 1 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 85] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 101] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 118 [117, 102, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [120, 126, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 118 [120, 102, 86] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [126, 102, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 87] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 103, 87] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 115, 127, 103, 55] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 54 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 128] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128, 104, 88, 56] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1228109365533442170262822191216) (.fork (leaf 4424177) (leaf 4489713))) (.fork (.fork (leaf 4530727) (leaf 4555249)) (.fork (leaf 139104664576213) (leaf 139104933028021)))) (.fork (.fork (.fork (leaf 139104664461525) (leaf 139104664330421)) (.fork (leaf 135805995245751) (leaf 1242968575382764907675556429942))) (.fork (.fork (leaf 4456951) (leaf 4522487)) (.fork (leaf 4588023) (leaf 4497955))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 104, 88, 56] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 2 (by decide))⟩⟩,⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 4 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 126, 106] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 90] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [126, 114, 106] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [126, 106, 90] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [121, 107, 91] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 127, 115, 107, 59] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 58 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 58 1 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 58 1 5 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 139105067229403) (.fork (leaf 139105067229371) (leaf 139105067229307))) (.fork (.fork (leaf 139105067032699) (leaf 139105066770555)) (.fork (leaf 141304224768221) (leaf 4465183)))) (.fork (.fork (.fork (leaf 4432411) (leaf 1267728283084220674326203465856)) (.fork (leaf 4424193) (leaf 1089541))) (.fork (.fork (leaf 1105927) (leaf 1122313)) (.fork (leaf 1155085) (leaf 1171471))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 109] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 93] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 61] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 93, 61] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 110] (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide))⟩⟩⟩,⟨⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 124, 112, 96, 64] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 63 1 0 (by decide)),(Wedge.Fifth.gone h fit 1 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 2 (by decide)),(Wedge.Fifth.gone h fit 3 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 5 (by decide)),(Wedge.Fifth.gone h fit 6 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1220629) (.fork (leaf 1237015) (leaf 1286173))) (.fork (.fork (leaf 1368103) (leaf 1384489)) (.fork (leaf 1400875) (leaf 1450033)))) (.fork (.fork (.fork (leaf 1515577) (leaf 1548349)) (.fork (leaf 1564735) (leaf 1613893))) (.fork (.fork (leaf 1630279) (leaf 1663051)) (.fork (leaf 1695823) (leaf 1712209))))) :=
  ⟨⟨⟨(Wedge.Fifth.gone h fit 9 (by decide)),⟨(Wedge.Fifth.gone h fit 10 (by decide)),(Wedge.Fifth.gone h fit 13 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 18 (by decide)),(Wedge.Fifth.gone h fit 19 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 20 (by decide)),(Wedge.Fifth.gone h fit 23 (by decide))⟩⟩⟩,⟨⟨⟨(Wedge.Fifth.gone h fit 27 (by decide)),(Wedge.Fifth.gone h fit 29 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 30 (by decide)),(Wedge.Fifth.gone h fit 33 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 34 (by decide)),(Wedge.Fifth.gone h fit 36 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 38 (by decide)),(Wedge.Fifth.gone h fit 39 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1728595) (.fork (leaf 1777753) (leaf 1810525))) (.fork (.fork (leaf 1826911) (leaf 1876069)) (.fork (leaf 1892455) (leaf 1908841)))) (.fork (.fork (.fork (leaf 1941613) (leaf 1957999)) (.fork (leaf 1974385) (leaf 2007157))) (.fork (.fork (leaf 2023543) (leaf 2039929)) (.fork (leaf 2105473) (leaf 137998977949721))))) :=
  ⟨⟨⟨(Wedge.Fifth.gone h fit 40 (by decide)),⟨(Wedge.Fifth.gone h fit 43 (by decide)),(Wedge.Fifth.gone h fit 45 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 46 (by decide)),(Wedge.Fifth.gone h fit 49 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 50 (by decide)),(Wedge.Fifth.gone h fit 51 (by decide))⟩⟩⟩,⟨⟨⟨(Wedge.Fifth.gone h fit 53 (by decide)),(Wedge.Fifth.gone h fit 54 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 55 (by decide)),(Wedge.Fifth.gone h fit 57 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 58 (by decide)),(Wedge.Fifth.gone h fit 59 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 63 (by decide)),(uniqueC h sub rfl (by decide) 11 60 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 138000722780211) (.fork (leaf 100617461096501) (leaf 117110135758901))) (.fork (.fork (leaf 138000991215671) (leaf 9663807499)) (.fork (leaf 9664815120) (leaf 11677319179)))) (.fork (.fork (.fork (leaf 12885426187) (leaf 13422362635)) (.fork (leaf 13690830859) (leaf 13691347020))) (.fork (.fork (leaf 13825064971) (leaf 16107044875)) (.fork (leaf 9866182672) (leaf 9663963152))))) :=
  ⟨⟨⟨(uniqueC h sub rfl (by decide) 24 60 (by decide)),⟨(uniqueC h sub rfl (by decide) 25 26 (by decide)),(uniqueC h sub rfl (by decide) 25 41 (by decide))⟩⟩,⟨⟨(uniqueC h sub rfl (by decide) 26 60 (by decide)),(jointC h 4 0 7 0 (by decide))⟩,⟨(jointC h 4 1 7 0 (by decide)),(jointC h 4 0 22 0 (by decide))⟩⟩⟩,⟨⟨⟨(jointC h 4 0 31 0 (by decide)),(jointC h 4 0 35 0 (by decide))⟩,⟨(jointC h 4 0 37 0 (by decide)),(jointC h 4 1 37 0 (by decide))⟩⟩,⟨⟨(jointC h 4 0 38 0 (by decide)),(jointC h 4 0 55 0 (by decide))⟩,⟨(jointC h 7 0 8 1 (by decide)),(jointC h 7 0 16 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 10939924496) (.fork (leaf 95667175669776) (leaf 98965710602256))) (.fork (.fork (leaf 100065222246416) (leaf 105562780467216)) (.fork (leaf 9664225296) (leaf 13087408144)))) (.fork (.fork (.fork (leaf 109960827043856) (leaf 112159850332176)) (.fork (leaf 113259361976336) (leaf 116557896908816))) (.fork (.fork (leaf 117657408552976) (leaf 131951059927056)) (.fork (leaf 138548129792016) (leaf 12080799796))))) :=
  ⟨⟨⟨(jointC h 7 0 16 1 (by decide)),⟨(jointC h 7 0 22 0 (by decide)),(jointC h 7 0 25 0 (by decide))⟩⟩,⟨⟨(jointC h 7 0 26 0 (by decide)),(jointC h 7 0 31 0 (by decide))⟩,⟨(jointC h 7 0 32 0 (by decide)),(jointC h 7 0 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(jointC h 7 0 35 0 (by decide)),(jointC h 7 0 37 0 (by decide))⟩,⟨(jointC h 7 0 38 0 (by decide)),(jointC h 7 0 41 0 (by decide))⟩⟩,⟨⟨(jointC h 7 0 42 0 (by decide)),(jointC h 7 0 55 0 (by decide))⟩,⟨(jointC h 7 0 61 0 (by decide)),(jointC h 8 1 25 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 12215017526) (.fork (leaf 12886106176) (leaf 13422977096))) (.fork (.fork (leaf 13691412556) (leaf 13825630286)) (.fork (leaf 14228283476) (leaf 14362501206)))) (.fork (.fork (leaf 16107331696) (.fork (leaf 16912638076) (leaf 11678277678))) (.fork (.fork (leaf 12080021539) (leaf 12885426211)) (.fork (leaf 12886237248) (leaf 13422362659))))) :=
  ⟨⟨⟨(jointC h 8 1 26 0 (by decide)),⟨(jointC h 8 1 31 0 (by decide)),(jointC h 8 1 35 0 (by decide))⟩⟩,⟨⟨(jointC h 8 1 37 0 (by decide)),(jointC h 8 1 38 0 (by decide))⟩,⟨(jointC h 8 1 41 0 (by decide)),(jointC h 8 1 42 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 8 1 55 0 (by decide)),⟨(jointC h 8 1 61 0 (by decide)),(jointC h 16 1 22 0 (by decide))⟩⟩,⟨⟨(jointC h 16 0 25 0 (by decide)),(jointC h 16 0 31 0 (by decide))⟩,⟨(jointC h 16 1 31 0 (by decide)),(jointC h 16 0 35 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 13690830883) (.fork (leaf 13691543628) (leaf 13825064995))) (.fork (.fork (leaf 14227767331) (leaf 14228414548)) (.fork (leaf 16107044899) (leaf 16107462768)))) (.fork (.fork (.fork (leaf 98967723868206) (leaf 100067235512366)) (.fork (leaf 105564793733166) (leaf 11677491246))) (.fork (.fork (leaf 109962840309806) (leaf 112161863598126)) (.fork (leaf 113261375242286) (leaf 116559910174766))))) :=
  ⟨⟨⟨(jointC h 16 0 37 0 (by decide)),⟨(jointC h 16 1 37 0 (by decide)),(jointC h 16 0 38 0 (by decide))⟩⟩,⟨⟨(jointC h 16 0 41 0 (by decide)),(jointC h 16 1 41 0 (by decide))⟩,⟨(jointC h 16 0 55 0 (by decide)),(jointC h 16 1 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(jointC h 22 0 25 0 (by decide)),(jointC h 22 0 26 0 (by decide))⟩,⟨(jointC h 22 0 31 0 (by decide)),(jointC h 22 0 32 0 (by decide))⟩⟩,⟨⟨(jointC h 22 0 35 0 (by decide)),(jointC h 22 0 37 0 (by decide))⟩,⟨(jointC h 22 0 38 0 (by decide)),(jointC h 22 0 41 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 131953073193006) (.fork (leaf 138550143057966) (leaf 105565196386356))) (.fork (.fork (leaf 12080144436) (leaf 109963242962996)) (.fork (leaf 112162266251316) (leaf 113261777895476)))) (.fork (.fork (.fork (leaf 131953475846196) (leaf 105565330604086)) (.fork (leaf 12214362166) (leaf 109963377180726))) (.fork (.fork (leaf 112162400469046) (leaf 113261912113206)) (.fork (leaf 131953610063926) (leaf 12885450816))))) :=
  ⟨⟨⟨(jointC h 22 0 55 0 (by decide)),⟨(jointC h 22 0 61 0 (by decide)),(jointC h 25 0 31 0 (by decide))⟩⟩,⟨⟨(jointC h 25 0 32 0 (by decide)),(jointC h 25 0 35 0 (by decide))⟩,⟨(jointC h 25 0 37 0 (by decide)),(jointC h 25 0 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(jointC h 25 0 55 0 (by decide)),(jointC h 26 0 31 0 (by decide))⟩,⟨(jointC h 26 0 32 0 (by decide)),(jointC h 26 0 35 0 (by decide))⟩⟩,⟨⟨(jointC h 26 0 37 0 (by decide)),(jointC h 26 0 38 0 (by decide))⟩,⟨(jointC h 26 0 55 0 (by decide)),(jointC h 31 0 32 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 109964048269376) (.fork (leaf 112163071557696) (leaf 113262583201856))) (.fork (.fork (leaf 116561118134336) (leaf 131954281152576)) (.fork (leaf 138551351017536) (leaf 13422362691)))) (.fork (.fork (.fork (leaf 13690830915) (leaf 13691805772)) (.fork (leaf 13825065027) (leaf 14227767363))) (.fork (.fork (leaf 14362001475) (leaf 16107044931)) (.fork (leaf 112163608428616) (leaf 113263120072776))))) :=
  ⟨⟨⟨(jointC h 31 0 35 0 (by decide)),⟨(jointC h 31 0 37 0 (by decide)),(jointC h 31 0 38 0 (by decide))⟩⟩,⟨⟨(jointC h 31 0 41 0 (by decide)),(jointC h 31 0 55 0 (by decide))⟩,⟨(jointC h 31 0 61 0 (by decide)),(jointC h 32 0 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(jointC h 32 0 37 0 (by decide)),(jointC h 32 1 37 0 (by decide))⟩,⟨(jointC h 32 0 38 0 (by decide)),(jointC h 32 0 41 0 (by decide))⟩⟩,⟨⟨(jointC h 32 0 42 0 (by decide)),(jointC h 32 0 55 0 (by decide))⟩,⟨(jointC h 35 0 37 0 (by decide)),(jointC h 35 0 38 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 116561655005256) (.fork (leaf 117661166649416) (leaf 131954818023496))) (.fork (.fork (leaf 138551887888456) (leaf 113263388508236)) (.fork (leaf 116561923440716) (leaf 117661435084876)))) (.fork (.fork (.fork (leaf 131955086458956) (leaf 138552156323916)) (.fork (leaf 116562057658446) (leaf 131955220676686))) (.fork (.fork (leaf 131955623329876) (leaf 131955757547606)) (.fork (leaf 138554572243056) (leaf 2433035))))) :=
  ⟨⟨⟨(jointC h 35 0 41 0 (by decide)),⟨(jointC h 35 0 42 0 (by decide)),(jointC h 35 0 55 0 (by decide))⟩⟩,⟨⟨(jointC h 35 0 61 0 (by decide)),(jointC h 37 0 38 0 (by decide))⟩,⟨(jointC h 37 0 41 0 (by decide)),(jointC h 37 0 42 0 (by decide))⟩⟩⟩,⟨⟨⟨(jointC h 37 0 55 0 (by decide)),(jointC h 37 0 61 0 (by decide))⟩,⟨(jointC h 38 0 41 0 (by decide)),(jointC h 38 0 55 0 (by decide))⟩⟩,⟨⟨(jointC h 41 0 55 0 (by decide)),(jointC h 42 0 55 0 (by decide))⟩,⟨(jointC h 55 0 61 0 (by decide)),(endpointC h 4 0 19 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 2433163) (.fork (leaf 2629643) (leaf 2629771))) (.fork (.fork (leaf 2891787) (leaf 3022859)) (.fork (leaf 3088395) (leaf 3285003)))) (.fork (.fork (.fork (leaf 3285131) (leaf 3580043)) (.fork (leaf 3743883) (leaf 3776523))) (.fork (.fork (leaf 3776651) (leaf 3793035)) (.fork (leaf 4071563) (leaf 19932512272))))) :=
  ⟨⟨⟨(endpointC h 4 1 19 0 (by decide)),⟨(endpointC h 4 0 31 0 (by decide)),(endpointC h 4 1 31 0 (by decide))⟩⟩,⟨⟨(endpointC h 4 0 47 0 (by decide)),(endpointC h 4 0 55 0 (by decide))⟩,⟨(endpointC h 4 0 59 0 (by decide)),(endpointC h 4 0 7 1 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 4 1 7 1 (by decide)),(endpointC h 4 1 25 1 (by decide))⟩,⟨(endpointC h 4 1 35 1 (by decide)),(endpointC h 4 0 37 1 (by decide))⟩⟩,⟨⟨(endpointC h 4 1 37 1 (by decide)),(endpointC h 4 1 38 1 (by decide))⟩,⟨(endpointC h 4 1 55 1 (by decide)),(endpointC h 7 0 19 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 20335165456) (.fork (leaf 20737818640) (leaf 21543125008))) (.fork (.fork (leaf 23690608656) (leaf 24764350480)) (.fork (leaf 25301221392) (leaf 25703874576)))) (.fork (.fork (.fork (leaf 27448705040) (leaf 29327753232)) (.fork (leaf 29461970960) (leaf 30669930512))) (.fork (.fork (leaf 30938365968) (leaf 31475236880)) (.fork (leaf 31609454608) (leaf 32548978704))))) :=
  ⟨⟨⟨(endpointC h 7 0 22 0 (by decide)),⟨(endpointC h 7 0 25 0 (by decide)),(endpointC h 7 0 31 0 (by decide))⟩⟩,⟨⟨(endpointC h 7 0 47 0 (by decide)),(endpointC h 7 0 55 0 (by decide))⟩,⟨(endpointC h 7 0 59 0 (by decide)),(endpointC h 7 0 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 7 0 11 1 (by decide)),(endpointC h 7 0 25 1 (by decide))⟩,⟨(endpointC h 7 0 26 1 (by decide)),(endpointC h 7 0 35 1 (by decide))⟩⟩,⟨⟨(endpointC h 7 0 37 1 (by decide)),(endpointC h 7 0 41 1 (by decide))⟩,⟨(endpointC h 7 0 42 1 (by decide)),(endpointC h 7 0 49 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 33354285072) (.fork (leaf 2433171) (leaf 2629779))) (.fork (.fork (leaf 3022995) (leaf 3088531)) (.fork (leaf 3285139) (leaf 3350675)))) (.fork (.fork (.fork (leaf 3580051) (leaf 3596435)) (.fork (leaf 3858579) (leaf 4071571))) (.fork (.fork (leaf 2433059) (leaf 2433187)) (.fork (leaf 2482339) (leaf 2531363))))) :=
  ⟨⟨⟨(endpointC h 7 0 55 1 (by decide)),⟨(endpointC h 8 1 19 0 (by decide)),(endpointC h 8 1 31 0 (by decide))⟩⟩,⟨⟨(endpointC h 8 1 55 0 (by decide)),(endpointC h 8 1 59 0 (by decide))⟩,⟨(endpointC h 8 1 7 1 (by decide)),(endpointC h 8 1 11 1 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 8 1 25 1 (by decide)),(endpointC h 8 1 26 1 (by decide))⟩,⟨(endpointC h 8 1 42 1 (by decide)),(endpointC h 8 1 55 1 (by decide))⟩⟩,⟨⟨(endpointC h 16 0 19 0 (by decide)),(endpointC h 16 1 19 0 (by decide))⟩,⟨(endpointC h 16 1 22 0 (by decide)),(endpointC h 16 0 25 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 2629667) (.fork (leaf 2629795) (leaf 2891811))) (.fork (.fork (leaf 3022883) (leaf 3023011)) (.fork (leaf 3088419) (leaf 3285027)))) (.fork (.fork (.fork (leaf 3285155) (leaf 3580067)) (.fork (leaf 3743907) (leaf 3776547))) (.fork (.fork (leaf 3776675) (leaf 4071587)) (.fork (leaf 19932758062) (leaf 21543370798))))) :=
  ⟨⟨⟨(endpointC h 16 0 31 0 (by decide)),⟨(endpointC h 16 1 31 0 (by decide)),(endpointC h 16 0 47 0 (by decide))⟩⟩,⟨⟨(endpointC h 16 0 55 0 (by decide)),(endpointC h 16 1 55 0 (by decide))⟩,⟨(endpointC h 16 0 59 0 (by decide)),(endpointC h 16 0 7 1 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 16 1 7 1 (by decide)),(endpointC h 16 1 25 1 (by decide))⟩,⟨(endpointC h 16 1 35 1 (by decide)),(endpointC h 16 0 37 1 (by decide))⟩⟩,⟨⟨(endpointC h 16 1 37 1 (by decide)),(endpointC h 16 1 55 1 (by decide))⟩,⟨(endpointC h 22 0 19 0 (by decide)),(endpointC h 22 0 31 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 24764596270) (.fork (leaf 25301467182) (leaf 26912079918))) (.fork (.fork (leaf 30938611758) (leaf 19932807220)) (.fork (leaf 20335460404) (leaf 21543419956)))) (.fork (.fork (.fork (leaf 24764645428) (leaf 26912129076)) (.fork (leaf 27448999988) (leaf 30938660916))) (.fork (.fork (leaf 19932823606) (leaf 21543436342)) (.fork (leaf 24764661814) (leaf 26912145462))))) :=
  ⟨⟨⟨(endpointC h 22 0 55 0 (by decide)),⟨(endpointC h 22 0 59 0 (by decide)),(endpointC h 22 0 7 1 (by decide))⟩⟩,⟨⟨(endpointC h 22 0 37 1 (by decide)),(endpointC h 25 0 19 0 (by decide))⟩,⟨(endpointC h 25 0 22 0 (by decide)),(endpointC h 25 0 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 25 0 55 0 (by decide)),(endpointC h 25 0 7 1 (by decide))⟩,⟨(endpointC h 25 0 11 1 (by decide)),(endpointC h 25 0 37 1 (by decide))⟩⟩,⟨⟨(endpointC h 26 0 19 0 (by decide)),(endpointC h 26 0 31 0 (by decide))⟩,⟨(endpointC h 26 0 55 0 (by decide)),(endpointC h 26 0 7 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 19932905536) (.fork (leaf 21543518272) (leaf 24764743744))) (.fork (.fork (leaf 25301614656) (leaf 26912227392)) (.fork (leaf 30938759232) (leaf 2433091)))) (.fork (.fork (.fork (leaf 2433219) (leaf 2482243)) (.fork (leaf 2629699) (leaf 2629827))) (.fork (.fork (leaf 2744387) (leaf 2793539)) (.fork (leaf 2809923) (leaf 2891843))))) :=
  ⟨⟨⟨(endpointC h 31 0 19 0 (by decide)),⟨(endpointC h 31 0 31 0 (by decide)),(endpointC h 31 0 55 0 (by decide))⟩⟩,⟨⟨(endpointC h 31 0 59 0 (by decide)),(endpointC h 31 0 7 1 (by decide))⟩,⟨(endpointC h 31 0 37 1 (by decide)),(endpointC h 32 0 19 0 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 32 1 19 0 (by decide)),(endpointC h 32 0 22 0 (by decide))⟩,⟨(endpointC h 32 0 31 0 (by decide)),(endpointC h 32 1 31 0 (by decide))⟩⟩,⟨⟨(endpointC h 32 0 38 0 (by decide)),(endpointC h 32 0 41 0 (by decide))⟩,⟨(endpointC h 32 0 42 0 (by decide)),(endpointC h 32 0 47 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 3022915) (.fork (leaf 3088451) (leaf 3285059))) (.fork (.fork (leaf 3285187) (leaf 3579971)) (.fork (leaf 3580099) (leaf 3743811)))) (.fork (.fork (.fork (leaf 3743939) (leaf 3776579)) (.fork (leaf 3776707) (leaf 3793091))) (.fork (.fork (leaf 4071619) (leaf 19932971080)) (.fork (leaf 21543583816) (leaf 24764809288))))) :=
  ⟨⟨⟨(endpointC h 32 0 55 0 (by decide)),⟨(endpointC h 32 0 59 0 (by decide)),(endpointC h 32 0 7 1 (by decide))⟩⟩,⟨⟨(endpointC h 32 1 7 1 (by decide)),(endpointC h 32 0 25 1 (by decide))⟩,⟨(endpointC h 32 1 25 1 (by decide)),(endpointC h 32 0 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 32 1 35 1 (by decide)),(endpointC h 32 0 37 1 (by decide))⟩,⟨(endpointC h 32 1 37 1 (by decide)),(endpointC h 32 1 38 1 (by decide))⟩⟩,⟨⟨(endpointC h 32 1 55 1 (by decide)),(endpointC h 35 0 19 0 (by decide))⟩,⟨(endpointC h 35 0 31 0 (by decide)),(endpointC h 35 0 55 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 25301680200) (.fork (leaf 26912292936) (leaf 27449163848))) (.fork (.fork (leaf 29462429768) (leaf 30938824776)) (.fork (leaf 19127697484) (leaf 19933003852)))) (.fork (.fork (.fork (leaf 20335657036) (leaf 20738310220)) (.fork (leaf 20872527948) (leaf 21543616588))) (.fork (.fork (leaf 24764842060) (leaf 25301712972)) (.fork (leaf 25704366156) (leaf 26107019340))))) :=
  ⟨⟨⟨(endpointC h 35 0 59 0 (by decide)),⟨(endpointC h 35 0 7 1 (by decide)),(endpointC h 35 0 11 1 (by decide))⟩⟩,⟨⟨(endpointC h 35 0 26 1 (by decide)),(endpointC h 35 0 37 1 (by decide))⟩,⟨(endpointC h 37 0 13 0 (by decide)),(endpointC h 37 0 19 0 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 37 0 22 0 (by decide)),(endpointC h 37 0 25 0 (by decide))⟩,⟨(endpointC h 37 0 26 0 (by decide)),(endpointC h 37 0 31 0 (by decide))⟩⟩,⟨⟨(endpointC h 37 0 55 0 (by decide)),(endpointC h 37 0 59 0 (by decide))⟩,⟨(endpointC h 37 0 62 0 (by decide)),(endpointC h 37 0 1 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 26912325708) (.fork (leaf 27449196620) (leaf 28925591628))) (.fork (.fork (leaf 29328244812) (leaf 29462462540)) (.fork (leaf 30670422092) (leaf 33354776652)))) (.fork (.fork (.fork (leaf 19933020238) (leaf 20335673422)) (.fork (leaf 21543632974) (leaf 24764858446))) (.fork (.fork (leaf 25301729358) (leaf 26912342094)) (.fork (leaf 28925608014) (leaf 29328261198))))) :=
  ⟨⟨⟨(endpointC h 37 0 7 1 (by decide)),⟨(endpointC h 37 0 11 1 (by decide)),(endpointC h 37 0 22 1 (by decide))⟩⟩,⟨⟨(endpointC h 37 0 25 1 (by decide)),(endpointC h 37 0 26 1 (by decide))⟩,⟨(endpointC h 37 0 35 1 (by decide)),(endpointC h 37 0 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 38 0 19 0 (by decide)),(endpointC h 38 0 22 0 (by decide))⟩,⟨(endpointC h 38 0 31 0 (by decide)),(endpointC h 38 0 55 0 (by decide))⟩⟩,⟨⟨(endpointC h 38 0 59 0 (by decide)),(endpointC h 38 0 7 1 (by decide))⟩,⟨(endpointC h 38 0 22 1 (by decide)),(endpointC h 38 0 25 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 30938873934) (.fork (leaf 33354793038) (leaf 19933069396))) (.fork (.fork (leaf 20335722580) (leaf 21543682132)) (.fork (leaf 24764907604) (leaf 25301778516)))) (.fork (.fork (.fork (leaf 25704431700) (leaf 26912391252)) (.fork (leaf 29462528084) (leaf 30938923092))) (.fork (.fork (leaf 19933085782) (leaf 21543698518)) (.fork (leaf 26912407638) (leaf 19933298800))))) :=
  ⟨⟨⟨(endpointC h 38 0 37 1 (by decide)),⟨(endpointC h 38 0 55 1 (by decide)),(endpointC h 41 0 19 0 (by decide))⟩⟩,⟨⟨(endpointC h 41 0 22 0 (by decide)),(endpointC h 41 0 31 0 (by decide))⟩,⟨(endpointC h 41 0 55 0 (by decide)),(endpointC h 41 0 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 41 0 62 0 (by decide)),(endpointC h 41 0 7 1 (by decide))⟩,⟨(endpointC h 41 0 26 1 (by decide)),(endpointC h 41 0 37 1 (by decide))⟩⟩,⟨⟨(endpointC h 42 0 19 0 (by decide)),(endpointC h 42 0 31 0 (by decide))⟩,⟨(endpointC h 42 0 7 1 (by decide)),(endpointC h 55 0 19 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 20335951984) (.fork (leaf 20738605168) (leaf 21543911536))) (.fork (.fork (leaf 23691395184) (leaf 25302007920)) (.fork (leaf 25704661104) (leaf 26107314288)))) (.fork (.fork (.fork (leaf 26912620656) (leaf 27449491568)) (.fork (leaf 27717927024) (leaf 29462757488))) (.fork (.fork (leaf 30939152496) (leaf 21544009852)) (.fork (leaf 26912718972) (leaf 27449589884))))) :=
  ⟨⟨⟨(endpointC h 55 0 22 0 (by decide)),⟨(endpointC h 55 0 25 0 (by decide)),(endpointC h 55 0 31 0 (by decide))⟩⟩,⟨⟨(endpointC h 55 0 47 0 (by decide)),(endpointC h 55 0 59 0 (by decide))⟩,⟨(endpointC h 55 0 62 0 (by decide)),(endpointC h 55 0 1 1 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 55 0 7 1 (by decide)),(endpointC h 55 0 11 1 (by decide))⟩,⟨(endpointC h 55 0 13 1 (by decide)),(endpointC h 55 0 26 1 (by decide))⟩⟩,⟨⟨(endpointC h 55 0 37 1 (by decide)),(endpointC h 61 0 31 0 (by decide))⟩,⟨(endpointC h 61 0 7 1 (by decide)),(endpointC h 61 0 11 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

def s0 : Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 72018481422339) (.fork (leaf 72022507954179) (leaf 638797008801739530532833755139))) (.fork (.fork (leaf 4210947) (leaf 4243715)) (.fork (leaf 4268551) (leaf 4276483)))) (.fork (.fork (leaf 4309251) (.fork (leaf 4342019) (leaf 4366867))) (.fork (.fork (leaf 11545476112387) (leaf 37933755179011)) (.fork (leaf 643768717489364360317315907589) (leaf 4227333))))) (.fork (.fork (.fork (leaf 8246941245443) (.fork (leaf 21441080778755) (leaf 39033266823171))) (.fork (.fork (leaf 21441483431939) (leaf 39034206347267)) (.fork (leaf 39035280089091) (leaf 22541666164743)))) (.fork (.fork (.fork (leaf 22541666164741) (leaf 653673446876986924340606976004)) (.fork (leaf 4227337) (leaf 4342025))) (.fork (.fork (leaf 14844279480323) (leaf 14844413698051)) (.fork (leaf 41233498071043) (leaf 663578176264681548157429039108)))))) (.fork (.fork (.fork (.fork (leaf 4342029) (.fork (leaf 668530540958528860065840054278) (leaf 668530539777937239348428750854))) (.fork (.fork (leaf 61028197326863) (leaf 4210959)) (.fork (leaf 4260111) (leaf 46730922074117)))) (.fork (.fork (.fork (leaf 46732801155093) (leaf 46732801122309)) (.fork (leaf 683387635040034771392100712452) (leaf 64327134912533))) (.fork (.fork (leaf 4325653) (leaf 688339998553290462583100424198)) (.fork (leaf 4210967) (leaf 48930482233353))))) (.fork (.fork (.fork (leaf 84114854322185) (.fork (leaf 84118612484121) (leaf 84118612418569))) (.fork (.fork (leaf 698225385127853240133640929290) (leaf 4210971)) (.fork (leaf 4243739) (leaf 4292891)))) (.fork (.fork (.fork (leaf 4325659) (leaf 4342043)) (.fork (leaf 18143888236565) (leaf 51129505521691))) (.fork (.fork (leaf 703197093815532109814848192524) (leaf 18144022454287)) (.fork (leaf 34636831121435) (leaf 34636696870935))))))) (.fork (.fork (.fork (.fork (.fork (leaf 53330676293663) (.fork (leaf 35736342732825) (leaf 53330676293661))) (.fork (.fork (leaf 53330676293657) (leaf 70925010083873)) (.fork (leaf 54428308889603) (leaf 54428443107331)))) (.fork (.fork (.fork (leaf 54429248413699) (leaf 29140078370853)) (.fork (leaf 24741763391493) (leaf 55528357437477))) (.fork (.fork (leaf 29140078338053) (leaf 30239724216359)) (.fork (leaf 25841275035655) (leaf 56628003282983))))) (.fork (.fork (.fork (leaf 30239321546759) (.fork (leaf 56628540153895) (leaf 727958917284696619459446849542))) (.fork (.fork (leaf 31339772715047) (leaf 4210983)) (.fork (leaf 4260135) (leaf 4358439)))) (.fork (.fork (.fork (leaf 57728185999399) (leaf 57727112241161)) (.fork (leaf 732911281978543932467369508872) (leaf 732911281978543932467369525256))) (.fork (.fork (leaf 732911281978543928618877485064) (leaf 732911281978507899821858521096)) (.fork (leaf 732911281978543932467369525284) (leaf 732911280207620468745741565960)))))) (.fork (.fork (.fork (.fork (leaf 66527500378153) (.fork (leaf 4227369) (leaf 4276521))) (.fork (.fork (leaf 4309289) (leaf 4358441)) (.fork (leaf 4374825) (leaf 32438747504683)))) (.fork (.fork (.fork (leaf 58827026571307) (leaf 95111044505643)) (.fork (leaf 95110776053797) (leaf 95111849812011))) (.fork (.fork (leaf 95115071037483) (leaf 95111044505637)) (.fork (leaf 95111849844781) (leaf 95115071070253))))) (.fork (.fork (.fork (leaf 95111849812005) (.fork (leaf 95115071037477) (leaf 95111849811981))) (.fork (.fork (leaf 95115071168557) (leaf 742796666782183246296282071052)) (.fork (leaf 4227373) (leaf 25841409253391)))) (.fork (.fork (.fork (leaf 61027123585067) (leaf 61027123585063)) (.fork (leaf 96214716899367) (leaf 747768376060085867642511212558))) (.fork (.fork (leaf 747768376060085868192602570766) (leaf 747768376060085868192602603534)) (.fork (leaf 747768376060022817247728025614) (leaf 747768376060085868192602603558)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 747768374289135386171611070478) (.fork (leaf 69826437963823) (leaf 4210991))) (.fork (.fork (leaf 4374831) (leaf 26941189365801)) (.fork (leaf 35737416622125) (leaf 62125695688749)))) (.fork (.fork (leaf 35737416605737) (.fork (leaf 62125695672361) (leaf 62126769446957))) (.fork (.fork (leaf 757673105447744466510940487698) (leaf 4276531)) (.fork (leaf 762625470141591779518863147028) (leaf 762625470141591779518863261732))))) (.fork (.fork (.fork (leaf 762625468075538427215415115796) (.fork (leaf 66528305684533) (leaf 4243765))) (.fork (.fork (leaf 65425170161703) (leaf 767577834835439091427274276886)) (.fork (leaf 66528439902263) (leaf 35737953558581)))) (.fork (.fork (.fork (leaf 35737953558569) (leaf 66524816023607)) (.fork (leaf 31339772715033) (leaf 66524279136297))) (.fork (.fork (leaf 35737953542185) (leaf 35737953542169)) (.fork (leaf 66524816023605) (leaf 31339638497305)))))) (.fork (.fork (.fork (.fork (leaf 66524279119913) (.fork (leaf 66524279119897) (leaf 35737953443865))) (.fork (.fork (leaf 66524816023593) (leaf 66524816023577)) (.fork (leaf 66524279021593) (leaf 70926620696633)))) (.fork (.fork (.fork (leaf 67624193450011) (leaf 35738222026797)) (.fork (leaf 35738221977645) (leaf 35738221912093))) (.fork (.fork (leaf 35738356244535) (leaf 35738356244527)) (.fork (leaf 69823350956091) (leaf 35738356211759))))) (.fork (.fork (.fork (leaf 69823350956087) (.fork (leaf 35738356146207) (leaf 69823350956079))) (.fork (.fork (leaf 69823350956063) (leaf 69823216672815)) (.fork (leaf 70927023349823) (leaf 35738356260921)))) (.fork (.fork (.fork (leaf 35738356260897) (leaf 35738356228129)) (.fork (leaf 35738222010401) (leaf 792339658304644127970357018656))) (.fork (.fork (leaf 792339658304644129069868646432) (leaf 792339658304644129070137081888)) (.fork (leaf 792339658304644129070137147424) (leaf 792339658304644129070137147440))))))) (.fork (.fork (.fork (.fork (.fork (leaf 792339655980340863884071403552) (.fork (leaf 4227393) (leaf 4292929))) (.fork (.fork (leaf 4325697) (leaf 4358465)) (.fork (leaf 4374849) (leaf 4399639)))) (.fork (.fork (.fork (leaf 54430456635395) (leaf 54430590853123)) (.fork (leaf 54430859288579) (leaf 54431396159491))) (.fork (.fork (leaf 807196751205662003570263212038) (leaf 807196751205625974773244248070)) (.fork (leaf 4211015) (leaf 817101480593356629586108497930))))) (.fork (.fork (.fork (leaf 4211019) (.fork (leaf 827006209981051255051862458382) (leaf 827006209981051255601953816590))) (.fork (.fork (leaf 827006209980988204657079271438) (leaf 827006209981051255601953849414)) (.fork (leaf 53332689952847) (leaf 62129856716879)))) (.fork (.fork (.fork (leaf 4211023) (leaf 62128917192783)) (.fork (leaf 831958574674831012416107118608) (leaf 70926084087889))) (.fork (.fork (leaf 4342097) (leaf 50033618231379)) (.fork (leaf 836910939368709852820780105746) (leaf 4211027)))))) (.fork (.fork (.fork (.fork (leaf 64327672045651) (.fork (leaf 841863304062557166928214392852) (leaf 841863303177095435342177665044))) (.fork (.fork (leaf 841863304062557166928214507588) (leaf 53332555800661)) (.fork (leaf 66528305946709) (leaf 4342101)))) (.fork (.fork (.fork (leaf 846815668756404478836625522710) (leaf 846815668756404478836625522758)) (.fork (leaf 66528440164439) (leaf 4211031))) (.fork (.fork (leaf 66526426882133) (leaf 66526963769431)) (.fork (leaf 66526426882073) (leaf 66526963769429))))) (.fork (.fork (.fork (leaf 66526426865689) (.fork (leaf 66526963769369) (leaf 52233044189211))) (.fork (.fork (leaf 67626206978075) (leaf 52232909840411)) (.fork (leaf 50033349713947) (leaf 67626072694811)))) (.fork (.fork (.fork (leaf 53332555817045) (leaf 53332555767837)) (.fork (leaf 53332690034767) (leaf 69825498701915))) (.fork (.fork (leaf 69825498701911) (leaf 69825498701903)) (.fork (leaf 53332689936415) (leaf 69825498701855))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 52232909938767) (.fork (leaf 69825364418639) (leaf 53332690018337))) (.fork (.fork (leaf 53332555735073) (leaf 53332287299617)) (.fork (leaf 871577492225609515379708264480) (leaf 871577492225609516479219892256)))) (.fork (.fork (leaf 871577492225609516479488327712) (.fork (leaf 871577492225609516479488393248) (leaf 871577492225609516479488393296))) (.fork (.fork (leaf 4227425) (leaf 4342113)) (.fork (leaf 4366867) (leaf 876496006111077417330701516834))))) (.fork (.fork (.fork (leaf 4211043) (.fork (leaf 4243811) (leaf 4276579))) (.fork (.fork (leaf 4358499) (leaf 4391267)) (.fork (leaf 881482221023039860632889884708) (leaf 4309349)))) (.fork (.fork (.fork (leaf 61029808365607) (leaf 65427854876711)) (.fork (leaf 56631493189671) (leaf 66528037642343))) (.fork (.fork (leaf 62129454243881) (leaf 66527500754985)) (.fork (leaf 62129454227497) (leaf 66527500738601)))))) (.fork (.fork (.fork (.fork (leaf 66528037642281) (.fork (leaf 67627415068771) (leaf 62129722712109))) (.fork (.fork (leaf 62129722662957) (leaf 901291679798411096616602468428)) (.fork (leaf 4227437) (leaf 69826572574827)))) (.fork (.fork (.fork (leaf 62129856929839) (leaf 69826572574823)) (.fork (leaf 62129856897071) (leaf 69826572574799))) (.fork (.fork (leaf 69826572574767) (leaf 62129856700463)) (.fork (leaf 69826438324303) (leaf 69826438324271))))) (.fork (.fork (.fork (leaf 61030076637231) (.fork (leaf 61029808201775) (leaf 69826438094895))) (.fork (.fork (leaf 70927023743087) (leaf 70926084202601)) (.fork (leaf 62129856913489) (leaf 911196409186092209084383756336)))) (.fork (.fork (.fork (leaf 911196409186092210183895384112) (leaf 911196409186092210184163819568)) (.fork (leaf 911196408632676376074215096368) (leaf 911196409186092210184164016176))) (.fork (.fork (leaf 911196409186092210184164016208) (leaf 4227441)) (.fork (leaf 4292977) (leaf 4309361))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4334095) (.fork (leaf 4358513) (leaf 4391281))) (.fork (.fork (leaf 65428794531939) (leaf 65428660183091)) (.fork (leaf 67627683438675) (leaf 66528306159701)))) (.fork (.fork (.fork (leaf 66528306159669) (leaf 66528306045013)) (.fork (leaf 66528306044981) (leaf 66528305913909))) (.fork (.fork (leaf 69827109511283) (leaf 69827109511271)) (.fork (leaf 69827109511255) (leaf 69827109511223))))) (.fork (.fork (.fork (leaf 66528440279127) (.fork (leaf 66528440279095) (leaf 66528440148023))) (.fork (.fork (leaf 66528440295513) (leaf 66528306077785)) (.fork (leaf 931005867666333555936184696888) (leaf 931005867666333557035696324664)))) (.fork (.fork (.fork (leaf 931005867666333557036501631032) (leaf 931005867666333557036501762104)) (.fork (leaf 931005867666333557036501762136) (leaf 4227449))) (.fork (.fork (leaf 4260217) (leaf 4276601)) (.fork (leaf 4301323) (leaf 4325753)))))) (.fork (.fork (.fork (.fork (leaf 4358521) (.fork (leaf 4391289) (leaf 69827243696219))) (.fork (.fork (leaf 137997233119347) (leaf 69827243630683)) (.fork (leaf 137997233119339) (leaf 137997233119323)))) (.fork (.fork (.fork (leaf 137997233119291) (leaf 4268551)) (.fork (leaf 69827243729007) (leaf 69827243728959))) (.fork (.fork (leaf 69826975227999) (leaf 69826975227967)) (.fork (leaf 945862961526514563876414799934) (leaf 4211071))))) (.fork (.fork (.fork (leaf 4235779) (.fork (leaf 4260223) (leaf 4358527))) (.fork (.fork (leaf 70927023808625) (leaf 70927023808609)) (.fork (leaf 70927023808577) (leaf 70927023743073)))) (.fork (.fork (.fork (leaf 70927023743041) (leaf 70927023611969)) (.fork (leaf 70926621089889) (leaf 70926621089857))) (.fork (.fork (leaf 70926620958785) (leaf 70926084087873)) (.fork (leaf 74225961426947) (leaf 107211310260227)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 955748349207967563039883952259) (.fork (leaf 4407683) (leaf 4432411))) (.fork (.fork (leaf 4440451) (leaf 4473219)) (.fork (leaf 4505987) (leaf 4538755)))) (.fork (.fork (.fork (leaf 4571523) (leaf 960700713901814876047806603268)) (.fork (leaf 4473221) (leaf 4571525))) (.fork (.fork (leaf 83022725570691) (leaf 109411541508227)) (.fork (leaf 965653078595662189055595044870) (leaf 4407687))))) (.fork (.fork (.fork (leaf 4473223) (.fork (leaf 84122371432583) (leaf 110510650499207))) (.fork (.fork (leaf 110511187370119) (leaf 84122371432581)) (.fork (leaf 110510650499205) (leaf 110511187370117)))) (.fork (.fork (.fork (leaf 110511187435657) (leaf 119310501748873)) (.fork (leaf 85221748859011) (leaf 94018647187587))) (.fork (.fork (leaf 111610833232003) (leaf 95117487743109)) (.fork (leaf 95118293082253) (leaf 112711552868493)))))) (.fork (.fork (.fork (.fork (leaf 112711552835717) (.fork (leaf 112711552966797) (leaf 96216999387271))) (.fork (.fork (leaf 113809185431687) (leaf 96217938927759)) (.fork (leaf 113810124972175) (leaf 113811198713999)))) (.fork (.fork (.fork (leaf 113811198697607) (leaf 985462537371051437238592258062)) (.fork (leaf 114912857825423) (leaf 4456847))) (.fork (.fork (leaf 114908697059469) (leaf 990414902064898750246514917392)) (.fork (leaf 990414902064898750246649135120) (leaf 990414902064898750246649167888))))) (.fork (.fork (.fork (leaf 990414902064831194602836918288) (.fork (leaf 990414901474535384244131266576) (leaf 990405230067978467210733617168))) (.fork (.fork (leaf 990414902064898750246649168008) (leaf 4424081)) (.fork (leaf 4456849) (leaf 4489617)))) (.fork (.fork (.fork (leaf 4506001) (leaf 4538769)) (.fork (leaf 4571537) (leaf 85222151577731))) (.fork (.fork (leaf 85222285795459) (leaf 98416693764227)) (.fork (leaf 116008879808643) (leaf 99516339658901))))))) (.fork (.fork (.fork (.fork (.fork (leaf 117108525703317) (.fork (leaf 99516071190661) (leaf 117108257235077))) (.fork (.fork (leaf 117110136316053) (leaf 1000319631452557347465475424276)) (.fork (leaf 101716973527189) (leaf 4522389)))) (.fork (.fork (.fork (leaf 100615985504407) (leaf 100615582834823)) (.fork (leaf 118207768879239) (leaf 118209782161559))) (.fork (.fork (leaf 101717107744919) (leaf 84122774184073)) (.fork (leaf 119307280507029) (leaf 1010224360840251973481186525208))))) (.fork (.fork (.fork (leaf 1010224360840251973481320742936) (.fork (leaf 1010224360840220446634527490072) (leaf 1010224360840251973481320841240))) (.fork (.fork (leaf 1010224359954776731096469012504) (leaf 1010214688548219814063071363096)) (.fork (leaf 4456857) (leaf 4473241)))) (.fork (.fork (.fork (leaf 4522393) (leaf 1015176725534081272640691126410)) (.fork (leaf 4489627) (leaf 1020129090227928585098253926428))) (.fork (.fork (leaf 4489629) (leaf 87421577519247)) (.fork (leaf 124806046703747) (leaf 99517413499013)))))) (.fork (.fork (.fork (.fork (leaf 125906229502117) (.fork (leaf 96218610196615) (leaf 100616656707719))) (.fork (.fork (leaf 100617059360903) (leaf 127005875364007)) (.fork (leaf 105015642808487) (leaf 128104447402149)))) (.fork (.fork (.fork (leaf 128105521160359) (leaf 129204361732267)) (.fork (leaf 1054795642494563965795006758954) (leaf 4407723))) (.fork (.fork (leaf 97318390292525) (leaf 95119232770093)) (.fork (leaf 95119232573485) (leaf 97318390243373))))) (.fork (.fork (.fork (leaf 103915728511021) (.fork (leaf 97318390046765) (leaf 130304007577645))) (.fork (.fork (leaf 103915460010029) (leaf 95118829920301)) (.fork (leaf 130303739076653) (leaf 103915459813421)))) (.fork (.fork (.fork (leaf 130304812884013) (leaf 130303738880045)) (.fork (leaf 1059748007188411278803332268172) (leaf 4440493))) (.fork (.fork (leaf 131403384938639) (leaf 131404458745903)) (.fork (leaf 131403384741935) (leaf 1064700371882245078263190896686)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1064700371882249584611597336622) (.fork (leaf 1064700371882249584611865772078) (leaf 1064700371365736244199323451438))) (.fork (.fork (leaf 1064700371882249584611865968686) (leaf 4407727)) (.fork (leaf 97318524526737) (leaf 132503030849709)))) (.fork (.fork (leaf 97318390276241) (.fork (leaf 132503030833297) (leaf 102816619602099))) (.fork (.fork (leaf 133602945179827) (leaf 102816485367859)) (.fork (leaf 133602945163315) (leaf 101717107974323))))) (.fork (.fork (.fork (leaf 99517816152213) (.fork (leaf 99517816021045) (leaf 1079557465668652625654730358836))) (.fork (.fork (leaf 1079557465668639113206580805684) (leaf 1079557465521065160616904392756)) (.fork (leaf 1079557465668652625655669882932) (leaf 1079557465668652625655670014004)))) (.fork (.fork (.fork (leaf 1079540540559590555808458506292) (leaf 4424117)) (.fork (leaf 4440501) (leaf 4473269))) (.fork (.fork (leaf 100617327665207) (leaf 1084509830362486425114991837238)) (.fork (leaf 1084509830362490931463398277174) (leaf 1084509830362490931464203583542)))))) (.fork (.fork (.fork (.fork (leaf 1084509830362490931464203714614) (.fork (leaf 1084492905179650891422031331382) (leaf 101717107974297))) (.fork (.fork (leaf 101717107875993) (leaf 101716973658265)) (.fork (leaf 136901614280857) (leaf 102816351084699)))) (.fork (.fork (.fork (leaf 103915996946589) (leaf 139100905971885)) (.fork (leaf 1104319288916514748262704726078) (leaf 4489663))) (.fork (.fork (leaf 4596271) (leaf 124807791796355)) (.fork (leaf 124807926014083) (leaf 124808194449539))))) (.fork (.fork (.fork (leaf 117111747322053) (.fork (leaf 125907840344261) (leaf 112713432342661))) (.fork (.fork (leaf 125908377215173) (leaf 117111478853765)) (.fork (leaf 114912724066501) (leaf 119311307448517)))) (.fork (.fork (.fork (leaf 121510330736837) (leaf 118211393167559)) (.fork (leaf 113812943986823) (leaf 118210990497927))) (.fork (.fork (leaf 1124119076801887445271303995462) (leaf 4587975)) (.fork (leaf 1129071441495734758279226654792) (leaf 1129071441495734758279360872520))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1129071441495703231432567619656) (.fork (leaf 1129071441200555326253214793800) (leaf 1129066605497276867736515969096))) (.fork (.fork (leaf 1129071441495734758279361364040) (leaf 132506789224649)) (.fork (leaf 4424137) (leaf 4473289)))) (.fork (.fork (.fork (leaf 4587977) (leaf 120410416455883)) (.fork (leaf 129206509478091) (leaf 1134023806189564056888371396682))) (.fork (.fork (leaf 4407755) (leaf 4489675)) (.fork (leaf 4538827) (leaf 1138976170883411369896294056012))))) (.fork (.fork (.fork (leaf 1138976170883411369896696709196) (.fork (leaf 1138976170440675999679115264076) (leaf 1138971334737397541162416439372))) (.fork (.fork (leaf 1138976170883411369896697167948) (leaf 4424141)) (.fork (leaf 4489677) (leaf 4587981)))) (.fork (.fork (.fork (leaf 113813078204559) (leaf 131405532717199)) (.fork (leaf 1143928535577249675704961974350) (leaf 1143928535577249675705230409806))) (.fork (.fork (leaf 1143928535060736335292688089166) (leaf 1143928535577249675705230868558)) (.fork (leaf 4407759) (leaf 114912858317001)))))) (.fork (.fork (.fork (.fork (leaf 132505178595533) (.fork (leaf 114912858316945) (leaf 132505178595529))) (.fork (.fork (leaf 114912858284177) (leaf 132505178579145)) (.fork (leaf 114912724066449) (leaf 132505178579089)))) (.fork (.fork (.fork (leaf 132505178546321) (leaf 133605092925651)) (.fork (leaf 1158785629363652716748094996564) (leaf 1158785629363652716749034913876))) (.fork (.fork (leaf 1163737993836125587323841855574) (leaf 1163737994057491022557568221270)) (.fork (leaf 119311441764553) (leaf 119311441764505))))) (.fork (.fork (.fork (leaf 119311441666201) (.fork (leaf 136903762043033) (leaf 119311307448473))) (.fork (.fork (leaf 136903761928345) (leaf 121510733373595)) (.fork (leaf 122610245001371) (leaf 120410684874907)))) (.fork (.fork (.fork (leaf 138003407790235) (leaf 139103053766861)) (.fork (leaf 139103053717709) (leaf 139103053652125))) (.fork (.fork (leaf 4563499) (leaf 129207986053219)) (.fork (leaf 1193447346517305449837751713954) (leaf 4407779)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4440547) (.fork (leaf 4506083) (leaf 4555235))) (.fork (.fork (leaf 4588003) (leaf 1198399711211152762293703704676)) (.fork (leaf 4440549) (leaf 4555237)))) (.fork (.fork (.fork (leaf 4588005) (leaf 131407277777123)) (.fork (leaf 128108608643239) (leaf 131407143526599))) (.fork (.fork (leaf 132506789404873) (leaf 132506789388489)) (.fork (leaf 1208304440598833875863278518376) (leaf 4473321))))) (.fork (.fork (.fork (leaf 4588009) (.fork (leaf 138004750229731) (leaf 131407411962027))) (.fork (.fork (leaf 138004481728715) (leaf 130307900154029)) (.fork (leaf 139104396091565) (leaf 132507057627309)))) (.fork (.fork (.fork (leaf 139104127393965) (leaf 132507192090799)) (.fork (leaf 132507192058031) (leaf 132507191861423))) (.fork (.fork (leaf 1223161534459014884902752075886) (leaf 4588015)) (.fork (leaf 141303419363561) (leaf 1228113899115946189564484649072)))))) (.fork (.fork (.fork (.fork (leaf 1228109365533442170262822191216) (.fork (leaf 4424177) (leaf 4489713))) (.fork (.fork (leaf 4530727) (leaf 4555249)) (.fork (leaf 139104664576213) (leaf 139104933028021)))) (.fork (.fork (.fork (leaf 139104664461525) (leaf 139104664330421)) (.fork (leaf 135805995245751) (leaf 1242968575382764907675556429942))) (.fork (.fork (leaf 4456951) (leaf 4522487)) (.fork (leaf 4588023) (leaf 4497955))))) (.fork (.fork (.fork (leaf 139105067229403) (.fork (leaf 139105067229371) (leaf 139105067229307))) (.fork (.fork (leaf 139105067032699) (leaf 139105066770555)) (.fork (leaf 141304224768221) (leaf 4465183)))) (.fork (.fork (.fork (leaf 4432411) (leaf 1267728283084220674326203465856)) (.fork (leaf 4424193) (leaf 1089541))) (.fork (.fork (leaf 1105927) (leaf 1122313)) (.fork (leaf 1155085) (leaf 1171471))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1220629) (.fork (leaf 1237015) (leaf 1286173))) (.fork (.fork (leaf 1368103) (leaf 1384489)) (.fork (leaf 1400875) (leaf 1450033)))) (.fork (.fork (.fork (leaf 1515577) (leaf 1548349)) (.fork (leaf 1564735) (leaf 1613893))) (.fork (.fork (leaf 1630279) (leaf 1663051)) (.fork (leaf 1695823) (leaf 1712209))))) (.fork (.fork (.fork (leaf 1728595) (.fork (leaf 1777753) (leaf 1810525))) (.fork (.fork (leaf 1826911) (leaf 1876069)) (.fork (leaf 1892455) (leaf 1908841)))) (.fork (.fork (.fork (leaf 1941613) (leaf 1957999)) (.fork (leaf 1974385) (leaf 2007157))) (.fork (.fork (leaf 2023543) (leaf 2039929)) (.fork (leaf 2105473) (leaf 137998977949721)))))) (.fork (.fork (.fork (.fork (leaf 138000722780211) (.fork (leaf 100617461096501) (leaf 117110135758901))) (.fork (.fork (leaf 138000991215671) (leaf 9663807499)) (.fork (leaf 9664815120) (leaf 11677319179)))) (.fork (.fork (.fork (leaf 12885426187) (leaf 13422362635)) (.fork (leaf 13690830859) (leaf 13691347020))) (.fork (.fork (leaf 13825064971) (leaf 16107044875)) (.fork (leaf 9866182672) (leaf 9663963152))))) (.fork (.fork (.fork (leaf 10939924496) (.fork (leaf 95667175669776) (leaf 98965710602256))) (.fork (.fork (leaf 100065222246416) (leaf 105562780467216)) (.fork (leaf 9664225296) (leaf 13087408144)))) (.fork (.fork (.fork (leaf 109960827043856) (leaf 112159850332176)) (.fork (leaf 113259361976336) (leaf 116557896908816))) (.fork (.fork (leaf 117657408552976) (leaf 131951059927056)) (.fork (leaf 138548129792016) (leaf 12080799796))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 12215017526) (.fork (leaf 12886106176) (leaf 13422977096))) (.fork (.fork (leaf 13691412556) (leaf 13825630286)) (.fork (leaf 14228283476) (leaf 14362501206)))) (.fork (.fork (leaf 16107331696) (.fork (leaf 16912638076) (leaf 11678277678))) (.fork (.fork (leaf 12080021539) (leaf 12885426211)) (.fork (leaf 12886237248) (leaf 13422362659))))) (.fork (.fork (.fork (leaf 13690830883) (.fork (leaf 13691543628) (leaf 13825064995))) (.fork (.fork (leaf 14227767331) (leaf 14228414548)) (.fork (leaf 16107044899) (leaf 16107462768)))) (.fork (.fork (.fork (leaf 98967723868206) (leaf 100067235512366)) (.fork (leaf 105564793733166) (leaf 11677491246))) (.fork (.fork (leaf 109962840309806) (leaf 112161863598126)) (.fork (leaf 113261375242286) (leaf 116559910174766)))))) (.fork (.fork (.fork (.fork (leaf 131953073193006) (.fork (leaf 138550143057966) (leaf 105565196386356))) (.fork (.fork (leaf 12080144436) (leaf 109963242962996)) (.fork (leaf 112162266251316) (leaf 113261777895476)))) (.fork (.fork (.fork (leaf 131953475846196) (leaf 105565330604086)) (.fork (leaf 12214362166) (leaf 109963377180726))) (.fork (.fork (leaf 112162400469046) (leaf 113261912113206)) (.fork (leaf 131953610063926) (leaf 12885450816))))) (.fork (.fork (.fork (leaf 109964048269376) (.fork (leaf 112163071557696) (leaf 113262583201856))) (.fork (.fork (leaf 116561118134336) (leaf 131954281152576)) (.fork (leaf 138551351017536) (leaf 13422362691)))) (.fork (.fork (.fork (leaf 13690830915) (leaf 13691805772)) (.fork (leaf 13825065027) (leaf 14227767363))) (.fork (.fork (leaf 14362001475) (leaf 16107044931)) (.fork (leaf 112163608428616) (leaf 113263120072776))))))) (.fork (.fork (.fork (.fork (.fork (leaf 116561655005256) (.fork (leaf 117661166649416) (leaf 131954818023496))) (.fork (.fork (leaf 138551887888456) (leaf 113263388508236)) (.fork (leaf 116561923440716) (leaf 117661435084876)))) (.fork (.fork (.fork (leaf 131955086458956) (leaf 138552156323916)) (.fork (leaf 116562057658446) (leaf 131955220676686))) (.fork (.fork (leaf 131955623329876) (leaf 131955757547606)) (.fork (leaf 138554572243056) (leaf 2433035))))) (.fork (.fork (.fork (leaf 2433163) (.fork (leaf 2629643) (leaf 2629771))) (.fork (.fork (leaf 2891787) (leaf 3022859)) (.fork (leaf 3088395) (leaf 3285003)))) (.fork (.fork (.fork (leaf 3285131) (leaf 3580043)) (.fork (leaf 3743883) (leaf 3776523))) (.fork (.fork (leaf 3776651) (leaf 3793035)) (.fork (leaf 4071563) (leaf 19932512272)))))) (.fork (.fork (.fork (.fork (leaf 20335165456) (.fork (leaf 20737818640) (leaf 21543125008))) (.fork (.fork (leaf 23690608656) (leaf 24764350480)) (.fork (leaf 25301221392) (leaf 25703874576)))) (.fork (.fork (.fork (leaf 27448705040) (leaf 29327753232)) (.fork (leaf 29461970960) (leaf 30669930512))) (.fork (.fork (leaf 30938365968) (leaf 31475236880)) (.fork (leaf 31609454608) (leaf 32548978704))))) (.fork (.fork (.fork (leaf 33354285072) (.fork (leaf 2433171) (leaf 2629779))) (.fork (.fork (leaf 3022995) (leaf 3088531)) (.fork (leaf 3285139) (leaf 3350675)))) (.fork (.fork (.fork (leaf 3580051) (leaf 3596435)) (.fork (leaf 3858579) (leaf 4071571))) (.fork (.fork (leaf 2433059) (leaf 2433187)) (.fork (leaf 2482339) (leaf 2531363)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2629667) (.fork (leaf 2629795) (leaf 2891811))) (.fork (.fork (leaf 3022883) (leaf 3023011)) (.fork (leaf 3088419) (leaf 3285027)))) (.fork (.fork (.fork (leaf 3285155) (leaf 3580067)) (.fork (leaf 3743907) (leaf 3776547))) (.fork (.fork (leaf 3776675) (leaf 4071587)) (.fork (leaf 19932758062) (leaf 21543370798))))) (.fork (.fork (.fork (leaf 24764596270) (.fork (leaf 25301467182) (leaf 26912079918))) (.fork (.fork (leaf 30938611758) (leaf 19932807220)) (.fork (leaf 20335460404) (leaf 21543419956)))) (.fork (.fork (.fork (leaf 24764645428) (leaf 26912129076)) (.fork (leaf 27448999988) (leaf 30938660916))) (.fork (.fork (leaf 19932823606) (leaf 21543436342)) (.fork (leaf 24764661814) (leaf 26912145462)))))) (.fork (.fork (.fork (.fork (leaf 19932905536) (.fork (leaf 21543518272) (leaf 24764743744))) (.fork (.fork (leaf 25301614656) (leaf 26912227392)) (.fork (leaf 30938759232) (leaf 2433091)))) (.fork (.fork (.fork (leaf 2433219) (leaf 2482243)) (.fork (leaf 2629699) (leaf 2629827))) (.fork (.fork (leaf 2744387) (leaf 2793539)) (.fork (leaf 2809923) (leaf 2891843))))) (.fork (.fork (.fork (leaf 3022915) (.fork (leaf 3088451) (leaf 3285059))) (.fork (.fork (leaf 3285187) (leaf 3579971)) (.fork (leaf 3580099) (leaf 3743811)))) (.fork (.fork (.fork (leaf 3743939) (leaf 3776579)) (.fork (leaf 3776707) (leaf 3793091))) (.fork (.fork (leaf 4071619) (leaf 19932971080)) (.fork (leaf 21543583816) (leaf 24764809288))))))) (.fork (.fork (.fork (.fork (.fork (leaf 25301680200) (.fork (leaf 26912292936) (leaf 27449163848))) (.fork (.fork (leaf 29462429768) (leaf 30938824776)) (.fork (leaf 19127697484) (leaf 19933003852)))) (.fork (.fork (.fork (leaf 20335657036) (leaf 20738310220)) (.fork (leaf 20872527948) (leaf 21543616588))) (.fork (.fork (leaf 24764842060) (leaf 25301712972)) (.fork (leaf 25704366156) (leaf 26107019340))))) (.fork (.fork (.fork (leaf 26912325708) (.fork (leaf 27449196620) (leaf 28925591628))) (.fork (.fork (leaf 29328244812) (leaf 29462462540)) (.fork (leaf 30670422092) (leaf 33354776652)))) (.fork (.fork (.fork (leaf 19933020238) (leaf 20335673422)) (.fork (leaf 21543632974) (leaf 24764858446))) (.fork (.fork (leaf 25301729358) (leaf 26912342094)) (.fork (leaf 28925608014) (leaf 29328261198)))))) (.fork (.fork (.fork (.fork (leaf 30938873934) (.fork (leaf 33354793038) (leaf 19933069396))) (.fork (.fork (leaf 20335722580) (leaf 21543682132)) (.fork (leaf 24764907604) (leaf 25301778516)))) (.fork (.fork (.fork (leaf 25704431700) (leaf 26912391252)) (.fork (leaf 29462528084) (leaf 30938923092))) (.fork (.fork (leaf 19933085782) (leaf 21543698518)) (.fork (leaf 26912407638) (leaf 19933298800))))) (.fork (.fork (.fork (leaf 20335951984) (.fork (leaf 20738605168) (leaf 21543911536))) (.fork (.fork (leaf 23691395184) (leaf 25302007920)) (.fork (leaf 25704661104) (leaf 26107314288)))) (.fork (.fork (.fork (leaf 26912620656) (leaf 27449491568)) (.fork (leaf 27717927024) (leaf 29462757488))) (.fork (.fork (leaf 30939152496) (leaf 21544009852)) (.fork (leaf 26912718972) (leaf 27449589884)))))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem link {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) s0 :=
  ⟨⟨⟨⟨⟨⟨bLLLLLL h sub fit,bLLLLLR h sub fit⟩,⟨bLLLLRL h sub fit,bLLLLRR h sub fit⟩⟩,⟨⟨bLLLRLL h sub fit,bLLLRLR h sub fit⟩,⟨bLLLRRL h sub fit,bLLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLLRLLL h sub fit,bLLRLLR h sub fit⟩,⟨bLLRLRL h sub fit,bLLRLRR h sub fit⟩⟩,⟨⟨bLLRRLL h sub fit,bLLRRLR h sub fit⟩,⟨bLLRRRL h sub fit,bLLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bLRLLLL h sub fit,bLRLLLR h sub fit⟩,⟨bLRLLRL h sub fit,bLRLLRR h sub fit⟩⟩,⟨⟨bLRLRLL h sub fit,bLRLRLR h sub fit⟩,⟨bLRLRRL h sub fit,bLRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLRRLLL h sub fit,bLRRLLR h sub fit⟩,⟨bLRRLRL h sub fit,bLRRLRR h sub fit⟩⟩,⟨⟨bLRRRLL h sub fit,bLRRRLR h sub fit⟩,⟨bLRRRRL h sub fit,bLRRRRR h sub fit⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bRLLLLL h sub fit,bRLLLLR h sub fit⟩,⟨bRLLLRL h sub fit,bRLLLRR h sub fit⟩⟩,⟨⟨bRLLRLL h sub fit,bRLLRLR h sub fit⟩,⟨bRLLRRL h sub fit,bRLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRLRLLL h sub fit,bRLRLLR h sub fit⟩,⟨bRLRLRL h sub fit,bRLRLRR h sub fit⟩⟩,⟨⟨bRLRRLL h sub fit,bRLRRLR h sub fit⟩,⟨bRLRRRL h sub fit,bRLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bRRLLLL h sub fit,bRRLLLR h sub fit⟩,⟨bRRLLRL h sub fit,bRRLLRR h sub fit⟩⟩,⟨⟨bRRLRLL h sub fit,bRRLRLR h sub fit⟩,⟨bRRLRRL h sub fit,bRRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRRRLLL h sub fit,bRRRLLR h sub fit⟩,⟨bRRRLRL h sub fit,bRRRLRR h sub fit⟩⟩,⟨⟨bRRRRLL h sub fit,bRRRRLR h sub fit⟩,⟨bRRRRRL h sub fit,bRRRRRR h sub fit⟩⟩⟩⟩⟩⟩
def a0 : List Nat := [43893531317140859200334999466348545,244597423605448176702958263867608043531,244597423605448176703030374238472605708,305741587804228498985678562294759821327,43974660955555465882030788471492624,24907690380234662015093871099580439,4536095224758256227553485590552,32886730854116157514563312765433374896712696565788,249914984625695158228618696732784168989,196739373710084838569004015051107209250,140940972068,145237708837,3644650234838908657026756775976,35421207669742643482666,3644650234838908665822849798187,271179793743935201530920368754601496620,42269670743487100654289191162679342,26449559607646075569163022626820145,149531234354,139865002036,212692057483959033993285391561339703349,29856826167367962444069992996016182,146311647288,3723878398533872701730916634685,233962301564917945434128989302559871038,249914984615784383621548223609961156672,249914984615784381850534671952799076418,212692057929625910616795628322530791500,329668097554835392535778668967513034829,212692057483959033993285395959386706009,212692057335377215059369014069516308575,1644360053834124851057981014944967000494182,196739374185455023761037313553412001900,265862232723678548598829126245079847022,24015571433298488652639064568369397,196735561181581219780415100482062913851,43162096766047774152942870219264391,24989711368122979023220606944547216,751328401830199965595201289394025873053751355124289943,43242750948432238402841872903016857,253903155380969617994779996593158066588,29858083935000943687662457752916442,285803329997958015855437189731939979740,271179793743935201531046476141237637598,200931459113980843165691595330604719211516793420667094614026472450009287947653114050908639,24892060886579868542115196375300742737013352965174494156373426355612325184462589006304,23434881360760067509729589630878447638850826920869707862182168656311437753819855327713,3723878398533908730527130325476,265862476172014914599720371986606068197,329669314529127012267078777397937967590,1742373338559485594938544453723869359903208,311059148824479106846075963685976281577,138792767978,265862395022569459364472591800288678379,265862232723678548598829143839681810925,32454242362093741088905258800255472,2911758290802637286683556647409,212692057483959033993321420358359093747,212692057483959038715741961816694886900,66172145064436149133767282719793861146257102007235979273650089616370326668626290822233124220537672182,271179956122054274810828167504234025464,212692057414605377573507233281307841017,37321971159045143031472553543995899,7276496306561772184571191256731885085623181350643326231294879739705339338009993829561609130349053,289791500822561956476607493682885169662,149533594111]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 371362034206483289912530065447247653756766191381680518318041720276497899619394138790806097857222326024538914065740868287264950368786936342507533649265680948407878632700634169187262713958741784083459768632754598505089039449898032613592036885372653403057461211060035477907098844461709021394358668523624257434846097306609120436253460128781603575367112097322535936280100922371870403973097758476249310637760940892823854476338708949272815061754689487254064371714514932878738639586562335482298507742946687451563103171854463200312943127012625899685517411981796907235842418950069778039168197244822082405703230506723273724750079495940558819460265725699060304057481814595217833634313080772672193782826048106998602457144914034350626526230847376036531236511576434894833983707072917867117404303156097314128403061887143725949155489622755995557927627049576255046661917127809990267483592417481685826269010194481476767403469125744566388973681089647789405779241040912650416645258584795263317589010093369959465221053853613313222100440897443531347740765053239478047721216218239825658650589868192758745454089210612202725019049532431339630025327895828686318438354124027281032960216313239011167681784299284984063020352726693783533062738309056168952221071121842723912689075638794116561663441291649856441779211026144365887951228616248953103214938303413758318595948165952169616113357307510385273479658469647366854438208265956167864480339784484376417383628253532025868587961808674297699952605084214822683846636192363621284655847180427745083261319078012467789512595458643926731170961327073074226197462852012636826496941779360346532047594599185751118223334041430107327313885347784893424566631031328020367464528184512901053292934944553303239249746467004221406689340803090878234931452937270953403263756452722081967972120452546362945977530523291210282258056267259097600743432478917859428223852304605060809194944850550687090362074556419130167093860202385396022465452302575118462113337181333153231996461777692233020609934969029321126446624623143148282195452916407698439916606263008834289767128680274323810476034870928471697814484444952064909059118689989489304597227238347802530412094359114805484200585617052003989828914606218712066918618395704208182786050406558902878686815651569720500939895953303908020720152254572227773170430774732929114107904304520803217074696350200464300629143645432440818423174877333115645808318386155610531501467553943490079798637365879270681718572921811104692904396813220576514493817357062994180096869975062955637403646957298192977315099384434788609823125371524908654599130540077743268135162827795365817919304650081184661734207255115004615227613837342894695052739312509340719212082232825751367087534493494209502192526728513552460105556410363714255045227327088086314300720209653687717627918130372808156166495984499041043176873975585409659556856437203714385041749309456201403748954948997419257180981353323939749916412640297006505702361555654555002667050254402069539128114807009777773346425097628519767224945831724720885204302429342033335035281120612871193677272834875127222331976234282485132030280005252729049599992476397809979233184379463730249926995417839171103061252091401982412692409314698927005168027240206545250813926)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [311059879228909325849004238567654429184,212692057483959033993159279775851745796,42594189297145527381072347183256074,212692057483966287548203083734434746895,2504646385162247045344412018594736892187154,4575714140242945341170752360979,33816018253591307232455464195466626796221188467054578428871541220853707527885188239892,200727545010123037155373195676716569110,1644360053834124851059899494347431228150295,41945152189828673927506035142103586,372204367044940739490769006057225261605,3268289863133308068728265839145,40242687689799242288995239051301420,33330351030534874964725598718760747069560586757291543548558588118418981456583886115374,35537218114064400044272287634625071,2674044785497858175912212894256,24502874109260193320881697697501747,30506011848043777960030392468935223,212692057483959033993285395959118205496,253903155380969617994779963608614539837,32453915510862602248077768600621630,212692057483966287548185071534948651584,42837340469862738669863241236419143,43486615319706200879726026239840841,41865230802654550431692758467351114,33269820484303325160455375848477168021908732458586845841771867372611349914410050654798,45434994447018386152554990564086354,138791064147,138792374868,138790015573,138790277718,138790802007,138791850584,138791981657,138792112730,138792243803,138793685596,41944676733798531495709248820712029,41944914447302065171209562179834462,42269433000960491897992718200410720,145238626914,145238757987,32844683807478442696995733242054867342899985047528508668245635015984255385282583990884,44218049870799285927118155486925416,140938351209,142012093034,142014452332,143087669870,143087145583,143084786288,143087276657,43242988661935772078342186262139506,43243483859711855619406721116672627,144159576693,144160363126,147384472183,147385389688,147386045049,147387093628,148457951869,33573184642063091098590531457113686932890887612173060988715064669636344492234537177726,44867086978116139380684467528077951,149531693696,150605435521,34058851865119523366320396933819566659551489321936095869028017772071070563535839302275,41864200768830801872999792976761476,135593912704869853809877137286362436229,41863963074673623860926996015354502,42919836864209926086590033632039559,44542112777886345611356556604084872,45515668438861625791706024665813641,135597158603546955172326193821592457867,43893095480028267547037878207058572,44542132587345121000604190248211085,44461220852975272587126889360790158,159525209876696388606557190382930498191,44217990394058842542234905365320336,45435014256477161523720047385776785,45110495702818734796936891365200530,44218069680258061298283212308615827,162184964378319169524951593471523164820,37159692081219635016118158491751062,2931520601028285667213412930199,29857420399139886651724736125899416,2614616409171798506208734876313,4417277155666058993050818908826,3723878398533908730527935632027,3723878398533872701730916668060,3723878398533908756916214698653,5070913132336882697304813867678,3644650234838872628229737812640,3327718237245794467389037351585,4912455596463784758257938600610,3307908780684068547398021354148,3307908778618033211142551573157,3723878398533908756920509665959,2931567749578026538715247284904,2931509719957967308410813944489,2753243933792595895187973280426,3347527697054273456135469601452,4971874301531059630702225724077,4575714142308998702820923478702,4575714142308998702820921643695,4575714142308998702819847901872,4912437462133768681051288769201,4892646137836059539611008307890,4833217762395335503453114077875,3644650234838908665829292249781,3307908780684086572792722690743,2674006099871630507778622296760,2931567749578026538715785073338,2931567748397308810611199840956,29856826167367962444069992995918526,24014927634359034497631122274652863,28559851265248772635984480359682752,3644649025913053013600563106497,40242687689799242252902669551702722,24015571433298488742719854550979267,24015571433298488598595869039923908,25963385914868820504593912849797829,29856964829951874714095794441851590,40242836246231324739633639013782215,24015403004544226530929624579445448,1287202962678927056298359362745851655836206944544625357,30506011848043777960030395153748687,4549711394572603867728902718383357571207631569,35374939035030261663501614721929939,3211666669366701461346791100682493295813825237,265862394982955378107340423002442961624,285803330275256584802972368094839116510,41657524977320113908159742146147949508162956137185,265862395022569459364706811967606887141,30506011840787713996911619969028838,30506011840787714159041206554366695,303081428020921273522829946884962128616,305740289611161949215212099532488086250,1742373338559495459771904199387447418688238,30506011840787713996916018015605487,2232717268080640571438278191558120968736769073704663709334219834544653106999892743376595325680,273042660615800446614623330683086696215063800397547103524662129304517604636526520339796723,272548494638796206328772335768942891224576092934343562400659039801097733290346472498795253,38032207369657976427904207508701099093862488277015233118689510685026639274917196837324689998167163705114959024888,233962301564954217193286221088143971066,253903155390880393487528392235268412155,904041075565377921909525143115272847847696676619227900,212692057483966287548203085935337280255,200727544564406592507241439458740343553,24015403015424558907461287151801090,233962301564917944991317059540984763141,37159860451945310204367207345001224,7677075364199310879089896398561754228064370975413836238921241606493871944598231785174293771981578,1742373338559485594938544435687479544124171,32453905642403350847595833979310860,265862476172013705378482625205320028942,1644360048722908113337516836491368429032207,253903155390880393044860577660962050834,957917872726526151593719225228767336236571685521855252,305741587804222453913786439643521487639,341258444614200906683808091031364788934652587824747289,2931567749430452586125570872091,2482843722555726864727908406820889285628702,116933334073092183373745099510575065645734681678624,30506011840789780032247875438809889,542082212367856852669768597224009170272850875723461800311835177319706197832227243039923681358480537031459,30506011840789780518643240049316644,37322139518890043049210806425490214,26449272401930183902095359579624232,212692057483891333261871203593506689834,1742373338559495534734897628679552258544427,2931567750906282192812317610796,24015403015424558925480083706876718,200727545010072261828227523482348884784,14274088631969260665719811098101734046914876213,200727545178486508242608070025156170553,3723877189607836898926196953914,26449272401930183902095358774317883,88431287059663199562113333663126607758584455467836,59609491623871837804914845235856139237597219194734374719833899470840375151860118348326942586903728958,5358087406120805716087221326655,99062616896,159523262696054630959053720231920276290,446096283949101959950209861,353583896776798888393265819896591225671,1030085803425866628615685378890,52093929536524157817678,32846217821076658661952704710464262440303225168285359074438029750057192218424053863247,32844683807478442696995733242054888296449182468135632260706497026516634676002512442193,19148843016445345784024781799428948,116933334073062274364467678859900350938675508712277,289791500574969112473386983034631885655,289791500535351403996074101564446774105,449620397100866812430520333771476291614156671230257361374606784704958796665696,3971604240612295381216374362978,285803329829580036330057194135986017124,303083537579696609788990885333387449189,34058903741786851357481435261334051058998635387121508389271738559768460171576259122023,212692057483966287548203085933189698409,1742373334908651895295463520217660850082666,200727545634048443732645679314963469164,303083537579696611560004540344373089133,40242687689799242252957645939315567,30506011840789780536655439535543152,37682782855849743492543294359478536248024195453936976103811409711331577559208891997023191497319988281573178742255629743166322,25963385847163809301628271050363764,291120891374731728695160988175095665525,24016086405474498940258565040116599,24015403015424706445376282910921592,7076247521943822613929365647550730583198107840097322427001394667492601126314524179632995539882874,10073527521509112260083666991940572200963388300604731826194018688010966729621249422994244457450623807611147137,271180037271499730046202059479529034626,291120891097433160043116065561255809923,29856964829951874786206165037912964,24014927634359181999515119844037510,305742967166545125882749791263095395208,244591987919657472651088141645614846857,134472424156832547780891244640526476868786043491210,212692057483891332376283350875260326796,1742373338559495534726633307168553978303373,11280538132163766671033091220603819863560642821651993858960,3723878398533908730527935533970,27098388727737259745465289083917204,3644650234838872628229469377430,24015571421209230582608956893565849,24014927625896258540359344638301083,10691910189625802976669755923948285365534270740629881099166,4152127990820226573958276153550868164364326363594021326639509989856160,212692057474055513678984341560707421089,289792230989307687936742755783931466660,305741506674584039602324779197553578918,265862232476086909831791068532863112105,289786957275600183955413381805773591467,350936555684355638941192705867319153581,22554663466326436531393935880426414,29856964820279139559226904380085167,24502874167286566609022247913329585,212692057474045842272445438925550818226,1742373338559485614281357567540343969158068,212692057483949362586764518720271717301,212692057483966287548113007343840957367,3723869935315211557992236618682,2384862337841872064376932596498124383097787,303082807254493345260005092149665469372,1742373338559485623952764232563559632999357,29856974733472189069193388112516030,305741993452420571576293064305409397698,353583896776796470836774495817057768388,359053624936848659371365319,233962301564917944991317048532981879753,455767690506018993347859404,395342634158854154639618625316646541445315296896352006772931364263824349205455,212692057483891332376283350872844178385,29856964820279139865504664390112210,253903155390880393044860584262595711956,30506011840789485334709255087100886,271180037271499730046202059476307809239,17039152398076022996331355254169720824377611225,29857420400348812579478538015904730,26449272401929003310474641363014619,23853846944154740722340333189534686,271179956122054274515806374113321948128,30994037522091017587401644041540578,839355314614974736729436039846618361818063768259372858866755596917061692832303455860691571683,196739780002075849433127916062397174757,2901971892952276043554826052449351789286374,233962301555043439782094429789128496103,258740232771953661839807464,253903155390880393487528398838243988458,271179956122074826697839982942993781740,249905249059174631115108806890540536815,24014927624687332720740317417149425,24015571418791378817263514471896050,24989701541982181408923888724874230,73926997299126930384323747969477793973857780897163963685409786,9099738621699757874886991609405729146024956924,957917872726771150242440230061687923431199852678353917,25963385914864098084067847676367871]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 2826369228505053006498748867007386011084291421207837881702878601229842300911852780908722218909216088227599111481787259581697102125200289904422827410138852539743517653173559947259082669534681427257637139135096319124598061970720568531258218153712529417433523488207972413650905855135058663592002200168203978119285414326063002892136560554058112585653853309060422377392030186125978482851479797256625507247924688631659244738755571142782770066450517593102088548064679417258020905437846954341628318491155361580459265541448022414839881330459111663213126204296564417763370046091272155363763785232187894195426780983434249887462070601097614208989038714908195524019500253633730764466866354983435697188273853328084499312132158930154549302416302389056190924919483824154929779053455359899368115748744684391590427993359838582167208867555603272218900180180855658239312457465189046418342877139511187541890351109759472349879130127680331617077851439050853061314484328208086266934488568067226160718025987312489054972177849462342169564947410821063860539576847452212178762888760918874208973052978808884264410266122457788266364555655662768816467251051930144313700930432759746923586603164654319823152592790787043983828133605497872008176001553539671774662115979395228021492891157590030059755334495709127311413000156871614414546797457480020829270166277903067005158134094767525664319279616477577974916428782082028595593894169235648156841512304243941664909542439303410232783504181047756893079451012526249038137835901314602028943843702588450574671872284780528665621203300312725973826692863686136698965786175256395401962550118410442139358398537369448368137800635261626148657301999304075280234852382510543968183758952481370060115395823637372852695156631702750259315597483355211406037162664096095015272784490642558020302947977133988263244508545918720543925293068133097738144789939935656909419919464381475999852171472723024248411280403048482210800784119297070245239042492349597098270006329347553957777067308592743794108392096160914652571688075310776510950206923401880210592288629921407843763724436321096125498062715119830394373574146755776600931209551506734159066141740357497932164456369813564833932457694817925923201051135288422357535242303799378595410507283173392881674226176986664295379754997952494937768994598001374660266037467861126637691127257545593588160412756180100912968419624273206889381070264425564878019686761471490401627468106647848606314087209033797697867724601454330937643009880954552881391733324136087082054086400530269115354888461520568375801995465298116285561792838443100629309726783462936079664754285582620282472565073877320010575158749325726281729143742339374690097286166771396822678840957999586780595990737701006558610635208741633787844020999009012226858355810294344968914936756291173006065041242745525419565070125819440164611071554773336849074752449665428591608719275103118601804079620630862160492354777955969433335167691867854160542470514092092284663406400188795986630540441536993333733931037888314580459140605933290858171362028074552957631701398995085796430143932497656579355556302467593151841185446666553754497893999611505358213758751068982370564891928648497543942863035302687154003945149944296931321584114895227834914647617923383201049621060306979613773321247911099057233017255150280839087870883746134242652458399593729639583435220188547029532951271096071241475304725750538857456224746301845648376990148909426750807321294633440483152180021757716489516875056617874202736614771150238786380301039745728508925221808671820245417442597968811829221239989809232083263341639343394682691394200347589983472732685590338275716365006497273982570297262320270407458199102050316019868375162070688002621030107960092728067571792853758003951396636384285588945919580180482112608754060983843079580912765395916845358659371831526872615645814634906818680758650891814214460161240682385843740454043618848129121783001746964209633393048424629814507884398503316078928033420885825589732976612332554330641001955345551019856238913568697471395626360694617278979736555131375328669113712539894245490378465026090633819646858564440235087736317142006384490179246470719385502145569004606621308848155133502750185062234356143960601955075962967658528393126)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [289792230989302851790598324310127547392,40242687687381390667784777257948161,1742373338559495512965968572126225486582786,212692057335377215059369014069516080133,30506011848043777960023795668063356,28051447383888529561925144223006299327314340954316624050737374282996257917,2232699858185503758098748341602686318398290786213532460606629696093028687411725157770673525887,30506011840787713996911622384948352,9024291662491080369180145015805360922276504953854073541766,265862394982954168886372903193915430023,30994037522090575153807239197201545,265862475835275876673440246468148991149,246649203724405085089174707,15421794621535795893116483472144313709396055324200395936342682015494564576030852912631,33103021987555305858152680596968953,246643448484270313025574395,271179956003212031039557772898600752637,10004741567913251166519343454445281643212277336707879671295]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 12900589668354230758993235437772516278359857671018049663824598758478727331531449807737237549767407875086687787589655103396122140174370573631227929755940390267844936529371939759920189810941985963521841989372051350358420742695030220161107792231430374220834421527436125677830508914254752586284609920033800653449945291057319307892790504548672780094335162898190926734613496908679508124265276602325794505863092921068695043737406082817861639529345292348177292111258588611185886867188877186407170655620560305295931078407243064511757516363391694892029238146870920594195836334916563436594577283048440645735086899708184619737749607425066379502551798025823385670789189072280064113869394196485675946818908820046669509103142527045140744176822877653529915034330995170663365120080041369013854637271060971024345163442325503943678260516459284453748721737011661389965937584237714613514320258958305560241583700639306269289520529337090281781172560050730156968162444242431673688691779057986146192844606076666446355269458273643803052726050910373198760932109525806221886881531149820653296640558228063778813978467238103431085446302623773945576669800986062578894598952428492842617495736950445432674480817433780277174483419660400193354492237123995478507450037835871839472032821175511986243692461173126353682778570516260924207026645003416509820780334821708828770814664000153492858039910302799629732270415162670999619560421737549673503296428626583024416562227533451344264713129257429523706663420288592345813799258030507902803983020919958114493705272008249918211394942450221434222675847871680889893731414221879891584509794096915745863760628352514739424966698328707390464708622299223279916636365960538649916260494105687050598024800901156550890572607507391353978899877599877560806025413616519041653157990292736619142475323074500586139158707864593857349984352724753994835884119535282548943488617864263478159538841858230674368060286809554759907587064723693507158427046019479786536809622414126015808352888028014416778832896485442624209976113473291062561554335767933458800816874594594797814030268190806785399925612412496635218451593951319986739517436690023901121750791330738073259769286481689260949679227958265359338521914188661648018671290096245627077186854346706531850279945258896510578235121928363363745179153150477000495059621217673306710868911493647191127150741631200256107872861769421419041025466245652778577908988990758354126060101391950962461524095745505299005448503035128915465462674977996500595997628183241629283903194878383445988659853974153049408832483252133264036768285643273308869847329379465282973415013761528395928812197264545702943533684294628942385032685904463271720146774811535064392000311810542910722596924913866005638633140738473286002212742467015381788477769145832967815499819571973698033145518929635200466859456108493016206284038584626466450)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [1742373338559485623952764124457377366808145,30505942510100885079679265815664210,354244615838900884223001227105633670739,134472424156832547780891244640526620986173679900251,285803573386873259675482277098955413084,35537218121317955232211248051066462,124973288054790075676879760345791534380006599235169,28559851265248772599962280142050915,30506011848043777960030401059362404,30505942510102213371373159853069926,30505942506474107620828778805761640,2941499083746621057438617540205,30506011848043777960023795399169646,2814891514334511264904423498508034680886895,4098382318317757939528648636289870492753551570281065241347629061695956791813740149,271180037271470711399096520520044910198,200727545178482882498184913062997464695,271182714549567408672370972777689912957,4536115777825355249546074101374,54455112777958980425343,37159692092101738334143883918808705,484814970777868088527394434,21905774882800077508576728058009219,23853123972658047252902510973785732,21905457970150020451226353882207877,203386325559850936588295129537867519622,2931588309728765365812755437193,212692057929624709955171399711740401290,25963385923326578659207678086092428,23853846944154740722340325673244301,212692057483966287548203083733629441678,3723877189607836879129082041999,30994037522091017821621812698257040,5239102497590665219607001962129,5110298694438806177156432041618,5437272044353652465894066198163,5546266388730122256313482352277,5506652307472990087516710377110,5427395123654208079483262867095,5556111869978225804651614344856,5110366405501928481405851276953,5358043881839388128300522247834,5397713584015876623325587445404,24015403015424558907461287150884510,24502874092334789106400322591856287,2931588308253061875310080956065,24502874146737336648951355551454883,2931508511032147689380639905444,29856905399157844589160423312758437,19797969284462789248651317559695015,19473292221276414624823875779172008,7677128331113706462880075449568157024905957881936679299184977634194521300248358875873511668717225,16415090839457098117784575761783014996336187050,41657524977319446616675792362226858838780171884204,7276549270492167700795269193830095121777004296232223208927834497561446293906938839867470077499053,9024291662491080369175492068733470661752793429391205996211,48259598896344099441664869203454967478970476092108630924351405746855351988,55635704398676391728822,27422946905149825990960749471700663,43893452080509369971880380652951225,43242849976383154589251181092116154,25963385922125917197128446701377211,3723877189608053071708310247100,14274088631965609663631308454577677358383535805,134472424723075037735335410661342324211491171243710,37159692092102476203906832300873407,9927296837154034762632290049041169192208429872708531648018621836367472312386335452858304059395566409108428482,25963385922117652839593048911386311,388070205934956382462777040,30506011840789337598651277476894420,69453655358316969359209138807360224539077977351934965764703594361399400904613186060062299301092005590,2901971893439123215611988925883110001841881,212692057483959033993285380564344379100,303082807244580152652856726250561214173,69453588510935417298385073556472418515129258489294478619829313142041919336253700605630387070735750878,69453588510937406227117366068596657236672760341838539768082407745885431675600788140607492421459646176,244591987919657471765518364900140160811,8478221253775263762090240565298454124614536852190440270782993441574105957506034169118320182695725,1742373338559495512965968373952445229602608,1742373338559495512970691100732083573397297,2177945404801116451703865372547618703939378,69453588510935417298451786989196989451107714760050157043340937793366234038802143470170021525121931060,69453655358316969359053497050101421728253501768019080769561225708689590058594856245838011186285123381,8478221260740521350163356401251210671167094422276803636020330782856469178278917905758273411749686,8478229413857659052205567896587786790147947029154939807738810501822906364735711929230431900669751,69453588567981376575489579328380332539503315221083011941851932510850815050547172343171192724342183736,69453588510935416934134656264148217717730150959884683624378030819765759101538873779585833594759157561,69453588543536944738073761916473293819138625198076571604915488620495611572253371708082647305409795900,8478221253775263762090240565298447540989369523107281375364301119830923424040368641016073952958269,8478221253775263762090240786181310332616187259545632118488288009487270073267869575439105743394622,69453588510931438105409766442794840794809827633157628159457484213370283489343393981756023487850878784,69453588519092512657765047426660615341784328477805819728857315616474159968694817572619014713450698561,9101171472046152706334875215407132996845182546957338567254454644716510633924773558671429120999772310909491010,7339764534965310387493098794256882539809486696221842029511039781514646881892045576433126225358130362723080003,895967350459632615660778661408310856910337731472270214251059993365607062851164453236049516108711885018948,895967350459689665598520151429337249634996342698268444130082089855257100165014651995607849339637973129029,69145754588289803814334756472618470360083195823324110735410969402709619573013326748209230182834487078524935477064,7339764534965310411937530449562312692976801490901195373893694672930668169146370929566564018177411924261082953,8440643871188158495336832221584676959305138634149164200719625420603519871975180687124319445499498095861831498,895967350459632618644718072456336998654394713244652214297770795540414348892952216069721121677471841261387,74556796699002082970295297765161749953750733254352924176655693790707407494772309048629233761970536865047297660748,895967350459632618644718072456336998654394713244652214297770795540414348892952216069721121677471841261389,568963797382029449227402046843901647012935253891328881608896932761911319159229652708351218715254969603918,69145754592773394393823777473111109210341421435219517383436985695714763398437459638030899168071149987312582530895,38015338324652964802214218438322426889763927031254803570681955497604834022967102242265790602275566757137313164359501093115728,60127351070435822393905101752172742352453477541743209231605531502776689796641716043651639947284490200032871946065,69145754588289530408022677100100148616922834527622338806428003137829265527798328270570887288062474647827688986450,4720988349834021038698077931304654196252102241372750604251565255100376973676874260801409575012237251146858956632894216019,69145754588291170846066266845295359625234059319760196314412241416310809773895754490632083035353203906146879412052,1238660052585704551531768188833366990622591225625356512824841516923844556878220973550583231241446475962197,69145754588289803814363274976226444762408900029495607439006666267771876367585022555943795176299213473555109386070,135891429498405355715648443926327678785741693716503305988655416144399645552138029820430123367234279255,10073614885225475629333197604998984583509159479666212452523623340191876673285537182427708745544307426959300440,68544527687098608882644876668230732266444361732710689963192922422122662587488013158893433774649615539416651536217,68544527687101069706629065497507072338544713621373654867296886502859325038380592422699325669097564796959244949338,561516770812700601961939757601246816623377928996812246454795222176367948401693560828437607293847214693441148786579291,265862475835275876673331959958191183708,311059149052264910220766420939401992031,30506011848043778176238361639622497,74556796699002082770026132840801862474679429726281611539895416217420342050725064490033087242484558374344719865698,36997412991305459100454209546622820,1742373338559485623952763962323389245069157,24015403004543193477223899436586868,364890367446768142612498218911770253175,5538028350021403060996528235910315700256592026874920968917231733308334864859704082444034646334173080964465056495729907587,957917872726771166196340265089409001712146944822089604,528259996122553125859839694090074859684572028957901408817184348048,23853123972658047252902511779092369,960911027232220818239393647272359377425656651473590165,4720988349834021038698077931304654196252161538683126339984465656191370192177332871349904715464976971480435266317204330390,40242687687381390649757184340432792,29856974723800044570458016686970785,30506011848043777960028193713592226,354247131343001714000621606652441073572,212692057474055513679002353759388211109,212692057483891333261871188200075466664,1742373334340447282100523302726456072116173,15386816557235697925503849008571561231635879745647918087227134503672621246345675234925090896451574,3044700021254004619758104831844318029179112509076774047282332180873679752457004314932660638780367481166479416648416117339307010168823,1644360053834124854685791491456983064057849,24015403003334267657609265698478074,957917872726771166862820630913576661849851770590992379,4660951425692694559111416808915210307233557157405313539407636571493375030363435489605196744157400443962628092,38182514099434170752747163195970863583523817910320566383689427494975068781641553462707664957756388764555243788285,38182514099434170752747166179910282042243670842614055264614468097711973565727858105491526316713370839755496986622,38182550829008197492934832560233464416942927144323299089372595545004076009592791387852888369815859726119887542271]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 110363609840443725111444857921328066195510453915545025822232071265245034819655570017982582575860264536518660679245004224099259790658047898375361186805916565818647980054059060362297457863347251840967553698359899076193657380046829493127120397940127839958056230739163796011427395956783545566762086053420495704498760551702365138724244195102787104491732419217202714215694970286181128858794306096946392335949115256981547348124788748781732434337610530450633866930970485777158298674084089421072987575465667972156367040015125267878017614634378796936655071795967376703536481923782775678032765099424588773127127026529979822120891487438957555103896236527226555538209248129473990669263089173164737623998786476812956307987476987281192118857205595800159474815549855595647935810197984624227633768330206523146330480583876141668183506240723390408054859478501925068364215563140798571311903814554911063507981358355931872909001505442063580856195588151357835563783399028123248529056569110773345345200238292188244840347607594659336808644479668716735128170103252435982065336136019179606791204238368445983307840545089174403135139213711825517704305251246791894680981633698440785451420807967311160311886170729260194975920989624184099218994206528838720166289162777982839147285078602725890489092477815221150760073085019376241588002466785618036723584847376099583994046100644260796100929867734067421285710831614656004202665341721348498727982677012735952724446090155537718333373866767261867706069984256362149656576451390775241162625207833154530593193215370089613140367199257030543957607214415914166480643208327659745508397979567215878505672301918530081067412324547193220190708425387277883587902100902186721861825824044406635670307351765795959427451328514075716170919008408065655757575515222088649453282182448669258262238853971369924249731518036684086653207474447564645020340172966793453412700257587652486097166711055814358473772525278773361143669268304152147270095125050636955711767009559101305705485990306937831282814303545851970631402817939927130180036436153928696753239423194807669249017106614168344821249950546209146425981729818032256961947454037009821445262101172268493326266098652325817869505492969960545966613522255149765192926145196385803496289081233780413877145532101627806435283995918252078958239665784146771506841122963615941198683175646940816087412717063823147519203578228728914978161644845744559647197872742156256610514581689052841830809787109743651949920500144258104486159210486858029977412539410560859047298769623252268868981323692233140210060365205772073261615091553587779644696688824583366089171628898900961305153072125160185295561969557498715883873954033020701235312486604823813995719578354882169563610521222038668524250578374201228454655302113563403447827081101125018666095089979269287128039433412398573632485433707162936259652807757351775598075802520605469237291657469021305719973481035952105771110559793452839833491595191976357450355236203614967039761943090418356303118027979610006401701055583166962915869090188321340955888392556463289844976304810270196611210110009579939813884437699238220923148007121978688802341402703799270682320918481804384024364285930769465972850328795803734247338264682104236990570775053143462232335075316192418737040099946664887438499080007756199636723539697567065999713691775254801658249351566086334345148350636835652438322897544065797060557598135029821368949381377561984306954456643783542637495621444018703521016032454322400965584649662523247461680033327458966963579524911698041129915033360353279624646506718039108)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [4660955911744164733020789743591564687601451089016138672525243675801091846607613351126385084297784039909201921,38182550829008197693183620161758203095672384377490553359069133263091294727266815669048570868198359469398683654146,4620119213670362479088226438092099630657760808633461814649769326501026879199857317411001991937878400818472920657990621187,38182514097194426010569364455969021810608437341403650501484019065092738451502653436631249837129978409150767536132,38182514110632894463656557095137601896161934534732355908363996385903202481618248177946811642784062559958734051333,38182514099434170752747165682587045632457028687220288585892379554960737984102239211492670272494438768178681190406,1502724033092768662603827131381880170667267291040389127,68544527687097241450432098818870895754334247671128054910014952912350136923532331351807828065398922046076761937930,3733735970368301969457898133525,33330402907202202955886637046275231469007732822476956068802308906116371064624305936407,30506011848043777960028189687060506,271179956003212031039557772901821978652,27098557114181036642074975015213088,272548494638750068319910710228250067942008298732851738541548975387391306364058919147935777,676028851320972053344302763172645959503978518905630001088127456237040669092663505340140103056559427636053561995434022,212692057474045842272445436725990561835,47371563053654512605230,117293223019939310667490138593108784160215018870833,30506011848043778176200983613020214,720795279660935807988099767229642014203691042759392062196585502779,271179956003210821818590253090073221183,1154365408601243508279332752498425836509249,45369565803617307838173282621204825586860849048792712531204752890043146737911412926606513208789801996645293970181130537146434,38182550829008197726558414614083004674374745604084797736910102379882004689325134694952013573504450929263772801095,33103031852386599208192030580414537,27745177965385903885832145736643130212963667095016642424959627440419631636618911684682,41864844518202969294263429038774356,134472424156832547294113414154952728294873352902743,388071239078751689385285721,957879872881373734910130217576068931558113126690265186,17201523623840541539299230637103204,253903155390880393487114028084201232485,2052652361666616801837239256099342342264936,2099763927886437872923593250922,26123742508572972947564,839355314614974736729436039846618361818087716790577572374699012047651790024934292885323913326,233962301495593302938909703538142615663,30587775367369972208587614129756275,671103600546460828673875219823503511472666342207903235322078834194232077156294125767881642428440570952775154795026551,30587597048392841823832122020239482,1023778252741565632822899702773044171239086309555411069,303081428020921273522829946867780196479,28559851264043388645290593989171328,138253748573827632040485981406441773185,16588309264942060023882866690225546726774765805277973426358866896243952071372898407307929092364418,1229689317044125443033837598266477610291645443692541131342803469142664006150245022940922654464193577097347,25963385923326578767318260009834628,9101171472046152681887955669043195198019413026497649456106242710692393857853752396425935445230191357326792837,3723877189608053087095567915142,34888131550802225155689387042216071,8367251914929029404619238598133993171635534891867749138256522011802784903179993176685777308582604288473700488,1227449572301947648272421647771855366992749754678512836570797359071596821875434039165351544306868500830345,212692057483959033993285373967274612874,3723878398533656487157964773515,70348208395153597006478743624777873505954420891728849820860261259635449330175526903943536384632471975289764190349,35537188440981190927180290747734159,2562385146778979052109176713962193537236500323335934476451466366020470503467602969380092341132629297898585440589237983377,4549891071638355204385110300131858758770989202,110356576607101797107680383093341082296983585298579,5538028350021494859180546608965092759468126872022409132141652617378825965976782065805165276702896604944522364951709882517,7847281172309873762125135349335499429561616254719530309782,64484862807928848371562462657479841267670916762348088536963223,1227499878901706989792615072935250944688003232331510032394693842176955013081831279204420750057793011587224,562748083506337924241968819891371484799830234159198642555133505793555410333060325606540815469206013582656839329781913,147920774390165763913281020312656380714821350225644416663087989133145871281822301223567848851634657434,271844407573464186166708255270979115166,30506011840787713996916020431526047,212692057474055513678912277369599727776,696978715322154366013312344543984573585569,388070943804739122054142114,28559851264043388645290593990744229,877118211282317343903817969535159654933436461655501939980378642600,30506011840787714159041205748668585,36997412993723163165631924589041834,38182550829011752242544573963448662505464728307011320940547579917336241251888807958551453411415276661734050896045,5538277075636878398214512005317972764154025587194884210386257818067044586239109403784121080003168731262119881997917100206,38182514079272366043401018513971239656470361738088087533099881295374927303416496918945977894379502336555348400305,2559086912301887650048164632692562303064242,116933334073092183373745110390907262020214528940213,196734181541972067974628985725641660598,14318020388172696730525442357800960131483146427,30506011840787714267134203002624188,11196291815866810011968004041531986138970036413,289501427590313865975098362466144044217556345030351211595064794381374279751875,30506011840789780032247877854730436,1742373334827225083570254157151570501212359,25963385885849878413316749631428809,11539956792213669062204276188902953801671322605974783627172367342286542317610729149584487371667959591606232801805797996576848675793377483,25963385885849878413301353515620558,233962301555014424677034017337763698895,24015403004543045903271312713062608,27423036036831769076487460338374866,196739780002063761798353350045605304532,24015571418791378817272311907096789,30506001937267399984085400833792217,212692057483930019773542571871187146973,290370052970161854091564477485846026588871671232436448,2371595695371990897816072511682687199973630725867708957609197884151723104174971108,2341300876746955265890076960502016124557545,30506001937267399713873821238073578,196734181541973276900448600354816366828,212692057929625917110103585463821408494,116933334073092183292447054099566875975658202470642,957920067075600686962934696280301302547739121623177464,1742373338559495515383820211353284813101307,212692057929624709955964055239074945281,308697109349908866256777160556881250735503485049051907609248722861819461820889295042377090508559078653796899665164282724513585414,30994037522091017821628415673833748,244591987919674398055284683396248672534,2482843722555667435136162192754301986937111,227315350220309965244987583531793979672,1034939616672985722633435742663166805841688610873662673423421540382181628814540637524139186457,362776109060855682663239280954361827960686576972837135150635617005468966721819,200727544703063131495139386151300012317,371667483063232985810315531230995853163120788741023906539003216754417211611864572649990963838376855450173888056404434216376867107,204715715884220399208252957143729346940,354249565232154152938852171278430050786,225985959965216787201858560815813269987,81210161378823094898900942589234868901736036448040543514250768424599383775668468026098273493775915494,29856974733472189105285956805892584,312791155337426099564447277316979084469414170328795747250210514133451444740598701684323144383719887984520229107636714,312791155337426099564447277316979084469414170328795747248402586228022827640908880878305573489955022720166701090052587,312791155337426099564447277316979084469414170328795747247398200847645926376619479004352834489130678050899364409350636,312791155337426099564447277316979084469414170328795747248402586228022827640908880878305573492374202687103253306513901,38182514079275646919488193031857798397145284463964324615283518826662942827259384629411502873227561427050170522094,312791155337426099564447277316979084469414170328795747248402586228022827640865322741173151425038531838795090738911727,312791155337426099564447277316979084469414170328795747247398200847645926376657591959000523646173818486648536328935920,4660951425692827993101586063459203905901523982417520094666039817449661965681273530191339931927134615409629681,38182514079275646919488193031857798397145284463964324615504198184547630822862986601321144977817020631386259823090,26444801136754468152684244273406622285796160766867989964882076301705619071967903625098582014623320191257507631614614015416819,3228125138763973163169463412281081821996601656111815181260019079626394736035648693157135139503523152099510252700019300852,312791155337426099564447277316979084469414170328795747248402586228022827640957886191602472772855731748302401216551413,312791155337426099564447277316979084469414170328795747248402586228022827640957886191602472772854403420595107349502454,38182514079275646919488193031857798397145284463964324615283518826662942827265366804469260019543673137817769318903,312791155337426099564447277316979084469414170328795747248402586228022827640903436360434838474539608726447792798669304,312791155337426099564447277316979084469414170328795747248402586228022827640957886856054171770776420245801669050341881,38182514079275646919488193031857798397145284463964324615258998898009088605524986706407738421536173504910271289850,312791155337426099564447277316979084469414170328795747247398200847645926376619479004352834478250050526462521678862843,312791155337426099564447277316979084469414170328795747247398200847645926332017988607291568388137985415081400817785340,38182514079275646919488193031857798397145284463964324615504198184547630822855675522796052840518949345959193188861,249133487632303714508400833600878583102903189651555475007738922246381194605067494333953092297848137363003853435436295261970864638,312791155337426099564447277316979084469414170328795747247398200847645926376614034486482079655794007966659215538362879]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 128083402396290713347188898450091012690224457919146224282752400268985576872486876302462588414937844890789603157353719751399233532838957794198864572629974397868971267040670818133984926769673423773702090840067998471591454455743573400267513177262712821190040897323205187133769389187558472032876643543149141014195469336591037258929990174056241865724140928996128484680771340120336232328147282482581344112228416101669638086448311647425625602050662577236691998514707558106303243211505191074092894527011545684536934673146280846889172224510307115540355631776414524506489520368224122355708777992798066999705447060602369437882347622981774099502330022530517608538857032223853419166698392966965881574396592657884349195869723795060946663400268737046267232883795318018467190470503586771377413996339993204436561887214397285109462744860542945720823679895090772230790041128069164988591654635163406952624834138639773959092745288193334217004834853216611431430640092979552574855245598597097995597027036522533773462321521580543349983765975050017721690046797670777097418901376178717394974497045625800677137786193265310919123508769964423939148948357121469307402822069909846738054118193642848865593763460498125362709149321077327625559860611377722004523661115069462748613895518562875331501097120041272163252991954196141422055388007582789513754742143019210698474668754755327154437268727000025872195745446748360369935539277749912210473230222923570216840691524111666183702859080457677275781893264137329618743176562107537940904556984166810915521057145184995100524854479517848909199298793285607710325213847132955794819573446553828930350873638594226250352137372761047004950598568361706630338232054725909282399937391669275736105755548145134180561976863958702726370567401303371452317416958083512275181133101360702077776222696663382471658553624993180120255411908244004121211596130786999792441105987078054771242662235435195887218636154762028566008698581332513807617375025656828045419224469214508171349393450984939197779077418566552564254289590055998402958579714695476245556533623682566561481978768587260805901200455285650071135308059563592440740974613065907500161931775539511108585748348890118571843961857356018498398722582353652716126521215440225854496867258843982693002537837479603199390633238762125111749071143153194024947853346674834048454820247638424985699526109420888723766334137279537317515732410822183565715406256937882675980325064063400517551307765097723334781135156341338989625049640841726570717211367850076196894953260411652301679254101082542496720002616199279032891567500784602026856815826602668669806421348500539510386758042237953372306444499013715213678540489934133248981144991116036522484649353570064159627254473274463818512149004082495384724189851301411310578034601488311380030825709013661464853538935576312892122236317315656820889746928283032211606459921073899062646095037102092916646927474570172733857867187979520733282718271725604325685477440395842029116264761260320564423928322626746478683951261196139266469345870325226929192236907441619360225705492549625095954870380567424320773484306586478151414770489727779150267943319530000976016375844146282277602597459118234160560487740104785694541386335101251504628699984782964195085834486671576552875887320545631597650465085270780600388629961911391468099374188768408167903138903710130811432036823274702316793342728665284379166339111593026058538687519086222062453016719488615109221546547812937536469924124146346523479054095275844525378116984242238260204738840702322248574024801827831437293772610312189477217131810)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [3712378257994409121698153519643524037344801271729997918125076923465421598414733439999511113867565530465832197264525859328,204451227295550740930907628373386205446847865340096894454403831365827722314326588157791599373708908667905058595051268631108360705,312791155337426099564447277316979084469414170328795747248402586228022827640908880878305573479074395195729858359564802,312791155337426099564447277316979084469414170328795747248402586228022827640979664263166542472930666077166528714873348,216635810912292603106789329087747049765242149002182573792313969052052895150932247300859918151745447468011267322796553890242337285,38182514079275646919488193031857798397145284463964324615209959040701380162058184215536820984268498049236669143559,312791155337426099564447277316979084469414170328795747248402586228022827640979664927780540365388602529070058855045640,2562387610756998353557192563990900263073089361636071146527116484703516675310427251057321945856383035133861729189524675110,4660951425692827993101586063459203905901523982417520094666039817449661965681273530191339931927134615141194283,134472424156832547780970483683373261853230235949623,212692057335377215059242889087204235833,26444801136754468152684244273406622285796160759454582266147425535508012883687768817620773700331973690133183984462324664736315,29856974740725743986936139547646524,139941895190940803294333172378121593791920363420023491581138884057656180896689391117580348375953341060121905723572926199678950198239184394821,568963797081644042126658455012109851969865862717285919435426823359659246747389986274506358926227103914681,233962301564954216012694591572492163773,1227449572301947634346217413004932597856994299844392761908219161292566433367475391381094327890302640593598,65538393181146734851898401831797309574769676877704905885294949041231386683551361547298952518511469083408801995455,1335398261873112376748421000288308951263297258978355902866268221621484390508024165955608037575080021133089245660865326496203530235663922619325125,568963797081644042126658455012109851969865862717285919435426421946245673196173438631577451255719996267354,6810663728911442962573182823550579007628412501862213157503351686221434041519334472516654870456888478479577719493242771738563808839033941239038227661376624630635,8478221260740521350163356401251210671167094422276803636020330782856469178278917905758273411750822,38182514079275646919492273569316097552245504626150993498404479511947646914349483907883580499788395990474555497389,38182514079275646919488193031857798408905860279337011216507033431919856771762780262699868719370648078833514814432,45435014256477161523720051951573985,2221506862812869276928886927525158287612898,163017752719556775398124467931346908368763794678539493658840395978113763423216587598522406700639831364060146852936792575908196375467383069677,49266593788180064192254704457544465444935587927294199699455375073347888798638174940628221195185039530987997317324939608990533336941348268057504788583835274974862325,3789461866457167752955770793468451175887036709765437600168620157133548541686865477266018773727093497982027946401139157234763320446961500300794284379276952677395049543638015]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 25170079574566745021961828743239620626268568139829000594906216674928423209148413704389135619095053051529118751360363288000526999353614454337403417254115111783594467926947625491773816586509483744125526211299744413379366629313869264912284295773249135070858111510399515205850387697753777643456753265809116492189464777851165276066663899088772937383001864361255231493553031007204917242259439989049973912812924784507770647303274903366534916411934673745299656918116181308544414621602634696269059773344139031350370460681440705606536227234804262477821020259384460336216680185977626089237913801325583498744034322761211599399842130266290054606883416427352350534059940863773188958681294847811689465431986885452512436511382735576385034531600628763518473996975978275991432823923933536469975933714791425604188719020028748914520291409452511335335187016056953418597006420835117974107711324415116761312888152661381673755614196375341368086369172148898283234957208802050254625064425010607904733535249000131270378899083949722675177294229343167239356655237567285639552633579797354782569117635861227124291676207049178589305454712909579980407621383307050826456107127646946069424297371580525431172035315073935392400582264972167042303099306014189481549925062230722468542048221591677341451232172476149355868149169304859837611643154645858440777391151862162427286840760096800107159242024548565329271630317764285952994964252648718949799865164908791526956397160933888303626972728594959450998302935196347653501138097382635577058908042821473375730426768243296298737564546866897334226647495646128966709139224579403384038261239647653577699223395965301765498091144804426431469493329042943770000194151137133933016394153425158222722809343063330341461004772698917127869026375785762479309686595742246418400787593219787179203652864542447330035951795918108478495231531474865405235916811566611286840792186652141246456413552845589782580742719223553917543630375110519184986481148714382955328547974558456257493919950084135478883492483382436897979860209912955342693711400970696661503813528356498136384914281262798675926297472919137958642340681141849717326069662118969852335568180067478958276571887276103411839370339572676277936160723395088206576760026355578115512969705716419786008070766401695947356896072957490442039138666599171266966912427134672497950835128407636194820599002465229746005776596338705285498391992512367886815544891805730211633931909637475747469747444868942191658347074842049784824405445412492252260709942445866779797116292857447802450286736835237799652394467089588866172964432024930886551326478809666585959148767276515639293653657848307429044488777062814963346174774120614529136180638384422854227841906461674631903301430387307096528478026132139060885708742294167836421266740135364743515833050661934413619889930049563941138952968766125328164561542426309613782646243137358274401540278861792418705431670381815290618)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [69453588510942876236164362184095440914290266444981191337332299673814782095914342929958423157819940033,20991059103942202225720951568635434270502427716267989086073631204353322775084354996682296586334041423764211591190909380828354,394058244478024067769709889194467995849194537989118431004098094955646627618143252042860928321196487367982540151430343,1742373338559495498458858736748476366822601,38182514079275646919488193031857798397145284463964324615258998898009088605525651239275992464865943712651406318796,44045416305794837099778989349779151221227435443378569729601199708684681694977657581887488693700313417399034755879723302231250,25963385905197413947661485484055763,30506011840789042432707510090341588,212692057335377215059368989879186529493,568963797081599231812241780004592347109152671688663739998054155965526187683401289052765255501916437322966,1034939118499831672498037118753654074785558988761458883990393059370536806394273000213484936407,346278497435313939672508409063586045145,30506011840787714159045607016864986,20991059103942202225720951568635434270502488446903857120251839573673666495011376577723727408650455726531604871013213950549218,102460365553585783292167485332236504682928372478861716360495515909932045672974244458798307,44284193000592734700102449826783400818358637324138488268577791793946959076,60127351070435823462028999465043928738177105377837271540662504515985276543232104704597637848885021849405884570853,7339764534965777740598992577630242222180394759895681974187118992707376017319454606224722921430718907003542758,7339764534965310481204214525538668568763460875299652232586690208057362752026153447867635905201397482274266343,7339764534965310481204214525538668568763460875299652232586690208057362752026153447867635905201397482274266344,1747805223165612392653747998189517231201513,29857420399139886651762124353084650,492563259969010265800941563619132623178668952906240936994843412128275388985463072543151872017974020620910172922027243,492563259969010265800908225496301226275086975501621507555507266833491380232221753384728319495748639178882116369882348,4035078225666132097441313789855082139721379290620958099889017080712842538241701779769297546329224075488450588215158611181,7339764534965310481201230586127620542621716818317879850586643497255187944740111660104802233595828722318023919,68694834412394766142810301865802698199576321432467699342427524534911176151300475022581414399760845160287820061936,212692057474026499459259540667647827186,30994037522090575153813840025558262,28559851264042208053661078337363191,26444801136754468152684244273406622285796160766867989964882076300299425677604034094343251727264560652666321569930052185988344,116933601937939536982780114292028967596159560752377,37682752606190047150485492958434542244082184639161287868860960604472067569685393961511570696254052323455003764099329038589179,21204497023377416170899944424274584381383366249801496420834361591455653116,17082750877800391027140279831313671117177778737795836374650742682819358011387479447325385201071419827152897524637044362497502712613149949,7871687354483501998481745929858229075831795608731890326782,3228125138763973163169463412281081821996601655206858186785574406189942978965792091994723352061589983384010880246784040191,47374697829508044332289,3238212052350250149847806846546718587130702068460097341132567361373524455122195688084457049334901901061067492466840673540,26043574681372147396584235627781382,3044608636876879049632366147849169917275613662746629293410254646973809554283210531707888437473564261178405162415003389028743948803405,48253119771935150450777737775642739960070743958033525558423245888214688165345116399313226099596449854499466616157,1633808795073425121983838784726577686963649792391973661353971880954174097935431859214364450143,74708332746279747064880678374706439906041285760379403850380364551440416250806685171341331952067823906039469186406,20991059103940849850563762929780044750796052861993327029307436905198500807873403536372956442602252020633104014197298699967853,2047352077690440415987104499884575604612463,395289557171692752492771227858065325752899534504399367583894140372161687438373048684091452931179874187195247514197447,213359267620377243752085420354783157705,14318456047314731561885420679146588914126265803,335779498205575279755650415656389982130255119128757007444111135275508431300155790075971383615246745562605591909902784529969552885,2058350199100515449185741215633288960455515570106215584890367175053333473040729720019494572832766328877317156964417194521209214861473614097393981699904662785995111444363961444916633087]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 1213203433012865305577432804686976010599917876676151739729822198265740002501851408794665041041562528093075315684496383368189393961505456753894278874802646657382996224912203118147169244274135568859185231417075825673135146838892392059379307403455420894143841156862348484596852646130370867370375076003802925236970655808748327025574684726783546751287308736098955274269393463469946693166924316400997365070850001789049698838417938704592863537024961081604104258570691586574193035163867730399795097623815094425825816971883811364244273857310116038755000369505791914774183760936440032429203699410090420351198088922909194421114036318806765820800658338096800837393916956494525566459621443342000272399045845308101666646334691773210625139940930461749513163816266663748827837702025790671910807348583297162899072550038375426886858395903309700513533213583002823362312636053309533597848070401021680873566516332295361958925092122327671962201571081745812495609747653516530316677545768476876580153677986581906959247822712039029782965855899524495268409240092806425490949251223638191426665427233935819320234224370742675667682344725749440769648443388791009401307563401253315455279680517415302244273692101583377020705706359430873017233048776292817932516010215169512880253883998828431254096401447822555967009034178932070716210737842754806819989259133455185496733637595079777687749246380590341089636197595028419092713289713338576593886649832458258384868134459915935120123186217861422756643589866036501397130838334702478666924774855544062522238611690947412930703776290507994800857153412942529191463269361379199106876823991742696903003063529500792759240277313983263328936449025029322360475242804137463829857692366291045141210333132993439739829216336408265230867756914622017319939980577557755777863284939230138500857871211474617651710124620214102796137900214887106609578660413600615761273767013243895299600297331478548054684785675828552552418420721991060548305318018459623899363156170264617536914629808991214861579669491272336240625869180917782571725644156688308704146683212345715319755311319991928896294257264061215249498230164419866347759607162443462490386540303938128398895106834818717369533465240021623869158056423383931083137226081012180420006060478358194041473489837473877465634874959777927929374946553924816638917193617217412682254625267736061361166517772440756796640510267333473731259741064441206974992252724225423121038181022805981349652385227891447113130923771711206888927876095074166792695665394180815066714619637500356221707082943406121831875422612515267986442228468013708604481963920870629082983541770549513546445648267565064010272280859622657411611144531613054337026922571610849203274111145918364241960299805755684843154792810416369729127063658554594228054145947851284160137732756896266513102668115992709506215818728311537322729002729046797681593714399858911411728244253260007753095250113447877066369394335594629089981467804174388195547918530116417197256357492926102510241620)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [29856964820279730287382827313307450,24989711411647998040291584386441143,87771913553172130672018449270587732997795544740720180823528080243829242773266595795768813024845078456,30506011848043778158188784126795705,312791155337426099564447277316979084469414170328795747248402586228022827640908880213691575586615425690111811816366010,38182514079275646919488193031857798397145284463964324615160913189409903171153904978725947288153678104243160063934,2221506864030021835537510339919148156198847,2562385144524194607631952095780692659973448296741193496124488318808647774679398476025240141190650130409292142418289860546,38182514079275646919488193031857798397145284463964324615504213151056084563061364951699602585460422631588018364356,8478221253775263880680339071748059573136283414754775624006302571343157910640504420061325010935749,568963797081644042126658455012109851794619626759951183425797718621882913160780243978003044772271718768592,17363000514100379571524840166891478,4660951429520617016248395202600069664721673261002134612660169056985953390600537012876160577858627027750461401,568963797548903444365712663564011631386786328856049035895152108624672446475150519783906732348946465791962,26859666439386342596571,1774680562993501004650818183886823831676920727601338702879005453299086425702398824547809750243645576502982581345124360461388368420863]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 61723025479584855241472424362428911613477365871584147595870443837729499378023997666983264849056622381921603215590109247045183004545216149541200107159882943346650088624653162438090754738152997187003014660787659405159375220780105187175229718242718278484416380383872856620681653390496149446398166698401456858815677892573897360329261005746045412420042711723461831041945899819685420926496448452458043286424015842811661625233500316172594776885058756229306775389774412467529800801348574818353446980034687269199978318620700728080716828526027574354325334692037854431640552889939073118636888381193303572577603299328989785691151010946805196102475142588097533936731209451381146709467435994002270929617306546146453368114061177944972683444612108441272854727018068229037324399142448978385382947862456889436793843908604167603629438896602483117504176923794684151336020652287796938607907134490866821291304406315234309262440352709184216284312614233336525844460881745506353180779359716342487888873854615934401581715600994315498057533953313777117948049615093783631876452803908869460131420991198581698856728408039803019234038220980457737676269339847411926651723723648141604111119426781992225124063133982609836431091623830240825900066930941529490035904827553274291712924529930380864814058931312024378750259232793848020790984217720182400322302991272276259019579118963293439361401198169297559067624690817736760043206382053717234423901618138582829001682366574856302133358071659359309508094888478448486407555339660021556954645106803984889429996451430936033992935640652408155941594403540770006597843502019698726561538232488723607316660850818749435259097184643285908672072321907568378696478358683936834208005492017137140133602800606930692534748324989587566309422302167698926861244104656914817976005918347757314314332206467934813111467842107466194430670355616803827443363273590076135978541428440743705241260681703972341602632771191317288449566538959417321357364041943292874557503104969014967354804410766981159863965038818138462847812704055692605987079913687844104174239719033238677698359646131809007826142173788089255881858964980366474413304453581322056068853633545984325924500165733744894876637143612055824273092275057859211872445247703283569693436421439851515821307998299908277589392193973193157414985500977006079623881281392156917420441406362282000499647286503033655401468589503683524525478813997835108738288867750763249997040681082620283707268690740605214765364654193880839741483347250724783616200935468838728767383244620026854389845423472891989932922434062476474471837104311217498932962426518367672304618314937692314578284685772661371377669722859843013363397314956259943176870588557055551347983563067155159599186908382982813958260712653044014232639498302932509997067375114635753712437987822012313744346026444366673938057910629802765192540)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [2562385144524194607631952095780692659973448296741193496124488318808647774679398476030557296602333626825825794118696149099,8478221253777024446588761331102277542163004417747735742539377698704556197886006000061924585775213,2562385144524194607631952095780692659973448296741193496124488318808647774679398486922252143130757004227367570789246279790,38182514079275646919488193031857798397145284463964324615160913189409903171154568943666920550838760533493685526639,38182514079275646919488193031857798397145284463964324615160913189409903171149916645681673346021503000528105349232,38182514079275646919488193031857798397145394932347439171738748532662507514348603427855557787059171747930176594033,312791155337426099564447277316979084469415075285790221694883827979571261557543760610058495615074106824514846729543794,312791155337426099564447277316979084469415075285790221694883827979571261557543759280992749203467133001057165266493555,5215247115260539538803119962611524553414383066094971593143542940069167589590644263227394217655023206550554015300113768564,5366550819054694338978271476596076030425889264893558908348464386741471161193193551975225000073781282611251466782891942006,2562385144524194607631952095780692659973448296741193496124490729387422515449792091013597034708797353859150613679683248248,312791155337426099564447277316979084469415075285790221694883950585208514597199870078447903350862804631287734084935801,2562385144524194607631952095780692659973440883333494761455623178181678839356142072316442570591875829278391799696588906618,1034939117892488264874476709980909546163548267620244021502589648114312510571375810367357198460,312791155337426099564447277316979084469415075285790221694883827979571261557543759281073878841881739682752954271637631,4660951425692827993101586063459203905901523982417520094624134910816638570697011299383793326498631519507161216,43962784309696056024909999936275054841248884858008034577190620257592423220579142756875863633537142088254725146543883752153217,4660951425692661184316466917902795348815234956818887100401130574419910386749519981144510603984313917041123458,3712296990905268523729948257031646548433421491362337595441323035541314408093949815987781206764508510662821055614794440835,312791155337426099564447277316979084469414170328795747250210391527814191700942596869286456720591422225393658370302084,38182514079275646919488193031857798397145394932347439171738748532662507514348602859849048844638125423591424106629,38182514079275646919488193031857798397145284463964324615160913189409903171153904978735850808467961146442353057926,38182514079275646919488193031857798397145284463964324615160913189409903171155898820699812784303023698611408052359,5366550819054694338978271476596076030425889264893558908348464386913131614588396698601046694242220148168061545744357761160,453161253772615786588128449344683416556814146894816601006020878347010348181468535313039926749725150182597495686799498,38182514079275646919488193031857798397145284463964324615160913189409903171145928718265778392255331999775503523980,312791155337426099564447277316979084469415075285790221694883827979571261557543758616459880949423803230849424131465357,312791155337426099564447277316979084469414170328795747247398200886560235239761922493549876353860826181045365130764430,4660951425692827993101586063459203905901523982417520094624134910816638570697011279571915666488515297334632591,38182514079275646919488193031857798397145394932347439171738748532662507514348603022108325673851488815169434394768,30411136949495959746395736121603248524766588857240269581855318307154447631106733197243987000288064434933868610595005455769745,204451227295550740930907628373386205446847865340104307862102566021531237135123259600130449625499219386840489446703489581897064594,20991059103942202225723194867826921993373942758855953064760729745798243423772111505079879316865508608255692118706310338420883,38182514079275646919488193031857798397145394932347439171738748532662507514348603427756517746884897294114460115092,20991059103942202225720951568635434270502427716267989085844463429757506289253797068145743405767554348106625477318930124087445,171958756179494520633106035250261477543955887851667366590906533620462345407893972594619922805583434959730328467147332101225947288,4660951429247210545270268608362205141159164477586468578847784819366435008741809484027053820901506252408365209,38182514079275646919488193031857798397145284463964324615160913189409903171151910893343354670524277306285724115099,2562385144524194607631952095780692659973448296741193496124489323194028151580261335683309675949258762673088929117853819036,656327848222774820026442249861048925239256552508154060387628922927657213159562665829095885742954350362118466578784413,4660951425692827993101586063459203905901523982417520094624134910816638570697579286080858087534839636087120030,4660951425692827993101586063459203905901523982417520094624134910816638570697741525550646672332146815711420575,312791155337426099564447277316979084469415075285790221694884073184851783868308538746291185202134440801997075605725345,2562385144524194607631952095780692659973448296741193496124490729264816878196752434900140636765440180321417280599537852578,171958756179494520633106035250261477543955887851667366590906533625400666983279005625566019045320758614812363491982994881273503907,38182514079275646919488193031857798397145394932347439171738778464947727522986882171069179632393373476167929143460,24957425206978212540861648944917676678358624840150802500004873969731442833417018502953150334305508968649842759008354197151909,2562385144524194607631952095780692659973440883333494761450686061343915424857824999011893656301965274387742667256056881318,163009484912430539457550648174943884809234895840918268425972981099473164519139835897156931051620271099567197987779708564432439960341842075816,312791155337426099564447277316979084469415075285790221694883827979571261557543756621887700714440726155807920815710377,38182514079275646919488193031857798397145284463964324615160913189409903171145928718265772347330959916260248363178,453161253772615786588128449344683416556814146894816601006020878347010348003040791000283849562840732727948158445920427,2085296738012743045305209940345907118796115568578593307452483237648847413499448174722337060623212392723620092000592278305097249824940,38182514079275646919488193031857798397145284463964324615504198184547630822868968776378904541984897676601968402605,312791155337426099564447277316979084469415075285790221694883827979571261557543756621968830352855037689598530468028590,30411136949495959746395736121603248524766588857240269581855318307957916653235132030342893996743704416813582815126188229501104,538812179050728020780813718901583553782514171460559027,898207095201810419871336140742347857129641909699980400418410571934435578537141655561789512565942340788404,312791155337426099564447277316979084469414170328795747248402586228022827640908880213691575586616458743826328756265266,898207095201810431309770518870130250967672742294751684098341161434552506493012828389408441866450488107315,4045165139252409084120750348783734038812305627129871420310867491787497292193057353688335602770583868959138583877985083730,7358112523893231053289640819247993146257586053408263852614215431202266829747941065534511028421323180573041109,9048524186843715864454692254182913133136835136427309474265,7358112523893231053289640637107963112673109181694493001828205881271407110572658955980047044646033561990832605,18217804213789270113516539010289748469328171982175126826471113524177811488492101286163526302140370577310025506131726503294583172031947263]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 942121705430758396980361857107163438509690906857319796008500603707943052313756148088749273207139658042676617237798308878796338363221378619893360519059288887622426217691823261480191735262932981270719199459830649379762707377949102426487001938846433500427929383722402794954886420500801094274783177526515862117338282443997486217481282182678643656774160274229351572210170114545763414966952378448608205064686031228892539636194653751651839760475867249966401068377778986116158475987752578835549840814481293295831682804178634038421439790319978843899139902146859139678023641659492242132814952828479397825580461754764164305065269878931814698967975021157030417936785329582482837153294048906723215870725689733695085686757690121219156325731533863582963156720798463157878259314191568543500919898634684881811372075981641975464124706999193102387153133717848713137044260675493569431429729876231147159519594098834660010985966722420217131350467577251126031259649195410463796243053254509109651516622097252800748427967914538929650309573077153716341808426132346836635195256796391782789803571054301781198492379452671950197294639841523362188446752926937894935851967395309019789183642774083829279797947931839858248834833924409584815658315503059242722591511425397989104273934966696795104866959779552294237267114299287674830020468237146113591412793640447490359582728720270141540522389714970630841483561246004162746035889801490240984237098262368767318076967896666960440524749687920833770613343299381972714210356088608871716703253590665700440871981144873204525288772551766933515621815520253570012193064239076629904246130988228612264646132121549375039851336490176533922801596312048224058281294416137438594709775132747295458049123829782447767602633431732696490686690323361075630722135512277568659225892749691848848662483584536773598811348000982762211029492914990666242657420312574025611171939088708677266171252724937565730596383284489171267746022919905038657702721737446023025779485759803684405502777852900138439539804566745131238589035283309421512551143700042928671512977042451385007590204774992633678190404046754694395809960244559456689719438067142359753839963242131652093742656866152698355603662077516638177997258578880438410177424515314047027067211362142512269244013709026243004325387744880838121329509232825722328188716221180881329163657277488665681741726302417655654002073929754263317566608041158046387884043043418030115133798300524757296192791798884340160173094595661851501165831253934009196083857907304268027391183030428463434036400188037234199284724196600401427699042427214996833029949312221803860392642049736983200977159594091403950010607734245819045698666787960020244025740995243667296269323438159689893004485023937256880400374811736557306460263253600642743989040152692730269148309897859730154782972239609111405388381639478796212635871141494208256698082745753055277493981469111909312254539870556571246785293712936555659754962347762930934796203211950274721068907085074738781941711907795094484487143490717008574792982532271627700877380044223616659872557303344518782074326807334392265122273556364418228)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [204451227295550740930907628373386205446847865340111718555813754258038948132804846840692509292448370740900328266413090395050320581,38182514079275646919488193031857798397145284463964324615283518826662942827265366804469260019543673137817500885702,30411136949495959746395736121603248524766588857240269581855318306150062289641217435885200447075021690487422730009607686693575,136961765566488278092219626100455334460856499187885519019739389340676522110486783381391920582221950004854564065717881019628242197516354953989,38182514079275647453562367337450615172212025422853645489744575203866841747939900473543831912575110827323043193658,4660951425692828058296187236900837359632125784282850555855644760725500298128551926943490234943051788349186875,568963797548903444365712663564011631386794557182378226834706669222813836303220400663551478316710028747580,38182514079275647420224244506053711590234620803424206153599280419858088506620742049991309687193668799266491048765,568963797081644049587660571990358214452909961152636626405922019209548543002062043576535248995285299471169,568963797081644046603721160942332072708852979380254626359211217034741256960274280742863643426525343228738,38182514079275647453562365844691659650106705708669757700631238748144687739490815038751736183208128051322428695363,312791155337426103939582913228395439490760912816210699716893293535386525172057881526535350853455641904219420992054084,4660951425692828058296187236900837359632044896214522774745321205119641097846702727747058284776783574640730949,3712296990905268523729948257031646548433421491362337595441323035639394122709366702922715416502128297676514567689143952201,568963797081644049090337320747423463691185880874965991011061605228995693545556100580593131586797915185994,1311151128865124829107952861421014423557473945281897340,349989309384411872476161300346581886087746568887201095596167601216940301912694266936160403655219013595449915258234977168425853835,20991059119949718750391669805448677863904947325772410031091497673180545237258250688208343518049023242521519255211463334273960,38182514079275646919496347641268766524418152012875810192479358233596853420210113860700494234410785755923252093865,233962301564917944548451073385712034731,568963797081644042126779968161415554946908442681474235185521715432881200258395398733686380509815390708652,38182514079275647820750332244771521695203245918882257311042312640257698702031452084284793069493384171100232065966,43962784309696056024909999936275054841248884858008034577190620257592374177727948007706954494898946613052736924563497403130800,4660951425692828054222115405745014492798238409990725572708252735925219805662720548742141088218202079292924860,249132000256373936449053191791709349601399479411895101059549130570120056351696840740414665123180394870401195232377703704356299727,1674864454005151669708400529505584202007721935827213578234891441459419241386781779729599027073866385507542147593641961716246963659728,568963797081644046106397902288703610758892391994040950408324923463263037616433642110439449600101967832061,20991059103942202372547421696550699212256514019239749272747060570164859479210038187228302463021344211025308349587145793577983]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 114625442241586301247210377161964908323443745824524948475566434013110796071470124523331072511903616122659623733520808624196757814415369407971810846724132523632266429470640888468790835391631266370981572289469159651332104503411772794091939300062923837424602368523205555570620061620523690886346172383942815053301284693384878340100691905350698417406666257500712471379451925565849851914311978971209762725292736800461720114724849597632226745240971275251443187944128167280961942184302952303081173774282390295068069596877539575827753802725841955362117557494886081212666178303606243084930307443013122331748474227571859030420531603688228858838211244360505879263705500153466989897438125056208582284930503059922317571607066994633021744657141360750173162256793383161631481268215999819398520275399706093323108239799252971291800328234140475481380193932007652970356882106168135211510562830034938204136777925129448265957278899012501939360803425538065302068900045379581301284280188616148614595640766276687897044194936785258410827832433680301165447427954965833128714164701421017274069955265891651717018225754525032591582456379367200937696183687527635544613786397702492323364167720790566693712984990353924490125452596065786693760449795747503445615227187548651478314229055929555578741729349767060778353544155947022304383723136389356108831067792119027813053758245959600048807746697159917240137181133704511585553724665674403852489456986385405449977685523799221978566043884869928521454778427487098661013742391401536605545676348764717638880811583366127702872007919392250367417398280427963200446624535085259714855491282886875483630019884596014128825438763334063258345489872992879982828476450513132389729836319647849631412518819694791470421607739697551567652145065819911103790637934018840537009453831562917026885854771607001729626154330827981420645866011042804489433029375374519830209679353391614042280360795733052421909904300937517957262865384546982830903048631446170164457802469248091503443063039271315145302467999455391688624627142396789383795913311901873204788953665207513545846098368132397012022428951300116317732586268614566069024688969782933870307877588578596252551097800099597514063694186940391141853800481080781207362297918495878355653756164988757961774066367667572674811551339736724828148773878116698384557085183753264100481173401309831279524908960347638385057558922495401228162990715874021114408893771577056542203863953897862896510128899513842583263605590541350510466038871819984605877359868037666934595803588286882702153499439514403870635781939964574220488392585943065950249290961982084317415816271393090955465557428873077346394550697189581495227753297841874404509270484720426179096268531265727153649508328150835302946184712429642183550250835603571890643662495789940044670614017940772954555129477339349526834250250051792543871889430015517400275809966924485127911316796068539990169980916994240980653298476118388543019385753537023078617996511013603200391135983862393)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [30505942510102213371373151262123019,568963797081644052571599975615929958778884655770056953508188616131212792058854808159274013059852978463787,69453588567981377486048909126466263597019815534185673327044935134847710751334550475979373717261231172,464243068015351733866581933453386266238647922349180029587778078772369662578690737544036249899485209374886716621562952,69453588510942876236164362184095440892897903657220603445531948071966149847522291960181225698766202244,568963797081644042126658455012109851794619626759951183425797718605546699469772977323198027319296238134708,69453588510942876236164362184095440892897903657220603445531948073960316547920210167641521229874177507,38182514108393149854892373191637569584585530862138224829984270493857660934680538681637111315193049223866542564839,312791155337426099564480705079837471147983413432081949166884727960787140093441916134760628969526309015438582043747833,76933870487724854479504658338967627268827943418962268202677076772324186287744590697635669855596982589380136348116439042620904205577283417006997466359295]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 85633090410336391209707203780900616545901773496256427943001741600444381867808957341836219942512672159388942287058320004474287356839560464985759995362060533628525424283212166050160811078757344733456778609179635529132473270007026448286679259437989846484252758554319838947886670533130930512204574464669061126095954221482475238345222788468650869689290324081783983354584850161454881477733526905115348482312851346701484798303384129859279804963238030886524536979405556916051036949863242014728548302234226136890229154562916735603269941566878936443223056371326110499817359731835970130633545200070578715547979872279232375376199122226060451364309096211301634560618844343622601716745398750651999336086187835175899849030979102757668990360350319865924247320110985780949720964336411110245151786185559511312838834631422507758267104170885290418022084527580061281754270431263565580051912316224284160401547928926519315218307391948458443395478428483393988734898491326420306708180143435524637014512214176276229894478081039657145961194116537755063638137139567002923580116540919376673908306546684866880718688966903013544113765040870261494487163515641498083388006748135325106564371685093045151391057613320055799673254522856938057440340401312132773354665974272699879566102197845156308584468463134288688373079479044027869311592722745922892336779045834344431293944428578101078377591707217904317231951597975282157613605729775714479419406687047779736592056226860875625285931112003703541173172346591314912590744322426584669143126308497798535918945755348992638814696255555801535066465860736713643010725711927759119832743906107050432736491823560865305902746041537480877414542053702473839302883196008477511613074139029901701088857054354257393415529064709264321828781127654876841389985615118480922755483229512939784569085709777759578680661129752841737429089934843893978981753921813805859532282698220508699098166386110000047460772317500934751635954727029499050446304655346972792467544756328177916438405519381105553376147994027173496134437053503247267228403454186792449690902264007094579393062315763509120831501025293599772761393014568719885202267227992621661225515341589640050985436969275966308728445032399424602720061898294456708035859667723724330248744441276433007007897375662302678516562576076268890256800099697915905062186630238665497973680753884277710366766820270388245180028117262687457017206611404521076813173263394408957778717100523993124433719570406705786123069421733631175402766863764670127974898770090597985188020696205882318138802537783320362856750418355805579409374180844757494226008843423558398111983000260004821776242421173491917338761938118440599704948176524595123513517570460893677893870892835075523952017046045791739420534768143397103796956854189251191949379517434978254657867007760974827545177214025248525593962376215277334928474749358732916001474114003120394536626588572183119356138398787798942670175618880192246809925454224066907105623758739860925606158183393849046429755119118132582164603199834813369618126597705248268767066319787380838882759484817961635143803961100788334333708)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [8478221253777206571797407493175712999621326130031811944034661629878680391636876425346796795045394]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 19 s11 9728 (Replay.Compact.unpack 19 9728 5008342477694261156642137143584281813823287185728333154456483391278397121821037670774014572233076)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Claims f s0) : Sat f 32566525340634699973512211395223295193467455958696207195906769891972985716744 := by
  have h := step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (init c)))))))))))) 9746
  rw [show get s12 9746 = 32566525340634699973512211395223295193467455958696207195906769891972985716744 by decide +kernel] at h
  exact h
end Q7.FiveReach.Reuse27
open Wedge Q7.FiveReach CertFive
theorem unit27 {f : Nat → Bool} {x : Nat} (h : CertFive.Valid f (CertFive.pos x)) : f x = true := by
  obtain ⟨i,hi,v⟩ := h
  simp [CertFive.pos,Nat.testBit_two_pow] at hi
  subst i
  simpa using v
theorem coord27 (q : Word 6) (x : Nat) (b : x < 64) :
    pack q = x ↔ q = (fun i : Fin 6 => x.testBit i.val) := by
  constructor
  · intro e; funext i; rw [← e,pack_bit]
  intro e
  obtain ⟨v,h⟩ := recover x b
  rw [← h] at e ⊢
  simp only [pack_bit] at e
  rw [e]
set_option maxHeartbeats 2000000 in
theorem block27 (f : Nat → Bool) (h : Replay.Sat f 32566525340634699973512211395223295193467455958696207195906769891972985716744)
    (b1 : f 1 = true)
    (b8 : f 8 = false)
    (b9 : f 9 = false)
    (b13 : f 13 = true)
    (b20 : f 20 = true)
    (b22 : f 22 = true)
    (b36 : f 36 = false)
    (b38 : f 38 = false)
    (b48 : f 48 = true)
    (b49 : f 49 = true)
    (b60 : f 60 = true)
    (b61 : f 61 = true)
    (b62 : f 62 = false)
    (b63 : f 63 = true)
    (b65 : f 65 = true)
    (b76 : f 76 = true)
    (b77 : f 77 = true)
    (b80 : f 80 = false)
    (b86 : f 86 = true)
    (b96 : f 96 = false)
    (b112 : f 112 = false)
    (b113 : f 113 = true)
    (b125 : f 125 = true)
    (b127 : f 127 = false) : False := by
  obtain ⟨i,hit,ok⟩ := h
  have lo : i < 255 := by
    by_contra! h
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (show 32566525340634699973512211395223295193467455958696207195906769891972985716744 < 2^255 by decide +kernel) (Nat.pow_le_pow_right (by decide) h))] at hit
    contradiction
  have c := (show ∀ z : Fin 255, (32566525340634699973512211395223295193467455958696207195906769891972985716744 : Nat).testBit z.val → z.val=3 ∨ z.val=16 ∨ z.val=18 ∨ z.val=27 ∨ z.val=41 ∨ z.val=45 ∨ z.val=72 ∨ z.val=76 ∨ z.val=97 ∨ z.val=99 ∨ z.val=121 ∨ z.val=123 ∨ z.val=124 ∨ z.val=127 ∨ z.val=131 ∨ z.val=153 ∨ z.val=155 ∨ z.val=160 ∨ z.val=173 ∨ z.val=192 ∨ z.val=224 ∨ z.val=227 ∨ z.val=251 ∨ z.val=254 by decide +kernel) ⟨i,lo⟩ hit
  rcases c with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b1,b8,b9,b13,b20,b22,b36,b38,b48,b49,b60,b61,b62,b63,b65,b76,b77,b80,b86,b96,b112,b113,b125,b127] at ok
set_option maxHeartbeats 1200000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H1_R1.H1 := by
  intro s q inj adj a b c d e f l b2 c2 d2 e2 sh has j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13
  let p : Wedge.Path := fun i => (s i,q i)
  have g : Good p := ⟨fun i j eq => inj i j (congrArg Prod.fst eq) (congrArg Prod.snd eq),adj⟩
  obtain ⟨t,u,h⟩ := projection p g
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
  have ne : s 0 ≠ s 51 := by
    have i := congrArg List.head? sh
    have j := congrArg List.getLast? sh
    rw [List.ofFn_succ] at i
    rw [List.ofFn_succ_last,List.replicate_succ' (n:=f)] at j
    simp [List.replicate_succ] at i
    simp [List.getLast?_append] at j
    simp [i,j]
  have incl : ([0, 12, 48, 21, 60] : List Nat) ⊆ u := by
    intro x hx
    have m : x ∈ ([0,12,48,60,21] : List Nat) := (show ([0, 12, 48, 21, 60]:List Nat) ⊆ [0,12,48,60,21] by decide) hx
    have lt : x < 64 := by simp at hx;omega
    exact Carries.port (has x m) lt h
  have full : ∀ x,x ∈ u ↔ x ∈ ([0, 12, 48, 21, 60]:List Nat) := by
    intro x;refine ⟨?_,fun e => incl e⟩
    intro a;by_contra no
    have b := (List.nodup_cons.mpr ⟨no,show ([0, 12, 48, 21, 60]:List Nat).Nodup by decide⟩).length_le_of_subset
      (show x::[0, 12, 48, 21, 60] ⊆ u from fun y hy => by rcases List.mem_cons.mp hy with rfl|m;exact a;exact incl m)
    simp [h.size] at b
  have hp : Physical u t p := ⟨g,h,ne,fun x hx => (h.ports x).mp (incl ((show CertFive.ports ⊆ [0, 12, 48, 21, 60] by decide) hx))⟩
  have result := Reuse27.last (total t p u) (Reuse27.link (t:=t) (p:=p) (d:=u) hp
    (fun x hx => incl ((show ([0, 12, 48, 21]:List Nat) ⊆ [0, 12, 48, 21, 60] by decide) hx))
    ⟨60,by decide,incl (by decide),fun x hx => (full x).mp hx⟩)
  have b1 : total t p u 1 = true := by
    exact unit27 (f:=total t p u) (x:=slot 0 0) (portPin (p:=p) (d:=u) (t:=t) hp 0 0 (incl (by decide)) (by decide))
  have b8 : total t p u 8 = false := by
    have eq : total t p u 8 = true ↔ (∃ i, q i = (fun h : Fin 6 => (7 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 7 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 7 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j11.mp (eq.mp z))
  have b9 : total t p u 9 = false := by
    have eq : total t p u 9 = true ↔ (∃ i, q i = (fun h : Fin 6 => (8 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 8 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 8 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j3.mp (eq.mp z))
  have b13 : total t p u 13 = true := by
    exact unit27 (f:=total t p u) (x:=slot 12 0) (portPin (p:=p) (d:=u) (t:=t) hp 12 0 (incl (by decide)) (by decide))
  have b20 : total t p u 20 = true := by
    have eq : total t p u 20 = true ↔ (∃ i, q i = (fun h : Fin 6 => (19 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 19 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 19 (by decide)]
    exact eq.mpr (j4.mpr trivial)
  have b22 : total t p u 22 = true := by
    exact unit27 (f:=total t p u) (x:=slot 21 0) (portPin (p:=p) (d:=u) (t:=t) hp 21 0 (incl (by decide)) (by decide))
  have b36 : total t p u 36 = false := by
    have eq : total t p u 36 = true ↔ (∃ i, q i = (fun h : Fin 6 => (35 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 35 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 35 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j12.mp (eq.mp z))
  have b38 : total t p u 38 = false := by
    have eq : total t p u 38 = true ↔ (∃ i, q i = (fun h : Fin 6 => (37 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 37 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 37 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j6.mp (eq.mp z))
  have b48 : total t p u 48 = true := by
    have eq : total t p u 48 = true ↔ (∃ i, q i = (fun h : Fin 6 => (47 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 47 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 47 (by decide)]
    exact eq.mpr (j7.mpr trivial)
  have b49 : total t p u 49 = true := by
    exact unit27 (f:=total t p u) (x:=slot 48 0) (portPin (p:=p) (d:=u) (t:=t) hp 48 0 (incl (by decide)) (by decide))
  have b60 : total t p u 60 = true := by
    have eq : total t p u 60 = true ↔ (∃ i, q i = (fun h : Fin 6 => (59 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 59 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 59 (by decide)]
    exact eq.mpr (j8.mpr trivial)
  have b61 : total t p u 61 = true := by
    exact unit27 (f:=total t p u) (x:=slot 60 0) (portPin (p:=p) (d:=u) (t:=t) hp 60 0 (incl (by decide)) (by decide))
  have b62 : total t p u 62 = false := by
    have eq : total t p u 62 = true ↔ (∃ i, q i = (fun h : Fin 6 => (61 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 61 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 61 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j10.mp (eq.mp z))
  have b63 : total t p u 63 = true := by
    have eq : total t p u 63 = true ↔ (∃ i, q i = (fun h : Fin 6 => (62 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 62 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 62 (by decide)]
    exact eq.mpr (j2.mpr trivial)
  have b65 : total t p u 65 = true := by
    exact unit27 (f:=total t p u) (x:=slot 0 1) (portPin (p:=p) (d:=u) (t:=t) hp 0 1 (incl (by decide)) (by decide))
  have b76 : total t p u 76 = true := by
    have eq : total t p u 76 = true ↔ (∃ i, q i = (fun h : Fin 6 => (11 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 11 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 11 (by decide)]
    exact eq.mpr (j1.mpr trivial)
  have b77 : total t p u 77 = true := by
    exact unit27 (f:=total t p u) (x:=slot 12 1) (portPin (p:=p) (d:=u) (t:=t) hp 12 1 (incl (by decide)) (by decide))
  have b80 : total t p u 80 = false := by
    have eq : total t p u 80 = true ↔ (∃ i, q i = (fun h : Fin 6 => (15 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 15 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 15 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j9.mp (eq.mp z))
  have b86 : total t p u 86 = true := by
    exact unit27 (f:=total t p u) (x:=slot 21 1) (portPin (p:=p) (d:=u) (t:=t) hp 21 1 (incl (by decide)) (by decide))
  have b96 : total t p u 96 = false := by
    have eq : total t p u 96 = true ↔ (∃ i, q i = (fun h : Fin 6 => (31 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 31 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 31 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j13.mp (eq.mp z))
  have b112 : total t p u 112 = false := by
    have eq : total t p u 112 = true ↔ (∃ i, q i = (fun h : Fin 6 => (47 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 47 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 47 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j5.mp (eq.mp z))
  have b113 : total t p u 113 = true := by
    exact unit27 (f:=total t p u) (x:=slot 48 1) (portPin (p:=p) (d:=u) (t:=t) hp 48 1 (incl (by decide)) (by decide))
  have b125 : total t p u 125 = true := by
    exact unit27 (f:=total t p u) (x:=slot 60 1) (portPin (p:=p) (d:=u) (t:=t) hp 60 1 (incl (by decide)) (by decide))
  have b127 : total t p u 127 = false := by
    have eq : total t p u 127 = true ↔ (∃ i, q i = (fun h : Fin 6 => (62 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 62 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 62 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j0.mp (eq.mp z))
  exact block27 (total t p u) result b1 b8 b9 b13 b20 b22 b36 b38 b48 b49 b60 b61 b62 b63 b65 b76 b77 b80 b86 b96 b112 b113 b125 b127
